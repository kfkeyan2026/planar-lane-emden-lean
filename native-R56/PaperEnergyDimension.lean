import PaperPhysicalSchur
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
noncomputable section
open Set Filter MeasureTheory
open PDELib.FunctionSpaces.Sobolev
open scoped Topology ENNReal Classical
namespace PlanarArxiv.PhysicalSchur

theorem energy_separable {Ω : Set Plane} (ho : IsOpen Ω) :
    TopologicalSpace.SeparableSpace (E ho) := by
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (DomainL2 Ω) := inferInstance
  let : SecondCountableTopology (PiLp 2 (fun _ : Fin 2 => DomainL2 Ω)) := inferInstance
  change TopologicalSpace.SeparableSpace (DirichletGradient.gradient ho).range
  infer_instance

theorem interpolating_tests {Ω : Set Plane} (ho : IsOpen Ω)
    {ι : Type*} [Fintype ι] (a : ι → Plane) (ha : Function.Injective a)
    (haΩ : ∀ i, a i ∈ Ω) :
    ∀ i, ∃ φ : H1Test Ω, ∀ j, φ.toFun (a j)=if j=i then 1 else 0 := by
  classical
  intro i
  let F : Set Plane := a '' {j | j ≠ i}
  have hc : IsClosed F := (Set.toFinite F).isClosed
  have hx : a i ∈ Ω \ F := by
    refine ⟨haΩ i,?_⟩
    rintro ⟨j,hj,he⟩
    exact hj (ha he)
  obtain ⟨f,hs,hcpt,hf,_,hfi⟩ := exists_contDiff_tsupport_subset
    (n := ⊤) ((ho.sdiff hc).mem_nhds hx)
  refine ⟨⟨f,hf,hcpt,fun x hx => (hs hx).1⟩,?_⟩
  intro j
  by_cases hji : j=i
  · simpa [hji] using hfi
  · rw [ite_eq_right hji]
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hs hmem).2 ⟨j,hji,rfl⟩

def testToH10 {Ω : Set Plane} (ho : IsOpen Ω) (φ : H1Test Ω) : H10 ho :=
  ⟨φ.toH1 ho,(smoothH1Submodule ho).le_topologicalClosure ⟨φ,rfl⟩⟩

theorem testToH10_ae {Ω : Set Plane} (ho : IsOpen Ω) (φ : H1Test Ω) :
    H10.toL2 ho (testToH10 ho φ)=ᵐ[volume.restrict Ω] φ.toFun :=
  φ.toH1_toL2_ae ho

/-- Arbitrarily many smooth test functions give actual independent Sobolev classes. -/
theorem finite_independent_tests {Ω : Set Plane} (ho : IsOpen Ω)
    {ι : Type*} [Fintype ι] (a : ι → Plane) (ha : Function.Injective a)
    (haΩ : ∀ i, a i ∈ Ω) :
    ∃ u : ι → H10 ho, LinearIndependent ℝ u := by
  classical
  choose φ hφ using interpolating_tests ho a ha haΩ
  let u : ι → H10 ho := fun i => testToH10 ho (φ i)
  refine ⟨u,?_⟩
  rw [Fintype.linearIndependent_iffₛ]
  intro c d hc i
  have hL : (∑ j, c j • H10.toL2 ho (u j) : DomainL2 Ω)=∑ j, d j • H10.toL2 ho (u j) := by
    have hm (c : ι → ℝ) : H10.toL2 ho (∑ j, c j • u j)=∑ j, c j • H10.toL2 ho (u j) := by
      change (H10.toL2 ho).toLinearMap.toAddMonoidHom (∑ j, c j • u j)=_
      rw [map_sum (H10.toL2 ho).toLinearMap.toAddMonoidHom]
      apply Finset.sum_congr rfl
      intro j _
      exact (H10.toL2 ho).toLinearMap.map_smul (c j) (u j)
    exact (hm c).symm.trans ((congrArg (H10.toL2 ho) hc).trans (hm d))
  have he (c : ι → ℝ) : ((∑ j, c j • H10.toL2 ho (u j) : DomainL2 Ω) : Plane → ℝ) =ᵐ[volume.restrict Ω]
        (fun x => ∑ j, c j*(φ j).toFun x) := by
      apply (Lp.coeFn_finsetSum Finset.univ (fun j => c j • H10.toL2 ho (u j))).trans
      have hterm (j : ι) : (c j • H10.toL2 ho (u j) : DomainL2 Ω) =ᵐ[volume.restrict Ω]
          (fun x => c j*(φ j).toFun x) :=
        (Lp.coeFn_smul (c j) (H10.toL2 ho (u j))).trans
          ((testToH10_ae ho (φ j)).const_smul (c j))
      have hsum := eventuallyEq_sum (s := Finset.univ) fun j _ => hterm j
      filter_upwards [hsum] with x hx
      simpa only [Finset.sum_apply] using hx
  have hs : (fun x => ∑ j, c j*(φ j).toFun x) =ᵐ[volume.restrict Ω]
      (fun x => ∑ j, d j*(φ j).toFun x) := by
    apply (he c).symm.trans
    rw [hL]
    exact he d
  have hcont (c : ι → ℝ) : Continuous (fun x => ∑ j, c j*(φ j).toFun x) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (φ j).smooth.continuous
  have hval := Measure.eqOn_open_of_ae_eq hs ho (hcont c).continuousOn (hcont d).continuousOn (haΩ i)
  simpa [hφ] using hval

theorem H10_infiniteDimensional {Ω : Set Plane} (ho : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℝ (H10 ho) := by
  intro hfinite
  let : FiniteDimensional ℝ (H10 ho) := hfinite
  obtain ⟨x,hx⟩ := hne
  have hinf : Ω.Infinite := infinite_of_mem_nhds x (ho.mem_nhds hx)
  let e := hinf.natEmbedding Ω
  let n := Module.finrank ℝ (H10 ho)+1
  let a : Fin n → Plane := fun i => e i
  have ha : Function.Injective a := by
    intro i j he
    apply Fin.ext
    exact e.injective (Subtype.ext he)
  obtain ⟨u,hu⟩ := finite_independent_tests ho a ha (fun i => (e i).property)
  have hc := hu.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hc
  omega

theorem energy_infiniteDimensional {Ω : Set Plane} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ¬ FiniteDimensional ℝ (E ho) := by
  intro hf
  let : FiniteDimensional ℝ (E ho) := hf
  exact H10_infiniteDimensional ho hne
    (FiniteDimensional.of_injective (DirichletGradient.planarEquiv ho hb).toLinearMap
      (DirichletGradient.planarEquiv ho hb).injective)

end PlanarArxiv.PhysicalSchur
