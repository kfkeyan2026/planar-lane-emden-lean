import PaperConformalStress
import AllPathSourceRobinStressAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.AllPathSourceRobin
open RadialPower RadialPower.ReducedEquations
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.BoundaryFlux
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def closedVectorStress (Ω : Set Plane) (p q : ℝ) (u v : Plane→ℝ)
    (X : Plane→Plane) (x : Plane) : Plane :=
  ∑j : Fin 2,(∑i : Fin 2,X x i*closedStressEntry Ω p q u v i j x) • EuclideanSpace.single j 1

theorem closedVectorStress_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (p q : ℝ) (u v : Plane→ℝ) (X : Plane→Plane) {x : Plane} (hx : x∈Ω) :
    closedVectorStress Ω p q u v X x=
      ∑j : Fin 2,vectorNonlinearStress p q u v X j x • EuclideanSpace.single j 1 := by
  simp only [closedVectorStress,closedStressEntry_eq hΩ p q u v hx,vectorNonlinearStress]

theorem closedVectorStress_continuousOn {Ω : Set Plane}
    (hΩd : UniqueDiffOn ℝ (closure Ω)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : Plane → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    (hv : ContDiffOn ℝ 1 v (closure Ω)) (X : Plane→Plane) (hX : ContinuousOn X (closure Ω)) :
    ContinuousOn (closedVectorStress Ω p q u v X) (closure Ω) := by
  have hdu (i : Fin 2) : ContinuousOn (closedPartial Ω u i) (closure Ω) :=
    (hu.continuousOn_fderivWithin hΩd (by norm_num)).clm_apply continuousOn_const
  have hdv (i : Fin 2) : ContinuousOn (closedPartial Ω v i) (closure Ω) :=
    (hv.continuousOn_fderivWithin hΩd (by norm_num)).clm_apply continuousOn_const
  have he : ContinuousOn (nonlinearEnergy p q u v) (closure Ω) := by
    exact (((ProjectedLinear.max_rpow_contDiff_one (p := q+1) (by linarith)).continuous.comp_continuousOn
      hu.continuousOn).div_const _).add
      (((ProjectedLinear.max_rpow_contDiff_one (p := p+1) (by linarith)).continuous.comp_continuousOn
      hv.continuousOn).div_const _)
  have hs (i j : Fin 2) : ContinuousOn (closedStressEntry Ω p q u v i j) (closure Ω) := by
    unfold closedStressEntry
    have hk : ContinuousOn (fun x => ∑ k : Fin 2, closedPartial Ω u k x * closedPartial Ω v k x)
        (closure Ω) := continuousOn_finsetSum _ (fun k _ => (hdu k).mul (hdv k))
    by_cases hij : i=j
    · simp only [hij,ite_true]
      exact (((hdu j).mul (hdv j)).add ((hdv j).mul (hdu j))).sub hk |>.add he
    · simp only [hij,ite_false,sub_zero,add_zero]
      exact ((hdu i).mul (hdv j)).add ((hdv i).mul (hdu j))
  apply continuousOn_finsetSum
  intro j _
  have hc : ContinuousOn (fun x : Plane => ∑ i : Fin 2, X x i*closedStressEntry Ω p q u v i j x)
      (closure Ω) := by
    apply continuousOn_finsetSum
    intro i _
    have hi : ContinuousOn (fun x : Plane => X x i) (closure Ω) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn hX
    exact hi.mul (hs i j)
  exact hc.smul (continuousOn_const (c := (EuclideanSpace.single j (1:ℝ) : Plane)))

theorem closedVectorStress_interior {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {u v : Plane → ℝ} (X : Plane→Plane)
    {x : Plane} (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hX : ContDiffAt ℝ 1 X x) (hCR : ConformalDifferential (fderiv ℝ X x))
    (hpu : -Laplacian.laplacian u x = (max (v x) 0)^p)
    (hpv : -Laplacian.laplacian v x = (max (u x) 0)^q) :
    ContDiffAt ℝ 1 (closedVectorStress Ω p q u v X) x ∧
      planarDivergence (closedVectorStress Ω p q u v X) x = nonlinearEnergy p q u v x*planarDivergence X x := by
  let F : Plane → Plane := fun y => ∑ j : Fin 2, vectorNonlinearStress p q u v X j y • EuclideanSpace.single j 1
  have hc : ContDiffAt ℝ 1 F x :=
    ContDiffAt.sum (fun j _ => (vectorNonlinearStress_contDiffAt hp hq hu hv hX j).smul contDiffAt_const)
  have hg : closedVectorStress Ω p q u v X =ᶠ[𝓝 x] F :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy => closedVectorStress_eq hΩ p q u v X hy
  refine ⟨hc.congr_of_eventuallyEq hg,?_⟩
  have hcomponent (j : Fin 2) : (fun y => F y j) = vectorNonlinearStress p q u v X j := by
    funext y
    dsimp only [F]
    simp [Fin.sum_univ_two,EuclideanSpace.single]
    fin_cases j <;> simp
  have hd (j : Fin 2) : (fderiv ℝ F x (EuclideanSpace.single j 1)) j =
      coordinatePartial (vectorNonlinearStress p q u v X j) j x := by
    have hh := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j).hasFDerivAt.comp x
      (hc.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt (fun y => F y j) _ x at hh
    rw [hcomponent] at hh
    rw [coordinatePartial,hh.fderiv]
    rfl
  unfold planarDivergence
  rw [hg.fderiv_eq,hd,hd]
  simpa only [Fin.sum_univ_two,planarDivergence] using vectorNonlinearStress_divergence hp hq hu hv hX hCR hpu hpv

theorem closedVectorStress_eq_covectorStress (Ω : Set Plane) {p q : ℝ}
    (hp : 0<p) (hq : 0<q) (u v : Plane→ℝ) (X : Plane→Plane) (x : Plane)
    (hu : u x=0) (hv : v x=0) :
    closedVectorStress Ω p q u v X x=
      covectorStress (fderivWithin ℝ u (closure Ω) x)
        (fderivWithin ℝ v (closure Ω) x) (X x) := by
  have he : nonlinearEnergy p q u v x=0 := by
    simp [nonlinearEnergy,hu,hv,Real.zero_rpow (by linarith : q+1≠0),
      Real.zero_rpow (by linarith : p+1≠0)]
  ext j
  rw [covectorStress_coordinates]
  simp only [closedVectorStress,closedStressEntry,closedPartial,he,ite_self,add_zero,
    Fin.sum_univ_two,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases j <;> simp [EuclideanSpace.single]

end PlanarArxiv.BoundaryFlux
