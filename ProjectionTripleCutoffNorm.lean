import ProjectionNestedQuantitativeH2
import ProjectionNestedQuantitativeH4
import ProjectionSobolevThirdSize

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

def graphCutoffProfile (Ω : Set EuclideanPlane) (χ : ℝ → ℝ)
    (η P : EuclideanPlane → ℝ) (x : EuclideanPlane) : ℝ :=
  η x*(euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x

theorem graphCutoffProfile_eqOn_of_one {Ω D : Set EuclideanPlane} {χ : ℝ → ℝ}
    {η P : EuclideanPlane → ℝ} (hDS : D ⊆ euclideanGraphLift χ ⁻¹' Ω)
    (hη : EqOn η (fun _ => 1) D) :
    EqOn (graphCutoffProfile Ω χ η P) (P ∘ euclideanGraphLift χ) D := by
  intro x hx
  simp only [graphCutoffProfile,hη hx,indicator_of_mem (hDS hx),one_mul]

/-- Three fixed nested cutoffs remove all higher solution norms from the
right-hand side. Only the original outer W1 size and actual forcing sizes
remain; no H2/H3 input about the outer solution is assumed. -/
theorem triple_localized_graph_H4_uniform_norm {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ)
    {η : Fin 3 → EuclideanPlane → ℝ}
    (hη : ∀ i,ContDiff ℝ 4 (η i)) (hηc : ∀ i,HasCompactSupport (η i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set EuclideanPlane) (D : Fin 3 → Set EuclideanPlane)
      (_hD : ∀ i,IsOpen (D i))
      (_hDS : ∀ i,D i ⊆ euclideanGraphLift χ ⁻¹' Ω) (_hDT : ∀ i,D i ⊆ HalfPlane)
      (f P v : EuclideanPlane → ℝ)
      (_hs : ∀ i,tsupport (η i) ∩ HalfPlane ⊆ D i)
      (_h01 : EqOn (η 0) (fun _ => 1) (D 1))
      (_h12 : EqOn (η 1) (fun _ => 1) (D 2))
      (wb : DeGiorgi.MemW1pWitness 2 v HalfPlane)
      (_hf0 : MemLp (fun x => η 0 x*f (euclideanGraphLift χ x)) 2 (volume.restrict HalfPlane))
      (wf1 : DeGiorgi.MemW1pWitness 2 (fun x => η 1 x*f (euclideanGraphLift χ x)) HalfPlane)
      (wf2 : DeGiorgi.MemW1pWitness 2 (fun x => η 2 x*f (euclideanGraphLift χ x)) HalfPlane)
      (wf2d : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wf2.weakGrad x i) HalfPlane),
      EqOn v (P ∘ euclideanGraphLift χ) (D 0) →
      (∀ i,LocalizedGraphPoisson Ω HalfPlane χ (η i) f P) →
      ∃ wv : DeGiorgi.MemW1pWitness 2 (graphCutoffProfile Ω χ (η 2) P) HalfPlane,
        (∀ j : Fin 2,MemW2 (fun x => wv.weakGrad x j) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2),MemW2 (fun x => wj.weakGrad x k) HalfPlane) ∧
        (∀ (j : Fin 2) (wj : DeGiorgi.MemW1pWitness 2 (fun x => wv.weakGrad x j) HalfPlane)
          (k : Fin 2) (wjk : DeGiorgi.MemW1pWitness 2 (fun x => wj.weakGrad x k) HalfPlane)
          (wjkd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => wjk.weakGrad x i) HalfPlane),
          w22Size wjk wjkd ≤ C*(l2Size HalfPlane (fun x => η 0 x*f (euclideanGraphLift χ x))+
            w12Size wf1+w22Size wf2 wf2d+w12Size wb)) := by
  obtain ⟨K0,hK0,hb0⟩ := localized_graph_poisson_H2_uniform_norm
    (hχ.of_le (by norm_num)) hχc ((hη 0).of_le (by norm_num)) (hηc 0)
  obtain ⟨K1,hK1,hb1⟩ := localized_graph_poisson_H3_uniform_norm
    (hχ.of_le (by norm_num)) hχc ((hη 1).of_le (by norm_num)) (hηc 1)
  obtain ⟨K2,hK2,hb2⟩ := localized_graph_poisson_H4_uniform_norm hχ hχc (hη 2) (hηc 2)
  obtain ⟨M,hM,hMb⟩ := compactC1MultiplyWitness_uniform_w12Size_le
    ((hη 1).of_le (by norm_num)) (hηc 1)
  let B := 5*M*K0+12*K1*(1+K0)
  refine ⟨K2*(1+B),by dsimp [B]; positivity,?_⟩
  intro Ω D hD hDS hDT f P v hs h01 h12 wb hf0 wf1 wf2 wf2d he hP
  have hT : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  let N := l2Size HalfPlane (fun x => η 0 x*f (euclideanGraphLift χ x))+
    w12Size wf1+w22Size wf2 wf2d+w12Size wb
  have hn0 := l2Size_nonneg HalfPlane (fun x => η 0 x*f (euclideanGraphLift χ x))
  have hn1 := w12Size_nonneg wf1
  have hn2 := w22Size_nonneg wf2 wf2d
  have hnb := w12Size_nonneg wb
  have h0N : l2Size HalfPlane (fun x => η 0 x*f (euclideanGraphLift χ x))+w12Size wb ≤ N := by
    dsimp [N]; linarith
  have h1N : w12Size wf1 ≤ N := by dsimp [N]; linarith
  have h2N : w22Size wf2 wf2d ≤ N := by dsimp [N]; linarith
  obtain ⟨w0,h0reg,h0bound⟩ := hb0 Ω (D 0) (hD 0) (hDS 0) (hDT 0)
    f P v (hs 0) wb hf0 he (hP 0)
  let wd0 (i : Fin 2) := (h0reg i).someWitness
  have h0b : w22Size w0 wd0 ≤ K0*N :=
    (h0bound wd0).trans (mul_le_mul_of_nonneg_left h0N hK0.le)
  have he0 := graphCutoffProfile_eqOn_of_one (P := P) (hDS 1) h01
  obtain ⟨w1,h1reg,h1reg2,h1bound⟩ := hb1 Ω (D 1) (hD 1) (hDS 1) (hDT 1)
    f P (graphCutoffProfile Ω χ (η 0) P) (hs 1) w0 wd0 wf1 he0 (hP 1)
  let wd1 (i : Fin 2) := (h1reg i).someWitness
  let wdd1 (i j : Fin 2) := (h1reg2 i (wd1 i) j).someWitness
  have h1b (i j : Fin 2) : w12Size (wdd1 i j) ≤ K1*(1+K0)*N := by
    apply (h1bound i (wd1 i) j (wdd1 i j)).trans
    calc
      _ ≤ K1*(N+K0*N) := mul_le_mul_of_nonneg_left (add_le_add h1N h0b) hK1.le
      _ = _ := by ring
  have hval : w12Size w1 ≤ M*K0*N := by
    rw [w12Size_congr_ae hT w1
      (compactC1MultiplyWitness hT w0 ((hη 1).of_le (by norm_num)) (hηc 1))
      (nested_cutoff_value_eq_ae hT (hDS 1) he0 (hs 1))]
    calc
      _ ≤ M*w12Size w0 := hMb HalfPlane hT _ w0
      _ ≤ M*w22Size w0 wd0 := mul_le_mul_of_nonneg_left (w22Size_first_le w0 wd0) hM.le
      _ ≤ M*(K0*N) := mul_le_mul_of_nonneg_left h0b hM.le
      _ = _ := by ring
  have hthird : w32Size w1 wd1 wdd1 ≤ B*N := by
    apply (w32Size_le_of_hessian_w12Size_le w1 wd1 wdd1 h1b).trans
    dsimp [B]
    nlinarith
  have he1 := graphCutoffProfile_eqOn_of_one (P := P) (hDS 2) h12
  obtain ⟨w2,h2reg,h2reg2,h2bound⟩ := hb2 Ω (D 2) (hD 2) (hDS 2) (hDT 2)
    f P (graphCutoffProfile Ω χ (η 1) P) (hs 2) w1 wd1 wdd1 wf2 wf2d he1 (hP 2)
  refine ⟨w2,h2reg,h2reg2,?_⟩
  intro j wj k wjk wjkd
  apply (h2bound j wj k wjk wjkd).trans
  rw [add_assoc (w22Size wf2 wf2d) (w22Size w1 wd1)]
  change K2*(w22Size wf2 wf2d+w32Size w1 wd1 wdd1) ≤ _
  calc
    _ ≤ K2*(N+B*N) := mul_le_mul_of_nonneg_left (add_le_add h2N hthird) hK2.le
    _ = _ := by dsimp [N]; ring

end RadialPower.ProjectionBoundaryGeometry
