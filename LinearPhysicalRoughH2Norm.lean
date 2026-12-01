import LinearLocalRoughH2Norm
import LinearPhysicalRoughH2
import LinearGraphSobolevNorm
import LinearRigidSobolevNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry
open ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem w22Size_restrict_le {Ω U : Set E} (hU : IsOpen U) (hsub : U ⊆ Ω)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) Ω)
    (v : DeGiorgi.MemW1pWitness 2 u U)
    (vd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => v.weakGrad x j) U) :
    w22Size v vd ≤ w22Size w wd := by
  rw [w22Size_congr_ae hU v vd (w.restrict hU hsub)
    (fun j => (wd j).restrict hU hsub) (Eventually.of_forall (fun _ => rfl))]
  exact add_le_add (restrictWitness_w12Size_le hU hsub w)
    (Finset.sum_le_sum (fun j _ => restrictWitness_w12Size_le hU hsub (wd j)))

/-- The inverse oriented graph map controls both true Sobolev orders with a
constant depending only on the compact graph, uniformly in the rigid chart. -/
theorem oriented_graph_return_w22Size_uniform {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : E ≃ₗᵢ[ℝ] E) (a : E) (Ω : Set E) (_hΩ : IsOpen Ω)
      (u : E → ℝ) (w : DeGiorgi.MemW1pWitness 2 u Ω)
      (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) Ω)
      (v : DeGiorgi.MemW1pWitness 2
        (u ∘ (orientedGraphChart e a (hχ.of_le (by norm_num))).symm)
        ((orientedGraphChart e a (hχ.of_le (by norm_num))).symm ⁻¹' Ω))
      (vd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => v.weakGrad x j)
        ((orientedGraphChart e a (hχ.of_le (by norm_num))).symm ⁻¹' Ω)),
      w22Size v vd ≤ C*w22Size w wd := by
  obtain ⟨C,hC,hCb⟩ := graph_w22Size_uniform hχ.neg hc.neg
  refine ⟨4*C,by positivity,?_⟩
  intro e a Ω hΩ u w wd v vd
  have hgf : ∀ (z : DeGiorgi.MemW1pWitness 2 (u ∘ euclideanGraphFlatten χ)
      (euclideanGraphFlatten χ ⁻¹' Ω))
      (zd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x j)
        (euclideanGraphFlatten χ ⁻¹' Ω)), w22Size z zd ≤ C*w22Size w wd := by
    rw [euclideanGraphFlatten_eq_lift_neg]
    exact hCb Ω hΩ u w wd
  obtain ⟨z,hz⟩ := memW2_graph_flatten hΩ hχ hc ⟨w,fun j => (wd j).memW1p⟩
  let zd := fun j => (hz j).someWitness
  have hgb := hgf z zd
  have hS : IsOpen (euclideanGraphFlatten χ ⁻¹' Ω) :=
    hΩ.preimage (euclideanGraphFlatten_contDiff hχ).continuous
  have he : Rigid.chart e.symm (-e.symm a) = (Rigid.chart e a).symm := by
    ext x
    simp [Rigid.chart_apply, Rigid.chart_symm_apply, sub_eq_add_neg]
  have hbb : w22Size v vd ≤ 4*w22Size z zd := by
    have hh := Rigid.chart_w22Size_le e.symm (-e.symm a) hS z zd
    rw [he] at hh
    exact hh v vd
  exact hbb.trans ((mul_le_mul_of_nonneg_left hgb (by norm_num)).trans_eq (by ring))

/-- A real chart H2 norm returns to any actual physical-patch witnesses. -/
theorem graph_H2_returns_original_patch_norm {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : E ≃ₗᵢ[ℝ] E) (a : E) (Ω : Set E) (_hΩ : IsOpen Ω)
      (c0 : E) (r R : ℝ) (_hrR : r ≤ R)
      (_hdom : ∀ x ∈ ball c0 R,
        orientedGraphChart e a (hχ.of_le (by norm_num)) x ∈ Ω ↔ x ∈ HalfPlane)
      (v P : E → ℝ) (w : DeGiorgi.MemW1pWitness 2 v HalfPlane)
      (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j) HalfPlane)
      (_he : EqOn v (P ∘ orientedGraphChart e a (hχ.of_le (by norm_num)))
        (ball c0 r ∩ HalfPlane)),
      ∀ (z : DeGiorgi.MemW1pWitness 2 P
          (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c0 r)))
        (zd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => z.weakGrad x j)
          (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c0 r))),
        w22Size z zd ≤ C*w22Size w wd := by
  obtain ⟨C,hC,hCb⟩ := oriented_graph_return_w22Size_uniform hχ hc
  refine ⟨C,hC,?_⟩
  intro e a Ω hΩ c0 r R hrR hdom v P w wd he z zd
  let T := orientedGraphChart e a (hχ.of_le (by norm_num))
  have hhalf : IsOpen HalfPlane := isOpen_lt continuous_const (by fun_prop)
  have hU : IsOpen (Ω ∩ (T '' ball c0 r)) := hΩ.inter (T.isOpenMap _ isOpen_ball)
  have hsub : Ω ∩ (T '' ball c0 r) ⊆ T.symm ⁻¹' HalfPlane := by
    rintro y ⟨hy,x,hx,rfl⟩
    simpa only [mem_preimage,Homeomorph.symm_apply_apply] using
      (hdom x (ball_subset_ball hrR hx)).mp hy
  obtain ⟨wr,hwr⟩ := memW2_oriented_graph_return e a hhalf hχ hc
    ⟨w,fun j => (wd j).memW1p⟩
  let wrd := fun j => (hwr j).someWitness
  have hret := hCb e a HalfPlane hhalf v w wd wr wrd
  have heq : P =ᵐ[volume.restrict (Ω ∩ (T '' ball c0 r))] (v ∘ T.symm) := by
    apply (show EqOn P (v ∘ T.symm) (Ω ∩ (T '' ball c0 r)) from ?_).aeEq_restrict hU.measurableSet
    rintro y ⟨hy,x,hx,rfl⟩
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using
      (he ⟨hx,(hdom x (ball_subset_ball hrR hx)).mp hy⟩).symm
  rw [w22Size_congr_ae hU z zd (wr.restrict hU hsub)
    (fun j => (wrd j).restrict hU hsub) heq]
  exact (w22Size_restrict_le hU hsub wr wrd _ _).trans hret

/-- A fixed physical graph patch has a genuine H2 estimate by the original
L2 source norm. Both the patch and constant precede all solution data. -/
theorem oriented_local_original_H2_norm (e : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hc : HasCompactSupport χ)
    {c0 : E} {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ ball c0 R,
      x ∈ euclideanGraphLift χ ⁻¹' ((Rigid.chart e a) ⁻¹' Ω) ↔ x ∈ HalfPlane) :
    ∃ r > 0, r < R ∧ ∃ C : ℝ, 0 < C ∧
      ∀ f P : E → ℝ, MemLp f 2 (volume.restrict Ω) → ProjectionWeak.IsH01Poisson Ω f P →
        MemW2 P (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c0 r)) ∧
        ∀ (w : DeGiorgi.MemW1pWitness 2 P
            (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c0 r)))
          (wd : ∀ j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x j)
            (Ω ∩ (orientedGraphChart e a (hχ.of_le (by norm_num)) '' ball c0 r))),
          w22Size w wd ≤ C*l2Size Ω f := by
  obtain ⟨r,hr,hrR,η,hη,hηc,hηs,hη1,A,hA,hAb⟩ :=
    local_graph_uniform_rough_H2_norm (hΩ.preimage (Rigid.chart e a).continuous)
      (Rigid.chart_preimage_bounded e a hb) hχ hc hR hlocal
  obtain ⟨B,hB,hBb⟩ := graph_H2_returns_original_patch_norm (hχ.of_le (by norm_num)) hc
  refine ⟨r,hr,hrR,B*A,mul_pos hB hA,?_⟩
  intro f P hf hP
  obtain ⟨_,he,w,hw,hwb⟩ := hAb (f ∘ Rigid.chart e a) (P ∘ Rigid.chart e a)
    (hf.comp_measurePreserving (Rigid.chart_restrict_measurePreserving e a Ω))
    (Rigid.isH01Poisson_comp_chart e a hΩ hP)
  let wd := fun j => (hw j).someWitness
  refine ⟨graph_H2_returns_original_patch e a hΩ (hχ.of_le (by norm_num)) hc
    hrR.le hlocal ⟨w,hw⟩ he,?_⟩
  intro z zd
  have hb1 := hBb e a Ω hΩ c0 r R hrR.le hlocal _ P w wd he z zd
  have hb2 := hwb wd
  rw [Rigid.chart_l2Size_eq e a hf] at hb2
  exact hb1.trans ((mul_le_mul_of_nonneg_left hb2 hB.le).trans_eq (by ring))

end RadialPower.ProjectionBoundaryGeometry
