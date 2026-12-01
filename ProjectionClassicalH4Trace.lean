import ProjectionH4ClassicalHolder
import ProjectionClassicalTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Zero trace of the actual continuous H2 representative, including the closed
inner half-ball. Higher integrability is proved from the actual compact H2 data. -/
theorem compactH2_representative_zero_closed_boundary
    {K : Set V} (hK : IsCompact K) {f v : V → ℝ}
    (h0 : DeGiorgi.MemH01 f UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane)
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f)
    {c : V} {r : ℝ} (hr : 0 < r) (hv : Continuous v)
    (ha : v =ᵐ[volume.restrict (ball c (2*r) ∩ UpperHalfPlane)] f) :
    EqOn v (fun _ => 0) (closedBall c r ∩ {x : V | x 1 = 0}) := by
  obtain ⟨wq,hgrad⟩ := halfPlane_ae_compactH2_memW1q (q := 4) (by norm_num)
    hK hs w (fun i => (wd i).memW1p)
  have hg (i : Fin 2) : MemLp (fun x => w.weakGrad x i) (ENNReal.ofReal 4)
      (volume.restrict UpperHalfPlane) := by
    rw [← hgrad]
    exact wq.weakGrad_component_memLp i
  have hh := h01_continuous_representative_zero_boundary h0 w (p := 4) (by norm_num)
    wq.memLp hg (c := c) (R := 8*r) (by positivity) hv (by simpa only [show 8*r/4=2*r by ring] using ha)
  intro x hx
  apply hh
  refine ⟨?_,hx.2⟩
  rw [mem_ball]
  have hd := mem_closedBall.mp hx.1
  linarith

/-- Genuine H01 and a true fourth-order Sobolev witness tree produce one and
the same classical C2 representative with pointwise zero flat-boundary values. -/
theorem compactH4_exists_classical_zero_trace
    {K : Set V} (hK : IsCompact K) {f : V → ℝ}
    (h0 : DeGiorgi.MemH01 f UpperHalfPlane)
    (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane)
    (wdd : ∀ i j : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) UpperHalfPlane)
    (wddd : ∀ i j k : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => (wdd i j).weakGrad x k) UpperHalfPlane)
    (hs : f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f)
    {c : V} {r : ℝ} (hc : 0 ≤ c 1) (hr : 0 < r) :
    ∃ v : V → ℝ, Continuous v ∧
      (v =ᵐ[volume.restrict (ball c r ∩ UpperHalfPlane)] f) ∧
      ContDiffOn ℝ 2 v (closedBall c r ∩ {x : V | 0 ≤ x 1}) ∧
      EqOn v (fun _ => 0) (closedBall c r ∩ {x : V | x 1 = 0}) := by
  obtain ⟨_,_,_,_,hrep⟩ := halfPlane_compactH4_classical_holder_uniform
    (q := 4) (by norm_num) hK hc (r := 2*r) (by positivity)
  obtain ⟨v,hv,ha,hv2,_,_,_⟩ := hrep w wd wdd wddd hs
  refine ⟨v,hv,?_,?_,compactH2_representative_zero_closed_boundary hK h0 w wd hs hr hv ha⟩
  · exact ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball (by linarith : r ≤ 2*r))) ha
  · exact hv2.mono (inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith : r ≤ 2*r)))

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
