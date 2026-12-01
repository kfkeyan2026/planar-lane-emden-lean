import PlanarPDE
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology

namespace PlanarPDE.KnownEntire

private theorem exterior_component_contact_impossible
    {D : Set Plane} (hD : IsOpen D)
    {w q B c : Plane → ℝ} {y : Plane} {t : ℝ}
    (hyD : y ∈ D)
    (hw2 : ContDiffAt ℝ 2 w y)
    (hB2 : ContDiffAt ℝ 2 B y)
    (ht : 0 < t)
    (hc : 0 ≤ c y)
    (hSup : 0 < -Laplacian.laplacian B y - c y * B y)
    (hEq : c y * q y ≤ -Laplacian.laplacian w y)
    (hbound : ∀ z ∈ closure D, -w z ≤ t * B z)
    (hqbound : -q y ≤ t * B y)
    (hcontact : -w y = t * B y) :
    False := by
  have hzero : -w y - t * B y = 0 := by
    rw [hcontact]
    ring
  have hmax :
      IsMaxOn (fun z => -w z - t * B z) (closure D) y := by
    intro z hz
    change -w z - t * B z ≤ -w y - t * B y
    rw [hzero]
    exact sub_nonpos.mpr (hbound z hz)
  have hlocal : IsLocalMax (fun z => -w z - t * B z) y :=
    hmax.isLocalMax
      (mem_of_superset (hD.mem_nhds hyD) subset_closure)
  have htB2 : ContDiffAt ℝ 2 (fun z => t * B z) y :=
    contDiffAt_const.mul hB2
  have hZ2 : ContDiffAt ℝ 2 (fun z => -w z - t * B z) y :=
    hw2.neg.sub htB2
  have hZlap :
      Laplacian.laplacian (fun z => -w z - t * B z) y ≤ 0 :=
    DifferentialGeometry.Analysis.laplacian_nonpos_of_localMax hZ2 hlocal
  have hscale :
      Laplacian.laplacian (fun z => t * B z) y =
        t * Laplacian.laplacian B y :=
    InnerProductSpace.laplacian_smul t hB2
  have hlin :
      Laplacian.laplacian (fun z => -w z - t * B z) y =
        -Laplacian.laplacian w y - t * Laplacian.laplacian B y := by
    change Laplacian.laplacian
      ((fun z => -w z) - (fun z => t * B z)) y = _
    rw [hw2.neg.laplacian_sub htB2, hscale]
    change Laplacian.laplacian (-w) y -
      t * Laplacian.laplacian B y = _
    rw [InnerProductSpace.laplacian_neg]
    simp only [Pi.neg_apply]
  have hqlower : -t * B y ≤ q y := by
    linarith [hqbound]
  have hclower : c y * (-t * B y) ≤ c y * q y :=
    mul_le_mul_of_nonneg_left hqlower hc
  have hstrict :
      0 < t * (-Laplacian.laplacian B y - c y * B y) :=
    mul_pos ht hSup
  rw [hlin] at hZlap
  nlinarith [hclower, hEq, hstrict]

theorem coupled_nonnegative_of_exterior_supersolution
    {D : Set Plane} (hD : IsOpen D)
    {u v B a b : Plane → ℝ}
    (hu : ContinuousOn u (closure D)) (hv : ContinuousOn v (closure D))
    (hB : ContinuousOn B (closure D))
    (hu2 : ∀ x ∈ D, ContDiffAt ℝ 2 u x)
    (hv2 : ∀ x ∈ D, ContDiffAt ℝ 2 v x)
    (hB2 : ∀ x ∈ D, ContDiffAt ℝ 2 B x)
    (hBp : ∀ x ∈ closure D, 0 < B x)
    (ha : ∀ x ∈ D, 0 ≤ a x) (hb : ∀ x ∈ D, 0 ≤ b x)
    (hSupU : ∀ x ∈ D, 0 < -Laplacian.laplacian B x - a x * B x)
    (hSupV : ∀ x ∈ D, 0 < -Laplacian.laplacian B x - b x * B x)
    (hEqU : ∀ x ∈ D, a x * v x ≤ -Laplacian.laplacian u x)
    (hEqV : ∀ x ∈ D, b x * u x ≤ -Laplacian.laplacian v x)
    (hboundary : ∀ x ∈ frontier D, 0 ≤ u x ∧ 0 ≤ v x)
    (htail : Tendsto (fun z => max (-u z / B z) (-v z / B z))
      (cocompact Plane) (𝓝 0)) :
    ∀ x ∈ closure D, 0 ≤ u x ∧ 0 ≤ v x := by
  intro x hx
  by_contra hnon
  let F : Plane → ℝ := fun z => max (-u z / B z) (-v z / B z)
  have hFc : ContinuousOn F (closure D) := by
    change ContinuousOn
      ((fun z => -u z / B z) ⊔ (fun z => -v z / B z)) (closure D)
    exact (hu.neg.div hB (fun z hz => (hBp z hz).ne')).sup
      (hv.neg.div hB (fun z hz => (hBp z hz).ne'))
  have hxpos : 0 < F x := by
    by_cases hux : 0 ≤ u x
    · have hvx : v x < 0 := by
        apply lt_of_not_ge
        intro hvx
        exact hnon ⟨hux, hvx⟩
      exact lt_of_lt_of_le
        (div_pos (neg_pos.mpr hvx) (hBp x hx))
        (le_max_right (-u x / B x) (-v x / B x))
    · exact lt_of_lt_of_le
        (div_pos (neg_pos.mpr (lt_of_not_ge hux)) (hBp x hx))
        (le_max_left (-u x / B x) (-v x / B x))
  obtain ⟨y, hy, hmax⟩ :=
    hFc.exists_isMaxOn' isClosed_closure hx (by
      have he : ∀ᶠ z in cocompact Plane ⊓ 𝓟 (closure D), F z < F x :=
        (htail.eventually (gt_mem_nhds hxpos)).filter_mono inf_le_left
      filter_upwards [he] with z hz
      exact hz.le)
  let t : ℝ := F y
  have ht : 0 < t :=
    lt_of_lt_of_le hxpos (hmax hx)
  have hyD : y ∈ D := by
    by_contra hny
    have hyfront : y ∈ frontier D := by
      change y ∈ closure D \ interior D
      rw [hD.interior_eq]
      exact ⟨hy, hny⟩
    obtain ⟨huy, hvy⟩ := hboundary y hyfront
    have hFy : F y ≤ 0 := by
      change max (-u y / B y) (-v y / B y) ≤ 0
      exact max_le_iff.mpr
        ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr huy)
            (hBp y hy).le,
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hvy)
            (hBp y hy).le⟩
    exact (not_lt_of_ge hFy) ht
  have huBound : ∀ z ∈ closure D, -u z ≤ t * B z := by
    intro z hz
    apply (div_le_iff₀ (hBp z hz)).mp
    exact le_trans (le_max_left (-u z / B z) (-v z / B z)) (hmax hz)
  have hvBound : ∀ z ∈ closure D, -v z ≤ t * B z := by
    intro z hz
    apply (div_le_iff₀ (hBp z hz)).mp
    exact le_trans (le_max_right (-u z / B z) (-v z / B z)) (hmax hz)
  rcases le_total (-v y / B y) (-u y / B y) with hleft | hright
  · have htEq : t = -u y / B y := by
      change max (-u y / B y) (-v y / B y) = -u y / B y
      exact max_eq_left hleft
    have hcontact : -u y = t * B y := by
      rw [htEq, div_mul_cancel₀ (-u y) (hBp y hy).ne']
    exact exterior_component_contact_impossible hD hyD
      (hu2 y hyD) (hB2 y hyD) ht (ha y hyD)
      (hSupU y hyD) (hEqU y hyD)
      huBound (hvBound y hy) hcontact
  · have htEq : t = -v y / B y := by
      change max (-u y / B y) (-v y / B y) = -v y / B y
      exact max_eq_right hright
    have hcontact : -v y = t * B y := by
      rw [htEq, div_mul_cancel₀ (-v y) (hBp y hy).ne']
    exact exterior_component_contact_impossible hD hyD
      (hv2 y hyD) (hB2 y hyD) ht (hb y hyD)
      (hSupV y hyD) (hEqV y hyD)
      hvBound (huBound y hy) hcontact

end PlanarPDE.KnownEntire
