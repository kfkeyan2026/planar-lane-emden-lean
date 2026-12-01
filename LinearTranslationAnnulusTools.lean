import LinearPhysicalCellC3
import ProjectionPhysicalFourthRemainder
import ProjectionActualSlope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial
local notation "Plane" => RadialLaplacian.Plane

/-- True logarithmic spatial jets, uniformly over translations of a fixed annulus. -/
theorem translated_log_jets_on_annulus {d R : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ξ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      ContDiffAt ℝ 3 (fun y : Plane => Real.log ‖y-ξ‖) x ∧
      ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (fun y : Plane => Real.log ‖y-ξ‖) x‖ ≤ K := by
  let S : Set Plane := Metric.closedBall 0 R ∩ {x : Plane | d ≤ ‖x‖}
  have hS : IsCompact S :=
    (isCompact_closedBall (0 : Plane) R).inter_right (isClosed_le continuous_const continuous_norm)
  have hc (x : Plane) (hx : x ∈ S) : ContDiffAt ℝ 3 (fun y : Plane => Real.log ‖y‖) x :=
    (contDiffAt_norm ℝ (norm_pos_iff.mp (hd.trans_le hx.2))).log (ne_of_gt (hd.trans_le hx.2))
  have hb (j : Fin 3) : ∃ C : ℝ, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ (j : ℕ) (fun y : Plane => Real.log ‖y‖) x‖ ≤ C := by
    apply hS.exists_bound_of_continuousOn
    intro x hx
    exact ((hc x hx).continuousAt_iteratedFDeriv (by exact_mod_cast j.isLt.le)).continuousWithinAt
  choose C hC using hb
  let K : ℝ := max 1 (∑ j : Fin 3, |C j|)
  refine ⟨K,le_max_left _ _,?_⟩
  intro ξ x hdx hxR
  have hx : x-ξ ∈ S := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using hxR,hdx⟩
  refine ⟨(hc (x-ξ) hx).comp x (contDiffAt_id.sub contDiffAt_const),?_⟩
  intro n hn
  rw [iteratedFDeriv_comp_sub (f := fun y : Plane => Real.log ‖y‖) n ξ x]
  let j : Fin 3 := ⟨n,by omega⟩
  calc
    _ ≤ C j := hC j (x-ξ) hx
    _ ≤ |C j| := le_abs_self _
    _ ≤ ∑ i : Fin 3, |C i| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)
    _ ≤ K := le_max_right _ _

/-- Local decomposition removes the large constant part of a physical cell
before taking its positive-order spatial jets. -/
theorem physical_cell_positive_jet_bound {w : ℝ → ℝ} {A q δ b c : ℝ}
    (hδ : 0 < δ) (ξ x : Plane) (hx : x ≠ ξ) {n : ℕ} (hn : 0 < n)
    (hlog : ContDiffAt ℝ n (fun y : Plane => Real.log ‖y-ξ‖) x)
    (hrem : ContDiffAt ℝ n (fun y : Plane => (A/q)*logTailRemainder w b c (‖y-ξ‖/δ)) x) :
    ‖iteratedFDeriv ℝ n (fun y : Plane => (A/q)*(q+w (δ⁻¹*‖y-ξ‖))) x‖ ≤
      |(A/q)*b| *‖iteratedFDeriv ℝ n (fun y : Plane => Real.log ‖y-ξ‖) x‖+
      ‖iteratedFDeriv ℝ n (fun y : Plane => (A/q)*logTailRemainder w b c (‖y-ξ‖/δ)) x‖ := by
  let rem := fun y : Plane => (A/q)*logTailRemainder w b c (‖y-ξ‖/δ)
  let logf := fun y : Plane => Real.log ‖y-ξ‖
  let z := (A/q)*(q+c+b*Real.log δ)
  have he : (fun y : Plane => (A/q)*(q+w (δ⁻¹*‖y-ξ‖))) =ᶠ[𝓝 x]
      (fun y => z+ (-(A/q)*b)*logf y+rem y) := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds hx] with y hy
    have hnz : ‖y-ξ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    dsimp [z,logf,rem,logTailRemainder]
    rw [Real.log_div hnz hδ.ne']
    simp only [div_eq_mul_inv, mul_comm ‖y-ξ‖ δ⁻¹]
    ring
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
  have hm : ContDiffAt ℝ n (fun y => (-(A/q)*b)*logf y) x := contDiffAt_const.mul hlog
  have hz : iteratedFDeriv ℝ n (fun _ : Plane => z) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hn) z]; rfl
  have hsum : iteratedFDeriv ℝ n (fun y => z+ (-(A/q)*b)*logf y+rem y) x =
      (-(A/q)*b) • iteratedFDeriv ℝ n logf x + iteratedFDeriv ℝ n rem x := by
    change iteratedFDeriv ℝ n (((fun _ : Plane => z)+(fun y => (-(A/q)*b)*logf y))+rem) x = _
    rw [iteratedFDeriv_add_apply
      (f := (fun _ : Plane => z)+(fun y => (-(A/q)*b)*logf y)) (g := rem)
      ((contDiffAt_const : ContDiffAt ℝ n (fun _ : Plane => z) x).add hm) hrem,
      iteratedFDeriv_add_apply (f := fun _ : Plane => z) (g := fun y => (-(A/q)*b)*logf y)
      contDiffAt_const hm,hz,zero_add]
    rw [show (fun y => (-(A/q)*b)*logf y)=(fun y => (-(A/q)*b) • logf y) from rfl,
      iteratedFDeriv_const_smul_apply' hlog]
  rw [hsum]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have ha : |-(A/q)*b|=|(A/q)*b| := by rw [neg_mul,abs_neg]
  rw [ha]
end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.translated_log_jets_on_annulus
#print axioms RadialPower.ProjectedLinear.physical_cell_positive_jet_bound
