import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Transport

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem centered_kernel_transport_bound
    (F : E × E → ℝ) {U Q : Set E} (_hU : IsOpen U) (hQopen : IsOpen Q)
    (hconv : Convex ℝ U) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ z ∈ U ×ˢ Q, ContDiffAt ℝ 1 F z)
    (hS : ∀ q ∈ Q, ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fun z => F (z, q)) x -
        fderiv ℝ (fun z => F (z, q)) y‖ ≤ A * ‖x - y‖)
    (hQ : ∀ q ∈ Q, ∀ r ∈ Q, ∀ x ∈ U,
      ‖fderiv ℝ (fun z => F (z, q)) x -
        fderiv ℝ (fun z => F (z, r)) x‖ ≤ B * ‖q - r‖)
    {q x y a b : E} (hq : q ∈ Q) (hx : x ∈ U) (hy : y ∈ U)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    HasDerivAt
      (fun t : ℝ => F (x + t • a, q + t • b) -
        F (y + t • a, q + t • b))
      (fderiv ℝ F (x, q) (a, b) -
        fderiv ℝ F (y, q) (a, b)) 0 ∧
    |fderiv ℝ F (x, q) (a, b) -
      fderiv ℝ F (y, q) (a, b)| ≤ (A + B) * ‖x - y‖ := by
  let S : E → E → E →L[ℝ] ℝ :=
    fun p z => fderiv ℝ (fun w : E => F (w, p)) z
  let P : E → E → E →L[ℝ] ℝ :=
    fun z p => fderiv ℝ (fun r : E => F (z, r)) p

  have hfull (z : E) (hz : z ∈ U) (p : E) (hp : p ∈ Q) :
      HasFDerivAt F (fderiv ℝ F (z, p)) (z, p) :=
    ((hF (z, p) ⟨hz, hp⟩).differentiableAt (by norm_num)).hasFDerivAt

  have hspace (z : E) (hz : z ∈ U) (p : E) (hp : p ∈ Q) :
      HasFDerivAt (fun w : E => F (w, p)) (S p z) z := by
    have hd :=
      (hfull z hz p hp).comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) p z))
    exact hd.differentiableAt.hasFDerivAt

  have hpole (z : E) (hz : z ∈ U) (p : E) (hp : p ∈ Q) :
      HasFDerivAt (fun r : E => F (z, r)) (P z p) p := by
    have hd :=
      (hfull z hz p hp).comp p
        ((hasFDerivAt_const (𝕜 := ℝ) z p).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) p))
    exact hd.differentiableAt.hasFDerivAt

  have hcenter (p : E) (hp : p ∈ Q) (r : E) (hr : r ∈ Q) :
      ‖(F (x, p) - F (y, p)) - (F (x, r) - F (y, r))‖ ≤
        (B * ‖x - y‖) * ‖p - r‖ := by
    have hd (z : E) (hz : z ∈ U) :
        HasFDerivAt (fun w : E => F (w, p) - F (w, r))
          (S p z - S r z) z :=
      (hspace z hz p hp).sub (hspace z hz r hr)
    have hbound (z : E) (hz : z ∈ U) :
        ‖fderiv ℝ (fun w : E => F (w, p) - F (w, r)) z‖ ≤
          B * ‖p - r‖ := by
      rw [(hd z hz).fderiv]
      exact hQ p hp r hr z hz
    have hm :=
      hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => (hd z hz).differentiableAt)
        hbound hy hx
    have heq :
        (F (x, p) - F (x, r)) - (F (y, p) - F (y, r)) =
          (F (x, p) - F (y, p)) - (F (x, r) - F (y, r)) := by
      ring
    rw [heq] at hm
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm

  have hpbound : ‖P x q - P y q‖ ≤ B * ‖x - y‖ := by
    apply ((hpole x hx q hq).sub (hpole y hy q hq)).le_of_lip'
      (mul_nonneg hB (norm_nonneg _))
    filter_upwards [hQopen.mem_nhds hq] with r hr
    exact hcenter r hr q hq

  have hsplit (z : E) (hz : z ∈ U) :
      fderiv ℝ F (z, q) (a, b) = S q z a + P z q b := by
    have hs :=
      (hfull z hz q hq).comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) q z))
    have hp :=
      (hfull z hz q hq).comp q
        ((hasFDerivAt_const (𝕜 := ℝ) z q).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) q))
    have hsval : S q z a = fderiv ℝ F (z, q) (a, 0) := by
      have he := congrArg (fun L : E →L[ℝ] ℝ => L a) hs.fderiv
      simpa [S, Function.comp_def] using he
    have hpval : P z q b = fderiv ℝ F (z, q) (0, b) := by
      have he := congrArg (fun L : E →L[ℝ] ℝ => L b) hp.fderiv
      simpa [P, Function.comp_def] using he
    rw [hsval, hpval, ← map_add]
    simp

  have hcurve (z : E) :
      HasDerivAt
        (fun t : ℝ => (z + t • a, q + t • b))
        (a, b) 0 := by
    have haCurve :
        HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
    have hbCurve :
        HasDerivAt (fun t : ℝ => q + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add q
    exact haCurve.prodMk hbCurve

  have htransport (z : E) (hz : z ∈ U) :
      HasDerivAt (fun t : ℝ => F (z + t • a, q + t • b))
        (fderiv ℝ F (z, q) (a, b)) 0 := by
    have hd := hfull z hz q hq
    have hc := hcurve z
    have hd' :
        HasFDerivAt F (fderiv ℝ F (z, q))
          ((fun t : ℝ => (z + t • a, q + t • b)) 0) := by
      simpa using hd
    exact hd'.comp_hasDerivAt 0 hc

  refine ⟨(htransport x hx).sub (htransport y hy), ?_⟩
  rw [hsplit x hx, hsplit y hy]
  have heq :
      S q x a + P x q b - (S q y a + P y q b) =
        (S q x - S q y) a + (P x q - P y q) b := by
    simp only [sub_apply]
    ring
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖(S q x - S q y) a + (P x q - P y q) b‖
        ≤ ‖(S q x - S q y) a‖ + ‖(P x q - P y q) b‖ :=
      norm_add_le _ _
    _ ≤ ‖S q x - S q y‖ * ‖a‖ + ‖P x q - P y q‖ * ‖b‖ :=
      add_le_add
        ((S q x - S q y).le_opNorm a)
        ((P x q - P y q).le_opNorm b)
    _ ≤ (A * ‖x - y‖) * ‖a‖ + (B * ‖x - y‖) * ‖b‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right (hS q hq x hx y hy) (norm_nonneg a))
        (mul_le_mul_of_nonneg_right hpbound (norm_nonneg b))
    _ ≤ (A * ‖x - y‖) * 1 + (B * ‖x - y‖) * 1 :=
      add_le_add
        (mul_le_mul_of_nonneg_left ha (mul_nonneg hA (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hb (mul_nonneg hB (norm_nonneg _)))
    _ = (A + B) * ‖x - y‖ := by ring

end RadialPower.Transport
