import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.AllPathSourceRobin

/-- Once a component is O(E) on a fixed strip and its source mass is at
least cE, every power at least two gives a normalized density O(E). -/
theorem power_density_of_linear_smallness {w E α A c p : ℝ}
    (hw : 0≤w) (hE : 0<E) (hA : 0≤A) (hc : 0<c) (hp : 2≤p)
    (hwA : w≤A*E) (hα : c*E≤α) (hsmall : A*E≤1) :
    w^p/α≤A^2*E/c := by
  have hα0 : 0<α := (mul_pos hc hE).trans_le hα
  have hwp : w^p≤(A*E)^2 := by
    calc
      w^p ≤ (A*E)^p := Real.rpow_le_rpow hw hwA (by linarith)
      _ ≤ (A*E)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_ge' (mul_nonneg hA hE.le) hsmall (by norm_num) hp
      _ = (A*E)^2 := Real.rpow_two _
  calc
    w^p/α ≤ (A*E)^2/(c*E) := div_le_div₀ (sq_nonneg _) hwp (mul_pos hc hE) hα
    _ = A^2*E/c := by field_simp

/-- A genuine pointwise smallness estimate for the source left outside an
interior cutoff. No weak convergence of that source is assumed. -/
theorem cutoff_power_residual_bound {X : Type*} {Ω K : Set X}
    (χ w : X→ℝ) {E α A c p : ℝ}
    (hχ : ∀x,0≤χ x ∧ χ x≤1) (hone : ∀x∈Ω,x∉K → χ x=1)
    (hw : ∀x∈Ω,0≤w x) (hbound : ∀x∈Ω,x∈K → w x≤A*E)
    (hE : 0<E) (hA : 0≤A) (hc : 0<c) (hp : 2≤p)
    (hα : c*E≤α) (hsmall : A*E≤1) :
    ∀x∈Ω,|(1-χ x)*(w x)^p/α|≤A^2*E/c := by
  intro x hx
  by_cases hK : x∈K
  · have hf0 : 0≤(w x)^p/α := div_nonneg (Real.rpow_nonneg (hw x hx) _) ((mul_pos hc hE).trans_le hα).le
    rw [mul_div_assoc,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hχ x).2) hf0)]
    exact (mul_le_mul_of_nonneg_right (by linarith [(hχ x).1] : 1-χ x≤1) hf0).trans
      (by simpa only [one_mul] using power_density_of_linear_smallness (hw x hx) hE hA hc hp (hbound x hx hK) hα hsmall)
  · rw [hone x hx hK]
    simp only [sub_self,zero_mul,zero_div,abs_zero]
    positivity

/-- The resulting explicit residual budget tends to zero along the actual
small-energy sequence; variable exponents need only eventually exceed two. -/
theorem cutoff_power_residual_tendsToZero {X : Type*} {Ω K : Set X}
    (χ : X→ℝ) (w : ℕ→X→ℝ) (E α p : ℕ→ℝ) {A c : ℝ}
    (hχ : ∀x,0≤χ x ∧ χ x≤1) (hone : ∀x∈Ω,x∉K → χ x=1)
    (hA : 0≤A) (hc : 0<c) (hE0 : ∀ᶠn in atTop,0<E n)
    (hE : Tendsto E atTop (𝓝 0)) (hp : ∀ᶠn in atTop,2≤p n)
    (hw : ∀ᶠn in atTop,∀x∈Ω,0≤w n x)
    (hbound : ∀ᶠn in atTop,∀x∈Ω,x∈K → w n x≤A*E n)
    (hα : ∀ᶠn in atTop,c*E n≤α n) :
    (∀ᶠn in atTop,∀x∈Ω,|(1-χ x)*(w n x)^(p n)/α n|≤A^2*E n/c) ∧
    Tendsto (fun n=>A^2*E n/c) atTop (𝓝 0) := by
  have hsmall : ∀ᶠn in atTop,A*E n≤1 := by
    have ht : Tendsto (fun n=>A*E n) atTop (𝓝 0) := by simpa using hE.const_mul A
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).mono (fun _ h=>h.le)
  refine ⟨?_,by simpa using (hE.const_mul (A^2)).div_const c⟩
  filter_upwards [hE0,hp,hw,hbound,hα,hsmall] with n hn hpn hwn hbn han hsn
  exact cutoff_power_residual_bound χ (w n) hχ hone hwn hbn hn hA hc hpn han hsn

end PlanarPDE.AllPathSourceRobin
