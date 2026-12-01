import PaperMorseForceGramDerivative
import PaperReducedActualGramUniform

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction

/-- Recover each multiplier derivative from the two spatial force equations.
The Gram matrix is transposed in the force equation. -/
theorem two_force_rows_limit (B:ℕ→Fin 2→Fin 2→ℝ) (c f:ℕ→Fin 2→ℝ) (F:Fin 2→ℝ)
    {g:ℝ} (hg:g≠0) (hB:∀l j,Tendsto (fun n=>B n l j) atTop (𝓝 (if l=j then g else 0)))
    (hf:∀j,Tendsto (fun n=>f n j) atTop (𝓝 (F j)))
    (heq:∀ᶠn in atTop,∀j,∑l:Fin 2,c n l*B n l j=f n j):
    ∀l,Tendsto (fun n=>c n l) atTop (𝓝 (F l/g)):=by
  let det:=fun n=>B n 0 0*B n 1 1-B n 1 0*B n 0 1
  have hd:Tendsto det atTop (𝓝 (g*g)):=by
    simpa [det] using ((hB 0 0).mul (hB 1 1)).sub ((hB 1 0).mul (hB 0 1))
  have h₀:Tendsto (fun n=>(f n 0*B n 1 1-f n 1*B n 1 0)/det n) atTop (𝓝 (F 0/g)):=by
    have h:=(((hf 0).mul (hB 1 1)).sub ((hf 1).mul (hB 1 0))).div hd (mul_ne_zero hg hg)
    change Tendsto (fun n=>(f n 0*B n 1 1-f n 1*B n 1 0)/det n) atTop _ at h
    convert h using 2
    simp [field]
  have h₁:Tendsto (fun n=>(f n 1*B n 0 0-f n 0*B n 0 1)/det n) atTop (𝓝 (F 1/g)):=by
    have h:=(((hf 1).mul (hB 0 0)).sub ((hf 0).mul (hB 0 1))).div hd (mul_ne_zero hg hg)
    change Tendsto (fun n=>(f n 1*B n 0 0-f n 0*B n 0 1)/det n) atTop _ at h
    convert h using 2
    simp [field]
  intro l
  fin_cases l
  · change Tendsto (fun n=>c n 0) atTop (𝓝 (F 0/g))
    apply h₀.congr'
    filter_upwards [hd.eventually_ne (mul_ne_zero hg hg),heq] with n hn he
    apply (div_eq_iff hn).mpr
    rw [←he 0,←he 1]
    simp only [Fin.sum_univ_two,det]
    ring
  · change Tendsto (fun n=>c n 1) atTop (𝓝 (F 1/g))
    apply h₁.congr'
    filter_upwards [hd.eventually_ne (mul_ne_zero hg hg),heq] with n hn he
    apply (div_eq_iff hn).mpr
    rw [←he 0,←he 1]
    simp only [Fin.sum_univ_two,det]
    ring

theorem physical_multiplier_scale_limit (p δ:ℕ→ℝ) (G:ℕ→Fin 2→Fin 2→ℝ)
    (dc DF:ℕ→Fin 2→ℝ) (H:Fin 2→ℝ) {K g:ℝ} (hK:K≠0) (hg:g≠0)
    (hδ:∀n,δ n≠0)
    (hG:∀l j,Tendsto (fun n=>p n*δ n*G n l j) atTop (𝓝 (if l=j then g else 0)))
    (hF:∀j,Tendsto (fun n=>DF n j) atTop (𝓝 (H j)))
    (hforce:∀ᶠn in atTop,∀j,DF n j= -((p n)^2/K)*∑l:Fin 2,dc n l*G n l j):
    ∀l,Tendsto (fun n=>p n/δ n*dc n l) atTop (𝓝 ((-K*H l)/g)):=by
  apply two_force_rows_limit (fun n l j=>p n*δ n*G n l j) _ (fun n j=> -K*DF n j) _ hg hG
  · intro j;exact (hF j).const_mul _
  · filter_upwards [hforce] with n hn j
    rw [hn,Fin.sum_univ_two,Fin.sum_univ_two]
    field_simp [hδ n,hK]

end PlanarArxiv.Construction
