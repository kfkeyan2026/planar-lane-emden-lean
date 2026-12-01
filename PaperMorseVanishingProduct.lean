import Mathlib

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.GroundStateEnergy

theorem vanishing_product_derivative {f g:ℝ→ℝ} {df:ℝ}
    (hf:HasDerivAt f df 0) (hf₀:f 0=0) (hg:ContinuousAt g 0):
    HasDerivAt (fun t=>f t*g t) (df*g 0) 0:=by
  have hd:=hasDerivAt_iff_tendsto_slope_zero.mp hf
  simp only [zero_add,hf₀,sub_zero,smul_eq_mul] at hd
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add,hf₀,zero_mul,sub_zero,smul_eq_mul,mul_assoc] using
    hd.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)

theorem finite_product_derivative_at_zero {ι:Type*} [Fintype ι]
    (f g:ι→ℝ→ℝ) (df:ι→ℝ)
    (hf:∀i,HasDerivAt (f i) (df i) 0) (hz:∀i,f i 0=0) (hg:∀i,ContinuousAt (g i) 0):
    HasDerivAt (fun t=>∑i,f i t*g i t) (∑i,df i*g i 0) 0:=
  HasDerivAt.fun_sum (fun i _=>vanishing_product_derivative (hf i) (hz i) (hg i))

variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous curve into a subtype near an interior point, equal to the
straight line on a neighborhood of zero. -/
theorem interior_line_germ {K:Set X} (a:K) (ha:(a:X)∈interior K) (v:X):
    ∃g:ℝ→K,g 0=a ∧ ContinuousAt g 0 ∧ ∀ᶠt in 𝓝 (0:ℝ),(g t:X)=(a:X)+t • v:=by
  classical
  let g (t:ℝ):K:=if h:(a:X)+t • v∈K then ⟨_,h⟩ else a
  have h₀:g 0=a:=by apply Subtype.ext;simp [g]
  have hline:ContinuousAt (fun t:ℝ=>(a:X)+t • v) 0:=continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev:∀ᶠt in 𝓝 (0:ℝ),(a:X)+t • v∈K:=hline (by simpa only [zero_smul,add_zero] using mem_interior_iff_mem_nhds.mp ha)
  have he:∀ᶠt in 𝓝 (0:ℝ),(g t:X)=(a:X)+t • v:=hev.mono (fun t h=>by simp only [g,dif_pos h])
  refine ⟨g,h₀,?_,he⟩
  apply tendsto_subtype_rng.mpr
  rw [h₀]
  have hl:Tendsto (fun t:ℝ=>(a:X)+t • v) (𝓝 0) (𝓝 (a:X)):=by
    simpa only [zero_smul,add_zero] using hline.tendsto
  exact hl.congr' (he.mono (fun _ h=>h.symm))

end PlanarArxiv.GroundStateEnergy
