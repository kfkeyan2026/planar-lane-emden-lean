import LinearClosedSmoothApprox

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every original continuous closed-domain datum has genuinely smooth
ambient approximants converging in the closed-domain uniform norm. -/
theorem closed_datum_smooth_sequence {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (f:closure Ω →ᵇ ℝ) :
    ∃fₙ:ℕ→(closure Ω →ᵇ ℝ),∃gₙ:ℕ→E→ℝ,
      (∀n,ContDiff ℝ ∞ (gₙ n)) ∧ (∀n (x:closure Ω),gₙ n x=fₙ n x) ∧
      Tendsto fₙ atTop (𝓝 f) := by
  classical
  let : CompactSpace (closure Ω):=isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hex (n:ℕ):∃g:E→ℝ,ContDiff ℝ ∞ g ∧
      ∀x (hx:x∈closure Ω),|g x-f ⟨x,hx⟩|<1/((n:ℝ)+1) :=
    closed_datum_smooth_approximation hb f (by positivity)
  choose g hg happrox using hex
  let fₙ (n:ℕ):closure Ω →ᵇ ℝ:=BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>g n x,(hg n).continuous.comp continuous_subtype_val⟩
  refine ⟨fₙ,g,hg,fun _ _=>rfl,?_⟩
  have hinv:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) := by
    have hn:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _=>by linarith) tendsto_natCast_atTop_atTop
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hnorm:∀n,‖fₙ n-f‖≤1/((n:ℝ)+1) := by
    intro n
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change |g n x-f x|≤1/((n:ℝ)+1)
    exact (happrox n x x.property).le
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _=>norm_nonneg _) hnorm hinv)

end RadialPower.ProjectedLinear
