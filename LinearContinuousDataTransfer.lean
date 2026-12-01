import LinearClosedSmoothSequence
import LinearStarContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem closed_extensions_uniform_on_closure {Ω:Set E}
    {fₙ:ℕ→(closure Ω →ᵇ ℝ)} {f:closure Ω →ᵇ ℝ}
    (hf:Tendsto fₙ atTop (𝓝 f)) :
    TendstoUniformlyOn (fun n=>closedDatumExtension (fₙ n))
      (closedDatumExtension f) atTop (closure Ω) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hh:=Metric.tendstoUniformly_iff.mp
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf) ε hε
  filter_upwards [hh] with n hn
  intro x hx
  rw [closedDatumExtension_apply (fₙ n) x hx,closedDatumExtension_apply f x hx]
  exact hn ⟨x,hx⟩

/-- A genuine bounded linear solution operator inherits the already-proved
uniform smooth-forcing bound for every continuous datum. This bridge has
an explicit operator and smooth-data estimate; actual Fredholm construction
and the actual C1 estimate must supply them before manuscript acceptance. -/
theorem smooth_estimate_extends_to_continuous {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1≤w x)
    (S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
      ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))) (C:ℝ)
    (hsmooth:∀f g:closure Ω →ᵇ ℝ,
      (∃F:E→ℝ,ContDiff ℝ ∞ F ∧ ∀x:closure Ω,F x=f x) →
      (∃G:E→ℝ,ContDiff ℝ ∞ G ∧ ∀x:closure Ω,G x=g x) →
      ∀x (hx:x∈Ω),|(S (f,g)).1 ⟨x,subset_closure hx⟩|+
        |(S (f,g)).2 ⟨x,subset_closure hx⟩|≤
        C*(starGauge Ω w (closedDatumExtension f)+starGauge Ω w (closedDatumExtension g))) :
    ∀f g:closure Ω →ᵇ ℝ,∀x (hx:x∈Ω),
      |(S (f,g)).1 ⟨x,subset_closure hx⟩|+|(S (f,g)).2 ⟨x,subset_closure hx⟩|≤
      C*(starGauge Ω w (closedDatumExtension f)+starGauge Ω w (closedDatumExtension g)) := by
  intro f g x hx
  obtain ⟨fₙ,F,hFc,hFe,hfl⟩:=closed_datum_smooth_sequence hb f
  obtain ⟨gₙ,G,hGc,hGe,hgl⟩:=closed_datum_smooth_sequence hb g
  have hSl:=S.continuous.tendsto (f,g) |>.comp (hfl.prodMk_nhds hgl)
  let y:closure Ω:=⟨x,subset_closure hx⟩
  have hU:=((BoundedContinuousFunction.lipschitz_eval_const y).continuous.tendsto _).comp hSl.fst_nhds
  have hV:=((BoundedContinuousFunction.lipschitz_eval_const y).continuous.tendsto _).comp hSl.snd_nhds
  have hsf:=starGauge_tendsto_of_uniform hb hw (closedDatumExtension f).continuous.continuousOn
    (fun n=>(closedDatumExtension (fₙ n)).continuous.continuousOn) (closed_extensions_uniform_on_closure hfl)
  have hsg:=starGauge_tendsto_of_uniform hb hw (closedDatumExtension g).continuous.continuousOn
    (fun n=>(closedDatumExtension (gₙ n)).continuous.continuousOn) (closed_extensions_uniform_on_closure hgl)
  exact le_of_tendsto_of_tendsto (hU.abs.add hV.abs) ((hsf.add hsg).const_mul C)
    (Eventually.of_forall (fun n=>hsmooth (fₙ n) (gₙ n) ⟨F n,hFc n,hFe n⟩
      ⟨G n,hGc n,hGe n⟩ x hx))

end RadialPower.ProjectedLinear
