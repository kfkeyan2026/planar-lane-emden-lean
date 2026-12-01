import SignedGreenMollifiedH1
import SignedGreenUniformL2Limit
import SignedGreenSmoothHarmonicActual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem mollified_harmonic_uniform_limit_identity {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    {R H α : ℝ} (hΩR : closure Ω ⊆ closedBall (0:E) R) (hH : 0 ≤ H) (hα : 0 < α)
    (hh : ∀ y ∈ closedBall (0:E) (R+1), ∀ z ∈ closedBall (0:E) (R+1),
      ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^α)
    {Hs : ℕ → E → ℝ} {g : E → ℝ}
    (hHs : ∀ n, IsWeakHarmonic Ω (Hs n))
    (hHt : ∀ n, DeGiorgi.MemH01 (fun x => Hs n x-mollified N (delta_n n) x) Ω)
    (hHc : ∀ n, ContinuousOn (Hs n) (closure Ω))
    (hHb : ∀ n, EqOn (Hs n) (mollified N (delta_n n)) (frontier Ω))
    (hg : ContinuousOn g (closure Ω))
    (hlim : TendstoUniformlyOn Hs g atTop (closure Ω)) :
    IsWeakHarmonic Ω g ∧ DeGiorgi.MemH01 (fun x => g x-N x) Ω ∧
      EqOn g N (frontier Ω) := by
  obtain ⟨V,hV,hVt,_hVu⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hΩb hN
  have hmoll (n : ℕ) : ContDiff ℝ 1 (mollified N (delta_n n)) :=
    (mollified_contDiff hN.continuous (delta_n_pos n)).of_le (by norm_cast)
  have hconv := mollified_dyadic_H1 hΩ hΩb hN (fun x hx => hΩR (subset_closure hx)) hH hα hh
  have ha : g =ᵐ[volume.restrict Ω] V := harmonic_replacements_limit_ae hΩ hΩb hV hHs
    (DeGiorgi.MemW1p.someWitness hV.1) (contDiffWitness hΩ hΩb hN)
    (fun n => DeGiorgi.MemW1p.someWitness (hHs n).1)
    (fun n => contDiffWitness hΩ hΩb (hmoll n)) hVt hHt hconv.1 hconv.2
    (continuousOn_closure_memLp hΩ hΩb hg) (uniform_closure_limit_L2 hΩ hΩb hHc hg hlim)
  refine ⟨smooth_weak_harmonic_congr_ae hV ha.symm,?_,?_⟩
  · exact memH01_of_ae hVt (ha.symm.mono (fun x hx => by change V x-N x=g x-N x; rw [hx]))
  · intro x hx
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hΩR (frontier_subset_closure hx))
    have ht := mollified_dyadic_tendsto hN hH hα hh hxR
    have ht' : Tendsto (fun n => Hs n x) atTop (𝓝 (N x)) := by
      convert ht using 1
      funext n
      exact hHb n hx
    exact tendsto_nhds_unique (hlim.tendsto_at (frontier_subset_closure hx)) ht'

end RadialPower.SignedGreen

