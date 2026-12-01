import TransportCorrectionWeakPartial
import TransportCorrectionWeakCutoff
import TransportCorrectionCompactC1Poisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open Residual.Spatial ProjectedLinear ProjectionWeak SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true weak transport commutator for a C2 correction. Third spatial
derivatives of the correction are never required: all differentiations of
the Poisson equation are performed on smooth compact test functions. -/
theorem transport_cutoff_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u F ζ : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hp : IsH01Poisson Ω F u) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ω) (i : Fin 2) :
    IsH01Poisson Ω (fun x => ζ x*classicalPartial F i x-transportCommutator ζ u i x)
      (fun x => ζ x*classicalPartial u i x) := by
  obtain ⟨hv,hcv,hsv,hg,_hcg⟩ := compact_transport_derivative_data hΩ hu hF hζ hc hs i
  apply compact_C1_isH01Poisson_of_distribution hΩ hb hv hcv hsv
    (continuous_memLp_two_bounded hΩ hb hg)
  intro φ hφ
  have hFD : ContinuousOn (classicalPartial F i) Ω := by
    intro x hx
    exact (((hF x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
      (by norm_num)).clm_apply continuousAt_const |>.continuousWithinAt
  have hd := weak_cutoff_poisson_distribution hΩ (classicalPartial_contDiffOn hΩ hu i) hFD hζ
    (fun ψ hψ => isH01Poisson_partial_distribution hΩ hb (hu.of_le (by norm_num)) hF hp i hψ) hφ
  simpa only [transportCommutator,sub_neg_eq_add] using hd

theorem transport_radial_cutoff_smooth {ζ : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hζ : ContDiff ℝ ∞ ζ)
    (hone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) :
    ContDiff ℝ ∞ (fun y : E => ζ ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (1:ℝ)) 0).congr_of_eventuallyEq
    have he : ∀ᶠy:E in 𝓝 0,‖y‖ < 13*ρ/4 :=
      continuous_norm.continuousAt.eventually_lt_const (by simp only [norm_zero]; positivity)
    filter_upwards [he] with y hy
    exact hone _ (norm_nonneg _) hy.le
  · exact hζ.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

/-- The manuscript's actual smooth radial transport cutoff has the needed
support strictly inside Ω. It yields the real all-H01 commuted equation for
the same C2 correction, with no third derivative or transport solver input. -/
theorem actual_radial_transport_isH01Poisson {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : E) (hinside : ball ξ (4*ρ) ⊆ Ω)
    {u F : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hp : IsH01Poisson Ω F u) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2 ≤ r → ζ r=0) (i : Fin 2) :
    IsH01Poisson Ω
      (fun x => ζ ‖x-ξ‖*classicalPartial F i x-
        transportCommutator (fun y => ζ ‖y-ξ‖) u i x)
      (fun x => ζ ‖x-ξ‖*classicalPartial u i x) := by
  let χ : E → ℝ := fun x => ζ ‖x-ξ‖
  have hχ : ContDiff ℝ ∞ χ :=
    (transport_radial_cutoff_smooth hρ hζ hone).comp (contDiff_id.sub contDiff_const)
  have hs : tsupport χ ⊆ closedBall ξ (7*ρ/2) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hn
    have hd : 7*ρ/2 < ‖x-ξ‖ := by
      simpa only [mem_closedBall,dist_eq_norm,not_le] using hn
    exact hx (hcut _ hd.le)
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall ξ (7*ρ/2)).of_isClosed_subset (isClosed_tsupport χ) hs
  have hsΩ : tsupport χ ⊆ Ω := by
    intro x hx
    apply hinside
    have hd : ‖x-ξ‖ ≤ 7*ρ/2 := by simpa only [mem_closedBall,dist_eq_norm] using hs hx
    rw [mem_ball,dist_eq_norm]
    linarith
  exact transport_cutoff_isH01Poisson hΩ hb hu hF hp hχ hc hsΩ i

end RadialPower.TransportCorrection
