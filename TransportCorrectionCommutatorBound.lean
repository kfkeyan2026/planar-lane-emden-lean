import TransportCorrectionCommutator
import NonlinearExteriorJetData
import ResidualWeightFacts

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Smoothness at the centre follows from the actual nonnegative radial
plateau. No condition on negative radii is needed. -/
theorem transport_radial_cutoff_contDiff {ζ : ℝ→ℝ} {ρ : ℝ}
    (hρ : 0<ρ) (hζ : ContDiff ℝ 2 ζ)
    (hone : ∀r,0≤r → r≤13*ρ/4 → ζ r=1) :
    ContDiff ℝ 2 (fun y : E=>ζ ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : E=>(1:ℝ)) 0).congr_of_eventuallyEq
    have hc : ContinuousAt (fun y : E=>‖y‖) 0 := continuous_norm.continuousAt
    have hr : ‖(0:E)‖<13*ρ/4 := by simpa only [norm_zero] using (show 0<13*ρ/4 by positivity)
    filter_upwards [hc.eventually_lt_const hr] with y hy
    exact hone ‖y‖ (norm_nonneg _) hy.le
  · exact hζ.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

/-- The transport annulus is outside every nonlinear core. This is derived
from the actual disjoint four-radius balls. -/
theorem transport_annulus_away_from_cores {N : ℕ} {ρ : ℝ} (hρ : 0<ρ)
    (ξ : Fin N→E)
    (hsep : ∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i : Fin N) (x : E) (hlo : 13*ρ/4≤‖x-ξ i‖) (hhi : ‖x-ξ i‖≤7*ρ/2) :
    ∀j,ρ≤‖x-ξ j‖ := by
  intro j
  by_cases hij : i=j
  · subst j
    linarith
  · have hxi : x∈ball (ξ i) (4*ρ) := by
      rw [mem_ball,dist_eq_norm]
      linarith
    by_contra hn
    have hxj : x∈ball (ξ j) (4*ρ) := by
      rw [mem_ball,dist_eq_norm]
      push Not at hn
      linarith
    exact Set.disjoint_left.mp (hsep i j hij) hxi hxj

/-- A constant chosen before all centres, corrections and physical scales
bounds the actual commutator in the manuscript's sum of two star gauges.
Only already established exterior spatial jets are used. -/
theorem radial_transport_commutator_star_bound {Ω : Set E} {ρ : ℝ} {ζ : ℝ→ℝ}
    (hρ : 0<ρ) (hζ : ContDiff ℝ 2 ζ)
    (hone : ∀r,0≤r → r≤13*ρ/4 → ζ r=1)
    (hcut : ∀r,7*ρ/2≤r → ζ r=0) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,∀ ξ : Fin N→E,
      (∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) →
      ∀ f g : E→ℝ,∀ A α : ℝ,0≤A → ActualExteriorC2Bound Ω ξ ρ α f g A →
      ∀ i : Fin N,∀ k : Fin 2,∀ σ : ℝ,∀ δ : Fin N→ℝ,(∀j,0<δ j) →
      BddAbove ((fun x=>|transportCommutator (fun y=>ζ ‖y-ξ i‖) f k x|/
        residualWeight σ δ ξ x) '' Ω) ∧
      BddAbove ((fun x=>|transportCommutator (fun y=>ζ ‖y-ξ i‖) g k x|/
        residualWeight σ δ ξ x) '' Ω) ∧
      starGauge Ω (residualWeight σ δ ξ) (transportCommutator (fun y=>ζ ‖y-ξ i‖) f k)+
        starGauge Ω (residualWeight σ δ ξ) (transportCommutator (fun y=>ζ ‖y-ξ i‖) g k)≤C*A := by
  let χ : E→ℝ := fun y=>ζ ‖y‖
  have hχ : ContDiff ℝ 2 χ := transport_radial_cutoff_contDiff hρ hζ hone
  have hin : ∀y,‖y‖<13*ρ/4 → χ y=1 := fun y hy=>hone ‖y‖ (norm_nonneg _) hy.le
  have hout : ∀y,7*ρ/2≤‖y‖ → χ y=0 := fun y hy=>hcut ‖y‖ hy
  obtain ⟨K,hK,hbound⟩ := fixed_cutoff_derivatives_uniform hχ (7*ρ/2)
  refine ⟨4*K,by positivity,?_⟩
  intro N ξ hsep f g A α hA hB i k σ δ hδ
  have hpoint (x : E) (hx : x∈Ω) :
      |transportCommutator (fun y=>ζ ‖y-ξ i‖) f k x|+
        |transportCommutator (fun y=>ζ ‖y-ξ i‖) g k x|≤2*K*A := by
    by_cases hh : ‖x-ξ i‖<13*ρ/4 ∨ 7*ρ/2<‖x-ξ i‖
    · rw [translated_transportCommutator_zero hin hout (ξ i) x hh f k,
        translated_transportCommutator_zero hin hout (ξ i) x hh g k]
      simpa only [abs_zero,add_zero] using (show 0≤2*K*A by positivity)
    · push Not at hh
      have hfar := transport_annulus_away_from_cores hρ ξ hsep i x hh.1 hh.2
      have hf := hB.hinterior x hx hfar
      have hfirst := hB.ordinary_size x hx hfar 1 (by norm_num)
      have hsecond := hB.ordinary_size x hx hfar 2 (by norm_num)
      simp only [norm_iteratedFDeriv_one] at hfirst
      have hc := transportCommutator_pair_bound hf.1 hf.2 (hbound (ξ i) x hh.2) k
      have hsize : ‖fderiv ℝ f x‖+‖fderiv ℝ g x‖+
          ‖iteratedFDeriv ℝ 2 f x‖+‖iteratedFDeriv ℝ 2 g x‖≤2*A := by linarith
      exact hc.trans ((mul_le_mul_of_nonneg_left hsize hK.le).trans_eq (by ring))
  have hw (x : E) : 1≤residualWeight σ δ ξ x := (residualWeight_bounds σ δ ξ hδ x).1
  have hp := paired_starGauge_bound
    (f:=transportCommutator (fun y=>ζ ‖y-ξ i‖) f k)
    (g:=transportCommutator (fun y=>ζ ‖y-ξ i‖) g k)
    (show 0≤2*K*A by positivity)
    (fun x _=>(zero_lt_one.trans_le (hw x))) (fun x hx=>
      ((div_le_div_of_nonneg_left (by positivity) zero_lt_one (hw x)).trans
        (by simpa only [div_one] using hpoint x hx)))
  refine ⟨hp.1,hp.2.1,?_⟩
  exact hp.2.2.trans_eq (by ring)

end RadialPower.TransportCorrection
