import TransportPhysicalSourceTail
import TransportCutoffCellDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set RadialShooting
namespace RadialPower.Matching
open ProjectionCell Geometric Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem uniform_matched_cell_far_source_transport {k₀ k₁ m l u E V ρ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hE : 0 ≤ E) (hV : 0 ≤ V) (hρ : 0 < ρ) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ, P ≤ p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ ξ : ℝ→Fin n→Plane, ∀ z : ℝ→Fin n→ℝ×ℝ, ∀ X : ℝ→Plane,
    ∀ j : Fin n, ∀ t dL : ℝ, ∀ dP : ℝ×ℝ,
    |(z t j).1|≤E →
    massRatioParameter globalSolution κ+(z t j).2/p∈Icc l u →
    ρ≤‖X t-ξ t j‖ →
    HasDerivAt (fun s=>p*concentrationRate κ+(z s j).1) dL t →
    HasDerivAt (fun s=>matchedNormalizedPair p κ hp hq (ξ s) (z s) j (X s)) dP t →
    |dL|≤V → |dP.1|+|dP.2|≤V →
    |deriv (fun s=>(max (matchedCellV p κ hp hq (ξ s) (z s) j (X s)) 0)^p) t|+
      |deriv (fun s=>(max (matchedCellU p κ hp hq (ξ s) (z s) j (X s)) 0)^(κ*p)) t|
      ≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P, C, hP, hC, htail⟩ :=
    uniform_physical_source_transport_tail hJ hk₀ hk hm hE hρ hV
  refine ⟨P, C, hP, hC, ?_⟩
  intro p κ hpP hκ hp hq n ξ z X j t dL dP hell hs hd hL hPair hdL hdP
  let a := matchedProfile p κ (z t j).2 hp hq
  let L : ℝ → ℝ := fun s => p * concentrationRate κ + (z s j).1
  let v : ℝ → ℝ :=
    fun s => (matchedNormalizedPair p κ hp hq (ξ s) (z s) j (X s)).2
  let w : ℝ → ℝ :=
    fun s => (matchedNormalizedPair p κ hp hq (ξ s) (z s) j (X s)).1
  have hv : HasDerivAt v dP.2 t := hPair.snd
  have hw : HasDerivAt w dP.1 t := hPair.fst
  have hdV : |dP.2| ≤ V :=
    (le_add_of_nonneg_left (abs_nonneg dP.1)).trans hdP
  have hdU : |dP.1| ≤ V :=
    (le_add_of_nonneg_right (abs_nonneg dP.2)).trans hdP
  have hrad :
      Real.exp (p * concentrationRate κ + (z t j).1) * ‖X t - ξ t j‖ =
        ‖X t - ξ t j‖ /
          Real.exp (-(p * concentrationRate κ + (z t j).1)) := by
    simp only [div_eq_mul_inv, Real.exp_neg, inv_inv]
    exact mul_comm _ _
  have hvt :
      v t = a.v
        (‖X t - ξ t j‖ /
          Real.exp (-(p * concentrationRate κ + (z t j).1))) := by
    change a.v
      (Real.exp (p * concentrationRate κ + (z t j).1) * ‖X t - ξ t j‖) = _
    rw [hrad]
  have hwt :
      w t = a.u
        (‖X t - ξ t j‖ /
          Real.exp (-(p * concentrationRate κ + (z t j).1))) := by
    change a.u
      (Real.exp (p * concentrationRate κ + (z t j).1) * ‖X t - ξ t j‖) = _
    rw [hrad]
  have hfunV :
      (fun s => matchedCellV p κ hp hq (ξ s) (z s) j (X s)) =
        (fun s => (amplitudeV p (κ*p) (L s)/p) * (p + v s)) := by
    funext s
    simp only [matchedCellV, v, matchedNormalizedPair, L,
      Real.exp_neg, inv_inv]
  have hfunU :
      (fun s => matchedCellU p κ hp hq (ξ s) (z s) j (X s)) =
        (fun s => (amplitudeU p (κ*p) (L s)/(κ*p)) * ((κ*p) + w s)) := by
    funext s
    simp only [matchedCellU, w, matchedNormalizedPair, L,
      Real.exp_neg, inv_inv]
  have hfunVpoint (s : ℝ) :
      matchedCellV p κ hp hq (ξ s) (z s) j (X s) =
        (amplitudeV p (κ*p) (L s)/p) * (p + v s) :=
    congrFun hfunV s
  have hfunUpoint (s : ℝ) :
      matchedCellU p κ hp hq (ξ s) (z s) j (X s) =
        (amplitudeU p (κ*p) (L s)/(κ*p)) * ((κ*p) + w s) :=
    congrFun hfunU s
  have hbound :=
    (htail p κ
      (massRatioParameter globalSolution κ + (z t j).2/p)
      (z t j).1 hpP hκ hs hell).2.2 a
      L v w t ‖X t - ξ t j‖ dL dP.2 dP.1
      hd rfl hvt hwt hL hv hw hdL hdV hdU
  simpa only [hfunVpoint, hfunUpoint] using hbound

end RadialPower.Matching
