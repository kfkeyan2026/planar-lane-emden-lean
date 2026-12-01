import PaperConstructionSelectedPrescribedPeaks
import PaperMainPropertiesOrderedPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
namespace PlanarArxiv.Construction
open RadialPower ReducedEquations IndividualPeaks
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed-ball attained maximum is the same unique critical point as
the physical core peak, whenever that fixed ball lies in the core. -/
theorem physicalCorePeak_eq_fixed_peak {f : E→ℝ} {ξ a x y : E} {ρs r : ℝ}
    (hx : PhysicalCorePeak f ξ ρs x) (hy : CoreLocalPeak f a r y)
    (hball : r+‖a-ξ‖≤ρs) : y=x := by
  apply hx.unique y
  · rw [mem_closedBall,dist_eq_norm]
    have hdist : ‖y-a‖<r := by simpa only [mem_ball,dist_eq_norm] using hy.inside
    exact ((norm_sub_le_norm_sub_add_norm_sub y a ξ).trans
      (add_le_add hdist.le le_rfl)).trans hball
  · exact hy.local_max.fderiv_eq_zero

/-- The already chosen ordered physical peaks are the actual maxima on
fixed limiting-center balls, and possess the very same leading-log height
expansions. No new peak locations are substituted. -/
theorem main_properties_same_fixed_peaks {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M Cc P ρs r : ℝ} {χ : ℝ→ℝ} {K : Set (Fin N→E)}
    (A : (p:ℝ)→P≤p→ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ : (p:ℝ)→P≤p→Icc k₀ k₁→K) (ξstar : Fin N→E)
    (xU xV : (p:ℝ)→P≤p→Icc k₀ k₁→Fin N→E)
    (hphysical : ∀p hp κ i,
      PhysicalCorePeak ((A p hp).correctedU (κ,Ξ p hp κ)) ((Ξ p hp κ:Fin N→E) i) ρs (xU p hp κ i) ∧
      PhysicalCorePeak ((A p hp).correctedV (κ,Ξ p hp κ)) ((Ξ p hp κ:Fin N→E) i) ρs (xV p hp κ i))
    (hconv : ∀ε>0,∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε)
    (hpeaks : SelectedPrescribedLocalPeaks A Ξ ξstar)
    (hρs : 0<ρs) (hr : 0<r) (hrρ : r≤ρs/2)
    (hinside : ∀j,ball (ξstar j) (2*r)⊆Ω)
    (hsep : ∀j k,j≠k→Disjoint (ball (ξstar j) (2*r)) (ball (ξstar k) (2*r))) :
    ∃Q C : ℝ,P≤Q ∧ 0<C ∧ ∀p hp,Q≤p → ∀κ:Icc k₀ k₁,∀i:Fin N,
      CoreLocalPeak ((A p hp).correctedU (κ,Ξ p hp κ)) (ξstar i) r (xU p hp κ i) ∧
      CoreLocalPeak ((A p hp).correctedV (κ,Ξ p hp κ)) (ξstar i) r (xV p hp κ i) ∧
      |(A p hp).correctedU (κ,Ξ p hp κ) (xU p hp κ i)-
          Real.exp (1/(1+(κ:ℝ)))*(1-Real.log p/((κ:ℝ)*p))|+
      |(A p hp).correctedV (κ,Ξ p hp κ) (xV p hp κ i)-
          Real.exp ((κ:ℝ)/(1+(κ:ℝ)))*(1-Real.log p/p)|≤C/p := by
  obtain ⟨Q₁,C,hPQ₁,hC,hfixed⟩ := hpeaks.leading_log_rate r hr hinside hsep
  obtain ⟨Q₂,_hPQ₂,hcenters⟩ := hconv (ρs/2) (half_pos hρs)
  refine ⟨max Q₁ Q₂,C,hPQ₁.trans (le_max_left _ _),hC,?_⟩
  intro p hp hpQ κ i
  have hdist : ‖ξstar i-(Ξ p hp κ:Fin N→E) i‖<ρs/2 := by
    rw [norm_sub_rev]
    exact (norm_le_pi_norm ((Ξ p hp κ:Fin N→E)-ξstar) i).trans_lt
      (hcenters p hp ((le_max_right _ _).trans hpQ) κ)
  have hball : r+‖ξstar i-(Ξ p hp κ:Fin N→E) i‖≤ρs := by linarith
  obtain ⟨yU,yV,hyU,hyV,hheight⟩ := hfixed p hp ((le_max_left _ _).trans hpQ) κ i
  have heU := physicalCorePeak_eq_fixed_peak (hphysical p hp κ i).1 hyU hball
  have heV := physicalCorePeak_eq_fixed_peak (hphysical p hp κ i).2 hyV hball
  rw [heU,heV] at hheight
  exact ⟨heU ▸ hyU,heV ▸ hyV,hheight⟩

end PlanarArxiv.Construction
