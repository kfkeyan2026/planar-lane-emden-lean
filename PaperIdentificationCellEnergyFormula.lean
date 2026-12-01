import PaperIdentificationTotalEnergy
import PaperIdentificationActualMatchingState
import PaperRadialEnergyDensity
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE.LeastEnergy.Actual RadialPower.ProjectionCell
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_cell_energy_formula {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ExpSmall p (fun n=>p n*solutionEnergy (Z n)-
      ∑a∈Q.atoms.points,
        amplitudeU (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))*
        amplitudeV (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))*
        radialEnergy (sameCenterRadial Z (ξ a) hp hq n)) := by
  classical
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have he:=Q.actual_total_cell_energy hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax hr hrρ
  have hamps:∀a:{a // a∈Q.atoms.points},∀ᶠn in atTop,
      amplitudeU (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))=peakA Z (ξ a) n ∧
      amplitudeV (p n) (q n) (Real.log (1/peakScale Z (ξ a) n))=peakB Z (ξ a) n:=by
    intro a
    filter_upwards [H.actual_matching_amplitudes hp hq a.property] with n hn
    simpa only [actual_matching_scale_identity,div_mul_cancel₀ _ (zero_lt_one.trans (hp n)).ne'] using hn
  apply he.congr
  filter_upwards [Filter.eventually_all.mpr hamps] with n hn
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [(hn ⟨a,ha⟩).1,(hn ⟨a,ha⟩).2]
  rfl

theorem ExpSmall.harmonic_weight_tendsto_zero {p q f:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) (hp0:∀n,0<p n) (hq0:∀n,0<q n)
    (h:ExpSmall p f) :
    Tendsto (fun n=>P (p n) (q n)*f n) atTop (𝓝 0) := by
  have hb (n:ℕ):0≤P (p n) (q n) ∧ P (p n) (q n)≤2*p n:=by
    have hpn:=hp0 n
    have hqn:=hq0 n
    unfold P
    constructor
    · positivity
    · apply (div_le_iff₀ (add_pos (hp0 n) (hq0 n))).mpr
      nlinarith [sq_nonneg (p n)]
  have ht:=((h.mul_p hp).tendsto_zero hp).norm.const_mul 2
  apply squeeze_zero_norm' (a:=fun n=>2*‖p n*f n‖) _ (by simpa using ht)
  filter_upwards with n
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (hb n).1,Real.norm_of_nonneg (hp0 n).le]
  exact (mul_le_mul_of_nonneg_right (hb n).2 (norm_nonneg _)).trans_eq (by ring)

end PlanarArxiv.Multicore
