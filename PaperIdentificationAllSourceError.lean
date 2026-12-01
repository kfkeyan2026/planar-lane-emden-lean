import PaperIdentificationActualSourceError
import PaperIdentificationExponentialScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem LogSourceErrorBound.of_budget_le {γ δ C γ' δ' C':ℝ} {f:Plane→ℝ}
    (h:LogSourceErrorBound γ δ C f) (hb:C*δ^γ≤C'*(δ')^γ') :
    LogSourceErrorBound γ' δ' C' f :=
  ⟨h.1,h.2.1,fun z=>(h.2.2.1 z).trans hb,h.2.2.2.trans hb⟩

/-- One exponentially small budget controls every actual core and both
sources, before the spatial point or the center is chosen. -/
theorem QuantizedFiniteCores.all_source_errors_exponentially_small {D:Domain}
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
    ∃c>0,∃C>0,∀ᶠn in atTop,∀a∈Q.atoms.points,
      LogSourceErrorBound 1 (Real.exp (-c*p n)) C (actualCoreSourceErrorU Z (ξ a) hp hq (2*r) n) ∧
      LogSourceErrorBound 1 (Real.exp (-c*p n)) C (actualCoreSourceErrorV Z (ξ a) hp hq (2*r) n) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  obtain ⟨c,hc,hexp⟩:=H.all_scales_exponentially_small hpt (hk₀.trans_le hkI.1) hκ hγ
  have hall:∃C>0,∀ᶠn in atTop,∀a∈Q.atoms.points,
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreSourceErrorU Z (ξ a) hp hq (2*r) n) ∧
      LogSourceErrorBound γ (peakScale Z (ξ a) n) C (actualCoreSourceErrorV Z (ξ a) hp hq (2*r) n):=by
    apply finite_eventual_uniform_constant Q.atoms.points
    · intro a _ha C C' hCC n hn
      have hb:C*(peakScale Z (ξ a) n)^γ≤C'*(peakScale Z (ξ a) n)^γ:=
        mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      exact ⟨hn.1.of_budget_le hb,hn.2.of_budget_le hb⟩
    · intro a ha
      exact Q.actual_source_error hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ.le hγ1 hm hmm
        hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨C,hC,hall⟩:=hall
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hexp,hall] with n hn he a ha
  have hb:C*(peakScale Z (ξ a) n)^γ≤C*(Real.exp (-c*p n))^(1:ℝ):=by
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (hn a ha) hC.le
  exact ⟨(he a ha).1.of_budget_le hb,(he a ha).2.of_budget_le hb⟩

end PlanarArxiv.Multicore
