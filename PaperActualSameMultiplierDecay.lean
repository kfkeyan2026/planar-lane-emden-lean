import PaperActualSameMultiplierBound
import LinearScaledConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original multiplier sequence vanishes, even after multiplication by p.
All actual projection data and the matching branch are the supplied ones.
Only the original small forcing and a fixed bound on the weak solution pair
are used; multiplier smallness is a conclusion. -/
theorem actual_same_projection_multiplier_decay {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hσ:0<σ) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχb:∀s,|χ s|≤1) (hcut:∀s,3*ρ ≤ s → χ s=0)
    (p κ:ℕ→ℝ) (hpl:Tendsto p atTop atTop) {κ₀:ℝ}
    (hκl:Tendsto κ atTop (𝓝 κ₀)) (hκ₀:0<κ₀) (hκI:∀n,κ n∈Icc k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<κ n*p n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (hinside:∀n i,ball (ξ n i) (4*ρ)⊆Ω)
    (hsep:∀n i j,i≠j→Disjoint (ball (ξ n i) (4*ρ)) (ball (ξ n j) (4*ρ)))
    (herr:∀n i x,x∈ball (ξ n i) (3*ρ)→
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n i x,x∈ball (ξ n i) (3*ρ)→
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)
    (u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ)
    (hPu:∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n))
    (hPv:∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
      (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
      (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n))
    (hf:∀n,ContinuousOn (f n) (closure Ω)) (hg:∀n,ContinuousOn (g n) (closure Ω))
    {M:ℝ} (hM:0≤M) (hval:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    (hpstar:Tendsto (fun n=>p n*(
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
      starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))) atTop (𝓝 0)) :
    Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0) ∧
      Tendsto (fun n=>p n*(∑j,|c n j|)) atTop (𝓝 0) := by
  obtain ⟨P,C,_hP,_hC,hMain⟩:=uniform_actual_same_projection_multiplier_bound (N:=N)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hσ hη hη1 hηm hχ hnear hχb hcut
  have hp0:∀n,0<p n := fun n=>zero_lt_one.trans (hp n)
  let S:=fun n=>starGauge Ω (residualWeight σ
      (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
    starGauge Ω (residualWeight σ
      (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n)
  have he:=scaled_concentration_power_tendsto_zero hpl hκl hκ₀ hk₀ hκI hp0 hη
  have hupper:Tendsto (fun n=>C*(p n*S n+
      (p n*(Real.exp (-(p n*concentrationRate (κ n))))^η)*M)) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero,mul_zero,S] using (hpstar.add (he.mul_const M)).const_mul C
  have hpc:Tendsto (fun n=>p n*(∑j,|c n j|)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (hp0 n).le
      (Finset.sum_nonneg (fun _ _=>abs_nonneg _)))) ?_ hupper
    filter_upwards [hpl.eventually (eventually_ge_atTop P)] with n hn
    have hh:=(hMain (p n) (κ n) hn (hκI n)).2.2 (hp n) (hq n) (ξ n) (z n) (hz n)
      (RU n) (RV n) (hspec n) (hmatch n) (hinside n) (hsep n) (herr n) (hrem n)
      (u n) (v n) (f n) (g n) (c n) (hPu n) (hPv n) (hf n) (hg n) M hM (hval n)
    have hh':=mul_le_mul_of_nonneg_left hh (hp0 n).le
    calc
      p n*(∑j,|c n j|) ≤ p n*(C*(S n+(Real.exp (-(p n*concentrationRate (κ n))))^η*M)) := hh'
      _ = _ := by ring
  refine ⟨?_,hpc⟩
  have hh:=hpc.mul (tendsto_inv_atTop_zero.comp hpl)
  have heq:∀a:ℝ,∀n,p n*a*(p n)⁻¹=a := by
    intro a n
    calc
      p n*a*(p n)⁻¹ = a*p n*(p n)⁻¹ := by ring
      _ = a := mul_inv_cancel_right₀ (hp0 n).ne' a
  simpa only [Function.comp_def,heq,zero_mul] using hh

end PlanarArxiv.Construction
