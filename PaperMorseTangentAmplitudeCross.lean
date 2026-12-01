import PaperMorseTangentCross
import PaperMorseMultiplierSmall
import PaperMorseActualValueBound
import PaperCorrectionClosedPair
import PaperMorseTangentMomentLimit
import PaperMorsePhysicalMultiplierLimit
import PaperMorseMeanTangentEnergy
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate
namespace PlanarArxiv.GroundStateEnergy
open Construction RadialPower.ProjectedLinear RadialPower.LinearInverse RadialPower.NonlinearFixedPoint
open RadialPower.ProjectionCell RadialPower.Geometric RadialPower.ReducedEquations
open RadialPower.TransportCorrection RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_mean_amplitude_cross_zero (D:PlanarPDE.Domain) {N:ℕ}
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCc:0 < Ccorr)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (_hσ2:σ ≤ 2) (hη:0 < η) (_hη1:η < 1) (_hηm:η ≤ m-2-σ)
    {χ ζ:ℝ→ℝ} (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (_hχone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hχcut:∀s,2*ρ ≤ s→χ s=0)
    (_hζ:ContDiff ℝ ∞ ζ) (_hζabs:∀s≥0,|ζ s| ≤ 1)
    (_hone:∀s,0 ≤ s→s ≤ 13*ρ/4→ζ s=1) (_hcut:∀s,7*ρ/2 ≤ s→ζ s=0)
    (p:ℕ→ℝ) (hpt:Tendsto p atTop atTop)
    (A:∀n,ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η Ccorr C (p n) χ K)
    (G:ℕ→(closure D.region →ᵇ ℝ)→L[ℝ](closure D.region →ᵇ ℝ))
    (B:∀n,NondegenerateActualFamily (A n) (G n) hχ)
    (κ:Icc k₀ k₁) (ξ:ℕ→K) (hin:∀n,(ξ n:Fin N→E)∈interior K)
    (_hκ:(κ:ℝ)=1) (hc:∀n,((A n).a (κ,ξ n)).c=0)
    (hp:∀n,2≤p n) (Z:∀n,PlanarPDE.Solution D (p n) (p n))
    (hZ:∀n,∀x∈D.region,(Z n).u x=((A n).d (κ,ξ n)).sumU x+((A n).a (κ,ξ n)).φ x ∧
      (Z n).v x=((A n).d (κ,ξ n)).sumV x+((A n).a (κ,ξ n)).ψ x)
    {q:Fin N→E} (hξ:Tendsto (fun n=>(ξ n:Fin N→E)) atTop (𝓝 q))
    (θ:E→ᵇℝ) (g s:ℕ→Energy D.isOpen) (ν:Fin N×Fin 2)
    (hgval:∀n,(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) (g n):E→ℝ)
      =ᵐ[volume.restrict D.region](fun x=>θ x*(Z n).u x))
    (hpair:∀n k,inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (s n)) k=
      ∑μ,(fderiv ℝ ((B n).T κ) (ξ n) (configurationCoordinateDirection ν.1 ν.2)).2 μ*
        (∫x in D.region,((A n).d (κ,ξ n)).testingWeight χ μ x*
          valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) k x)):
    Tendsto (fun n=>inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (p n • s n)) (g n))
      atTop (𝓝 0):=by
  let d:=fun n=>(A n).d (κ,ξ n)
  have hχb:∀r,|χ r|≤1:=fun r=>abs_le.mpr ⟨by linarith [(hχ01 r).1],(hχ01 r).2⟩
  obtain ⟨P,Bv,_,hBv,hbound⟩:=uniform_actual_nonnegative_value_bound D.isOpen hb hg hholder hα₀ hα₀1
    hJ hk₀ hk (by linarith) hρ hH hCg hη hCc hK hinside
  have hvals:∀ᶠn in atTop,∀x∈D.region,|(Z n).u x|≤Bv:=by
    filter_upwards [hpt.eventually_ge_atTop P] with n hn
    have hdp:P≤(d n).p:=by simpa only [d,(A n).hdp] using hn
    apply hbound (d n) hdp ((A n).a (κ,ξ n)).closedPair ((A n).a (κ,ξ n)).closedPair_norm
      (Z n).u
    · intro x hx
      dsimp only
      rw [((A n).a (κ,ξ n)).closedPair_eq.1 (subset_closure hx)]
      exact (hZ n x hx).1
    · exact fun x hx=>((Z n).positive_u x hx).le
  refine mean_tangent_bounded_cross_zero D hb hg hχ.continuous hχb d p hp Z
    (fun n=>(fderiv ℝ ((B n).T κ) (ξ n) (configurationCoordinateDirection ν.1 ν.2)).2)
    s g ?_ hpair (fun n x=>θ x*(Z n).u x) hgval
    (mul_nonneg (norm_nonneg θ) hBv.le) ?_
  · intro μ
    exact actual_multiplier_p_derivative_zero D.isOpen hb hg hholder hα₀ hα₀1 hJ hk₀ hk
      hH hρ hCg (by linarith) hη hCc.le hK hsub hχ hnear hχ01 hχcut hinside hsep
      p hpt A G B κ ξ hin hc hξ (configurationCoordinateDirection ν.1 ν.2) μ.1 μ.2
  · filter_upwards [hvals] with n hn x hx
    rw [abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using θ.norm_coe_le_norm x)
      (hn x hx) (abs_nonneg _) (norm_nonneg θ)

end PlanarArxiv.GroundStateEnergy
