import PaperMorseMeanTangentEnergy
import PaperConstructedNondegenerateMomentBound
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction
open RadialPower RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

/-- Actual shared-source tangent equations make their p-scaled energy
pairings vanish against every uniformly bounded physical test. -/
theorem mean_tangent_bounded_cross_zero (D:Domain)
    (hb:Bornology.IsBounded D.region) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m:ℝ} {K:Set (Fin N→E)} {χ:ℝ→ℝ}
    (hχ:Continuous χ) (hχb:∀r,|χ r|≤1)
    (d:ℕ → Construction.ActualLinearBackground D.isOpen hb hg k₀ k₁ ρ H Cg Cg m K)
    (p:ℕ→ℝ) (hp:∀n,2≤p n) (Z:∀n,Solution D (p n) (p n))
    (c:ℕ→Fin N×Fin 2→ℝ) (s g:ℕ→Energy D.isOpen)
    (hc:∀μ,Tendsto (fun n=>p n*c n μ) atTop (𝓝 0))
    (hpair:∀n k,inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (s n)) k=
      ∑μ,c n μ*(∫x in D.region,(d n).testingWeight χ μ x*
        valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) k x))
    (T:ℕ→E→ℝ) (hTval:∀n,
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) (g n):E→ℝ)
      =ᵐ[volume.restrict D.region]T n)
    {M:ℝ} (hM:0≤M) (hT:∀ᶠn in atTop,∀x∈D.region,|T n x|≤M):
    Tendsto (fun n=>inner ℝ (groundStateSchur D (Z n) (hp n) (hp n) (p n • s n)) (g n))
      atTop (𝓝 0):=by
  classical
  let J:=fun n μ=>∫x in D.region,(d n).testingWeight χ μ x*T n x
  have hJ(μ:Fin N×Fin 2):∀ᶠn in atTop,|J n μ|≤testingMass*M:=by
    filter_upwards [hT] with n hn
    exact testing_moment_abs_bound D.isOpen.measurableSet hχ hχb (Real.exp_pos _) _ μ.2 hM hn
  have ht(μ:Fin N×Fin 2):Tendsto (fun n=>p n*c n μ*J n μ) atTop (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun n=>|p n*c n μ| * (testingMass*M))
    · filter_upwards [hJ μ] with n hn
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left hn (abs_nonneg (p n*c n μ))
    · simpa only [abs_zero,zero_mul] using (hc μ).abs.mul_const (testingMass*M)
  have hh:=tendsto_finsetSum Finset.univ (fun μ _=>ht μ)
  simp only [Finset.sum_const_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun n=>by
    dsimp only
    rw [map_smul,real_inner_smul_left,hpair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    have he:(∫x in D.region,(d n).testingWeight χ μ x*
        valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) (g n) x)=J n μ:=
      integral_congr_ae ((hTval n).mono fun x hx=>by dsimp only; rw [hx])
    rw [he]
    ring

end PlanarArxiv.GroundStateEnergy
