import LinearProjectedPotentialGap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem uniform_pair_perturbation {f g a b:ℕ→E→ℝ} {F G:E→ℝ} {S:Set E}
    {e:ℕ→ℝ} (he:Tendsto e atTop (𝓝 0))
    (ha:TendstoUniformlyOn a F atTop S) (hb:TendstoUniformlyOn b G atTop S)
    (hgap:∀ᶠn in atTop,∀x∈S,|f n x-a n x|+|g n x-b n x|≤e n) :
    TendstoUniformlyOn f F atTop S ∧ TendstoUniformlyOn g G atTop S := by
  constructor <;> apply Metric.tendstoUniformlyOn_iff.mpr <;> intro ε hε
  · filter_upwards [hgap,he.eventually (Iio_mem_nhds (half_pos hε)),
      Metric.tendstoUniformlyOn_iff.mp ha (ε/2) (half_pos hε)] with n hn heps hax x hx
    have hh:=hax x hx
    rw [Real.dist_eq] at hh ⊢
    have hg:|f n x-a n x|≤e n := (le_add_of_nonneg_right (abs_nonneg _)).trans (hn x hx)
    have ht:=abs_sub_le (F x) (a n x) (f n x)
    rw [abs_sub_comm (a n x) (f n x)] at ht
    linarith
  · filter_upwards [hgap,he.eventually (Iio_mem_nhds (half_pos hε)),
      Metric.tendstoUniformlyOn_iff.mp hb (ε/2) (half_pos hε)] with n hn heps hbx x hx
    have hh:=hbx x hx
    rw [Real.dist_eq] at hh ⊢
    have hg:|g n x-b n x|≤e n := (le_add_of_nonneg_left (abs_nonneg _)).trans (hn x hx)
    have ht:=abs_sub_le (G x) (b n x) (g n x)
    rw [abs_sub_comm (b n x) (g n x)] at ht
    linarith

/-- The literal projected potentials converge at each actual bubble scale.
The same matching data and actual Poisson projections are used throughout;
the target coefficient convergence or a potential discrepancy bound is not assumed. -/
theorem actual_projected_potentials_tendsto_locally_uniform {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr κ₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (p κ:ℕ→ℝ) (hp:Tendsto p atTop atTop) (hκ:Tendsto κ atTop (𝓝 κ₀))
    (hκI:∀n,κ n∈Icc k₀ k₁) (hκ₀:0<κ₀)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ)
    (hz:∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H)
    (hspec:∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n)
      (ξ n) (z n) (RU n) (RV n))
    (hmatch:∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
      (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0)
    (i:Fin N) (hinside:∀n,ball (ξ n i) ρ⊆Ω)
    (herr:∀n x,x∈ball (ξ n i) ρ→
      |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
      |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖)
    (hrem:∀n x,x∈ball (ξ n i) ρ→
      |localRemainderU hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i x|+
      |localRemainderV hΩ hb hgraph (p n) (κ n) (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i x|≤
        Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n)
    (R:ℝ) :
    TendstoUniformlyOn (fun n=>rescaledProjectedPotentialU hΩ hb hgraph (p n) (κ n)
      (hp1 n) (hq1 n) (ξ n) (z n) (RV n) i)
      (fun x=>translationCoefficientU κ₀/translationCoefficientV κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖x‖))
      atTop (closedBall 0 R) ∧
    TendstoUniformlyOn (fun n=>rescaledProjectedPotentialV hΩ hb hgraph (p n) (κ n)
      (hp1 n) (hq1 n) (ξ n) (z n) (RU n) i)
      (fun x=>translationCoefficientV κ₀/translationCoefficientU κ₀*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖x‖))
      atTop (closedBall 0 R) := by
  obtain ⟨P,C,_hP,hC,hgap⟩:=actual_rescaled_potential_gap_uniform (N:=N)
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr
  let δ:ℕ→ℝ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)+(z n i).1))
  let ε:ℕ→ℝ:=fun n=>Real.exp (-(p n*concentrationRate (κ n)))
  have hδ:Tendsto δ atTop (𝓝 0) := matching_scale_tendsto hp hκ hκ₀ (fun n=>(hz n i).1)
  have hε:Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero] using matching_scale_tendsto (ell:=fun _=>0) hp hκ hκ₀
      (fun _=>show |(0:ℝ)|≤0 by simp)
  have hep:Tendsto (fun n=>(ε n)^(m-2)) atTop (𝓝 0) :=
    hε.rpow_const_nhds_zero (by linarith)
  have her:Tendsto (fun n=>C*(δ n*R+(ε n)^(m-2))) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_add,mul_zero] using ((hδ.mul_const R).add hep).const_mul C
  have hsmall:∀ᶠn in atTop,P≤p n ∧ δ n*R<ρ :=
    (hp.eventually (eventually_ge_atTop P)).and
      ((by simpa only [zero_mul] using hδ.mul_const R :
        Tendsto (fun n=>δ n*R) atTop (𝓝 0)).eventually (Iio_mem_nhds hρ))
  let a:=fun n=>matchedProfile (p n) (κ n) (z n i).2 (hp1 n) (hq1 n)
  have hown:=actual_own_potentials_tendsto_locally_uniform hk₀ hk hH hp hκ hκI
    (fun n=>(hz n i).2) (fun n=>(hz n i).1) hκ₀ a R
  apply uniform_pair_perturbation her hown.1 hown.2
  filter_upwards [hsmall] with n hn y hy
  have hyR:‖y‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hy
  have hδpos:0<δ n := Real.exp_pos _
  have hdist:δ n*‖y‖<ρ := (mul_le_mul_of_nonneg_left hyR hδpos.le).trans_lt hn.2
  have hh:=hgap (p n) (κ n) hn.1 (hκI n) (hp1 n) (hq1 n) (ξ n) (z n)
    (hz n) (RU n) (RV n) (hspec n) (hmatch n) i (hinside n) (herr n) (hrem n) y hdist
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hyR hδpos.le) le_rfl) hC.le)

end RadialPower.LinearInverse
