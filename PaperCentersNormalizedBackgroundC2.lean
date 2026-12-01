import PaperCentersNormalizedBackgroundValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same literal projected background differs from its own finite bubble
by O(1/p) in genuine spatial C2 on each fixed rescaled ball, including order zero. -/
theorem actual_normalized_background_C2_rate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let δ:=Real.exp (-L)
      let A:=amplitudeU d.p (d.κ*d.p) L
      let B:=amplitudeV d.p (d.κ*d.p) L
      let eU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
      let eV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
      MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
      ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
      ∀y∈closedBall (0:E) R,∀n:ℕ,n≤2→
        ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖≤C/d.p := by
  obtain ⟨Pj,Cj,hPj,hCj,hjets⟩:=uniform_normalized_background_error_jets
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨Cv,hCv,hval⟩:=actual_normalized_background_value_bound (K:=K) (ρ:=ρ) (m:=m) hΩ hb hgraph hk₀ hk hH hCg hCr
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let D:=Real.exp H/lam0
  let F:=1/(lam0*(m-2))
  have hD:0 < D:=by dsimp [D]; positivity
  have hF:0 < F:=by dsimp [F]; positivity
  refine ⟨Pj+2+2/k₀,Cv*(R*D+F)+Cj*D,by positivity,by positivity,?_⟩
  intro d hp i L δ A B eU eV
  have hp0:0 < d.p:=by linarith [d.hp]
  have hp2:2≤d.p:=by linarith [div_pos (by norm_num : (0:ℝ) < 2) hk₀]
  have hq2:2≤d.κ*d.p:=by
    have hcut:2/k₀≤d.p:=by linarith
    have hh:2≤d.p*k₀:=(div_le_iff₀ hk₀).mp hcut
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  have hj:=hjets d (by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]) i
  have hd:δ≤D/d.p:=shifted_concentration_scale_reciprocal hp0 hlam
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1
  have hf:(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)≤F/d.p:=
    exponential_power_inverse_bound hp0 hlam (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (by linarith)
  refine ⟨hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2.1,?_⟩
  intro y hy n hn
  have hy2:y∈closedBall (0:E) (2*R):=closedBall_subset_closedBall (by linarith) hy
  have hlarge:0≤Cv*(R*D+F):=by positivity
  have hsmall:0≤Cj*D:=by positivity
  by_cases hn0:n=0
  · subst n
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    have hx:d.ξ i+δ•y∈ball (d.ξ i) (3*ρ):=by
      have ht:=hj.2.1 y hy2
      rw [mem_closedBall] at ht
      rw [mem_ball]
      linarith
    have hv:=hval d hp2 hq2 i (d.ξ i+δ•y) hx
    change |eU y|+|eV y|≤Cv*(‖d.ξ i+δ•y-d.ξ i‖+_) at hv
    have hyn:‖y‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hy
    have he:‖d.ξ i+δ•y-d.ξ i‖≤R*D/d.p:=by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      calc
        _≤(D/d.p)*R:=mul_le_mul hd hyn (norm_nonneg _) (by positivity)
        _=R*D/d.p:=by ring
    calc
      _≤Cv*(R*D/d.p+F/d.p):=hv.trans (mul_le_mul_of_nonneg_left (add_le_add he hf) hCv.le)
      _=Cv*(R*D+F)/d.p:=by ring
      _≤(Cv*(R*D+F)+Cj*D)/d.p:=div_le_div_of_nonneg_right (by linarith) hp0.le
  · have hpos:1≤n:=by omega
    have ht:=hj.2.2.2.2.2 y hy2 n hpos hn
    change ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖≤Cj*δ at ht
    calc
      _≤Cj*(D/d.p):=ht.trans (mul_le_mul_of_nonneg_left hd hCj.le)
      _=Cj*D/d.p:=by ring
      _≤(Cv*(R*D+F)+Cj*D)/d.p:=div_le_div_of_nonneg_right (by linarith) hp0.le

end PlanarArxiv.Construction
