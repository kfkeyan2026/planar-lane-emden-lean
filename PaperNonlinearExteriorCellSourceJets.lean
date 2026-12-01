import NonlinearOtherBubbleSources
import NonlinearCorrectionSourceClassical
import ProjectionExteriorCutoffJets
import PaperActualLinearBackground

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine globally C2 extension of the actual exterior cell source.
The explicit exterior cutoffs remove only the centers; on the original
far region the literal sum of p/q powers is unchanged. All jets are small
on an arbitrary fixed bounded ambient set, which may cross the boundary. -/
theorem actual_exterior_cell_source_lifting {N:ℕ} {Ω S:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hSb:Bornology.IsBounded S)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2 < m) (hρ:0 < ρ) (hH:0 ≤ H) (hr:0 < r)
    {K:Set (Fin N→E)} (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      let f:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
      let g:=fun x:E=>∑j:Fin N,exteriorCutoff (d.ξ j) r hr x*
        (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      (∀x,(∀j,r ≤ ‖x-d.ξ j‖)→
        f x=(∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p) ∧
        g x=(∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))) ∧
      ∀x∈S,∀n:ℕ,n ≤ 2→
        ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ ≤
          C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := by
  obtain ⟨R,_hR,hradius⟩ := bounded_domain_uniform_radius (hb.union hSb)
  obtain ⟨L,hL,hcut⟩ := exterior_product_finite_jets 2 r hr R
  obtain ⟨PS,hPS,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  obtain ⟨PA,A,hPA,hA,hann⟩ := actual_physical_sources_annulus_two_jets
    (R:=R) hJ hk₀ hk hm (by positivity : 0 < r/4) hH
  refine ⟨PS+PA,2*((N:ℝ)+1)*L*A,by positivity,by positivity,?_⟩
  intro d hp f g
  have hpS : PS ≤ d.p := by linarith
  have hpA : PA ≤ d.p := by linarith
  have hp0 : 0 < d.p := by linarith [d.hp]
  let ε:=Real.exp (-(d.p*concentrationRate d.κ))
  let b:=A*ε^(m-2)/d.p
  have hbnd : 0 ≤ b := by dsimp [b,ε]; positivity
  let F:=fun j:Fin N=>fun x:E=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
  let G:=fun j:Fin N=>fun x:E=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
  let FF:=fun j:Fin N=>fun x:E=>exteriorCutoff (d.ξ j) r hr x*F j x
  let GG:=fun j:Fin N=>fun x:E=>exteriorCutoff (d.ξ j) r hr x*G j x
  have hall (j:Fin N) := hann d.p d.κ
    (massRatioParameter globalSolution d.κ+(d.z j).2/d.p) (d.z j).1 hpA d.hκ
    (hshift d.p d.κ (d.z j).2 hpS d.hκ (d.hz j).2) (d.hz j).1
  have hF (j:Fin N) : ContDiff ℝ 2 (F j) :=
    (max_rpow_contDiff_two (hall j).1).comp (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2
  have hG (j:Fin N) : ContDiff ℝ 2 (G j) :=
    (max_rpow_contDiff_two (hall j).2.1).comp (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1
  have hraw (j:Fin N) (x:E) (hx:r/4 ≤ ‖x-d.ξ j‖) (hxR:‖x-d.ξ j‖ ≤ R) :
      ∀n:ℕ,n ≤ 2→‖iteratedFDeriv ℝ n (F j) x‖+‖iteratedFDeriv ℝ n (G j) x‖ ≤ b :=
    ((hall j).2.2 (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq) (d.ξ j) x hx hxR).2.2
  have hFF (j:Fin N) : ContDiff ℝ 2 (FF j) ∧
      ∀x:E,‖x-d.ξ j‖ ≤ R→∀n:ℕ,n ≤ 2→‖iteratedFDeriv ℝ n (FF j) x‖ ≤ L*b :=
    hcut (d.ξ j) (F j) b hbnd (fun x _=>(hF j).contDiffAt)
      (fun x hx hxR n hn=>(le_add_of_nonneg_right (norm_nonneg _)).trans (hraw j x hx hxR n hn))
  have hGG (j:Fin N) : ContDiff ℝ 2 (GG j) ∧
      ∀x:E,‖x-d.ξ j‖ ≤ R→∀n:ℕ,n ≤ 2→‖iteratedFDeriv ℝ n (GG j) x‖ ≤ L*b :=
    hcut (d.ξ j) (G j) b hbnd (fun x _=>(hG j).contDiffAt)
      (fun x hx hxR n hn=>(le_add_of_nonneg_left (norm_nonneg _)).trans (hraw j x hx hxR n hn))
  refine ⟨ContDiff.sum (fun j _=>(hFF j).1),ContDiff.sum (fun j _=>(hGG j).1),?_,?_⟩
  · intro x hx
    constructor
    · apply Finset.sum_congr rfl
      intro j _
      rw [exteriorCutoff_eq_one hr (by linarith [hx j]),one_mul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [exteriorCutoff_eq_one hr (by linarith [hx j]),one_mul]
  · intro x hx n hn
    have hcenter (j:Fin N) : d.ξ j∈Ω :=
      hinside d.ξ d.hξ j (mem_ball_self (by positivity))
    have hRj (j:Fin N) : ‖x-d.ξ j‖ ≤ R :=
      hradius (d.ξ j) (Or.inl (hcenter j)) x (subset_closure (Or.inr hx))
    have hn' : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
    have hs:=norm_iteratedFDeriv_finite_pair_sum_le Finset.univ FF GG x
      (fun j _=>((hFF j).1.contDiffAt.of_le hn'))
      (fun j _=>((hGG j).1.contDiffAt.of_le hn'))
    calc
      _ ≤ ∑j:Fin N,(‖iteratedFDeriv ℝ n (FF j) x‖+‖iteratedFDeriv ℝ n (GG j) x‖) := hs
      _ ≤ ∑_j:Fin N,(L*b+L*b) := Finset.sum_le_sum
        (fun j _=>add_le_add ((hFF j).2 x (hRj j) n hn) ((hGG j).2 x (hRj j) n hn))
      _ = 2*(N:ℝ)*L*b := by simp; ring
      _ ≤ 2*((N:ℝ)+1)*L*b := by nlinarith [mul_nonneg hL.le hbnd]
      _ = _ := by dsimp [b,ε]; ring

end PlanarArxiv.Construction
