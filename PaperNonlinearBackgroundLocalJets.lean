import PaperNonlinearBackgroundHarmonicJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def localBackgroundRemainderU (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (i:Fin N) : E→ℝ := fun x=>d.harmonicOffsetU x+
      ∑j∈Finset.univ.erase i,matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x
def localBackgroundRemainderV (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (i:Fin N) : E→ℝ := fun x=>d.harmonicOffsetV x+
      ∑j∈Finset.univ.erase i,matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x

theorem sum_eq_cell_add_localBackgroundRemainder
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) :
    d.sumU=(fun x=>matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x+d.localBackgroundRemainderU i x) ∧
    d.sumV=(fun x=>matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x+d.localBackgroundRemainderV i x) := by
  have hs (f:Fin N→ℝ) : ∑j,f j=(∑j∈Finset.univ.erase i,f j)+f i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  constructor
  · funext x
    dsimp [localBackgroundRemainderU,harmonicOffsetU,cellSumU]
    rw [hs]; ring
  · funext x
    dsimp [localBackgroundRemainderV,harmonicOffsetV,cellSumV]
    rw [hs]; ring

theorem localBackgroundRemainders_contDiffOn
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (i:Fin N) :
    ContDiffOn ℝ 2 (d.localBackgroundRemainderU i) Ω ∧
    ContDiffOn ℝ 2 (d.localBackgroundRemainderV i) Ω := by
  have he := d.sum_eq_cell_add_localBackgroundRemainder i
  have hu : d.localBackgroundRemainderU i=(fun x=>d.sumU x-matchedCellU d.p d.κ d.hp d.hq d.ξ d.z i x) := by
    funext x; have h:=congrFun he.1 x; linarith
  have hv : d.localBackgroundRemainderV i=(fun x=>d.sumV x-matchedCellV d.p d.κ d.hp d.hq d.ξ d.z i x) := by
    funext x; have h:=congrFun he.2 x; linarith
  rw [hu,hv]
  exact ⟨(d.projected_sums_contDiffOn.1.mono subset_closure).sub
      (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).1.contDiffOn,
    (d.projected_sums_contDiffOn.2.mono subset_closure).sub
      (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i).2.contDiffOn⟩

theorem norm_iteratedFDeriv_add_finite_sum_le {n:ℕ} {h:E→ℝ} {f:Fin N→E→ℝ}
    (S:Finset (Fin N)) (x:E) (hh:ContDiffAt ℝ n h x)
    (hf:∀j∈S,ContDiff ℝ n (f j)) :
    ‖iteratedFDeriv ℝ n (fun y=>h y+∑j∈S,f j y) x‖≤
      ‖iteratedFDeriv ℝ n h x‖+∑j∈S,‖iteratedFDeriv ℝ n (f j) x‖ := by
  have hs : ContDiff ℝ n (fun y=>∑j∈S,f j y) := ContDiff.sum hf
  rw [fun_iteratedFDeriv_add_apply hh hs.contDiffAt]
  have hd : iteratedFDeriv ℝ n (fun y=>∑j∈S,f j y) x=
      ∑j∈S,iteratedFDeriv ℝ n (f j) x := by
    have ht := iteratedFDeriv_sum (𝕜:=ℝ) (i:=n) (u:=S) (f:=f) hf
    simpa only [Finset.sum_apply] using congrFun ht x
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

/-- Removing the own actual bubble leaves a genuine locally C2 background
whose first and second physical derivatives are uniformly O(1/p). -/
theorem uniform_localBackgroundRemainders_jets {l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀i x,x∈closedBall (d.ξ i) (ρ/2)→∀n:ℕ,1≤n→n≤2→
        ‖iteratedFDeriv ℝ n (d.localBackgroundRemainderU i) x‖+
          ‖iteratedFDeriv ℝ n (d.localBackgroundRemainderV i) x‖≤C/d.p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,harm⟩ := uniform_harmonic_offsets_jets hJ hk₀ hk hm hρ hH hCg hCr hinside hsep
  obtain ⟨R,_hR,hradius⟩ := bounded_domain_uniform_radius hb
  obtain ⟨P₁,C₁,_hP₁,hC₁,hcells⟩ := actual_physical_cells_positive_jets (R:=R) hJ hk₀ hk hm hρ hH
  obtain ⟨P₂,_hP₂,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  refine ⟨max P₀ (max P₁ P₂),C₀+(N:ℝ)*C₁,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hp i x hx n hn hn2
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hp
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  have hp0:0<d.p := by linarith [d.hp]
  have hxn:‖x-d.ξ i‖≤ρ/2 := by simpa only [mem_closedBall,dist_eq_norm] using hx
  have hx3:x∈ball (d.ξ i) (3*ρ) := by rw [mem_ball,dist_eq_norm]; linarith
  have hdist := separated_local_ball hρ d.ξ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) i hx3
  have hcenter (j:Fin N):d.ξ j∈Ω := (hinside d.ξ d.hξ j) (mem_ball_self (by positivity))
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn2
  have hsum : ∑j∈Finset.univ.erase i,
      (‖iteratedFDeriv ℝ n (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j) x‖+
       ‖iteratedFDeriv ℝ n (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j) x‖)≤(N:ℝ)*C₁/d.p := by
    calc
      _ ≤ ∑j∈Finset.univ.erase i,C₁/d.p := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hcells d.p d.κ (massRatioParameter globalSolution d.κ+(d.z j).2/d.p)
          (d.z j).1 hp₁ d.hκ (hshift d.p d.κ (d.z j).2 hp₂ d.hκ (d.hz j).2) (d.hz j).1).2.2
          (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq) (d.ξ j) x (hdist.2 j hj)
          (hradius (d.ξ j) (hcenter j) x hdist.1) n hn hn2
      _ ≤ ∑j:Fin N,C₁/d.p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _=>by positivity)
      _ = _ := by simp; ring
  have hh := harm d hp₀ i x hx
  have hu := norm_iteratedFDeriv_add_finite_sum_le (Finset.univ.erase i) x (hh.1.of_le hn')
    (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1.of_le hn')
  have hv := norm_iteratedFDeriv_add_finite_sum_le (Finset.univ.erase i) x (hh.2.1.of_le hn')
    (fun j _=>(matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2.of_le hn')
  change ‖iteratedFDeriv ℝ n (fun y=>d.harmonicOffsetU y+∑j∈Finset.univ.erase i,
    matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j y) x‖+
    ‖iteratedFDeriv ℝ n (fun y=>d.harmonicOffsetV y+∑j∈Finset.univ.erase i,
    matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j y) x‖≤_
  rw [Finset.sum_add_distrib] at hsum
  calc
    _ ≤ C₀/d.p+(N:ℝ)*C₁/d.p := by linarith [hh.2.2 n hn2]
    _ = _ := by ring

end PlanarArxiv.Construction.ActualLinearBackground
