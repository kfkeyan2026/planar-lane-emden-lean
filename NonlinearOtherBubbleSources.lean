import NonlinearPhysicalSourceAnnulus
import NonlinearNormalizedErrorJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem norm_iteratedFDeriv_finite_pair_sum_le {N n:ℕ} (S:Finset (Fin N))
    (f g:Fin N→E→ℝ) (x:E) (hf:∀j∈S,ContDiffAt ℝ n (f j) x)
    (hg:∀j∈S,ContDiffAt ℝ n (g j) x) :
    ‖iteratedFDeriv ℝ n (fun y=>∑j∈S,f j y) x‖+
      ‖iteratedFDeriv ℝ n (fun y=>∑j∈S,g j y) x‖≤
      ∑j∈S,(‖iteratedFDeriv ℝ n (f j) x‖+‖iteratedFDeriv ℝ n (g j) x‖) := by
  rw [iteratedFDeriv_fun_sum_apply hf,iteratedFDeriv_fun_sum_apply hg,Finset.sum_add_distrib]
  exact add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

/-- The sum of all other genuine bubble sources, with its exact physical
delta_i squared scaling, has uniformly small actual jets through order two
on every fixed inner ball. Both sources retain their original p/q powers. -/
theorem uniform_actual_other_bubble_source_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let ε:=Real.exp (-(d.p*concentrationRate d.κ))
      let f:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
        (max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^d.p
      let g:=fun y:E=>δ^2*∑j∈Finset.univ.erase i,
        (max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j (d.ξ i+δ•y)) 0)^(d.κ*d.p)
      ContDiffOn ℝ 2 f (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 g (ball 0 (2*R)) ∧
      ∀y∈closedBall (0:E) (2*R),∀n:ℕ,n≤2→
        ‖iteratedFDeriv ℝ n f y‖+‖iteratedFDeriv ℝ n g y‖≤C*ε^(m-2) := by
  obtain ⟨PE,D,hPE,_hD,herror⟩ := uniform_normalized_background_error_jets hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨PS,hPS,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  obtain ⟨R₀,_hR₀,hradius⟩ := bounded_domain_uniform_radius hb
  obtain ⟨PA,C,hPA,hC,hannulus⟩ := actual_physical_sources_annulus_two_jets (R:=R₀) hJ hk₀ hk hm hρ hH
  refine ⟨PE+PS+PA,((N:ℝ)+1)*C,by positivity,by positivity,?_⟩
  intro d hp i δ ε f g
  let F:=fun j:Fin N=>fun x:E=>(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p
  let G:=fun j:Fin N=>fun x:E=>(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p)
  let SF:=fun x:E=>∑j∈Finset.univ.erase i,F j x
  let SG:=fun x:E=>∑j∈Finset.univ.erase i,G j x
  have hp0:0<d.p := by linarith [d.hp]
  have hd:0<δ := Real.exp_pos _
  have heps:0≤ε^(m-2) := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  obtain ⟨hd1,hpoint,_hmap,_heU,_heV,_hej⟩ := herror d (by linarith) i
  have hcenter (j:Fin N):d.ξ j∈Ω := (hinside d.ξ d.hξ j) (mem_ball_self (by positivity))
  have hsource : ∀y∈closedBall (0:E) (2*R),∀j∈Finset.univ.erase i,
      ContDiffAt ℝ 2 (F j) (d.ξ i+δ•y) ∧ ContDiffAt ℝ 2 (G j) (d.ξ i+δ•y) ∧
      ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n (F j) (d.ξ i+δ•y)‖+
        ‖iteratedFDeriv ℝ n (G j) (d.ξ i+δ•y)‖≤C*ε^(m-2)/d.p := by
    intro y hy j hj
    have hx: d.ξ i+δ•y∈ball (d.ξ i) (3*ρ) := by
      have hh:dist (d.ξ i+δ•y) (d.ξ i)≤ρ/2 := hpoint y hy
      change dist (d.ξ i+δ•y) (d.ξ i)<3*ρ
      linarith
    have hdist := separated_local_ball hρ d.ξ (hinside d.ξ d.hξ) (hsep d.ξ d.hξ) i hx
    exact (hannulus d.p d.κ (massRatioParameter globalSolution d.κ+(d.z j).2/d.p) (d.z j).1
      (by linarith) d.hκ (hshift d.p d.κ (d.z j).2 (by linarith) d.hκ (d.hz j).2)
      (d.hz j).1).2.2 (matchedProfile d.p d.κ (d.z j).2 d.hp d.hq) (d.ξ j) (d.ξ i+δ•y)
      (hdist.2 j hj) (hradius (d.ξ j) (hcenter j) _ hdist.1)
  have hSF (y:E) (hy:y∈closedBall (0:E) (2*R)):ContDiffAt ℝ 2 SF (d.ξ i+δ•y) :=
    ContDiffAt.sum (fun j hj=>(hsource y hy j hj).1)
  have hSG (y:E) (hy:y∈closedBall (0:E) (2*R)):ContDiffAt ℝ 2 SG (d.ξ i+δ•y) :=
    ContDiffAt.sum (fun j hj=>(hsource y hy j hj).2.1)
  have ht:ContDiff ℝ 2 (fun y:E=>d.ξ i+δ•y) := by fun_prop
  have hcf : ContDiffOn ℝ 2 f (ball 0 (2*R)) := fun y hy=>
    (contDiffAt_const.mul ((hSF y (ball_subset_closedBall hy)).comp y ht.contDiffAt)).contDiffWithinAt
  have hcg : ContDiffOn ℝ 2 g (ball 0 (2*R)) := fun y hy=>
    (contDiffAt_const.mul ((hSG y (ball_subset_closedBall hy)).comp y ht.contDiffAt)).contDiffWithinAt
  refine ⟨hcf,hcg,?_⟩
  intro y hy n hn
  have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  have hsf := norm_iteratedFDeriv_positive_affine_rescale SF (d.ξ i) hd (sq_pos_of_pos hd) n y
  have hsg := norm_iteratedFDeriv_positive_affine_rescale SG (d.ξ i) hd (sq_pos_of_pos hd) n y
  change ‖iteratedFDeriv ℝ n f y‖=_ at hsf
  change ‖iteratedFDeriv ℝ n g y‖=_ at hsg
  have hcoeff:δ^2*δ^n≤1 := mul_le_one₀ (pow_le_one₀ hd.le hd1)
    (pow_nonneg hd.le _) (pow_le_one₀ hd.le hd1)
  have hsum := norm_iteratedFDeriv_finite_pair_sum_le (Finset.univ.erase i) F G (d.ξ i+δ•y)
    (fun j hj=>((hsource y hy j hj).1.of_le hn'))
    (fun j hj=>((hsource y hy j hj).2.1.of_le hn'))
  have htotal : ‖iteratedFDeriv ℝ n SF (d.ξ i+δ•y)‖+
      ‖iteratedFDeriv ℝ n SG (d.ξ i+δ•y)‖≤((N:ℝ)+1)*C*ε^(m-2) := by
    calc
      _ ≤ ∑j∈Finset.univ.erase i,C*ε^(m-2)/d.p := hsum.trans
        (Finset.sum_le_sum (fun j hj=>(hsource y hy j hj).2.2 n hn))
      _ ≤ ∑j:Fin N,C*ε^(m-2)/d.p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _=>by positivity)
      _ = (N:ℝ)*(C*ε^(m-2)/d.p) := by simp
      _ ≤ (N:ℝ)*(C*ε^(m-2)) := mul_le_mul_of_nonneg_left
        (div_le_self (mul_nonneg hC.le heps) d.hp.le) (Nat.cast_nonneg N)
      _ ≤ _ := by nlinarith only [mul_nonneg hC.le heps]
  rw [hsf,hsg]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n SF (d.ξ i+δ•y)‖+‖iteratedFDeriv ℝ n SG (d.ξ i+δ•y)‖ := by
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hcoeff)
        (mul_le_of_le_one_left (norm_nonneg _) hcoeff)
    _ ≤ _ := htotal

end RadialPower.NonlinearFixedPoint
