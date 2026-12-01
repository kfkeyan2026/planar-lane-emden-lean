import PaperMulticoreUniformSubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The original normalized pair converges in all true planar C² jets
to the canonical pair with its varying actual ratio. No exponent-ratio
limit, subsequence, or canonical profile is an extra assumption. -/
theorem actual_v_peak_full_C2_limits (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    ∀r:ℝ,∀ε>0,∀ᶠn in atTop,∀x∈closedBall (0:Plane) r,
      pairJetDistance (peakNormalizedU Z ξ n) (peakNormalizedV Z ξ n)
        (canonicalU (q n/p n)) (canonicalV (q n/p n)) x<ε := by
  intro r
  apply uniform_smallness_of_strictMono_further
  intro j hj
  let A' := A.subsequence j hj
  obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A' (show a∈A'.points from ha) hR hball
    (show ∀b∈A'.points,b≠a→R<dist b a from hsep) (ξ∘j) (fun n=>hξ (j n)) (fun n=>hmax (j n))
  refine ⟨T.j,T.strictMono,?_⟩
  have ht := T.pair_jets r
  rw [T.canonical_profile.1,T.canonical_profile.2] at ht
  have hc := canonical_C2_uniform_convergence T.ratio_tendsto T.ratio_pos
    (show 0 ≤ max r 1 from le_trans zero_le_one (le_max_right _ _))
  intro ε hε
  filter_upwards [ht (ε/2) (half_pos hε),hc (ε/2) (half_pos hε)] with n hn hm x hx
  have hx' : x∈closedBall (0:Plane) (max r 1) := closedBall_subset_closedBall (le_max_left _ _) hx
  have hm' := hm x hx'
  rw [pairJetDistance_comm] at hm'
  change pairJetDistance (canonicalU T.κ) (canonicalV T.κ)
    (canonicalU (q (j (T.j n))/p (j (T.j n))))
    (canonicalV (q (j (T.j n))/p (j (T.j n)))) x<ε/2 at hm'
  have htri := pairJetDistance_triangle (peakNormalizedU Z ξ (j (T.j n)))
    (peakNormalizedV Z ξ (j (T.j n))) (canonicalU T.κ) (canonicalV T.κ)
    (canonicalU (q (j (T.j n))/p (j (T.j n)))) (canonicalV (q (j (T.j n))/p (j (T.j n)))) x
  have hn' : pairJetDistance (peakNormalizedU Z ξ (j (T.j n)))
    (peakNormalizedV Z ξ (j (T.j n))) (canonicalU T.κ) (canonicalV T.κ) x<ε/2 := hn x hx
  exact htri.trans_lt (by linarith)

end PlanarArxiv.Multicore
