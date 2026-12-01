import PaperMulticoreUniformComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The one-sided and center estimates needed for actual blow-up
compactness are derived from the original energy atoms and equations.
They hold for arbitrary choices of the prescribed v maximizing points. -/
theorem actual_v_peak_normalized_comparison (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    let B := fun n=>(Z n).v (ξ n)
    let amp := fun n=>(q n/p n)^(1/(q n+1))*(B n)^((p n+1)/(q n+1))
    ∃C>0,∀ᶠn in atTop,
      (∀x∈closedBall (a : Plane) R,q n*((Z n).u x/amp n-1)≤C ∧
        p n*((Z n).v x/B n-1)≤0) ∧
      |q n*((Z n).u (ξ n)/amp n-1)|≤C := by
  dsimp only
  let B : Domain := {
    region := ball (a : Plane) R
    isOpen := isOpen_ball
    compact := by rw [closure_ball _ hR.ne']; exact isCompact_closedBall _ _
    nonempty := ⟨a,mem_ball_self hR⟩ }
  have hcl : closure B.region=closedBall (a : Plane) R := closure_ball _ hR.ne'
  have hBD : closure B.region⊆D.region := by rw [hcl]; exact hball
  have hSf : IsCompact (frontier B.region) :=
    B.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hdis : ∀b∈A.points,(b : Plane)∉frontier B.region := by
    intro b hb hbf
    have he : dist (b : Plane) (a : Plane)=R := frontier_ball_subset_sphere hbf
    by_cases hba : b=a
    · subst b
      simp only [dist_self] at he
      linarith
    · exact (ne_of_gt (hsep b hb hba)) he
  obtain ⟨Cb,hCb,hb⟩ := A.off_atoms_compact_bound hpt hqt hk₀ (fun n=>(hratio n).1)
    hSf (frontier_subset_closure.trans (hBD.trans subset_closure)) hdis
  obtain ⟨C,hC,hcomp⟩ := local_normalized_comparison_uniform hk₀ hCb.le
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hpos n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hfloor := peak_lower_of_density_divergence hp hpt (fun n=>(hpos n).le) hdiv
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hfloor] with n hn hf
  have hbnd : ∀x∈frontier B.region,(Z n).u x≤Cb/p n ∧ (Z n).v x≤Cb/p n := by
    intro x hx
    have hh := hn x hx
    exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hh),
      (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hh)⟩
  have hξB : ξ n∈closure B.region := by rw [hcl]; exact hξ n
  have hmaxB : IsMaxOn (Z n).v (closure B.region) (ξ n) := by rw [hcl]; exact hmax n
  have hh := hcomp D B hBD (p n) (q n) (hp n) (hq n) (hratio n) (Z n) hbnd (ξ n) hξB hmaxB hf.le
  refine ⟨?_,hh.2⟩
  intro x hx
  exact ⟨hh.1 x (by rw [hcl]; exact hx),
    mul_nonpos_of_nonneg_of_nonpos (hp n).le (sub_nonpos.mpr ((div_le_one (hpos n)).mpr (hmax n hx)))⟩

end PlanarArxiv.Multicore
