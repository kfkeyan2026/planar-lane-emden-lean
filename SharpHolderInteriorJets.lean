import SharpHolderPoissonInterior
import SharpPlaneHarmonicSmooth
import SharpConvexHessianHolder
import SharpActualHolderReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity
open DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On an interior closed ball, a genuine ordinary Hessian Holder estimate
and C2 regularity control all actual within jets. -/
theorem interior_actual_holder_of_hessian {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) {x : E} {r : ℝ} (hr : 0<r)
    (hs : closedBall x r ⊆ Ω) {α K : ℝ≥0} (hα1 : α≤1)
    (hH : HolderOnWith K α (iteratedFDeriv ℝ 2 u) (closedBall x r)) :
    ∃ C : ℝ, 0<C ∧ ActualC2HolderBound (α:ℝ) (closedBall x r) u C := by
  have hUD : UniqueDiffOn ℝ (closedBall x r) := by
    apply uniqueDiffOn_convex (convex_closedBall x r)
    rw [interior_closedBall x hr.ne']
    exact ⟨x,mem_ball_self hr⟩
  have hC : ContDiffOn ℝ 2 u (closedBall x r) := hu.mono hs
  have hbounds (n : Fin 3) : ∃ B : ℝ≥0, ∀ y∈closedBall x r,
      ‖iteratedFDerivWithin ℝ n.val u (closedBall x r) y‖≤B := by
    apply exists_norm_bound_of_continuousOn_isCompact (isCompact_closedBall x r)
    apply hC.continuousOn_iteratedFDerivWithin (m:=n.val) _ hUD
    exact_mod_cast (show n.val≤2 by omega)
  choose B hB using hbounds
  let N : ℝ := (∑ n : Fin 3, (B n:ℝ))+(K:ℝ)
  have hsum : 0 ≤ ∑ n : Fin 3, (B n:ℝ) := Finset.sum_nonneg (fun _ _=>NNReal.coe_nonneg _)
  have hN : 0≤N := add_nonneg hsum K.coe_nonneg
  have hKN : (K:ℝ)≤N := by dsimp [N]; linarith
  have hBnd (y:E) (hy:y∈closedBall x r) (n:ℕ) (hn:n≤2) :
      ‖iteratedFDerivWithin ℝ n u (closedBall x r) y‖≤N := by
    let j : Fin 3 := ⟨n,by omega⟩
    have hh := hB j y hy
    have hsumj : (B j:ℝ) ≤ ∑ k : Fin 3, (B k:ℝ) :=
      Finset.single_le_sum (fun _ _=>NNReal.coe_nonneg _) (Finset.mem_univ j)
    exact hh.trans (hsumj.trans (by dsimp [N]; linarith [K.coe_nonneg]))
  have he (y:E) (hy:y∈closedBall x r) :
      iteratedFDerivWithin ℝ 2 u (closedBall x r) y=iteratedFDeriv ℝ 2 u y :=
    iteratedFDerivWithin_eq_iteratedFDeriv hUD ((hu y (hs hy)).contDiffAt (hΩ.mem_nhds (hs hy))) hy
  apply convex_actual_holder_of_hessian α.coe_nonneg (by exact_mod_cast hα1)
    isBounded_closedBall (convex_closedBall x r) hUD hN hC hBnd
  intro y hy z hz
  rw [he y hy,he z hz]
  have hh := hH.holderWith.dist_le ⟨y,hy⟩ ⟨z,hz⟩
  change dist (iteratedFDeriv ℝ 2 u y) (iteratedFDeriv ℝ 2 u z)≤
    (K:ℝ)*dist y z^(α:ℝ) at hh
  exact (show ‖iteratedFDeriv ℝ 2 u y-iteratedFDeriv ℝ 2 u z‖≤
      (K:ℝ)*dist y z^(α:ℝ) by simpa only [dist_eq_norm] using hh).trans
    (mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg dist_nonneg _))

/-- A compact Holder Newton source and the actual harmonic remainder give
the Hessian Holder estimate of the original weak Poisson representative. -/
theorem isH01Poisson_holder_interior_hessian {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u) (huc : ContDiffOn ℝ 1 u Ω)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderOnWith K α f Ω)
    {x : E} {r : ℝ} (hr : 0<r) (hs : closedBall x (2*r)⊆Ω) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 2 u) (closedBall x r) := by
  obtain ⟨hC2,hP⟩ := isH01Poisson_holder_interior_classical hΩ hb hu huc hα hα1 hf
  obtain ⟨g,Kg,hgc,hg,hgf⟩ := exists_compact_holder_extension (isCompact_closedBall x (2*r))
    hα hα1.le (hf.mono hs)
  let N := newtonPotential g
  have hN : ContDiff ℝ 2 N := compact_holder_newtonPotential_contDiff hgc hg hα hα1
  have hNf (y:E) (hy:y∈ball x (2*r)) : -Laplacian.laplacian N y=f y :=
    (compact_holder_newtonPotential_poisson hgc hg hα hα1 y).trans
      (hgf (ball_subset_closedBall hy))
  have hBΩ : ball x (2*r)⊆Ω := ball_subset_closedBall.trans hs
  let H : E → ℝ := fun y=>u y-N y
  have hharm : HarmonicOnNhd H (ball x (2*r)) := by
    intro y hy
    have hyΩ := hBΩ hy
    have huy := (hC2 y hyΩ).contDiffAt (hΩ.mem_nhds hyΩ)
    refine ⟨huy.sub hN.contDiffAt,?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    change Laplacian.laplacian (u-N) z=0
    rw [((hC2 z (hBΩ hz)).contDiffAt (hΩ.mem_nhds (hBΩ hz))).laplacian_sub hN.contDiffAt]
    linarith [hP z (hBΩ hz),hNf z hz]
  have hH3 := plane_harmonic_contDiffOn isOpen_ball hharm 3
  have hsub : closedBall x r⊆ball x (2*r) := closedBall_subset_ball (by linarith)
  have hHC : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 H) (closedBall x r) := by
    intro y hy
    exact (((hH3 y (hsub hy)).contDiffAt (isOpen_ball.mem_nhds (hsub hy))).iteratedFDeriv_right
      (m:=1) (i:=2) (by norm_num)).contDiffWithinAt
  obtain ⟨KH,hKH⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall x r) (convex_closedBall x r) hHC hα1.le
  have hHH := HolderWith.restrict_iff.mp hKH
  obtain ⟨KN,hKN⟩ := compact_holder_newtonPotential_hessian hgc hg hα hα1
    (isBounded_closedBall (x:=x) (r:=r))
  have he (y:E) (hy:y∈closedBall x r) :
      iteratedFDeriv ℝ 2 u y=iteratedFDeriv ℝ 2 H y+iteratedFDeriv ℝ 2 N y := by
    have hHy : ContDiffAt ℝ 2 H y :=
      ((hH3 y (hsub hy)).contDiffAt (isOpen_ball.mem_nhds (hsub hy))).of_le (by norm_num)
    have hid : u=(fun z=>H z+N z) := by funext z; simp [H]
    rw [hid,fun_iteratedFDeriv_add_apply hHy hN.contDiffAt]
  refine ⟨KH+KN,?_⟩
  intro y hy z hz
  rw [he y hy,he z hz]
  calc
    _ ≤ edist (iteratedFDeriv ℝ 2 H y) (iteratedFDeriv ℝ 2 H z)+
        edist (iteratedFDeriv ℝ 2 N y) (iteratedFDeriv ℝ 2 N z) := edist_add_add_le _ _ _ _
    _ ≤ (KH:ℝ≥0∞)*edist y z^(α:ℝ)+(KN:ℝ≥0∞)*edist y z^(α:ℝ) :=
      add_le_add (hHH y hy z hz) (hKN y hy z hz)
    _ = ((KH+KN:ℝ≥0):ℝ≥0∞)*edist y z^(α:ℝ) := by rw [ENNReal.coe_add,add_mul]

/-- Original-data interior C2,alpha regularity, with no Hessian or Holder
estimate for the solution among the hypotheses. -/
theorem isH01Poisson_holder_interior_actual {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u) (huc : ContDiffOn ℝ 1 u Ω)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderOnWith K α f Ω)
    {x : E} {r : ℝ} (hr : 0<r) (hs : closedBall x (2*r)⊆Ω) :
    ∃ C : ℝ, 0<C ∧ ActualC2HolderBound (α:ℝ) (closedBall x r) u C := by
  obtain ⟨A,hA⟩ := isH01Poisson_holder_interior_hessian hΩ hb hu huc hα hα1 hf hr hs
  exact interior_actual_holder_of_hessian hΩ
    (isH01Poisson_holder_interior_C2 hΩ hb hu huc hα hα1 hf) hr
    ((closedBall_subset_closedBall (by linarith : r≤2*r)).trans hs) hα1.le hA

/-- An interior point has an actual open patch in the original closure,
ready for the same finite-cover gluing used at boundary charts. -/
theorem isH01Poisson_holder_interior_patch {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u f : E → ℝ}
    (hu : IsH01Poisson Ω f u) (huc : ContDiffOn ℝ 1 u Ω)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1) (hf : HolderOnWith K α f Ω)
    {x : E} (hx : x∈Ω) :
    ∃ r : ℝ, 0<r ∧ ∃ C : ℝ, 0<C ∧
      ActualC2HolderBound (α:ℝ) (closure Ω ∩ ball x r) u C := by
  obtain ⟨R,hR,hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  have hball : closedBall x (2*(R/2))⊆Ω := by
    rw [show 2*(R/2)=R by ring]
    exact hRΩ
  obtain ⟨C,hC,hA⟩ := isH01Poisson_holder_interior_actual hΩ hb hu huc hα hα1 hf
    (by positivity : 0<R/2) hball
  refine ⟨R/2,by positivity,C,hC,?_⟩
  have he : closure Ω ∩ ball x (R/2)=closedBall x (R/2) ∩ ball x (R/2) := by
    apply Set.Subset.antisymm
    · intro y hy
      exact ⟨ball_subset_closedBall hy.2,hy.2⟩
    · intro y hy
      exact ⟨subset_closure (hRΩ (closedBall_subset_closedBall (by linarith) hy.1)),hy.2⟩
  rw [he]
  exact hA.inter_open isOpen_ball

end RadialPower.SharpSchauder
