import PaperC2HolderGreenInverse
import ProjectionLaplacianTwoJets
import SharpBoundedHolderFromC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric Filter
open DifferentialGeometry.Analysis.Schauder RadialPower.ProjectionWeak RadialPower.SharpSchauder
open scoped Topology ContDiff NNReal ENNReal
namespace PlanarArxiv.Construction
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A fixed enclosing convex ball controls the usual Holder norm on the
actual closed domain; no convexity of the original domain is needed. -/
theorem holder_restriction_of_C1_ball {S : Set E} {c : E} {R : ℝ}
    (hS : S⊆closedBall c R) {α : ℝ≥0} (hα1 : α≤1)
    {f : E→ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ} (hM : 0 ≤ M)
    (hvalue : ∀x∈closedBall c R,‖f x‖ ≤ M)
    (hderiv : ∀x∈closedBall c R,‖fderiv ℝ f x‖ ≤ M) :
    ∃ F : BoundedHolderSpace (X:=S) (F:=ℝ) α,
      (∀x : S,F x=f x) ∧ ‖F‖ ≤ 4*M := by
  let B : ℝ≥0 := ⟨M,hM⟩
  let g : S→ℝ := fun x=>f x
  have hlipBall : LipschitzOnWith B f (closedBall c R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _=>(hf.differentiable (by norm_num)) x)
      (fun x hx=>by exact_mod_cast hderiv x hx) (convex_closedBall c R)
  have hlip : LipschitzWith B g := LipschitzWith.of_dist_le_mul (by
    intro x y
    exact hlipBall.dist_le_mul x (hS x.property) y (hS y.property))
  have hval (x : S) : ‖g x‖ ≤ B := hvalue x (hS x.property)
  have hh : HolderWith (B+2*B) α g := by
    have ht := holderWith_restrict_of_norm_le_of_lipschitzOnWith
      (s:=univ) (epsilon:=1) (by norm_num) hα1 (fun x _=>hval x) hlip.lipschitzOnWith
    have hs := HolderWith.restrict_iff.mp ht
    intro x y
    simpa only [NNReal.one_rpow,mul_one,div_one] using hs x (mem_univ _) y (mem_univ _)
  have hs : eSupNormOn univ g ≤ (B:ℝ≥0∞) := by
    rw [eSupNormOn_le]
    intro x _
    exact (ENNReal.ofReal_le_ofReal (hval x)).trans_eq ENNReal.ofReal_coe_nnreal
  have hgauge : eHolderGauge α g ≤ ENNReal.ofReal (4*M) := by
    calc
      eHolderGauge α g ≤ (B:ℝ≥0∞)+((B+2*B:ℝ≥0):ℝ≥0∞) := add_le_add hs hh.eHolderNorm_le
      _ = ((B+(B+2*B):ℝ≥0):ℝ≥0∞) := (ENNReal.coe_add _ _).symm
      _ = ((4*B:ℝ≥0):ℝ≥0∞) := by congr 1; ring
      _ = ENNReal.ofReal (4*M) := by rw [←ENNReal.ofReal_coe_nnreal]; rfl
  let F : BoundedHolderSpace (X:=S) (F:=ℝ) α :=
    ⟨g,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgauge⟩
  refine ⟨F,fun _=>rfl,?_⟩
  change (eHolderGauge α g).toReal ≤ 4*M
  simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4*M)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hgauge

/-- Four actual derivatives of the lifting datum control the exact
negative-Laplacian source in the full closed-domain Holder Banach norm. -/
theorem negative_laplacian_holder_data (D : PlanarPDE.Domain)
    {c : E} {R : ℝ} (hball : closure D.region⊆closedBall c R)
    {α : ℝ≥0} (hα1 : α≤1) {f : E→ℝ} (hf : ContDiff ℝ 4 f)
    {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀x∈closedBall c R,∀n : ℕ,n≤4 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) :
    ∃ F : SchauderBridge.OriginalHolderData D α,
      (∀x : closure D.region,F x= -Laplacian.laplacian f x) ∧ ‖F‖ ≤ 8*M := by
  obtain ⟨hsource,hsourceJet⟩ := negative_laplacian_two_jet_bound hf hM hj
  obtain ⟨F,hF,hFn⟩ := holder_restriction_of_C1_ball hball hα1
    (hsource.of_le (by norm_num)) (by positivity : 0 ≤ 2*M)
    (fun x hx=>by simpa only [norm_iteratedFDeriv_zero] using hsourceJet x hx 0 (by omega))
    (fun x hx=>by simpa only [norm_iteratedFDeriv_one] using hsourceJet x hx 1 (by omega))
  refine ⟨F,hF,?_⟩
  nlinarith only [hFn]

end PlanarArxiv.Construction
