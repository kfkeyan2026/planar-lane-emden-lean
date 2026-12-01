import SharpSupportedHolder
import SharpFlatNewtonWithin
import SharpOddNewtonAlgebra
import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

def flatHalfDisk (R : ℝ) : Set ℂ := {z | ‖z‖≤R ∧ 0≤z.im}

theorem isCompact_flatHalfDisk (R : ℝ) : IsCompact (flatHalfDisk R) := by
  have he : flatHalfDisk R=closedBall (0:ℂ) R ∩ {z : ℂ | 0≤z.im} := by
    ext z
    simp [flatHalfDisk,mem_closedBall,dist_zero_right]
  rw [he]
  exact (isCompact_closedBall (0:ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

instance flatHalfDiskCompactSpace (R : ℝ) : CompactSpace (flatHalfDisk R) :=
  isCompact_iff_compactSpace.mp (isCompact_flatHalfDisk R)

abbrev FlatHolderData (α : ℝ≥0) (S : ℝ) :=
  supportedHolderSubmodule (X:=ℂ) α (closedBall (0:ℂ) S)

def flatNewtonPotential {α : ℝ≥0} {S : ℝ} (f : FlatHolderData α S) : ℂ → ℝ :=
  logarithmicPotential (oddReflection (fun z=>f.1 z))

theorem flatNewtonPotential_contDiffOn {α : ℝ≥0} {S : ℝ}
    (hα : 0<α) (hα1 : α<1) (f : FlatHolderData α S) :
    ContDiffOn ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} :=
  compact_holder_oddNewton_contDiffOn
    (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f)
    hα hα1 (supportedHolder_holderWith f)

theorem flatNewtonPotential_add {α : ℝ≥0} {S : ℝ} (hα : 0<α)
    (f g : FlatHolderData α S) : flatNewtonPotential (f+g)=flatNewtonPotential f+flatNewtonPotential g := by
  exact oddNewton_add (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f)
    ((supportedHolder_holderWith f).continuous hα)
    (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) g)
    ((supportedHolder_holderWith g).continuous hα)

theorem flatNewtonPotential_smul {α : ℝ≥0} {S : ℝ} (a : ℝ)
    (f : FlatHolderData α S) : flatNewtonPotential (a • f)=a • flatNewtonPotential f :=
  oddNewton_smul a (fun z=>f.1 z)

def flatNewtonJetLinear {α : ℝ≥0} {S : ℝ} (hα : 0<α) (hα1 : α<1)
    (R : ℝ) (j : ℕ) (hj : j≤2) :
    FlatHolderData α S →ₗ[ℝ]
      C(flatHalfDisk R,ContinuousMultilinearMap ℝ (fun _ : Fin j=>ℂ) ℝ) where
  toFun f := ⟨fun x=>iteratedFDerivWithin ℝ j (flatNewtonPotential f) {z : ℂ | 0≤z.im} x,by
    apply continuousOn_iff_continuous_domRestrict.mp
    exact ((flatNewtonPotential_contDiffOn hα hα1 f).continuousOn_iteratedFDerivWithin
      (m:=j) (by exact_mod_cast hj) complex_upper_uniqueDiff).mono
        (show flatHalfDisk R ⊆ {z : ℂ | 0≤z.im} from fun _ hx=>hx.2)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    change iteratedFDerivWithin ℝ j (flatNewtonPotential (f+g)) _ x = _
    rw [flatNewtonPotential_add hα]
    exact iteratedFDerivWithin_add_apply
      (((flatNewtonPotential_contDiffOn hα hα1 f) x x.2.2).of_le (by exact_mod_cast hj))
      (((flatNewtonPotential_contDiffOn hα hα1 g) x x.2.2).of_le (by exact_mod_cast hj))
      complex_upper_uniqueDiff x.2.2
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    change iteratedFDerivWithin ℝ j (flatNewtonPotential (a • f)) _ x = _
    rw [flatNewtonPotential_smul]
    exact iteratedFDerivWithin_const_smul_apply
      (((flatNewtonPotential_contDiffOn hα hα1 f) x x.2.2).of_le (by exact_mod_cast hj))
      complex_upper_uniqueDiff x.2.2

theorem flatNewton_hessian_isBoundedHolder {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S) :
    IsBoundedHolder α (fun x : flatHalfDisk R=>
      iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x) := by
  obtain ⟨C,hC⟩ := compact_holder_oddNewton_within_hessian
    (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f)
    hα hα1 (supportedHolder_holderWith f) hR
  have hh := hC.holderWith
  change HolderWith C α (fun x : flatHalfDisk R=>
    iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x) at hh
  have hc := hh.continuous hα
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hB x (mem_univ x))
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh.eHolderNorm_le

def flatNewtonHessianLinear {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) :
    FlatHolderData α S →ₗ[ℝ]
      BoundedHolderSpace (X:=flatHalfDisk R)
        (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α where
  toFun f := ⟨_,flatNewton_hessian_isBoundedHolder hα hα1 hR f⟩
  map_add' f g := by
    apply boundedHolderSpace_ext
    intro x
    exact congrArg (fun t=>t x) ((flatNewtonJetLinear hα hα1 R 2 le_rfl).map_add f g)
  map_smul' a f := by
    apply boundedHolderSpace_ext
    intro x
    exact congrArg (fun t=>t x) ((flatNewtonJetLinear hα hα1 R 2 le_rfl).map_smul a f)

end RadialPower.SharpSchauder
