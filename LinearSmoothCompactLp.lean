import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
namespace RadialPower.ProjectedLinear.SmoothLp

variable (X:Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The actual smooth compactly supported scalar functions, before quotienting
by almost-everywhere equality. -/
def compactSmoothSubmodule : Submodule ℝ (X→ℝ) where
  carrier:={f | HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  zero_mem':=⟨HasCompactSupport.zero,contDiff_const⟩
  add_mem':=fun hf hg=>⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem':=by
    intro a f hf
    refine ⟨?_,hf.2.const_smul a⟩
    have he:(a • f:X→ℝ)=(fun _:X=>a) • f:=by ext x; rfl
    rw [he]
    exact hf.1.smul_left

variable {X} [MeasurableSpace X] [BorelSpace X]
variable (μ:Measure X) [IsFiniteMeasureOnCompacts μ] (p:ℝ≥0∞)

theorem compactSmooth_memLp (f:compactSmoothSubmodule X) : MemLp (f:X→ℝ) p μ :=
  f.property.2.continuous.memLp_of_hasCompactSupport f.property.1

/-- The canonical linear map is the genuine Lp equivalence class of each datum. -/
def compactSmoothToLp : compactSmoothSubmodule X →ₗ[ℝ] Lp ℝ p μ where
  toFun:=fun f=>(compactSmooth_memLp μ p f).toLp (f:X→ℝ)
  map_add':=by
    intro f g
    exact MemLp.toLp_add (compactSmooth_memLp μ p f) (compactSmooth_memLp μ p g)
  map_smul':=by
    intro a f
    exact MemLp.toLp_const_smul a (compactSmooth_memLp μ p f)

theorem compactSmoothToLp_coeFn (f:compactSmoothSubmodule X) :
    (compactSmoothToLp μ p f:X→ℝ)=ᵐ[μ](f:X→ℝ) :=
  (compactSmooth_memLp μ p f).coeFn_toLp

theorem compactSmoothToLp_norm (f:compactSmoothSubmodule X) :
    ‖compactSmoothToLp μ p f‖=(eLpNorm (f:X→ℝ) p μ).toReal :=
  Lp.norm_toLp (f:X→ℝ) (compactSmooth_memLp μ p f)

variable [FiniteDimensional ℝ X] [Fact (1 ≤ p)]

/-- The density is proved from actual compact smooth approximation in Lp. -/
theorem compactSmoothToLp_denseRange (hp:p≠⊤) : DenseRange (compactSmoothToLp μ p) := by
  have hd:=Lp.dense_hasCompactSupport_contDiff (E:=X) (F:=ℝ) (μ:=μ) hp
  apply hd.mono
  intro f hf
  rcases hf with ⟨g,hfg,hgc,hgs⟩
  refine ⟨⟨g,hgc,hgs⟩,?_⟩
  apply Lp.ext
  exact (compactSmoothToLp_coeFn μ p ⟨g,hgc,hgs⟩).trans hfg.symm

variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The bounded extension is defined using the canonical dense Lp map. Its
agreement and bounds below require precisely the proved datum estimate. -/
def extendCompactSmoothOperator (T:compactSmoothSubmodule X →ₗ[ℝ] Y) : Lp ℝ p μ →L[ℝ] Y :=
  T.extendOfNorm (compactSmoothToLp μ p)

theorem extendCompactSmoothOperator_apply (hp:p≠⊤)
    (T:compactSmoothSubmodule X →ₗ[ℝ] Y) {C:ℝ}
    (hT:∀f,‖T f‖ ≤ C*‖compactSmoothToLp μ p f‖) (f:compactSmoothSubmodule X) :
    extendCompactSmoothOperator μ p T (compactSmoothToLp μ p f)=T f :=
  LinearMap.extendOfNorm_eq (compactSmoothToLp_denseRange μ p hp) ⟨C,hT⟩ f

theorem extendCompactSmoothOperator_norm_apply_le (hp:p≠⊤)
    (T:compactSmoothSubmodule X →ₗ[ℝ] Y) {C:ℝ}
    (hT:∀f,‖T f‖ ≤ C*‖compactSmoothToLp μ p f‖) (f:Lp ℝ p μ) :
    ‖extendCompactSmoothOperator μ p T f‖ ≤ C*‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (compactSmoothToLp_denseRange μ p hp) C hT f

theorem extendCompactSmoothOperator_norm_le (hp:p≠⊤)
    (T:compactSmoothSubmodule X →ₗ[ℝ] Y) {C:ℝ} (hC:0 ≤ C)
    (hT:∀f,‖T f‖ ≤ C*‖compactSmoothToLp μ p f‖) :
    ‖extendCompactSmoothOperator μ p T‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (compactSmoothToLp_denseRange μ p hp) hC hT

theorem extendCompactSmoothOperator_unique (hp:p≠⊤)
    (T:compactSmoothSubmodule X →ₗ[ℝ] Y) {C:ℝ}
    (hT:∀f,‖T f‖ ≤ C*‖compactSmoothToLp μ p f‖)
    (S:Lp ℝ p μ →L[ℝ] Y) (hS:∀f,S (compactSmoothToLp μ p f)=T f) :
    extendCompactSmoothOperator μ p T=S := by
  apply LinearMap.extendOfNorm_unique (compactSmoothToLp_denseRange μ p hp) C hT S
  ext f
  exact hS f

end RadialPower.ProjectedLinear.SmoothLp
