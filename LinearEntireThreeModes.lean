import LinearActualHigherModes
import LinearActualFirstMode
import LinearThreeAngularReconstruction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
open Set Filter RadialShooting
open scoped Topology
noncomputable section
namespace RadialPower.LinearInverse
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Genuine Fourier reconstruction identifies every bounded entire solution
with the actual dilation and the two translation radial profiles. -/
theorem actual_entire_three_modes {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hPDEf : ∀ z : ℂ, -Laplacian.laplacian f z = Real.exp ((globalSolution s).v ‖z‖)*g z)
    (hPDEg : ∀ z : ℂ, -Laplacian.laplacian g z = Real.exp ((globalSolution s).u ‖z‖)*f z)
    (hb : ∃ M : ℝ, ∀ z : ℂ, |f z| ≤ M ∧ |g z| ≤ M) :
    ∃ c d e : ℝ, ∀ r ≥ 0, ∀ a : AddCircle (1:ℝ),
      f (r • fourier (T:=1) 1 a) = c*(2+r*deriv (globalSolution s).u r) +
        d*(globalSolution s).du r*(fourier (T:=1) 1 a).re +
        e*(globalSolution s).du r*(fourier (T:=1) 1 a).im ∧
      g (r • fourier (T:=1) 1 a) = c*(2+r*deriv (globalSolution s).v r) +
        d*(globalSolution s).dv r*(fourier (T:=1) 1 a).re +
        e*(globalSolution s).dv r*(fourier (T:=1) 1 a).im := by
  obtain ⟨c,hc⟩ := actual_zero_angular_classification hs hf hg hPDEf hPDEg hb
  obtain ⟨d,e,hde⟩ := actual_first_angular_classification (globalSolution s) hs hf hg
    hPDEf hPDEg (by obtain ⟨M,hM⟩ := hb; exact ⟨M,fun z => (hM z).1⟩)
  have hhigh := actual_higher_angular_vanishes (globalSolution s) hs hf hg hPDEf hPDEg hb
  refine ⟨c,-2*d,2*e,?_⟩
  intro r hr a
  have hfr := actual_three_angular_reconstruction hf.continuous r
    (fun k hk => ⟨(hhigh k hk r hr).1,(hhigh k hk r hr).2.2.1⟩) a
  have hgr := actual_three_angular_reconstruction hg.continuous r
    (fun k hk => ⟨(hhigh k hk r hr).2.1,(hhigh k hk r hr).2.2.2⟩) a
  rw [(hc r hr).1] at hfr
  rw [(hc r hr).2] at hgr
  rcases eq_or_lt_of_le hr with heq|hpos
  · subst r
    have hf0 := actual_angular_profiles_zero (f:=f) (by norm_num : (1:ℤ)≠0)
    have hg0 := actual_angular_profiles_zero (f:=g) (by norm_num : (1:ℤ)≠0)
    rw [hf0.1,hf0.2] at hfr
    rw [hg0.1,hg0.2] at hgr
    simpa only [(globalSolution s).initial_du,(globalSolution s).initial_dv,
      mul_zero,zero_mul,add_zero,sub_zero] using And.intro hfr hgr
  · obtain ⟨hfr1,hgr1,hfi1,hgi1⟩ := hde r hpos
    rw [hfr1,hfi1] at hfr
    rw [hgr1,hgi1] at hgr
    dsimp only [entireTranslationU,entireTranslationV] at hfr hgr
    constructor <;> nlinarith only [hfr,hgr]

end RadialPower.LinearInverse
