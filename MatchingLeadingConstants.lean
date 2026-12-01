import MatchingRadialJacobian
import FiniteExpansionFiniteCoefficientSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching

def radialJu (κ : ℝ) : ℝ :=
  (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).2.1-
    (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.1/radialB κ
def radialJv (κ : ℝ) : ℝ :=
  (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).2.2-
    (correctorMomentFamily globalSolution κ (massRatioParameter globalSolution κ)).1.2/radialB κ
def radialLambda (κ : ℝ) : ℝ :=
  matchingLambda (radialA κ) (radialB κ) (radialAP κ) (radialBP κ) (radialJu κ) (radialJv κ)
def radialT (κ : ℝ) : ℝ :=
  matchingT (radialA κ) (radialB κ) (radialAP κ) (radialBP κ) (radialJu κ) (radialJv κ)

theorem actual_leading_constants_solve {κ : ℝ} (hκ : 0<κ) :
    radialA κ*radialLambda κ+(radialAP κ/radialB κ)*radialT κ=radialJu κ ∧
    radialB κ*radialLambda κ+(radialBP κ/radialB κ)*radialT κ=radialJv κ := by
  have hs := radial_coefficients_signs hκ
  exact matching_constants_solve _ _ _ _ _ _ hs.2.1.ne' hs.2.2.2.2.ne'

theorem actual_leading_constants_smooth {κ : ℝ} (hκ : 0<κ) (N : ℕ) :
    ContDiffAt ℝ N radialJu κ ∧ ContDiffAt ℝ N radialJv κ ∧
    ContDiffAt ℝ N radialLambda κ ∧ ContDiffAt ℝ N radialT κ := by
  have hs := (massRatioParameter_spec globalSolution hκ).1
  have hg : ContDiffAt ℝ N (massRatioParameter globalSolution) κ :=
    (massRatioParameter_contDiffAt globalSolution hκ).of_le (by exact_mod_cast (le_top : (N : ℕ∞)≤⊤))
  have he := (entireCoefficientMap_contDiffAt globalSolution hs N).comp κ hg
  have hc := (correctorMomentFamily_joint_contDiffAt globalSolution hs hκ N).comp κ
    (contDiffAt_id.prodMk hg)
  have hm : ContDiffAt ℝ N radialData κ := (radial_coefficients_smooth hκ).1.of_le
    (by exact_mod_cast (le_top : (N : ℕ∞)≤⊤))
  have hd : ContDiffAt ℝ N radialDet κ := (radial_coefficients_smooth hκ).2.of_le
    (by exact_mod_cast (le_top : (N : ℕ∞)≤⊤))
  have hb : radialB κ≠0 := (radial_coefficients_signs hκ).2.1.ne'
  have hD : radialDet κ≠0 := (radial_coefficients_signs hκ).2.2.2.2.ne'
  have hJu : ContDiffAt ℝ N radialJu κ := he.snd.fst.sub (hc.fst.fst.div hm.fst.snd hb)
  have hJv : ContDiffAt ℝ N radialJv κ := he.snd.snd.sub (hc.fst.snd.div hm.fst.snd hb)
  refine ⟨hJu,hJv,?_,?_⟩
  · exact ((hJu.mul hm.snd.snd).sub (hJv.mul hm.snd.fst)).div hd hD
  · exact (hm.fst.snd.mul ((hm.fst.fst.mul hJv).sub (hm.fst.snd.mul hJu))).div hd hD

theorem actual_leading_constants_uniform {k₀ k₁ : ℝ} (hk₀ : 0<k₀) :
    ∃ C : ℝ,0<C ∧ ∀ κ∈Icc k₀ k₁,
      |radialJu κ|+|radialJv κ|+|radialLambda κ|+|radialT κ|≤C := by
  have hc : ContinuousOn (fun κ => |radialJu κ|+|radialJv κ|+|radialLambda κ|+|radialT κ|)
      (Icc k₀ k₁) := by
    intro κ hκ
    obtain ⟨hJu,hJv,hΛ,hT⟩ := actual_leading_constants_smooth (hk₀.trans_le hκ.1) 0
    exact (((hJu.continuousAt.abs.add hJv.continuousAt.abs).add hΛ.continuousAt.abs).add
      hT.continuousAt.abs).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|C|+1,by positivity,?_⟩
  intro κ hκ
  have hb := hC κ hκ
  rw [Real.norm_of_nonneg (by positivity)] at hb
  exact hb.trans (by linarith [le_abs_self C])

theorem limiting_matching_unique {κ : ℝ} (hκ : 0<κ) (Φ ell t : ℝ) :
    (radialJu κ-radialA κ*ell-(radialAP κ/radialB κ)*t+2*Real.pi*radialA κ*Φ=0 ∧
     radialJv κ-radialB κ*ell-(radialBP κ/radialB κ)*t+2*Real.pi*radialB κ*Φ=0) ↔
    (ell=2*Real.pi*Φ+radialLambda κ ∧ t=radialT κ) := by
  have hs := radial_coefficients_signs hκ
  constructor
  · rintro ⟨h₁,h₂⟩
    have he₁ : radialA κ*(ell-2*Real.pi*Φ)+(radialAP κ/radialB κ)*t=radialJu κ := by
      nlinarith [h₁]
    have he₂ : radialB κ*(ell-2*Real.pi*Φ)+(radialBP κ/radialB κ)*t=radialJv κ := by
      nlinarith [h₂]
    have hu := matching_constants_unique _ _ _ _ _ _ (ell-2*Real.pi*Φ) t
      hs.2.1.ne' hs.2.2.2.2.ne' he₁ he₂
    have hu₁ : ell-2*Real.pi*Φ=radialLambda κ := hu.1
    exact ⟨by linarith,hu.2⟩
  · rintro ⟨rfl,rfl⟩
    have hc := actual_leading_constants_solve hκ
    constructor <;> nlinarith [hc.1,hc.2]

end RadialPower.Matching
