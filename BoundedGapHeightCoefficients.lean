import BoundedGapRadialRegularity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.BoundedGap
open Matching ProjectionCell ProjectedLinear

def gapHeightU (κ:ℝ) : ℝ :=
  1/(1+κ)+(2*radialLambda κ+massRatioParameter globalSolution κ)/κ
def gapHeightV (κ:ℝ) : ℝ :=
  -Real.log κ+1/(1+κ)+2*radialLambda κ

/-- The actual nonlogarithmic height coefficients have a common Lipschitz
constant on the fixed interval about the symmetric exponent ratio. -/
theorem actual_height_coefficients_lipschitz :
    ∃C:ℝ,0<C ∧ ∀κ∈Icc (1/2:ℝ) (3/2),
      |gapHeightU κ-(1/2+2*radialLambda 1)|+
      |gapHeightV κ-(1/2+2*radialLambda 1)| ≤ C*|κ-1| := by
  have hc (κ:ℝ) (hκ:κ∈Icc (1/2:ℝ) (3/2)) :
      ContDiffAt ℝ 1 gapHeightU κ ∧ ContDiffAt ℝ 1 gapHeightV κ := by
    have hk:0<κ:=by linarith [hκ.1]
    have hl:ContDiffAt ℝ 1 radialLambda κ:=
      (actual_leading_constants_smooth hk 1).2.2.1
    have hs:ContDiffAt ℝ 1 (massRatioParameter globalSolution) κ:=
      (massRatioParameter_contDiffAt globalSolution hk).of_le (by norm_num)
    have hi:ContDiffAt ℝ 1 (fun t:ℝ=>1/(1+t)) κ:=
      contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (by linarith)
    constructor
    · exact hi.add (((contDiffAt_const.mul hl).add hs).div contDiffAt_id hk.ne')
    · exact ((Real.contDiffAt_log.mpr hk.ne').neg.add hi).add (contDiffAt_const.mul hl)
  have hu:ContDiffOn ℝ 1 gapHeightU (Icc (1/2:ℝ) (3/2)):=
    fun κ hκ=>(hc κ hκ).1.contDiffWithinAt
  have hv:ContDiffOn ℝ 1 gapHeightV (Icc (1/2:ℝ) (3/2)):=
    fun κ hκ=>(hc κ hκ).2.contDiffWithinAt
  obtain ⟨Lu,hLu⟩:=hu.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨Lv,hLv⟩:=hv.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨(Lu:ℝ)+(Lv:ℝ)+1,by positivity,?_⟩
  intro κ hκ
  have hh:=add_le_add (hLu.norm_sub_le hκ (by norm_num : (1:ℝ)∈Icc (1/2:ℝ) (3/2)))
    (hLv.norm_sub_le hκ (by norm_num : (1:ℝ)∈Icc (1/2:ℝ) (3/2)))
  simp only [gapHeightU,gapHeightV,actual_shape_at_one,Real.log_one,neg_zero,
    zero_add,add_zero,div_one,Real.norm_eq_abs] at hh
  norm_num only at hh
  dsimp only [gapHeightU,gapHeightV]
  nlinarith [abs_nonneg (κ-1)]

/-- Substituting the actual signed ratio into both complete fine-height
coefficients costs only a uniform logarithmic inverse-square error. -/
theorem signed_gap_height_coefficients {Θ B:ℝ} (hΘ:0≤Θ) (hB:0≤B) :
    ∃Cb D:ℝ,0<Cb ∧ 0<D ∧ ∀p θ Φ:ℝ,1≤p→2*Θ≤p→|θ|≤Θ→|Φ|≤B→
      let κ:=1+θ/p
      let b₀:=(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2)/p
      let bU:=(-Real.log p+2*concentrationRate κ+4*Real.pi*Φ+
        2*radialLambda κ+massRatioParameter globalSolution κ)/(κ*p)
      let bV:=(-Real.log p-Real.log κ+2*concentrationRate κ/κ+
        4*Real.pi*Φ+2*radialLambda κ)/p
      |bU-b₀|+|bV-b₀|≤Cb*(1+Real.log p)/p^2 ∧
      |b₀|≤D*(1+Real.log p)/p := by
  obtain ⟨L,hL,hLip⟩:=actual_height_coefficients_lipschitz
  let D:=4*Real.pi*B+2*|radialLambda 1|+2
  let Cb:=(2+8*Real.pi*B+2*L)*Θ+1
  have hD:0<D:=by dsimp [D]; positivity
  have hCb:0<Cb:=by dsimp [Cb]; positivity
  refine ⟨Cb,D,hCb,hD,?_⟩
  intro p θ Φ hp1 hlarge hθ hΦ κ b₀ bU bV
  have hp:0<p:=by linarith
  have hk:=signed_gap_leading_rates hp hΘ hθ hlarge
  have hk0:0<κ:=by linarith [hk.1]
  have hk1:1+κ≠0:=by positivity
  have hlog:0≤Real.log p:=Real.log_nonneg hp1
  have hW:1≤1+Real.log p:=by linarith
  have hd:|κ-1|≤Θ/p:=by
    dsimp only [κ]
    rw [add_sub_cancel_left,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right hθ hp.le
  have hi:|1/κ-1|≤2*Θ/p:=by
    have he:1/κ-1= -(κ-1)/κ:=by field_simp; ring
    rw [he,abs_div,abs_neg,abs_of_pos hk0]
    calc
      _≤(Θ/p)/κ:=div_le_div_of_nonneg_right hd hk0.le
      _≤(Θ/p)/(1/2):=div_le_div_of_nonneg_left (by positivity) (by norm_num) hk.1
      _=2*Θ/p:=by ring
  have hh:|gapHeightU κ-(1/2+2*radialLambda 1)|+
      |gapHeightV κ-(1/2+2*radialLambda 1)|≤L*Θ/p:=
    (hLip κ ⟨hk.1,hk.2.1⟩).trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd hL.le)
  have heU:bU-b₀=((1/κ-1)*(-Real.log p+4*Real.pi*Φ)+
      (gapHeightU κ-(1/2+2*radialLambda 1)))/p:=by
    dsimp [bU,b₀,gapHeightU,concentrationRate]
    field_simp
    ring
  have heV:bV-b₀=(gapHeightV κ-(1/2+2*radialLambda 1))/p:=by
    dsimp [bV,b₀,gapHeightV,concentrationRate]
    field_simp
    ring
  have hbase:|-Real.log p+4*Real.pi*Φ|≤Real.log p+4*Real.pi*B:=by
    calc
      _≤|-Real.log p|+|4*Real.pi*Φ|:=abs_add_le _ _
      _=Real.log p+(4*Real.pi)*|Φ|:=by
        rw [abs_neg,abs_of_nonneg hlog,abs_mul,abs_of_pos (by positivity : 0<4*Real.pi)]
      _≤Real.log p+4*Real.pi*B:=by gcongr
  constructor
  · rw [heU,heV,abs_div,abs_div,abs_of_pos hp]
    calc
      _≤(|1/κ-1| *|-Real.log p+4*Real.pi*Φ|+
          |gapHeightU κ-(1/2+2*radialLambda 1)|+
          |gapHeightV κ-(1/2+2*radialLambda 1)|)/p:=by
        rw [←add_div]
        apply div_le_div_of_nonneg_right _ hp.le
        exact add_le_add ((abs_add_le _ _).trans (by rw [abs_mul])) le_rfl
      _≤((2*Θ/p)*(Real.log p+4*Real.pi*B)+L*Θ/p)/p:=by
        apply div_le_div_of_nonneg_right _ hp.le
        linarith [mul_le_mul hi hbase (abs_nonneg _) (by positivity : 0≤2*Θ/p)]
      _=((2*Real.log p+8*Real.pi*B+L)*Θ)/p^2:=by ring
      _≤Cb*(1+Real.log p)/p^2:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg p)
        dsimp [Cb]
        nlinarith [mul_nonneg (show 0≤8*Real.pi*B by positivity) hlog,
          mul_nonneg hL.le hlog,mul_nonneg hΘ (show 0≤(8*Real.pi*B+2*L)*Real.log p by positivity)]
  · have hh₀:|-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2|≤
        Real.log p+4*Real.pi*B+2*|radialLambda 1|+1/2:=by
      calc
        _≤|-Real.log p+4*Real.pi*Φ+2*radialLambda 1|+|(1/2:ℝ)|:=abs_add_le _ _
        _≤(|-Real.log p+4*Real.pi*Φ|+|2*radialLambda 1|)+|(1/2:ℝ)|:=by gcongr; exact abs_add_le _ _
        _≤Real.log p+4*Real.pi*B+2*|radialLambda 1|+1/2:=by
          rw [abs_mul]
          norm_num
          exact hbase
    dsimp only [b₀]
    rw [abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    apply hh₀.trans
    dsimp [D]
    nlinarith [mul_nonneg (show 0≤4*Real.pi*B+2*|radialLambda 1| by positivity) hlog]

end RadialPower.BoundedGap
