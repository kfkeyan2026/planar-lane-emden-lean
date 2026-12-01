import PaperC2RollingBalls

/-! Generic Riemann-map bounds, adapted from OAI/Analysis/HotSpots/Riemann.lean
and ClosedChart.lean at revision 3344da59991ed94f9ba711217b29c1d760badfa6.
The assumptions concern actual holomorphic maps and actual two-sided rolling
balls; no closed derivative regularity is presumed. Retain upstream OAI and
inherited Mathlib attribution and licenses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric Complex Function InnerProductSpace
open scoped Topology ComplexConjugate NNReal
namespace PlanarArxiv.Conformal

def mobius (a z : ℂ) : ℂ := (z-a)/(1-conj a*z)

lemma mobius_denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1-conj a*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hh : ‖conj a*z‖ < 1 := by
    rw [norm_mul,norm_conj]
    nlinarith [norm_nonneg a,norm_nonneg z]
  rw [← he,norm_one] at hh
  exact lt_irrefl _ hh

lemma mobius_norm_identity (a z : ℂ) :
    ‖1-conj a*z‖^2-‖z-a‖^2=(1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,
    one_re,one_im,mul_re,mul_im,conj_re,conj_im]
  ring

lemma norm_mobius_lt {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobius a z‖ < 1 := by
  have hden : 0 < ‖1-conj a*z‖ := norm_pos_iff.mpr (mobius_denom_ne ha hz)
  rw [mobius,norm_div,div_lt_one₀ hden]
  have hpos : 0 < (1-‖a‖^2)*(1-‖z‖^2) := mul_pos
    (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  have hh := mobius_norm_identity a z
  nlinarith [norm_nonneg (z-a)]

@[simp] lemma mobius_self (a : ℂ) : mobius a a=0 := by simp [mobius]
@[simp] lemma mobius_zero (a : ℂ) : mobius a 0 = -a := by simp [mobius]

lemma mobius_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mobius a) (ball 0 1) := by
  intro x hx y hy he
  have hx' := mobius_denom_ne ha (mem_ball_zero_iff.mp hx)
  have hy' := mobius_denom_ne ha (mem_ball_zero_iff.mp hy)
  have haa := mobius_denom_ne ha ha
  have hcross := (div_eq_div_iff hx' hy').mp he
  have hmul : (x-y)*(1-conj a*a)=0 := by linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right haa)

lemma hasDerivAt_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mobius a) ((1-conj a*a)/(1-conj a*z)^2) z := by
  have hh := ((hasDerivAt_id z).sub_const a).div
    ((hasDerivAt_const z 1).sub ((hasDerivAt_id z).const_mul (conj a))) (mobius_denom_ne ha hz)
  change HasDerivAt (fun w => (w-a)/(1-conj a*w))
    ((1*(1-conj a*z)-(z-a)*(0-conj a*1))/(1-conj a*z)^2) z at hh
  have he : 1*(1-conj a*z)-(z-a)*(0-conj a*1)=1-conj a*a := by ring
  rw [he] at hh
  exact hh

lemma hasDerivAt_mobius_zero {a : ℂ} (ha : ‖a‖ < 1) :
    HasDerivAt (mobius a) (1-conj a*a) 0 := by
  simpa using hasDerivAt_mobius ha (by simp : ‖(0:ℂ)‖<1)

lemma norm_mobius_self_deriv {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(1-conj a*a)/(1-conj a*a)^2‖=1/(1-‖a‖^2) := by
  have hh : 0 < 1-‖a‖^2 := by nlinarith [norm_nonneg a]
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  norm_cast
  rw [norm_div,norm_pow,Real.norm_of_nonneg hh.le]
  field_simp

lemma norm_mobius_zero_deriv {a : ℂ} (ha : ‖a‖ < 1) :
    ‖1-conj a*a‖=1-‖a‖^2 := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  norm_cast
  exact Real.norm_of_nonneg (by nlinarith [norm_nonneg a])

lemma mobius_neg_zero (z : ℂ) : mobius (-z) 0 = z := by simp


theorem schwarz_mobius_ball {f : ℂ → ℂ} {c x : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r))
    (hm : MapsTo f (ball c r) (ball 0 1)) (hx : x ∈ ball c r) :
    ‖mobius (f c) (f x)‖ ≤ dist x c / r := by
  have hr : 0 < r := nonempty_ball.mp ⟨x,hx⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have hfc : ‖f c‖ < 1 := mem_ball_zero_iff.mp (hm hc)
  let g : ℂ → ℂ := fun y => mobius (f c) (f y)
  have hg0 : g c = 0 := mobius_self _
  have hgd : DifferentiableOn ℂ g (ball c r) := by
    intro y hy
    exact ((hasDerivAt_mobius hfc (mem_ball_zero_iff.mp (hm hy))).differentiableAt.comp y
      ((hd y hy).differentiableAt (isOpen_ball.mem_nhds hy))).differentiableWithinAt
  have hgm : MapsTo g (ball c r) (closedBall (g c) 1) := by
    intro y hy
    rw [hg0,mem_closedBall_zero_iff]
    exact (norm_mobius_lt hfc (mem_ball_zero_iff.mp (hm hy))).le
  have H := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hgm hx
  simpa only [g,hg0,dist_zero_right,one_div,div_eq_mul_inv,mul_comm,mul_one] using H



theorem schwarz_pick_deriv {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    ‖deriv f z‖ * (1-‖z‖^2) ≤ 1-‖f z‖^2 := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hm hz)
  have hneg : ‖-z‖ < 1 := by simpa only [norm_neg] using hz'
  let g : ℂ → ℂ := fun w => mobius (f z) (f (mobius (-z) w))
  have hg0 : g 0 = 0 := by simp [g]
  have hgd (w : ℂ) (hw : w ∈ ball 0 1) : DifferentiableAt ℂ g w := by
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hmw : mobius (-z) w ∈ ball 0 1 := mem_ball_zero_iff.mpr (norm_mobius_lt hneg hw')
    exact ((hasDerivAt_mobius hfz (mem_ball_zero_iff.mp (hm hmw))).differentiableAt.comp w
      (((hd _ hmw).differentiableAt (isOpen_ball.mem_nhds hmw)).comp _
        (hasDerivAt_mobius hneg hw').differentiableAt))
  have hgm : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    intro w hw
    rw [hg0,mem_closedBall_zero_iff]
    exact (norm_mobius_lt hfz (mem_ball_zero_iff.mp
      (hm (mem_ball_zero_iff.mpr (norm_mobius_lt hneg (mem_ball_zero_iff.mp hw)))))).le
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball
    (fun w hw => (hgd w hw).differentiableWithinAt) hgm (by norm_num : (0:ℝ)<1)
  have hdf : HasDerivAt f (deriv f z) (mobius (-z) (0:ℂ)) := by
    simpa only [mobius_neg_zero] using
      ((hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hinner : HasDerivAt (fun w : ℂ => f (mobius (-z) w))
      (deriv f z * (1-conj (-z)*(-z))) (0:ℂ) := by
    exact hdf.comp (0:ℂ) (hasDerivAt_mobius_zero hneg)
  have houter : HasDerivAt (mobius (f z))
      ((1-conj (f z)*f z)/(1-conj (f z)*f z)^2) (f (mobius (-z) (0:ℂ))) := by
    simpa only [mobius_neg_zero] using hasDerivAt_mobius hfz hfz
  have hd0 := houter.comp (0:ℂ) hinner
  change HasDerivAt g
    (((1-conj (f z)*f z)/(1-conj (f z)*f z)^2)*
      (deriv f z*(1-conj (-z)*(-z)))) 0 at hd0
  rw [hd0.deriv,norm_mul,norm_mul,norm_mobius_self_deriv hfz,
    norm_mobius_zero_deriv hneg,norm_neg] at hle
  have hpos : 0 < 1-‖f z‖^2 := by nlinarith [norm_nonneg (f z)]
  have hh : (‖deriv f z‖*(1-‖z‖^2))/(1-‖f z‖^2) ≤ 1 := by
    simpa only [one_div,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,one_mul] using hle
  exact (div_le_one hpos).mp hh

lemma mobius_deficit_identity {a y : ℂ} (ha : ‖a‖ < 1) (hy : ‖y‖ < 1) :
    (1-‖mobius a y‖^2)*‖1-conj a*y‖^2 = (1-‖a‖^2)*(1-‖y‖^2) := by
  have hn : ‖1-conj a*y‖ ≠ 0 := norm_ne_zero_iff.mpr (mobius_denom_ne ha hy)
  rw [mobius,norm_div,div_pow]
  calc
    _ = ‖1-conj a*y‖^2-‖y-a‖^2 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    _ = _ := mobius_norm_identity a y



lemma mobius_boundary_deficit {a y : ℂ} {m t : ℝ}
    (hm : m < 1) (ha : ‖a‖ ≤ m) (hy : ‖y‖ < 1)
    (ht : t < 1) (hmt : ‖mobius a y‖ ≤ t) :
    (1-m)^2*(1-t) ≤ 2*(1-‖y‖) := by
  have ha' : ‖a‖ < 1 := ha.trans_lt hm
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hmt
  have hm0 : 0 ≤ m := (norm_nonneg _).trans ha
  have hmul : ‖a‖*‖y‖ ≤ m :=
    (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans ha
  have hden : 1-m ≤ ‖1-conj a*y‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (conj a*y)
    simp only [norm_one,norm_mul,_root_.Complex.norm_conj] at hh
    linarith
  have hden2 : (1-m)^2 ≤ ‖1-conj a*y‖^2 :=
    pow_le_pow_left₀ (by linarith) hden 2
  have hmt2 : ‖mobius a y‖^2 ≤ t := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hmt 2
    nlinarith
  have hn : 0 ≤ 1-‖mobius a y‖^2 := by nlinarith
  calc
    _ ≤ ‖1-conj a*y‖^2*(1-‖mobius a y‖^2) :=
      mul_le_mul hden2 (by linarith) (by linarith) (sq_nonneg _)
    _ = (1-‖a‖^2)*(1-‖y‖^2) :=
      (mul_comm _ _).trans (mobius_deficit_identity ha' hy)
    _ ≤ 1-‖y‖^2 := mul_le_of_le_one_left
      (by nlinarith [norm_nonneg y]) (by nlinarith [sq_nonneg ‖a‖])
    _ ≤ 2*(1-‖y‖) := by nlinarith [sq_nonneg (1-‖y‖)]



theorem disk_distance_from_interior_ball {f : ℂ → ℂ} {c x : ℂ} {r m : ℝ}
    (hd : DifferentiableOn ℂ f (ball c r))
    (hf : MapsTo f (ball c r) (ball 0 1)) (hx : x ∈ ball c r)
    (hm : m < 1) (hfc : ‖f c‖ ≤ m) :
    (1-m)^2*(r-dist x c) ≤ 2*r*(1-‖f x‖) := by
  have hr : 0 < r := nonempty_ball.mp ⟨x,hx⟩
  have ht : dist x c/r < 1 := (div_lt_one hr).mpr hx
  have H := mobius_boundary_deficit hm hfc (mem_ball_zero_iff.mp (hf hx)) ht
    (schwarz_mobius_ball hd hf hx)
  have H' := mul_le_mul_of_nonneg_left H hr.le
  have hcancel : r*((1-m)^2*(1-dist x c/r)) = (1-m)^2*(r-dist x c) := by
    field_simp
  rw [hcancel] at H'
  nlinarith only [H']


end PlanarArxiv.Conformal
