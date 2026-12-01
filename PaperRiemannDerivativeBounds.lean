import PaperRiemannBoundaryMetric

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

lemma compact_disk_separation {U K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) (hm : MapsTo f U (ball 0 1)) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ x ∈ K, ‖f x‖ ≤ m := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0,le_rfl,by norm_num,by simp⟩
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hne (hf.norm.mono hKU)
  exact ⟨‖f a‖,norm_nonneg _,mem_ball_zero_iff.mp (hm (hKU ha)),hmax⟩

lemma core_of_ball_subset {U : Set ℂ} (hc : Uᶜ.Nonempty) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hin : ball c r ⊆ U) :
    c ∈ {x | x ∈ closure U ∧ r ≤ infDist x Uᶜ} := by
  refine ⟨subset_closure (hin (mem_ball_self hr)),(le_infDist hc).mpr ?_⟩
  intro y hy
  by_contra h
  exact hy (hin (by simpa only [mem_ball,dist_comm] using lt_of_not_ge h))




theorem domain_distance_le_disk_distance {U : Set ℂ} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : Uᶜ.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier U, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ U ∧ ball (p+r•n) r ⊆ Uᶜ)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U) (hm : MapsTo f U (ball 0 1)) :
    ∃ C > 0, ∀ x ∈ U, infDist x Uᶜ ≤ C*(1-‖f x‖) := by
  let K : Set ℂ := {x | x ∈ closure U ∧ r ≤ infDist x Uᶜ}
  have hK := compact_core hb hr
  obtain ⟨m,hm0,hm1,hfm⟩ := compact_disk_separation hK.1 hK.2 hd.continuousOn hm
  obtain ⟨M,hM⟩ := (hb.isCompact_closure.image (continuous_infDist_pt Uᶜ)).bddAbove
  let C := max (2*r/(1-m)^2) ((|M|+1)/(1-m))
  have hp : 0 < 1-m := sub_pos.mpr hm1
  have hpp : 0 < (1-m)^2 := sq_pos_of_pos hp
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2*r/(1-m)^2) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro x hx
  have hfx : 0 < 1-‖f x‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hm hx))
  by_cases hnear : infDist x Uᶜ < r
  · obtain ⟨p,hpfr,hpd,hxp,hball⟩ := nearest_frontier ho hc hx
    obtain ⟨n,hn,hin,hout⟩ := hroll p hpfr
    obtain ⟨hdist,hxin⟩ := Rolling.near_interior_ball hn hr hxp hball hout (by rwa [hpd])
    have hcenter : p-r•n ∈ K := core_of_ball_subset hc hr hin
    have hh := disk_distance_from_interior_ball (hd.mono hin) (hm.mono_left hin)
      hxin hm1 (hfm _ hcenter)
    rw [hdist] at hh
    have hh' : infDist x Uᶜ ≤ (2*r/(1-m)^2)*(1-‖f x‖) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hpp).mpr
      nlinarith only [hh,hpd]
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx.le)
  · have hxK : x ∈ K := ⟨subset_closure hx,le_of_not_gt hnear⟩
    have hnorm := hfm x hxK
    have hxm : infDist x Uᶜ ≤ M := hM ⟨x,subset_closure hx,rfl⟩
    have hxm' : infDist x Uᶜ ≤ |M|+1 := hxm.trans (by linarith [le_abs_self M])
    have hh : infDist x Uᶜ ≤ ((|M|+1)/(1-m))*(1-‖f x‖) := by
      calc
        _ ≤ |M|+1 := hxm'
        _ = ((|M|+1)/(1-m))*(1-m) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hfx.le)

lemma exterior_ball_distance {U : Set ℂ} (ho : IsOpen U) (hc : Uᶜ.Nonempty)
    {r : ℝ} (hr : 0 < r) {b y : ℂ} (hout : ball b r ⊆ Uᶜ) (hy : y ∈ U) :
    r+infDist y Uᶜ ≤ dist y b := by
  have hδ := boundary_distance_pos ho hc hy
  have hdisj : Disjoint (ball y (infDist y Uᶜ)) (ball b r) := by
    refine disjoint_left.mpr (fun a ha ha' => ?_)
    exact hout ha' (ball_infDist_compl_subset ha)
  simpa only [add_comm] using (disjoint_ball_ball_iff hδ hr).mp hdisj


theorem schwarz_exterior_ball {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1))
    {b : ℂ} {r : ℝ} (hr : 0 < r)
    (hout : ∀ z ∈ ball (0:ℂ) 1, r < dist (F z) b)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    r*‖deriv F z‖*(1-‖z‖^2) ≤ dist (F z) b ^2-r^2 := by
  let f : ℂ → ℂ := fun w => (r:ℂ)/(F w-b)
  have hne (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : F w-b ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hh := hout w hw
    rw [dist_eq_norm] at hh
    linarith
  have hf (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) :
      HasDerivAt f (-(r:ℂ)*deriv F w/(F w-b)^2) w := by
    simpa only [f,zero_mul,zero_sub,neg_mul] using
      (hasDerivAt_const w (r:ℂ)).fun_div
        (((hd w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const b) (hne w hw)
  have hm : MapsTo f (ball 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    dsimp [f]
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le]
    exact (div_lt_one (by simpa only [dist_eq_norm] using hr.trans (hout w hw))).mpr
      (by simpa only [dist_eq_norm] using hout w hw)
  have hh := schwarz_pick_deriv (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt) hm hz
  rw [(hf z hz).deriv,norm_div,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg hr.le,
    norm_pow] at hh
  have he : ‖f z‖ = r/dist (F z) b := by
    dsimp [f]
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,dist_eq_norm]
  rw [he,← dist_eq_norm,div_pow] at hh
  have hp : 0 < dist (F z) b ^2 := sq_pos_of_pos (hr.trans (hout z hz))
  have hh' := mul_le_mul_of_nonneg_right hh hp.le
  have hc₁ : (r*‖deriv F z‖/dist (F z) b ^2*(1-‖z‖^2))*dist (F z) b ^2 =
      r*‖deriv F z‖*(1-‖z‖^2) := by field_simp [(hr.trans (hout z hz)).ne']
  have hc₂ : (1-r^2/dist (F z) b ^2)*dist (F z) b ^2 = dist (F z) b ^2-r^2 := by field_simp [(hr.trans (hout z hz)).ne']
  rwa [hc₁,hc₂] at hh'



theorem bounded_deriv_of_rolling_balls (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1)
    (hd : DifferentiableOn ℂ e (ball 0 1))
    (hdi : DifferentiableOn ℂ e.symm e.target)
    (hb : Bornology.IsBounded e.target)
    (hc : e.targetᶜ.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier e.target, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ e.target ∧ ball (p+r•n) r ⊆ e.targetᶜ) :
    ∃ B > 0, ∀ z ∈ ball (0:ℂ) 1, ‖deriv e z‖ ≤ B := by
  have hmi : MapsTo e.symm e.target (ball 0 1) := by simpa only [← hes] using e.mapsTo_symm
  obtain ⟨C,hC,hδ⟩ := domain_distance_le_disk_distance e.open_target hb hc hr hroll hdi hmi
  obtain ⟨M,hM⟩ := (hb.isCompact_closure.image (continuous_infDist_pt e.targetᶜ)).bddAbove
  let L := 2*r+|M|+1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C*L/r,by positivity,?_⟩
  intro z hz
  have hzs : z ∈ e.source := hes.symm ▸ hz
  have hx : e z ∈ e.target := e.map_source hzs
  have hδz : infDist (e z) e.targetᶜ ≤ C*(1-‖z‖) := by
    simpa only [e.left_inv hzs] using hδ (e z) hx
  have hδM : infDist (e z) e.targetᶜ ≤ M := hM ⟨e z,subset_closure hx,rfl⟩
  obtain ⟨p,hp,hpd,hxp,hball⟩ := nearest_frontier e.open_target hc hx
  obtain ⟨n,hn,hin,hout⟩ := hroll p hp
  have hnormal := Rolling.nearest_normal_of_balls hn hr hxp hball hout
  have hdist : dist (e z) (p+r•n) = r+infDist (e z) e.targetᶜ := by
    rw [dist_eq_norm,show e z-(p+r•n) = -(r+dist (e z) p)•n by
      calc
        _ = (p-dist (e z) p•n)-(p+r•n) := congrArg (fun a => a-(p+r•n)) hnormal
        _ = _ := by module,
      norm_smul,hn,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity),hpd]
  have hbound := schwarz_exterior_ball hd hr (fun w hw =>
    lt_of_lt_of_le (by linarith [boundary_distance_pos e.open_target hc (e.map_source (hes.symm ▸ hw))] :
        r < r+infDist (e w) e.targetᶜ)
      (exterior_ball_distance e.open_target hc hr hout (e.map_source (hes.symm ▸ hw)))) hz
  rw [hdist] at hbound
  have hleft : r*‖deriv e z‖*(1-‖z‖) ≤ r*‖deriv e z‖*(1-‖z‖^2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hz' := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  have hright : (r+infDist (e z) e.targetᶜ)^2-r^2 ≤ L*(C*(1-‖z‖)) := by
    calc
      _ = (2*r+infDist (e z) e.targetᶜ)*infDist (e z) e.targetᶜ := by ring
      _ ≤ L*(C*(1-‖z‖)) := mul_le_mul (by dsimp [L]; linarith [le_abs_self M]) hδz
        infDist_nonneg hL.le
  have hzz : 0 < 1-‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hh : r*‖deriv e z‖ ≤ L*C := (mul_le_mul_iff_left₀ hzz).mp (by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hleft.trans (hbound.trans hright))
  apply (le_div_iff₀ hr).mpr
  nlinarith only [hh]

lemma schwarz_pick_center {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r)) (hm : MapsTo f (ball c r) (ball 0 1)) :
    r*‖deriv f c‖ ≤ 1-‖f c‖^2 := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hfc : ‖f c‖ < 1 := mem_ball_zero_iff.mp (hm hc)
  let g := fun y => mobius (f c) (f y)
  have hg0 : g c = 0 := mobius_self _
  have hgd : DifferentiableOn ℂ g (ball c r) := by
    intro y hy
    exact ((hasDerivAt_mobius hfc (mem_ball_zero_iff.mp (hm hy))).differentiableAt.comp y
      ((hd y hy).differentiableAt (isOpen_ball.mem_nhds hy))).differentiableWithinAt
  have hgm : MapsTo g (ball c r) (closedBall (g c) 1) := by
    intro y hy
    rw [hg0,mem_closedBall_zero_iff]
    exact (norm_mobius_lt hfc (mem_ball_zero_iff.mp (hm hy))).le
  have hle := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hgm hr
  have hder := (hasDerivAt_mobius hfc hfc).comp c
    ((hd c hc).differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
  change HasDerivAt g (((1-conj (f c)*f c)/(1-conj (f c)*f c)^2)*deriv f c) c at hder
  rw [hder.deriv,norm_mul,norm_mobius_self_deriv hfc] at hle
  have hpos : 0 < 1-‖f c‖^2 := by nlinarith [norm_nonneg (f c)]
  have hh : ‖deriv f c‖/(1-‖f c‖^2) ≤ 1/r := by simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hle
  have hh' := (div_le_div_iff₀ hpos hr).mp hh
  nlinarith only [hh']



theorem disk_distance_le_domain_distance (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1) (hd : DifferentiableOn ℂ e (ball 0 1))
    (hc : e.targetᶜ.Nonempty) {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier e.target, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ e.target ∧ ball (p+r•n) r ⊆ e.targetᶜ) :
    ∃ A > 0, ∀ z ∈ ball (0:ℂ) 1, 1-‖z‖ ≤ A*infDist (e z) e.targetᶜ := by
  have h0 : (0:ℂ) ∈ e.source := by rw [hes]; exact mem_ball_self (by norm_num)
  have hδ0 := boundary_distance_pos e.open_target hc (e.map_source h0)
  let m := r/(r+infDist (e 0) e.targetᶜ)
  have hm : m < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hδ0])
  have hpos : 0 < (1-m)^2 := sq_pos_of_pos (sub_pos.mpr hm)
  refine ⟨2/(r*(1-m)^2),by positivity,?_⟩
  intro z hz
  have hzs : z ∈ e.source := hes.symm ▸ hz
  have hx := e.map_source hzs
  have hδ := boundary_distance_pos e.open_target hc hx
  obtain ⟨p,hp,hpd,hxp,hball⟩ := nearest_frontier e.open_target hc hx
  obtain ⟨n,hn,hin,hout⟩ := hroll p hp
  let b := p+r•n
  have hnormal := Rolling.nearest_normal_of_balls hn hr hxp hball hout
  have hdist : dist (e z) b = r+infDist (e z) e.targetᶜ := by
    rw [dist_eq_norm,show e z-b = -(r+dist (e z) p)•n by
      calc
        _ = (p-dist (e z) p•n)-(p+r•n) := congrArg (fun a => a-(p+r•n)) hnormal
        _ = _ := by module,
      norm_smul,hn,mul_one,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity),hpd]
  have hsep (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : r < dist (e w) b := by
    have hδw := boundary_distance_pos e.open_target hc (e.map_source (hes.symm ▸ hw))
    exact lt_of_lt_of_le (by linarith) (exterior_ball_distance e.open_target hc hr hout
      (e.map_source (hes.symm ▸ hw)))
  let f := fun w : ℂ => (r:ℂ)/(e w-b)
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    intro w hw
    apply DifferentiableWithinAt.fun_div (differentiableWithinAt_const (r:ℂ)) ((hd w hw).sub_const b)
    apply norm_ne_zero_iff.mp
    have h := hr.trans (hsep w hw)
    simpa only [dist_eq_norm] using h.ne'
  have hnorm (w : ℂ) : ‖f w‖ = r/dist (e w) b := by
    dsimp [f]
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,dist_eq_norm]
  have hfm : MapsTo f (ball 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff,hnorm]
    exact (div_lt_one (hr.trans (hsep w hw))).mpr (hsep w hw)
  have hfc : ‖f 0‖ ≤ m := by
    rw [hnorm]
    exact div_le_div_of_nonneg_left hr.le (by positivity)
      (exterior_ball_distance e.open_target hc hr hout (e.map_source h0))
  have hh := disk_distance_from_interior_ball hf hfm hz hm hfc
  rw [dist_zero_right,hnorm,hdist] at hh
  have hright : r*(1-r/(r+infDist (e z) e.targetᶜ)) ≤ infDist (e z) e.targetᶜ := by
    have hsum : 0 < r+infDist (e z) e.targetᶜ := by positivity
    apply (mul_le_mul_iff_left₀ hsum).mp
    field_simp
    nlinarith [sq_nonneg (infDist (e z) e.targetᶜ)]
  have hh' := mul_le_mul_of_nonneg_left hh hr.le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hr hpos)).mpr
  nlinarith only [hh',hright]



theorem bounded_inverse_deriv_of_rolling_balls (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1) (hd : DifferentiableOn ℂ e (ball 0 1))
    (hdi : DifferentiableOn ℂ e.symm e.target)
    (hc : e.targetᶜ.Nonempty) {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier e.target, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ e.target ∧ ball (p+r•n) r ⊆ e.targetᶜ) :
    ∃ B > 0, ∀ x ∈ e.target, ‖deriv e.symm x‖ ≤ B := by
  obtain ⟨A,hA,hδ⟩ := disk_distance_le_domain_distance e hes hd hc hr hroll
  refine ⟨2*A,by positivity,?_⟩
  intro x hx
  have hδx := boundary_distance_pos e.open_target hc hx
  have hin : ball x (infDist x e.targetᶜ) ⊆ e.target := ball_infDist_compl_subset
  have hmi : MapsTo e.symm e.target (ball 0 1) := by
    simpa only [← hes] using e.mapsTo_symm
  have hh := schwarz_pick_center hδx (hdi.mono hin) (hmi.mono_left hin)
  have hz : e.symm x ∈ ball (0:ℂ) 1 := hmi hx
  have H : 1-‖e.symm x‖ ≤ A*infDist x e.targetᶜ := by
    simpa only [e.right_inv hx] using hδ (e.symm x) hz
  have H' : 1-‖e.symm x‖^2 ≤ 2*(A*infDist x e.targetᶜ) := by
    have hsq := sq_nonneg (1-‖e.symm x‖)
    nlinarith only [hsq,H]
  exact (mul_le_mul_iff_right₀ hδx).mp (by
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hh.trans H')


end PlanarArxiv.Conformal
