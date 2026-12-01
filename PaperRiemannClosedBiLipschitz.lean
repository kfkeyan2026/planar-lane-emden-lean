import PaperRiemannDerivativeBounds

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

lemma complex_lipschitz_extension {f : ℂ → ℂ} {U : Set ℂ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f U) :
    ∃ (F : ℂ → ℂ) (B : ℝ≥0), LipschitzWith B F ∧ EqOn f F U := by
  obtain ⟨a,ha,hea⟩ := (Complex.reCLM.lipschitz.comp_lipschitzOnWith hf).extend_real
  obtain ⟨b,hb,heb⟩ := (Complex.imCLM.lipschitz.comp_lipschitzOnWith hf).extend_real
  let F : ℂ → ℂ := fun z => (a z:ℂ)+(b z:ℂ)*I
  refine ⟨F,‖Complex.reCLM‖₊*K+‖Complex.imCLM‖₊*K,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h₁ := ha.dist_le_mul x y
    have h₂ := hb.dist_le_mul x y
    have hh := norm_le_abs_re_add_abs_im (F x-F y)
    have hre : |(F x-F y).re| = dist (a x) (a y) := by simp [F,Real.dist_eq]
    have him : |(F x-F y).im| = dist (b x) (b y) := by simp [F,Real.dist_eq]
    rw [hre,him] at hh
    simpa only [dist_eq_norm,NNReal.coe_add,NNReal.coe_mul,add_mul,mul_assoc] using
      hh.trans (add_le_add h₁ h₂)
  · intro x hx
    apply Complex.ext
    · simpa [F] using hea hx
    · simpa [F] using heb hx



theorem closed_disk_extension (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1) (hd : DifferentiableOn ℂ e (ball 0 1))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z ∈ ball (0:ℂ) 1, ‖deriv e z‖ ≤ B) :
    ∃ (F : ℂ → ℂ) (L : ℝ≥0), LipschitzWith L F ∧ EqOn e F (ball 0 1) ∧
      F '' closedBall 0 1 = closure e.target := by
  have hLip : LipschitzOnWith ⟨B,hB⟩ e (ball 0 1) :=
    (convex_ball (0:ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => (hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)) hbound
  obtain ⟨F,L,hF,he⟩ := complex_lipschitz_extension hLip
  have him : F '' ball (0:ℂ) 1 = e.target := by
    calc
      F '' ball (0:ℂ) 1 = e '' ball (0:ℂ) 1 := image_congr he.symm
      _ = e.target := by rw [← hes,e.image_source_eq_target]
  refine ⟨F,L,hF,he,?_⟩
  apply Subset.antisymm
  · rw [← closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    simpa only [him] using image_closure_subset_closure_image (s := ball (0:ℂ) 1) hF.continuous
  · have hclosed : IsClosed (F '' closedBall (0:ℂ) 1) :=
      ((isCompact_closedBall (0:ℂ) 1).image hF.continuous).isClosed
    apply closure_minimal _ hclosed
    rw [← him]
    exact image_mono ball_subset_closedBall

lemma dist_image_le_on_ball {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f U) {B : ℝ} (hB : ∀ z ∈ U, ‖deriv f z‖ ≤ B)
    {c : ℂ} {r : ℝ} (hin : ball c r ⊆ U) {x y : ℂ}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    dist (f x) (f y) ≤ B*dist x y := by
  simpa only [dist_eq_norm] using (convex_ball c r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z (hin hz)).differentiableAt (ho.mem_nhds (hin hz)))
    (fun z hz => hB z (hin hz)) hy hx




theorem lipschitz_of_rolling_balls {U : Set ℂ} (ho : IsOpen U) (hc : Uᶜ.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier U, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ U ∧ ball (p+r•n) r ⊆ Uᶜ)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f U)
    (hm : MapsTo f U (ball 0 1)) {B : ℝ} (hB : 0 < B)
    (hbound : ∀ x ∈ U, ‖deriv f x‖ ≤ B) :
    ∃ L : ℝ≥0, LipschitzOnWith L f U := by
  let L : ℝ := 40*B+40/r
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨⟨L,hL.le⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change dist (f x) (f y) ≤ L*dist x y
  have hδx := boundary_distance_pos ho hc hx
  have hδy := boundary_distance_pos ho hc hy
  have hLB : B ≤ L := by
    dsimp [L]
    have := div_pos (by norm_num : (0:ℝ)<40) hr
    linarith
  by_cases hdirect : dist x y < infDist x Uᶜ
  · have hh := dist_image_le_on_ball ho hd hbound (ball_infDist_compl_subset (s := U) (x := x))
      (mem_ball_self hδx) (by simpa only [mem_ball,dist_comm] using hdirect)
    exact hh.trans (mul_le_mul_of_nonneg_right hLB dist_nonneg)
  by_cases hnear : dist x y < r/10
  · let d := dist x y
    have hd0 : 0 < d := hδx.trans_le (le_of_not_gt hdirect)
    have hdx : infDist x Uᶜ ≤ d := le_of_not_gt hdirect
    have hdy : infDist y Uᶜ ≤ 2*d := by
      have hh : infDist y Uᶜ ≤ infDist x Uᶜ+dist y x := infDist_le_infDist_add_dist
      rw [dist_comm y x] at hh
      linarith
    obtain ⟨p,hp,hpx,hxp,hballx⟩ := nearest_frontier ho hc hx
    obtain ⟨q,hq,hqy,hyq,hbally⟩ := nearest_frontier ho hc hy
    obtain ⟨n,hn,hip,hop⟩ := hroll p hp
    obtain ⟨m,hnm,hiq,hoq⟩ := hroll q hq
    have hxpball : x ∈ ball (p-r•n) r :=
      (Rolling.near_interior_ball hn hr hxp hballx hop (by rw [hpx]; dsimp [d] at hdx; linarith)).2
    have hyqball : y ∈ ball (q-r•m) r :=
      (Rolling.near_interior_ball hnm hr hyq hbally hoq (by rw [hqy]; dsimp [d] at hdy; linarith)).2
    have hpq : dist p q ≤ 4*d := by
      have hh := dist_triangle4 p x y q
      rw [dist_comm p x,hpx,hqy] at hh
      dsimp [d] at *
      linarith
    have hcc : dist (p-r•n) (q-r•m) ≤ 8*d :=
      (Rolling.interior_centers_bound hr hn hnm hip hop hiq hoq).trans (by linarith)
    let a := p-(9*d)•n
    have ht : 9*d < r := by dsimp [d]; linarith
    have hap : dist a p = 9*d := by
      simp [a,hn,abs_of_pos hd0]
    have hac : dist a (p-r•n) = r-9*d := by
      rw [dist_eq_norm,show a-(p-r•n)=(r-9*d)•n by
        dsimp only [a]
        rw [sub_smul]
        abel,
        norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht)]
    have ha₁ : a ∈ ball (p-r•n) r := by rw [mem_ball,hac]; linarith
    have ha₂ : a ∈ ball (q-r•m) r := by
      have hh := dist_triangle a (p-r•n) (q-r•m)
      rw [hac] at hh
      change dist a (q-r•m) < r
      linarith
    have hxa : dist x a ≤ 10*d := by
      have hh := dist_triangle x p a
      rw [hpx,dist_comm p a,hap] at hh
      linarith
    have hay : dist a y ≤ 11*d := by
      have hh := dist_triangle a x y
      rw [dist_comm a x] at hh
      dsimp [d] at *
      linarith
    have h₁ := dist_image_le_on_ball ho hd hbound hip hxpball ha₁
    have h₂ := dist_image_le_on_ball ho hd hbound hiq ha₂ hyqball
    calc
      _ ≤ dist (f x) (f a)+dist (f a) (f y) := dist_triangle _ _ _
      _ ≤ B*(dist x a+dist a y) := by nlinarith only [h₁,h₂]
      _ ≤ B*(21*d) := mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ ≤ L*d := by dsimp [L]; nlinarith [div_pos (by norm_num : (0:ℝ)<40) hr]
  · have hfar : r/10 ≤ dist x y := le_of_not_gt hnear
    have hdist : dist (f x) (f y) ≤ 2 := by
      have hh := dist_triangle (f x) 0 (f y)
      rw [dist_zero_right,dist_zero_left] at hh
      linarith [mem_ball_zero_iff.mp (hm hx),mem_ball_zero_iff.mp (hm hy)]
    apply hdist.trans
    have hpos := div_mul_cancel₀ (40:ℝ) hr.ne'
    have hh := mul_le_mul_of_nonneg_left hfar (show 0 ≤ 40/r by positivity)
    dsimp [L]
    nlinarith [mul_nonneg hB.le (dist_nonneg (x:=x) (y:=y))]

theorem closed_bilipschitz_extension (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1) (hd : DifferentiableOn ℂ e (ball 0 1))
    (hdi : DifferentiableOn ℂ e.symm e.target)
    (hb : Bornology.IsBounded e.target) (hc : e.targetᶜ.Nonempty)
    {r : ℝ} (hr : 0 < r)
    (hroll : ∀ p ∈ frontier e.target, ∃ n : ℂ, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ e.target ∧ ball (p+r•n) r ⊆ e.targetᶜ) :
    ∃ (F G : ℂ → ℂ) (L M : ℝ≥0),
      LipschitzWith L F ∧ LipschitzWith M G ∧
      EqOn e F (ball 0 1) ∧ EqOn e.symm G e.target ∧
      F '' closedBall 0 1 = closure e.target ∧
      G '' closure e.target = closedBall 0 1 ∧
      (∀ z ∈ closedBall 0 1, G (F z) = z) ∧
      (∀ x ∈ closure e.target, F (G x) = x) := by
  obtain ⟨B,hB,hbound⟩ := bounded_deriv_of_rolling_balls e hes hd hdi hb hc hr hroll
  obtain ⟨F,L,hF,he,himage⟩ := closed_disk_extension e hes hd hB.le hbound
  obtain ⟨C,hC,hcbound⟩ := bounded_inverse_deriv_of_rolling_balls e hes hd hdi hc hr hroll
  have hmi : MapsTo e.symm e.target (ball 0 1) := by simpa only [← hes] using e.mapsTo_symm
  obtain ⟨K,hK⟩ := lipschitz_of_rolling_balls e.open_target hc hr hroll hdi hmi hC hcbound
  obtain ⟨G,M,hG,hi⟩ := complex_lipschitz_extension hK
  have hleft₀ : EqOn (G ∘ F) id (ball (0:ℂ) 1) := by
    intro z hz
    change G (F z) = z
    rw [← he hz,← hi (e.map_source (hes.symm ▸ hz)),e.left_inv (hes.symm ▸ hz)]
  have hleft : ∀ z ∈ closedBall (0:ℂ) 1, G (F z) = z := by
    have hh := hleft₀.closure (hG.continuous.comp hF.continuous) continuous_id
    rwa [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hh
  have hright₀ : EqOn (F ∘ G) id e.target := by
    intro x hx
    change F (G x) = x
    rw [← hi hx,← he (hmi hx),e.right_inv hx]
  have hright : ∀ x ∈ closure e.target, F (G x) = x :=
    hright₀.closure (hF.continuous.comp hG.continuous) continuous_id
  refine ⟨F,G,L,M,hF,hG,he,hi,himage,?_,hleft,hright⟩
  rw [← himage,image_image]
  exact image_congr hleft |>.trans (image_id _)



def closedHomeomorph {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G)
    {U : Set ℂ} (hf : MapsTo F (closedBall 0 1) (closure U))
    (hg : MapsTo G (closure U) (closedBall 0 1))
    (hl : ∀ z ∈ closedBall 0 1, G (F z) = z)
    (hr : ∀ x ∈ closure U, F (G x) = x) :
    (closedBall (0:ℂ) 1) ≃ₜ closure U where
  toFun z := ⟨F z,hf z.property⟩
  invFun x := ⟨G x,hg x.property⟩
  left_inv z := Subtype.ext (hl z z.property)
  right_inv x := Subtype.ext (hr x x.property)
  continuous_toFun := hF.continuousOn.domRestrict.codRestrict _
  continuous_invFun := hG.continuousOn.domRestrict.codRestrict _

lemma closed_extension_frontier (e : OpenPartialHomeomorph ℂ ℂ)
    (hes : e.source = ball 0 1) {F G : ℂ → ℂ}
    (_he : EqOn e F (ball 0 1)) (hi : EqOn e.symm G e.target)
    (hf : MapsTo F (closedBall 0 1) (closure e.target))
    (hl : ∀ z ∈ closedBall 0 1, G (F z) = z) :
    MapsTo F (sphere 0 1) (frontier e.target) := by
  intro z hz
  rw [mem_sphere,dist_zero_right] at hz
  have hzcl : z ∈ closedBall (0:ℂ) 1 := by simp only [mem_closedBall_zero_iff,hz,le_refl]
  rw [e.open_target.frontier_eq]
  refine ⟨hf hzcl,?_⟩
  intro hmem
  have him : G (F z) ∈ ball (0:ℂ) 1 := by
    rw [← hi hmem,← hes]
    exact e.map_target hmem
  rw [hl z hzcl,mem_ball_zero_iff,hz] at him
  exact lt_irrefl _ him


end PlanarArxiv.Conformal
