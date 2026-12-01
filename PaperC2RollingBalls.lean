import PaperRiemannMap
import NormalizedBoundaryDefiningFunction

/-! Two-sided uniform rolling disks from the original C2 graph hypothesis.
The quantitative Taylor and rolling-ball arguments are adapted from
OAI/Analysis/HotSpots/ClosedChart.lean at revision
3344da59991ed94f9ba711217b29c1d760badfa6. Only their C2 ingredients are used;
the upstream smooth-boundary wrapper is not assumed. Retain upstream OAI
and inherited Mathlib attribution and licenses. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.Conformal
local notation "Plane" => PlanarPDE.Plane

namespace Rolling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma taylor_quadratic {f : E → ℝ} {U : Set E} {K : ℝ≥0}
    (hU : Convex ℝ U) (hd : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hL : LipschitzOnWith K (fderiv ℝ f) U) {p x : E} (hp : p ∈ U) (hx : x ∈ U) :
    ‖f x-f p-fderiv ℝ f p (x-p)‖ ≤ (K:ℝ)*‖x-p‖^2 := by
  have hs : segment ℝ p x ⊆ U := hU.segment_subset hp hx
  have H := (convex_segment p x).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => hd y (hs hy))
    (φ := fderiv ℝ f p) (C := (K:ℝ)*‖x-p‖)
    (fun y hy => (hL.norm_sub_le (hs hy) hp).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) K.coe_nonneg))
    (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
  simpa only [pow_two,mul_assoc] using H

lemma norm_sub_smul_sq (y n : E) (r : ℝ) :
    ‖y-r•n‖^2 = ‖y‖^2 - 2*r*inner ℝ y n + r^2*‖n‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

lemma tangent_ball_linear {p n x : E} {r : ℝ} (hn : ‖n‖ = 1) (hr : 0 < r)
    (hx : x ∈ ball (p+r•n) r) :
    ‖x-p‖^2 < 2*r*inner ℝ (x-p) n := by
  have hh : ‖(x-p)-r•n‖ < r := by
    simpa only [mem_ball,dist_eq_norm,sub_add_eq_sub_sub] using hx
  have hh2 := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hh
  rw [norm_sub_smul_sq,hn,one_pow,mul_one] at hh2
  linarith



lemma balls_of_taylor {f : E → ℝ} {p n : E} {U : Set E} {a K r : ℝ}
    (hn : ‖n‖ = 1) (ha : 0 < a) (hr : 0 < r)
    (hsmall : 2*r*K ≤ a) (hzero : f p = 0)
    (hD : ∀ v, fderiv ℝ f p v = a*inner ℝ n v)
    (hB : ball p (2*r) ⊆ U)
    (hT : ∀ x ∈ U, ‖f x-f p-fderiv ℝ f p (x-p)‖ ≤ K*‖x-p‖^2) :
    ball (p-r•n) r ⊆ {x | f x < 0} ∧
    ball (p+r•n) r ⊆ {x | 0 < f x} := by
  have hside (N : E) (hN : ‖N‖ = 1) (x : E) (hx : x ∈ ball (p+r•N) r) :
      x ∈ U ∧ ‖x-p‖^2 < 2*r*inner ℝ (x-p) N := by
    refine ⟨hB ?_,tangent_ball_linear hN hr hx⟩
    have hd : dist (p+r•N) p = r := by
      simp [dist_eq_norm,norm_smul,hN,abs_of_pos hr]
    calc
      dist x p ≤ dist x (p+r•N)+dist (p+r•N) p := dist_triangle _ _ _
      _ < r+r := add_lt_add_of_lt_of_le hx (le_of_eq hd)
      _ = 2*r := by ring
  constructor
  · intro x hx
    have hx' : x ∈ ball (p+r•(-n)) r := by simpa [smul_neg,sub_eq_add_neg] using hx
    obtain ⟨hxU,hx2⟩ := hside (-n) (by simpa using hn) x hx'
    rw [inner_neg_right,real_inner_comm n (x-p)] at hx2
    have ht := hT x hxU
    rw [hzero,sub_zero,hD,Real.norm_eq_abs] at ht
    have he := (le_abs_self (f x-a*inner ℝ n (x-p))).trans ht
    have hk := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x-p‖)
    have hstrict := mul_lt_mul_of_pos_left hx2 ha
    have hmul := mul_le_mul_of_nonneg_left he (mul_pos (by norm_num : (0:ℝ)<2) hr).le
    change f x < 0
    nlinarith only [hmul,hstrict,hk,hr]
  · intro x hx
    obtain ⟨hxU,hx2⟩ := hside n hn x hx
    rw [real_inner_comm n (x-p)] at hx2
    have ht := hT x hxU
    rw [hzero,sub_zero,hD,Real.norm_eq_abs] at ht
    have he' : -(K*‖x-p‖^2) ≤ f x-a*inner ℝ n (x-p) := by
      have hh := neg_abs_le (f x-a*inner ℝ n (x-p))
      linarith [ht]
    have hk := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖x-p‖)
    have hstrict := mul_lt_mul_of_pos_left hx2 ha
    have hmul := mul_le_mul_of_nonneg_left he' (mul_pos (by norm_num : (0:ℝ)<2) hr).le
    change 0 < f x
    nlinarith only [hmul,hstrict,hk,hr]

lemma tangent_ball_mono {p n : E} {s r : ℝ} (hn : ‖n‖ = 1)
    (hsr : s ≤ r) : ball (p+s•n) s ⊆ ball (p+r•n) r := by
  intro x hx
  have hd : dist (p+s•n) (p+r•n) = r-s := by
    rw [dist_eq_norm,show (p+s•n)-(p+r•n) = (s-r)•n by module,norm_smul,hn,mul_one,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hsr)]
    ring
  calc
    dist x (p+r•n) ≤ dist x (p+s•n)+dist (p+s•n) (p+r•n) := dist_triangle _ _ _
    _ < s+(r-s) := add_lt_add_of_lt_of_le hx (le_of_eq hd)
    _ = r := by ring




end Rolling

lemma boundary_level_zero {Ω U : Set Plane} {ρ : Plane → ℝ} {q : Plane}
    (ho : IsOpen Ω) (hU : IsOpen U) (hq : q ∈ frontier Ω) (hqU : q ∈ U)
    (hc : ContinuousAt ρ q) (hlevel : Ω ∩ U = {x | ρ x < 0} ∩ U) : ρ q = 0 := by
  have hnonneg : 0 ≤ ρ q := by
    by_contra hh
    have hmem : q ∈ Ω ∩ U := hlevel ▸ ⟨lt_of_not_ge hh,hqU⟩
    exact hq.2 (ho.interior_eq.symm ▸ hmem.1)
  apply le_antisymm _ hnonneg
  by_contra hh
  have hp : 0 < ρ q := lt_of_not_ge hh
  have hnh : U ∩ ρ ⁻¹' Ioi 0 ∈ 𝓝 q :=
    inter_mem (hU.mem_nhds hqU) (hc.preimage_mem_nhds (Ioi_mem_nhds hp))
  obtain ⟨x,⟨hxU,hxρ⟩,hxΩ⟩ := mem_closure_iff_nhds.mp hq.1 _ hnh
  have hx : x ∈ {x | ρ x < 0} ∩ U := hlevel ▸ ⟨hxΩ,hxU⟩
  exact lt_asymm (show ρ x < 0 from hx.1) (show 0 < ρ x from hxρ)




theorem local_rolling_balls_of_defining {Ω : Set Plane}
    (ho : IsOpen Ω) {p : Plane} (_hp : p ∈ frontier Ω)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ 2 ρ) (hD : fderiv ℝ ρ p ≠ 0)
    (hgerm : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ ∃ r > 0,
      ∀ q ∈ frontier Ω ∩ V, ∃ n : Plane, ‖n‖=1 ∧
        ball (q-r•n) r ⊆ Ω ∧ ball (q+r•n) r ⊆ Ωᶜ := by
  obtain ⟨U,hg,hU,hpU⟩ := _root_.mem_nhds_iff.mp hgerm
  have hlevel : Ω ∩ U={x | ρ x<0} ∩ U := by
    ext x
    constructor
    · intro hx
      exact ⟨(hg hx.2).mp hx.1,hx.2⟩
    · intro hx
      exact ⟨(hg hx.2).mpr hx.1,hx.2⟩
  have hc : ContDiffAt ℝ 2 ρ p := hρ.contDiffAt
  have hdc : ContDiffAt ℝ 1 (fderiv ℝ ρ) p := hc.fderiv_right (by norm_num)
  obtain ⟨K,A,hA,hL⟩ := hdc.exists_lipschitzOnWith
  let a : ℝ := ‖fderiv ℝ ρ p‖/2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hD)
  have han : a < ‖fderiv ℝ ρ p‖ := by dsimp [a]; linarith [norm_pos_iff.mpr hD]
  have hAn : {x | a < ‖fderiv ℝ ρ x‖} ∈ 𝓝 p :=
    hdc.continuousAt.norm.preimage_mem_nhds (Ioi_mem_nhds han)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hpU) (inter_mem hA hAn))
  let r : ℝ := min (R/8) (a/(4*((K:ℝ)+1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : 2*r ≤ R/4 := by have := min_le_left (R/8) (a/(4*((K:ℝ)+1))); dsimp [r]; linarith
  have hrK : 2*r*(K:ℝ) ≤ a := by
    have hh : r ≤ a/(4*((K:ℝ)+1)) := min_le_right _ _
    have hc' : 0 < 4*((K:ℝ)+1) := by positivity
    have hh' := (le_div_iff₀ hc').mp hh
    nlinarith [K.coe_nonneg]
  refine ⟨ball p (R/4),isOpen_ball,mem_ball_self (by positivity),r,hr,?_⟩
  intro q hq
  have hqR : q ∈ ball p R := ball_subset_ball (by linarith : R/4 ≤ R) hq.2
  have hqU := (hsub hqR).1
  have hqρ : ρ q = 0 := boundary_level_zero ho hU hq.1 hqU
    hρ.continuous.continuousAt hlevel
  let g := (toDual ℝ Plane).symm (fderiv ℝ ρ q)
  have hg : ‖g‖ = ‖fderiv ℝ ρ q‖ := by simp only [g,LinearIsometryEquiv.norm_map]
  have hga : a < ‖g‖ := by rw [hg]; exact (hsub hqR).2.2
  have hgpos : 0 < ‖g‖ := ha.trans hga
  let n : Plane := ‖g‖⁻¹ • g
  have hn : ‖n‖ = 1 := by simp [n,norm_smul,ne_of_gt hgpos]
  have hDq (v : Plane) : fderiv ℝ ρ q v = ‖g‖*inner ℝ n v := by
    rw [show n = ‖g‖⁻¹ • g from rfl,real_inner_smul_left,
      ← mul_assoc,mul_inv_cancel₀ hgpos.ne',one_mul]
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      ((toDual ℝ Plane).apply_symm_apply (fderiv ℝ ρ q)).symm
  have hball : ball q (2*r) ⊆ ball p R := by
    intro x hx
    calc
      dist x p ≤ dist x q + dist q p := dist_triangle _ _ _
      _ < 2*r+R/4 := add_lt_add hx hq.2
      _ < R := by linarith
  have hT (x : Plane) (hx : x ∈ ball p R) :
      ‖ρ x-ρ q-fderiv ℝ ρ q (x-q)‖ ≤ (K:ℝ)*‖x-q‖^2 :=
    Rolling.taylor_quadratic (convex_ball p R)
      (fun y hy => (hρ.differentiable (by norm_num)) y)
      (hL.mono (fun _ hy => (hsub hy).2.1)) hqR hx
  obtain ⟨hin,hout⟩ := Rolling.balls_of_taylor hn hgpos hr
    (hrK.trans hga.le) hqρ hDq hball hT
  refine ⟨n,hn,?_,?_⟩
  · intro x hx
    have hxR : x ∈ ball p R := hball (by
      have hh : dist x q < 2*r := by
        have hd : dist (q-r•n) q = r := by
          simp [norm_smul,hn,abs_of_pos hr]
        calc
          dist x q ≤ dist x (q-r•n)+dist (q-r•n) q := dist_triangle _ _ _
          _ < r+r := add_lt_add_of_lt_of_le hx (le_of_eq hd)
          _ = 2*r := by ring
      exact hh)
    have hh : x ∈ Ω ∩ U := hlevel ▸ ⟨hin hx,(hsub hxR).1⟩
    exact hh.1
  · intro x hx hxΩ
    have hxU : x ∈ U := (hsub (hball (by
      have hd : dist (q+r•n) q = r := by
        simp [dist_eq_norm,norm_smul,hn,abs_of_pos hr]
      calc
        dist x q ≤ dist x (q+r•n)+dist (q+r•n) q := dist_triangle _ _ _
        _ < r+r := add_lt_add_of_lt_of_le hx (le_of_eq hd)
        _ = 2*r := by ring))).1
    have hh : x ∈ {x | ρ x < 0} ∩ U := hlevel ▸ ⟨hxΩ,hxU⟩
    exact lt_asymm (show 0 < ρ x from hout hx) (show ρ x < 0 from hh.1)

theorem original_C2_local_rolling_balls {Ω : Set Plane}
    (ho : IsOpen Ω) {p : Plane} (hp : p ∈ frontier Ω)
    (hgraph : PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω p) :
    ∃ V : Set Plane, IsOpen V ∧ p ∈ V ∧ ∃ r > 0,
      ∀ q ∈ frontier Ω ∩ V, ∃ n : Plane, ‖n‖=1 ∧
        ball (q-r•n) r ⊆ Ω ∧ ball (q+r•n) r ⊆ Ωᶜ := by
  obtain ⟨F⟩ := hgraph.defining_function
  apply local_rolling_balls_of_defining ho hp F.smooth.neg
  · change fderiv ℝ (-F.f) p ≠ 0
    rw [fderiv_neg]
    exact neg_ne_zero.mpr F.regular
  · filter_upwards [F.domain_germ] with x hx
    simpa only [neg_lt_zero] using hx

lemma finite_positive_lower {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 < f a) : ∃ r > 0, ∀ a ∈ s, r ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a s hmem ih =>
    obtain ⟨r,hr,hR⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine ⟨min r (f a),lt_min hr (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hR b hb)




theorem original_C2_uniform_rolling_balls {Ω : Set Plane}
    (hs : ∀ p ∈ frontier Ω, PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt Ω p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ r > 0, ∀ p ∈ frontier Ω, ∃ n : Plane, ‖n‖ = 1 ∧
      ball (p-r•n) r ⊆ Ω ∧ ball (p+r•n) r ⊆ Ωᶜ := by
  classical
  have hlocal (p : frontier Ω) := original_C2_local_rolling_balls ho p.property (hs p p.property)
  choose V hVo hpV r hr hballs using hlocal
  have hc : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcover : frontier Ω ⊆ ⋃ p : frontier Ω, V p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩
  obtain ⟨s,hcov⟩ := hc.elim_finite_subcover V hVo hcover
  obtain ⟨R,hR,hRs⟩ := finite_positive_lower s r (fun p _ => hr p)
  refine ⟨R,hR,?_⟩
  intro p hp
  obtain ⟨q,hq⟩ := mem_iUnion.mp (hcov hp)
  obtain ⟨hqs,hpV⟩ := mem_iUnion.mp hq
  obtain ⟨n,hn,hin,hout⟩ := hballs q p ⟨hp,hpV⟩
  refine ⟨n,hn,?_,?_⟩
  · have hmono := Rolling.tangent_ball_mono (p := p) (n := -n)
      (by simpa only [norm_neg] using hn) (hRs q hqs)
    have hmono' : ball (p-R•n) R ⊆ ball (p-r q•n) (r q) := by
      simpa only [smul_neg,← sub_eq_add_neg] using hmono
    exact hmono'.trans hin
  · exact (Rolling.tangent_ball_mono hn (hRs q hqs)).trans hout


end PlanarArxiv.Conformal
