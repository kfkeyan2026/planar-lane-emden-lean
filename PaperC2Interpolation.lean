import PaperC2UniqueDiff
import SignedGreenLocalInterpolation
import SignedGreenCompactInterpolation
import NormalizedBoundaryGraphGeometry
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace PlanarArxiv.BoundaryGeometry

open PlanarPDE.NormalizedBoundary
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.SignedGreen

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem c2_rigid_chart_add_smul
    (e : E ≃ₗᵢ[ℝ] E) (a z v : E) (s : ℝ) :
    Rigid.chart e a (z + s • v) = Rigid.chart e a z + s • e v := by
  change e (z + s • v) + a = (e z + a) + s • e v
  rw [map_add, map_smul]
  abel

/-- A genuine boundary graph supplies two fixed inward directions on a common
neighborhood in the physical closed domain. -/
theorem finite_C2_inward_segments {Ω : Set E} {x : E}
    (hgraph : C2GraphBoundaryAt Ω x) :
    ∃ (U : Set E) (τ L : ℝ) (e : E ≃ₗᵢ[ℝ] E) (p m : E),
      IsOpen U ∧ x ∈ U ∧ 0 < τ ∧ 0 ≤ L ∧
      ‖p‖ ≤ 1 ∧ ‖m‖ ≤ 1 ∧
      (L + 2) • (p - m) = (2 : ℝ) • EuclideanSpace.single 0 1 ∧
      (L + 2) • (p + m) = (2 * (L + 1)) • EuclideanSpace.single 1 1 ∧
      ∀ y ∈ closure Ω ∩ U, ∀ s ∈ Icc (0 : ℝ) (2 * τ),
        y + s • e p ∈ closure Ω ∧ y + s • e m ∈ closure Ω := by
  obtain ⟨e, a, ψ, I, W, c, hW, hI, hψ, hc, hbase, hex, hdom⟩ := hgraph
  obtain ⟨r, hr, _, χ, hχ, heq, K, hK⟩ :=
    finite_C1_graph_lipschitz_extension hI
      (hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) hc
  let L : ℝ := K
  have hL : 0 ≤ L := K.coe_nonneg
  let z₀ : E := euclideanGraphLift ψ (coordinatesToPlane (c, 0))
  let T := Rigid.chart e a
  let W' : Set E := W ∩ (fun z : E => z 0) ⁻¹' ball c r
  have hW' : IsOpen W' := hW.inter (isOpen_ball.preimage (by fun_prop))
  have hz₀ : z₀ ∈ W' := ⟨hbase, by
    change c ∈ ball c r
    exact mem_ball_self hr⟩
  have hlocal (z : E) (hz : z ∈ W') : T z ∈ Ω ↔ χ (z 0) < z 1 := by
    rw [heq hz.2]
    exact hdom z hz.1
  have habove (z : E) (hz : z ∈ W') (hy : T z ∈ closure Ω) :
      χ (z 0) ≤ z 1 := by
    let B : Set E := W' ∩ {w : E | w 1 < χ (w 0)}
    have hB : IsOpen B := hW'.inter
      (isOpen_lt (by fun_prop) (hχ.continuous.comp (by fun_prop)))
    have hsub : Ω ⊆ (T '' B)ᶜ := by
      rintro y hy ⟨w, hw, rfl⟩
      exact (not_lt_of_ge hw.2.le) ((hlocal w hw.1).mp hy)
    have hclosed : IsClosed ((T '' B)ᶜ) := (T.isOpenMap _ hB).isClosed_compl
    exact le_of_not_gt (fun h => (closure_minimal hsub hclosed hy) ⟨z, ⟨hz, h⟩, rfl⟩)
  obtain ⟨R, hR, hRW⟩ := Metric.mem_nhds_iff.mp (hW'.mem_nhds hz₀)
  let b₀ : E := EuclideanSpace.single 0 1
  let b₁ : E := EuclideanSpace.single 1 1
  let d : ℝ := L + 2
  have hd : 0 < d := by dsimp [d]; linarith
  let v (ε : ℝ) : E := (ε / d) • b₀ + ((L + 1) / d) • b₁
  have hv₀ (ε : ℝ) : v ε 0 = ε / d := by
    simp [v, b₀, b₁, EuclideanSpace.single]
  have hv₁ (ε : ℝ) : v ε 1 = (L + 1) / d := by
    simp [v, b₀, b₁, EuclideanSpace.single]
  have hv (ε : ℝ) (hε : |ε| = 1) : ‖v ε‖ ≤ 1 := by
    calc
      ‖v ε‖ ≤ ‖(ε / d) • b₀‖ + ‖((L + 1) / d) • b₁‖ := norm_add_le _ _
      _ = 1 := by
        simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hd, hε,
          abs_of_nonneg (show 0 ≤ L + 1 by linarith)]
        have hb₀ : ‖b₀‖ = 1 := by simp [b₀]
        have hb₁ : ‖b₁‖ = 1 := by simp [b₁]
        rw [hb₀, hb₁, mul_one, mul_one, ← add_div]
        exact (div_eq_one_iff_eq hd.ne').mpr (by dsimp [d]; ring)
  have hdiff : d • (v 1 - v (-1)) = (2 : ℝ) • b₀ := by
    ext i
    fin_cases i
    · change d * (v 1 0 - v (-1) 0) = 2 * b₀ 0
      rw [hv₀, hv₀]
      simp [b₀, EuclideanSpace.single]
      field_simp [hd.ne']
      ring
    · change d * (v 1 1 - v (-1) 1) = 2 * b₀ 1
      simp [hv₁, b₀, EuclideanSpace.single]
  have hsum : d • (v 1 + v (-1)) = (2 * (L + 1)) • b₁ := by
    ext i
    fin_cases i
    · change d * (v 1 0 + v (-1) 0) = (2 * (L + 1)) * b₁ 0
      rw [hv₀,hv₀]
      rw [show b₁ 0=0 by simp [b₁],mul_zero]
      ring
    · change d * (v 1 1 + v (-1) 1) = (2 * (L + 1)) * b₁ 1
      rw [hv₁, hv₁]
      simp [b₁, EuclideanSpace.single]
      field_simp [hd.ne']
      ring
  refine ⟨T '' ball z₀ (R / 2), R / 8, L, e, v 1, v (-1),
    T.isOpenMap _ isOpen_ball, ⟨z₀, mem_ball_self (half_pos hR), hex⟩,
    by positivity, hL, hv 1 (by norm_num), hv (-1) (by norm_num), hdiff, hsum, ?_⟩
  rintro y ⟨hy, ⟨z, hz, rfl⟩⟩ s hs
  have hzR := mem_ball.mp hz
  have hzW : z ∈ W' := hRW (by rw [mem_ball]; linarith)
  have hzge := habove z hzW hy
  have hstep (ε : ℝ) (hε : |ε| = 1) : T z + s • e (v ε) ∈ closure Ω := by
    have hs₀ : 0 ≤ s := hs.1
    rcases hs₀.eq_or_lt with hs_zero | hs_pos
    · simpa [← hs_zero] using hy
    let w := z + s • v ε
    have hdist : dist w z ≤ s := by
      calc
        dist w z = s * ‖v ε‖ := by
          simp [w, dist_eq_norm, norm_smul, abs_of_nonneg hs₀]
        _ ≤ s := by simpa using mul_le_mul_of_nonneg_left (hv ε hε) hs₀
    have hwW : w ∈ W' := by
      apply hRW
      rw [mem_ball]
      have htri := dist_triangle w z z₀
      have hsR : s ≤ 2 * (R / 8) := hs.2
      linarith
    have hw₀ : w 0 = z 0 + s * (ε / d) := by
      change z 0 + s * v ε 0 = _
      rw [hv₀]
    have hw₁ : w 1 = z 1 + s * ((L + 1) / d) := by
      change z 1 + s * v ε 1 = _
      rw [hv₁]
    have hχdist : |χ (w 0) - χ (z 0)| ≤ L * (s / d) := by
      have hh := hK.dist_le_mul (w 0) (z 0)
      rw [Real.dist_eq, Real.dist_eq, hw₀, add_sub_cancel_left,
        abs_mul, abs_of_nonneg hs₀, abs_div, hε, abs_of_pos hd,
        mul_one_div] at hh
      simpa only [hw₀,L] using hh
    have hχle : χ (w 0) - χ (z 0) ≤ L * (s / d) :=
      (le_abs_self _).trans hχdist
    have hmargin : L * (s / d) < s * ((L + 1) / d) := by
      have hp : 0 < s / d := div_pos hs_pos hd
      calc
        L * (s / d) < (L + 1) * (s / d) :=
          mul_lt_mul_of_pos_right (by linarith) hp
        _ = s * ((L + 1) / d) := by ring
    have hwΩ : T w ∈ Ω := (hlocal w hwW).mpr (by rw [hw₁]; linarith)
    have hchart : T w = T z + s • e (v ε) :=
      c2_rigid_chart_add_smul e a z (v ε) s
    rw [← hchart]
    exact subset_closure hwΩ
  exact ⟨hstep 1 (by norm_num), hstep (-1) (by norm_num)⟩

private theorem c2_inward_operator_bound
    (D : E →L[ℝ] ℝ) (e : E ≃ₗᵢ[ℝ] E) (p m : E) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hdiff : (L + 2) • (p - m) = (2 : ℝ) • EuclideanSpace.single 0 1)
    (hsum : (L + 2) • (p + m) = (2 * (L + 1)) • EuclideanSpace.single 1 1)
    (hp : ‖D (e p)‖ ≤ B) (hm : ‖D (e m)‖ ≤ B) :
    ‖D‖ ≤ 2 * ((L + 2) * B) := by
  let F : E →L[ℝ] ℝ := D.comp e.toLinearIsometry.toContinuousLinearMap
  have hcoord (i : Fin 2) : ‖F (EuclideanSpace.single i 1)‖ ≤ (L + 2) * B := by
    fin_cases i
    · have hh := congrArg (fun z : E => ‖F z‖) hdiff
      simp only [map_smul, map_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ L + 2 by linarith),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
      have htriangle : |F p - F m| ≤ B + B := by
        have h := norm_sub_le (F p) (F m)
        change ‖F p‖ ≤ B at hp
        change ‖F m‖ ≤ B at hm
        simpa only [Real.norm_eq_abs] using h.trans (add_le_add hp hm)
      have hb := mul_le_mul_of_nonneg_left htriangle (show 0 ≤ L + 2 by linarith)
      rw [hh] at hb
      change |F (EuclideanSpace.single 0 1)| ≤ (L+2)*B
      nlinarith only [hb]
    · have hh := congrArg (fun z : E => ‖F z‖) hsum
      simp only [map_smul, map_add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ L + 2 by linarith),
        abs_of_nonneg (show 0 ≤ 2 * (L + 1) by positivity)] at hh
      have htriangle : |F p + F m| ≤ B + B := by
        have h := norm_add_le (F p) (F m)
        change ‖F p‖ ≤ B at hp
        change ‖F m‖ ≤ B at hm
        simpa only [Real.norm_eq_abs] using h.trans (add_le_add hp hm)
      have hb := mul_le_mul_of_nonneg_left htriangle (show 0 ≤ L + 2 by linarith)
      rw [hh] at hb
      have hn := mul_nonneg hL (abs_nonneg (F (EuclideanSpace.single 1 1)))
      change |F (EuclideanSpace.single 1 1)| ≤ (L+2)*B
      nlinarith only [hb, hn]
  have hF : ‖F‖ ≤ 2 * ((L + 2) * B) :=
    plane_linear_norm_le_coordinate_bound F (by positivity) hcoord
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  calc
    ‖D z‖ = ‖F (e.symm z)‖ := by simp [F]
    _ ≤ ‖F‖ * ‖e.symm z‖ := F.le_opNorm _
    _ ≤ (2 * ((L + 2) * B)) * ‖z‖ := by
      rw [e.symm.norm_map]
      exact mul_le_mul_of_nonneg_right hF (norm_nonneg z)

theorem original_domain_local_interpolation_c2 {Ω : Set E}
    (hΩ : IsOpen Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {β : ℝ} (hβ : 0 ≤ β) {x : E} (hx : x ∈ closure Ω) :
    ∃ U : Set E, ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ IsOpen U ∧ x ∈ U ∧
      ∀ (f : E → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
        ActualC2HolderBound β (closure Ω) f H →
        (∀ y ∈ closure Ω, |f y| ≤ A) →
        ∀ t : ℝ, 0 < t → t ≤ τ → ∀ y ∈ closure Ω ∩ U,
          ‖fderivWithin ℝ f (closure Ω) y‖ ≤ C * (A / t + H * (2 * t) ^ β * t) := by
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  by_cases hxi : x ∈ Ω
  · obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hxi)
    refine ⟨ball x (r / 2), 8, r / 8, by norm_num, by positivity, isOpen_ball,
      mem_ball_self (half_pos hr), ?_⟩
    intro f A H hA hH hf hval t ht htr y hy
    have hdir (i : Fin 2) :
        ‖fderivWithin ℝ f (closure Ω) y (EuclideanSpace.single i 1)‖ ≤
          4 * A / t + 4 * H * (2 * t) ^ β * t := by
      have hseg : ∀ s ∈ Icc (0 : ℝ) (2 * t),
          y + s • EuclideanSpace.single i 1 ∈ closure Ω := by
        intro s hs
        apply subset_closure (hrΩ ?_)
        rw [mem_ball]
        have hd := dist_triangle (y + s • EuclideanSpace.single i 1) y x
        have he : dist (y + s • EuclideanSpace.single i 1) y = s := by
          simp [dist_eq_norm, norm_smul, abs_of_nonneg hs.1]
        rw [he] at hd
        have hyx := mem_ball.mp hy.2
        linarith [hs.2]
      simpa only [Real.norm_eq_abs] using
        directional_holder_interpolation huniq hf.1 ht hA hH hβ
          (by simp : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1) hseg hval
          (fun z hz w hw => (hf.2.2 z hz w hw).2.2)
    exact (plane_linear_norm_le_coordinate_bound _ (by positivity) hdir).trans_eq (by ring)
  · have hxb : x ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx, hxi⟩
    obtain ⟨U, τ, L, e, p, m, hU, hxU, hτ, hL, hp, hm, hdiff, hsum, hseg⟩ :=
      finite_C2_inward_segments (hgraph x hxb)
    refine ⟨U, 8 * (L + 2), τ, by positivity, hτ, hU, hxU, ?_⟩
    intro f A H hA hH hf hval t ht htτ y hy
    have hdir (v : E) (hv : ‖v‖ ≤ 1)
        (hvs : ∀ s ∈ Icc (0 : ℝ) (2 * t), y + s • e v ∈ closure Ω) :
        ‖fderivWithin ℝ f (closure Ω) y (e v)‖ ≤
          4 * A / t + 4 * H * (2 * t) ^ β * t := by
      simpa only [Real.norm_eq_abs] using
        directional_holder_interpolation huniq hf.1 ht hA hH hβ
          (show ‖e v‖ ≤ 1 by simpa only [e.norm_map] using hv) hvs hval
          (fun z hz w hw => (hf.2.2 z hz w hw).2.2)
    have hs (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (2 * t)) :
        s ∈ Icc (0 : ℝ) (2 * τ) := ⟨hs.1, by linarith [hs.2]⟩
    have hb := c2_inward_operator_bound (fderivWithin ℝ f (closure Ω) y)
      e p m hL (by positivity) hdiff hsum
      (hdir p hp (fun s h => (hseg y hy s (hs s h)).1))
      (hdir m hm (fun s h => (hseg y hy s (hs s h)).2))
    exact hb.trans_eq (by ring)

/-- Uniform interpolation using the actual derivatives on the physical
closed domain. The proof uses only the lower bound on the Hölder exponent. -/
theorem original_domain_uniform_interpolation_c2 {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {β : ℝ} (hβ : 0 ≤ β) (_hβ1 : β ≤ 1) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
      ∀ (f : E → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
        ActualC2HolderBound β (closure Ω) f H →
        (∀ y ∈ closure Ω, |f y| ≤ A) →
        ∀ t : ℝ, 0 < t → t ≤ τ → ∀ y ∈ closure Ω,
          ‖fderivWithin ℝ f (closure Ω) y‖ ≤ C * (A / t + H * (2 * t) ^ β * t) := by
  have hc : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨C, τ, hC, hτ, hbound⟩ :=
    SignedGreenCompactInterpolation.uniformize_of_isCompact hc
      (fun (f : E → ℝ) (y : E) => ‖fderivWithin ℝ f (closure Ω) y‖)
      (fun f A H => ActualC2HolderBound β (closure Ω) f H ∧
        ∀ y ∈ closure Ω, |f y| ≤ A)
      β (by
        intro x hx
        obtain ⟨U, C, τ, hC, hτ, hU, hxU, hlocal⟩ :=
          original_domain_local_interpolation_c2 hΩ hgraph hβ hx
        exact ⟨U, C, τ, hC, hτ, hU, hxU,
          fun f A H hA hH hf => hlocal f A H hA hH hf.1 hf.2⟩)
  exact ⟨C, τ, hC, hτ, fun f A H hA hH hf hval =>
    hbound f A H hA hH ⟨hf, hval⟩⟩

end PlanarArxiv.BoundaryGeometry
