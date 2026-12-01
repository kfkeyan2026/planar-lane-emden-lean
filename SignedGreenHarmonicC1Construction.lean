import SignedGreenHarmonicGradient
import SignedGreenHarmonicBaseline
import SignedGreenHarmonicLimitIdentity
import SignedGreenOriginalC1Limit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_C1_holder_datum {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ closure Ω ⊆ closedBall (0:E) R ∧
      ∀ N : E → ℝ, ContDiff ℝ 1 N →
      ∀ B H : ℝ, 0 ≤ B → 0 ≤ H → (∀ y, |N y| ≤ B) →
      (∀ y ∈ closedBall (0:E) (R+1), ∀ z ∈ closedBall (0:E) (R+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^((3:ℝ)/4)) →
      ∃ g : E → ℝ, ContDiffOn ℝ 1 g (closure Ω) ∧ IsWeakHarmonic Ω g ∧
        DeGiorgi.MemH01 (fun x => g x-N x) Ω ∧ EqOn g N (frontier Ω) ∧
        ∀ x ∈ closure Ω, |g x|+‖fderivWithin ℝ g (closure Ω) x‖ ≤ C*(B+H) := by
  obtain ⟨R₀,C₀,hR₀,hC₀,hΩR₀,hbase⟩ := harmonic_mollified_baseline_bounds hΩ hΩb hgraph
  obtain ⟨R₁,C₁,hR₁,hC₁,hgrad⟩ := harmonic_smoothing_gradient_rate hΩ hΩb hgraph
  obtain ⟨R₂,C₂,hR₂,_hC₂,hval⟩ := harmonic_smoothing_increment_bounds hΩ hΩb hgraph
    (β := (3:ℝ)/4) (by norm_num) (by norm_num)
  let R := max R₀ (max R₁ R₂)
  let S : ℝ := ∑' n, (delta_n n)^((1:ℝ)/4)
  have hS : 0 ≤ S := tsum_nonneg (fun n => Real.rpow_nonneg (delta_n_pos n).le _)
  let C := C₀+(2+C₁)*S+1
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hR₁R : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂R : R₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hΩR : closure Ω ⊆ closedBall (0:E) R := hΩR₀.trans (closedBall_subset_closedBall hR₀R)
  refine ⟨R,C,hR₀.trans_le hR₀R,by dsimp [C]; positivity,hΩR,?_⟩
  intro N hN B H hB hH hNb hh
  have hhold {r : ℝ} (hr : r ≤ R) :
      ∀ y ∈ closedBall (0:E) (r+1), ∀ z ∈ closedBall (0:E) (r+1),
        ‖fderiv ℝ N y-fderiv ℝ N z‖ ≤ H*‖y-z‖^((3:ℝ)/4) :=
    fun y hy z hz => hh y (closedBall_subset_closedBall (by linarith) hy)
      z (closedBall_subset_closedBall (by linarith) hz)
  have hex (n : ℕ) := smooth_classical_harmonic_replacement_exists hΩ hΩb hgraph
    ((mollified_contDiff hN.continuous (delta_n_pos n)).of_le (by norm_cast) :
      ContDiff ℝ 4 (mollified N (delta_n n)))
  choose U hUw hUt hU2 hUh hUb using hex
  have hscale (n : ℕ) : delta_n (n+1)=delta_n n/2 := by simp [delta_n,pow_succ,div_eq_mul_inv]
  have hUbn (n : ℕ) : EqOn (U (n+1)) (mollified N (delta_n n/2)) (frontier Ω) := by
    simpa only [hscale n] using hUb (n+1)
  let a : ℕ → ℝ := fun n => (2*(B+H))*(delta_n n)^((1:ℝ)/4)
  let b : ℕ → ℝ := fun n => (C₁*(B+H))*(delta_n n)^((1:ℝ)/4)
  have ha : Summable a := summable_delta_n_quarter.mul_left _
  have hb : Summable b := summable_delta_n_quarter.mul_left _
  have hvalue (n : ℕ) (x : E) (hx : x ∈ closure Ω) : |U (n+1) x-U n x| ≤ a n := by
    have ht := (hval N hN (delta_n n) B H ((3:ℝ)/4) (delta_n_pos n) (delta_n_le_one n)
      hB hH (by norm_num) (by norm_num) hNb (hhold hR₂R) (U n) (U (n+1))
      (hU2 n) (hU2 (n+1)) (hUh n) (hUh (n+1)) (hUb n) (hUbn n)).1 x hx
    rw [abs_sub_comm] at ht
    have hp : (delta_n n)^((3:ℝ)/4) ≤ (delta_n n)^((1:ℝ)/4) :=
      Real.rpow_le_rpow_of_exponent_ge (delta_n_pos n) (delta_n_le_one n) (by norm_num)
    calc
      _ ≤ 2*H*(delta_n n)^((3:ℝ)/4)*delta_n n := ht
      _ ≤ 2*H*(delta_n n)^((3:ℝ)/4) := mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.rpow_nonneg (delta_n_pos n).le _)) (delta_n_le_one n)
      _ ≤ 2*H*(delta_n n)^((1:ℝ)/4) := mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (2*(B+H))*(delta_n n)^((1:ℝ)/4) := mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (delta_n_pos n).le _)
      _ = a n := rfl
  have hder (n : ℕ) (x : E) (hx : x ∈ closure Ω) :
      ‖fderivWithin ℝ (U (n+1)) (closure Ω) x-fderivWithin ℝ (U n) (closure Ω) x‖ ≤ b n := by
    have ht := hgrad N hN (delta_n n) B H (delta_n_pos n) (delta_n_le_one n) hB hH hNb
      (hhold hR₁R) (U n) (U (n+1)) (hU2 n) (hU2 (n+1)) (hUh n) (hUh (n+1)) (hUb n) (hUbn n) x hx
    have he := (((hU2 n).differentiableOn (by norm_num) x hx).hasFDerivWithinAt.sub
      ((hU2 (n+1)).differentiableOn (by norm_num) x hx).hasFDerivWithinAt).fderivWithin
        (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx)
    rw [he,norm_sub_rev] at ht
    exact ht
  obtain ⟨g,hgc,hlim,_hDlim,hgb,hDb⟩ := original_domain_summable_C1_limit hΩ hΩb hgraph
    (fun n => (hU2 n).of_le (by norm_num)) ha hb hvalue hder
  obtain ⟨hgw,hgt,hgbdry⟩ := mollified_harmonic_uniform_limit_identity hΩ hΩb hN hΩR hH
    (by norm_num : (0:ℝ)<3/4) hh hUw hUt (fun n => (hU2 n).continuousOn) hUb hgc.continuousOn hlim
  refine ⟨g,hgc,hgw,hgt,hgbdry,?_⟩
  intro x hx
  have h0 := hbase N hN B H ((3:ℝ)/4) hB hH (by norm_num) (by norm_num) hNb
    (hhold hR₀R) (U 0) (hU2 0) (hUh 0) (by simpa only [delta_n,pow_zero] using hUb 0) x hx
  have hv := hgb x hx
  have hd := hDb x hx
  have hsumA : (∑' n,a n)=(2*(B+H))*S := tsum_mul_left
  have hsumB : (∑' n,b n)=(C₁*(B+H))*S := tsum_mul_left
  rw [hsumA] at hv
  rw [hsumB] at hd
  have hv' : |g x| ≤ |g x-U 0 x|+|U 0 x| := by simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add (g x) (U 0 x)
  have hd' := norm_le_norm_sub_add (fderivWithin ℝ g (closure Ω) x) (fderivWithin ℝ (U 0) (closure Ω) x)
  dsimp [C]
  nlinarith

end RadialPower.SignedGreen

