import TransportPhysicalCutoffJets
import TransportDatumCalculus
import TransportActualHarmonicTailParameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Transport
open ProjectionCell ProjectionSpatial
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal differentiated physical boundary datum has its actual two
spatial jets uniformly small; no derivative datum estimate is assumed. -/
theorem uniform_physical_harmonic_datum_bound {k₀ k₁ m l u d R M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M →
      ∀ b : Bool, ∀ ξ : Plane, ∀ L' σ' : ℝ, ∀ v : Plane,
      let L := p*concentrationRate κ+ell
      let G := fun x => exteriorCutoff ξ d hd x*(selectedTailAmplitude b p κ L*
        selectedOriginalTail b (p,(κ,s)) (‖x-ξ‖/Real.exp (-L)))
      let D := fun x => exteriorCutoff ξ d hd x*(selectedTailAmplitude b p κ L*
        deriv (fun τ => selectedOriginalTail b (p,(κ,τ)) (‖x-ξ‖/Real.exp (-L))) s)
      let V := fun x => (selectedTailLogSlope b p κ*L')*G x+
        fderiv ℝ G x (L' • (x-ξ)-v)+σ'*D x
      ∀ x : Plane, ‖x-ξ‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
        ‖iteratedFDeriv ℝ n V x‖ ≤ C*(|L'|+‖v‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hcut⟩ := uniform_physical_cutoff_tail_jets (R:=R) hJ hk₀ hk hm hd hM
  obtain ⟨K,hK,hcalc⟩ := linear_affine_datum_two_jets R
  refine ⟨max P₀ (max 2 (2/k₀)),3*K*C₀,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell b ξ L' σ' v
  have hp₀ := (le_max_left P₀ (max 2 (2/k₀))).trans hp
  have hp2 : 2≤p := (le_max_left 2 (2/k₀)).trans ((le_max_right _ _).trans hp)
  have hp0 : 0<p := by linarith
  have hq2 : 2≤κ*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right 2 (2/k₀)).trans ((le_max_right _ _).trans hp))
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  let L := p*concentrationRate κ+ell
  let A := C₀*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have hA : 0≤A := by dsimp [A]; positivity
  let G := fun x => exteriorCutoff ξ d hd x*(selectedTailAmplitude b p κ L*
    selectedOriginalTail b (p,(κ,s)) (‖x-ξ‖/Real.exp (-L)))
  let D := fun x => exteriorCutoff ξ d hd x*(selectedTailAmplitude b p κ L*
    deriv (fun τ => selectedOriginalTail b (p,(κ,τ)) (‖x-ξ‖/Real.exp (-L))) s)
  have hj := hcut p κ s ell hp₀ hκ hs hell ξ
  have hsel : ContDiff ℝ 3 G ∧ ContDiff ℝ 2 D ∧
      (∀x : Plane, ‖x-ξ‖≤R → ∀n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n G x‖≤A) ∧
      (∀x : Plane, ‖x-ξ‖≤R → ∀n : ℕ,n≤2 → ‖iteratedFDeriv ℝ n D x‖≤A) := by
    cases b
    · refine ⟨hj.2.1,hj.2.2.2.1,?_,?_⟩
      · intro x hx n hn
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hj.2.2.2.2.1 x hx n hn)
      · intro x hx n hn
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hj.2.2.2.2.2 x hx n hn)
    · refine ⟨hj.1,hj.2.2.1,?_,?_⟩
      · intro x hx n hn
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hj.2.2.2.2.1 x hx n hn)
      · intro x hx n hn
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hj.2.2.2.2.2 x hx n hn)
  have hlog : |selectedTailLogSlope b p κ*L'|≤2*|L'| := by
    have hh := Residual.amplitude_curve_log_bound hp2 hq2 (abs_nonneg L') le_rfl
    cases b
    · exact hh.2
    · exact hh.1
  dsimp only
  intro x hx n hn
  have hraw := (hcalc G D ξ x v (selectedTailLogSlope b p κ*L') L' σ' A hA hx
    hsel.1.contDiffAt hsel.2.1.contDiffAt (hsel.2.2.1 x hx) (hsel.2.2.2 x hx)).2 n hn
  have hcoef : |selectedTailLogSlope b p κ*L'|+|L'|+‖v‖+|σ'| ≤ 3*(|L'|+‖v‖+|σ'|) := by
    nlinarith [norm_nonneg v,abs_nonneg σ']
  have hbnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hK.le) hA
  calc
    _ ≤ K*(|selectedTailLogSlope b p κ*L'|+|L'|+‖v‖+|σ'|)*A := hraw
    _ ≤ K*(3*(|L'|+‖v‖+|σ'|))*A := hbnd
    _ = _ := by dsimp [A]; ring

end RadialPower.Transport
