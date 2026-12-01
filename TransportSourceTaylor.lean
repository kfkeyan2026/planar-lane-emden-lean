import TransportTailTaylor
import TransportTailMixedParameter
import FiniteExpansionJetTaylorBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.Transport

theorem source_quadratic_remainder_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → ℝ} {S : Set H} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hreg : ContDiffOn ℝ 2 F S) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 F z‖ ≤ D)
    {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    |F y-F x-fderiv ℝ F x (y-x)| ≤ D*‖y-x‖^2 := by
  have hjet := norm_iteratedJet_remainder_le 0 hS hconv hreg hD hb hx hy
  let T := iteratedFDeriv ℝ 0 F y-iteratedFDeriv ℝ 0 F x-
    (iteratedFDeriv ℝ 1 F x).curryLeft (y-x)
  have heval := T.le_opNorm (fun i => Fin.elim0 i)
  have hs : |F y-F x-fderiv ℝ F x (y-x)| ≤ ‖T‖ := by
    simpa [T,_root_.sub_apply,ContinuousMultilinearMap.curryLeft_apply,
      iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply] using heval
  exact hs.trans hjet

/-- The true parameter Taylor remainder of the improper tail is small in
the full radial C2 norm, obtained from the actual second source derivative. -/
theorem parameter_tail_quadratic_two_jet
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m : ℝ} (hm : 2 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 ≤ D → ∀ S : Set H,
      IsOpen S → Convex ℝ S → ∀ F : H → ℝ → ℝ,
      (∀ t ≥ 1, ContDiffOn ℝ 2 (fun x => F x t) S) →
      (∀ n ≤ 1, ∀ x ∈ S, ∀ v,
        ContinuousOn (fun t => iteratedFDeriv ℝ n (fun y => F y t) x v) (Ici 1)) →
      (∀ n ≤ 2, ∀ t ≥ 1, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ n (fun y => F y t) x‖ ≤ D*t^(-m)) →
      ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ 1 →
      let rem := fun r => negativeLogTail (F y) r-negativeLogTail (F x) r-
        fderiv ℝ (fun z => negativeLogTail (F z) r) x (y-x)
      ContDiffOn ℝ 2 rem (Ioi 1) ∧ ∀ r > 1, ∀ j : ℕ, j ≤ 2 →
        |iteratedDeriv j rem r| ≤ C*D*‖y-x‖^2*r^(2-m-(j:ℝ)) := by
  obtain ⟨C,hC,hTaylor⟩ := negativeLogTail_remainder_two_jet hm
  obtain ⟨_A,_hA,hMixed⟩ := parameter_negativeLogTail_two_jet (H:=H) hm
  refine ⟨C,hC,?_⟩
  intro D hD S hS hconv F hreg hcont hb x hx y hy hxy
  let g := fun t => fderiv ℝ (fun z => F z t) x (y-x)
  have hc₀ : ContinuousOn (F x) (Ici 1) := by
    simpa only [iteratedFDeriv_zero_apply] using hcont 0 (by omega) x hx (fun i => Fin.elim0 i)
  have hc₁ : ContinuousOn (F y) (Ici 1) := by
    simpa only [iteratedFDeriv_zero_apply] using hcont 0 (by omega) y hy (fun i => Fin.elim0 i)
  have hcg : ContinuousOn g (Ici 1) := by
    simpa only [iteratedFDeriv_one_apply,g] using hcont 1 le_rfl x hx (fun _ => y-x)
  have hbg : ∀ t ≥ 1, |g t| ≤ D*t^(-m) := by
    intro t ht
    have hh := hb 1 (by omega) t ht x hx
    rw [norm_iteratedFDeriv_one] at hh
    exact ((fderiv ℝ (fun z => F z t) x).le_opNorm (y-x)).trans
      ((mul_le_mul_of_nonneg_left hxy (norm_nonneg _)).trans (by simpa only [mul_one] using hh))
  have hb₀ (z : H) (hz : z ∈ S) (t : ℝ) (ht : 1 ≤ t) : |F z t| ≤ D*t^(-m) := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hb 0 (by omega) t ht z hz
  have hrem : ∀ t ≥ 1, |F y t-F x t-1*g t| ≤ (D*‖y-x‖^2)*1^2*t^(-m) := by
    intro t ht
    have hh := source_quadratic_remainder_bound hS hconv (hreg t ht)
      (mul_nonneg hD (Real.rpow_nonneg (zero_le_one.trans ht) _))
      (fun z hz => hb 2 le_rfl t ht z hz) hx hy
    dsimp [g]
    simp only [one_mul,one_pow,mul_one]
    nlinarith [hh]
  have hT := hTaylor D (D*‖y-x‖^2) 1 hD (mul_nonneg hD (sq_nonneg _))
    (F x) (F y) g hc₀ hc₁ hcg
    (fun t ht => ⟨hb₀ x hx t ht,hb₀ y hy t ht,hbg t ht⟩) hrem
  simp only [one_mul,one_pow,mul_one] at hT
  have hM := hMixed D hD S hS hconv F hreg hcont hb x hx (y-x) hxy
  have heq (r : ℝ) (hr : 1 ≤ r) :
      negativeLogTail (F y) r-negativeLogTail (F x) r-
        fderiv ℝ (fun z => negativeLogTail (F z) r) x (y-x) =
      negativeLogTail (F y) r-negativeLogTail (F x) r-negativeLogTail g r := by
    rw [hM.1 r hr]
  refine ⟨hT.1.congr (fun r hr => heq r hr.le),?_⟩
  intro r hr j hj
  have he : (fun r => negativeLogTail (F y) r-negativeLogTail (F x) r-
      fderiv ℝ (fun z => negativeLogTail (F z) r) x (y-x)) =ᶠ[𝓝 r]
      (fun r => negativeLogTail (F y) r-negativeLogTail (F x) r-negativeLogTail g r) := by
    filter_upwards [Ioi_mem_nhds hr] with z hz
    exact heq z hz.le
  rw [he.iteratedDeriv_eq j]
  convert! hT.2 r hr j hj using 1
  ring

end RadialPower.Transport
