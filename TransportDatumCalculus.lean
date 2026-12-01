import TransportAffineDerivativeJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open scoped ContDiff

noncomputable section

namespace RadialPower.Transport

theorem linear_affine_datum_two_jets (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f g : Plane → ℝ) (ξ x v : Plane) (a b s A : ℝ),
        0 ≤ A →
        ‖x - ξ‖ ≤ R →
        ContDiffAt ℝ 3 f x →
        ContDiffAt ℝ 2 g x →
        (∀ n : ℕ, n ≤ 3 → ‖iteratedFDeriv ℝ n f x‖ ≤ A) →
        (∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n g x‖ ≤ A) →
        let D := fun y =>
          a * f y + fderiv ℝ f y (b • (y - ξ) - v) + s * g y
        ContDiffAt ℝ 2 D x ∧
          ∀ n : ℕ, n ≤ 2 →
            ‖iteratedFDeriv ℝ n D x‖ ≤
              C * (|a| + |b| + ‖v‖ + |s|) * A := by
  obtain ⟨K, hK, hdir⟩ := affine_direction_two_jets R
  refine ⟨K + 1, by linarith, ?_⟩
  intro f g ξ x v a b s A hA hxR hf hg hfjets hgjets
  obtain ⟨hd, hdjets⟩ := hdir f ξ x v b A hA hxR hf hfjets
  have hf2 : ContDiffAt ℝ 2 f x :=
    hf.of_le (by norm_num)
  change
    ContDiffAt ℝ 2
      (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v) +
        s • g y) x ∧ _
  refine ⟨((hf2.const_smul a).add hd).add (hg.const_smul s), ?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 2 := by exact_mod_cast hn
  have hfn : ContDiffAt ℝ n f x := hf2.of_le hn'
  have hgn : ContDiffAt ℝ n g x := hg.of_le hn'
  have hdn : ContDiffAt ℝ n
      (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x :=
    hd.of_le hn'
  have he1 :
      iteratedFDeriv ℝ n
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v) +
          s • g y) x =
      iteratedFDeriv ℝ n
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v)) x +
      iteratedFDeriv ℝ n (fun y => s • g y) x := by
    have hsum :
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v) +
          s • g y) =
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v)) +
          (fun y => s • g y) := by
      funext y
      rfl
    rw [hsum]
    exact iteratedFDeriv_add_apply
      ((hfn.const_smul a).add hdn) (hgn.const_smul s)
  have he2 :
      iteratedFDeriv ℝ n
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v)) x =
      iteratedFDeriv ℝ n (fun y => a • f y) x +
      iteratedFDeriv ℝ n
        (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x := by
    have hsum :
        (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v)) =
        (fun y => a • f y) +
          (fun y => fderiv ℝ f y (b • (y - ξ) - v)) := by
      funext y
      rfl
    rw [hsum]
    exact iteratedFDeriv_add_apply (hfn.const_smul a) hdn
  change
    ‖iteratedFDeriv ℝ n
      (fun y => a • f y + fderiv ℝ f y (b • (y - ξ) - v) +
        s • g y) x‖ ≤
      (K + 1) * (|a| + |b| + ‖v‖ + |s|) * A
  rw [he1, he2,
    iteratedFDeriv_const_smul_apply' hfn,
    iteratedFDeriv_const_smul_apply' hgn]
  have hcoef :
      |a| + K * (|b| + ‖v‖) + |s| ≤
        (K + 1) * (|a| + |b| + ‖v‖ + |s|) := by
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg s,
      norm_nonneg v,
      mul_nonneg (le_of_lt hK) (abs_nonneg a),
      mul_nonneg (le_of_lt hK) (abs_nonneg s)]
  calc
    ‖a • iteratedFDeriv ℝ n f x +
        iteratedFDeriv ℝ n
          (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x +
        s • iteratedFDeriv ℝ n g x‖
        ≤ (‖a • iteratedFDeriv ℝ n f x‖ +
            ‖iteratedFDeriv ℝ n
              (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x‖) +
            ‖s • iteratedFDeriv ℝ n g x‖ :=
      (norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)
    _ = (|a| * ‖iteratedFDeriv ℝ n f x‖ +
            ‖iteratedFDeriv ℝ n
              (fun y => fderiv ℝ f y (b • (y - ξ) - v)) x‖) +
            |s| * ‖iteratedFDeriv ℝ n g x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|a| * A + K * (|b| + ‖v‖) * A) + |s| * A :=
      add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left
            (hfjets n (by omega)) (abs_nonneg a))
          (hdjets n hn))
        (mul_le_mul_of_nonneg_left (hgjets n hn) (abs_nonneg s))
    _ = (|a| + K * (|b| + ‖v‖) + |s|) * A := by ring
    _ ≤ (K + 1) * (|a| + |b| + ‖v‖ + |s|) * A :=
      mul_le_mul_of_nonneg_right hcoef hA

end RadialPower.Transport
