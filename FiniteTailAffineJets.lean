import FiniteExpansionProfileJets

set_option autoImplicit false

noncomputable section

namespace RadialPower

theorem norm_iteratedFDeriv_affine_comp_le_pow
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {x : E} {N : ℕ} {C W : ℝ}
    (hf : ContDiffAt ℝ N f x) (hC : 1 ≤ C)
    (hjet : ∀ i : ℕ, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (L : F →L[ℝ] G) (c : G) (hW : 1 ≤ W) (hL : ‖L‖ ≤ W) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ‖iteratedFDeriv ℝ n (fun y => c + L (f y)) x‖ ≤ (W * C)^n := by
  intro n hn hnN
  have hn0 : n ≠ 0 := by omega
  have hfn : ContDiffAt ℝ n f x := by
    apply hf.of_le
    exact_mod_cast hnN
  have hLn : ContDiffAt ℝ n (L ∘ f) x :=
    L.contDiff.comp_contDiffAt x hfn
  have hc : iteratedFDeriv ℝ n (fun _ : E => c) x = 0 := by
    rw [iteratedFDeriv_const_of_ne hn0 c]
    rfl
  have haff :
      iteratedFDeriv ℝ n (fun y => c + L (f y)) x =
        iteratedFDeriv ℝ n (L ∘ f) x := by
    have hadd := iteratedFDeriv_add_apply
      (f := fun _ : E => c) (g := L ∘ f)
      (contDiffAt_const : ContDiffAt ℝ n (fun _ : E => c) x) hLn
    change
      iteratedFDeriv ℝ n
        ((fun _ : E => c) + (L ∘ f)) x =
          iteratedFDeriv ℝ n (L ∘ f) x
    rw [hadd, hc, zero_add]
  have hW0 : 0 ≤ W := le_trans zero_le_one hW
  have hWC : 1 ≤ W * C := by
    calc
      1 ≤ W := hW
      _ ≤ W * C := le_mul_of_one_le_right hW0 hC
  have hp : ∀ k : ℕ, 1 ≤ (W * C)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        exact ih.trans
          (le_mul_of_one_le_right (le_trans zero_le_one ih) hWC)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 1 := by
    exact ⟨n - 1, by omega⟩
  have hpower : W * C ≤ (W * C)^n := by
    rw [hk, pow_succ]
    calc
      W * C = 1 * (W * C) := by rw [one_mul]
      _ ≤ (W * C)^k * (W * C) :=
        mul_le_mul_of_nonneg_right (hp k) (le_trans zero_le_one hWC)
  rw [haff]
  calc
    ‖iteratedFDeriv ℝ n (L ∘ f) x‖ ≤
        ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ :=
      L.norm_iteratedFDeriv_comp_left hfn le_rfl
    _ ≤ W * C :=
      mul_le_mul hL (hjet n hn hnN) (norm_nonneg _) hW0
    _ ≤ (W * C)^n := hpower

end RadialPower

#print axioms RadialPower.norm_iteratedFDeriv_affine_comp_le_pow
