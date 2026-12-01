import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace RadialPower.ReducedEquations

theorem weighted_moving_jet_error
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c : ℝ → ℝ) (g e : ℝ → Y) (c' : ℝ) (g' e' : Y)
    (hc : HasDerivAt c c' 0) (hg : HasDerivAt g g' 0)
    (he : HasDerivAt e e' 0)
    {p a de dc M : ℝ} (hp : 0 ≤ p) (_hde : 0 ≤ de)
    (hdc : 0 ≤ dc) (_hM : 0 ≤ M)
    (heb : ‖e 0‖ + ‖e'‖ ≤ de) (hcb : |c 0 - a| + |c'| ≤ dc)
    (hgb : ‖g 0‖ + ‖g'‖ ≤ M) :
    let F := fun t : ℝ => p • e t + (c t - a) • g t
    HasDerivAt F (p • e' + c' • g 0 + (c 0 - a) • g') 0 ∧
      ‖F 0‖ + ‖deriv F 0‖ ≤ p * de + M * dc := by
  dsimp only
  have hF :
      HasDerivAt (fun t : ℝ => p • e t + (c t - a) • g t)
        (p • e' + c' • g 0 + (c 0 - a) • g') 0 := by
    have hsmul :
        HasDerivAt (fun t : ℝ => (c t - a) • g t)
          (c' • g 0 + (c 0 - a) • g') 0 := by
      have hraw :
          HasDerivAt ((fun t : ℝ => c t - a) • g)
            ((c 0 - a) • g' + c' • g 0) 0 :=
        (hc.sub_const a).smul hg
      have hfun :
          ((fun t : ℝ => c t - a) • g) =
            (fun t : ℝ => (c t - a) • g t) := by
        funext t
        rfl
      rw [hfun, add_comm ((c 0 - a) • g') (c' • g 0)] at hraw
      exact hraw
    have hadd :
        HasDerivAt (p • e + (fun t : ℝ => (c t - a) • g t))
          (p • e' + (c' • g 0 + (c 0 - a) • g')) 0 :=
      (he.const_smul p).add hsmul
    have hfun :
        (p • e + (fun t : ℝ => (c t - a) • g t)) =
          (fun t : ℝ => p • e t + (c t - a) • g t) := by
      funext t
      rfl
    have hder :
        p • e' + (c' • g 0 + (c 0 - a) • g') =
          p • e' + c' • g 0 + (c 0 - a) • g' :=
      (add_assoc (p • e') (c' • g 0) ((c 0 - a) • g')).symm
    rw [hfun, hder] at hadd
    exact hadd
  refine ⟨hF, ?_⟩
  rw [hF.deriv]
  have h0 := norm_add_le (p • e 0) ((c 0 - a) • g 0)
  have h1 :
      ‖p • e' + c' • g 0 + (c 0 - a) • g'‖ ≤
        ‖p • e'‖ + ‖c' • g 0‖ + ‖(c 0 - a) • g'‖ :=
    (norm_add_le (p • e' + c' • g 0) ((c 0 - a) • g')).trans
      (add_le_add (norm_add_le (p • e') (c' • g 0)) le_rfl)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp] at h0 h1
  have hcross : 0 ≤ |c'| * ‖g'‖ :=
    mul_nonneg (abs_nonneg c') (norm_nonneg g')
  calc
    ‖p • e 0 + (c 0 - a) • g 0‖ +
        ‖p • e' + c' • g 0 + (c 0 - a) • g'‖ ≤
        p * (‖e 0‖ + ‖e'‖) +
          (|c 0 - a| + |c'|) * (‖g 0‖ + ‖g'‖) := by
      nlinarith [h0, h1, hcross]
    _ ≤ p * de + dc * M := by
      exact add_le_add
        (mul_le_mul (le_refl p) heb
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) hp)
        (mul_le_mul hcb hgb
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) hdc)
    _ = p * de + M * dc := by ring

theorem finite_weighted_moving_jet_error
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} [Fintype ι]
    (c : ι → ℝ → ℝ) (g e : ι → ℝ → Y)
    (c' : ι → ℝ) (g' e' : ι → Y)
    (hc : ∀ j, HasDerivAt (c j) (c' j) 0)
    (hg : ∀ j, HasDerivAt (g j) (g' j) 0)
    (he : ∀ j, HasDerivAt (e j) (e' j) 0)
    {p a de dc M : ℝ} (hp : 0 ≤ p) (hde : 0 ≤ de)
    (hdc : 0 ≤ dc) (hM : 0 ≤ M)
    (heb : ∀ j, ‖e j 0‖ + ‖e' j‖ ≤ de)
    (hcb : ∀ j, |c j 0 - a| + |c' j| ≤ dc)
    (hgb : ∀ j, ‖g j 0‖ + ‖g' j‖ ≤ M) :
    let F := fun t : ℝ => ∑ j, (p • e j t + (c j t - a) • g j t)
    HasDerivAt F (∑ j, (p • e' j + c' j • g j 0 + (c j 0 - a) • g' j)) 0 ∧
      ‖F 0‖ + ‖deriv F 0‖ ≤ (Fintype.card ι : ℝ) * (p * de + M * dc) := by
  classical
  dsimp only
  let f : ι → ℝ → Y := fun j t => p • e j t + (c j t - a) • g j t
  let d : ι → Y := fun j => p • e' j + c' j • g j 0 + (c j 0 - a) • g' j
  have hj : ∀ j, HasDerivAt (f j) (d j) 0 ∧
      ‖f j 0‖ + ‖deriv (f j) 0‖ ≤ p * de + M * dc := by
    intro j
    exact weighted_moving_jet_error
      (c j) (g j) (e j) (c' j) (g' j) (e' j)
      (hc j) (hg j) (he j) hp hde hdc hM (heb j) (hcb j) (hgb j)
  have hF : HasDerivAt (fun t : ℝ => ∑ j, f j t) (∑ j, d j) 0 :=
    HasDerivAt.fun_sum (fun j _ => (hj j).1)
  have hb : ∀ j, ‖f j 0‖ + ‖d j‖ ≤ p * de + M * dc := by
    intro j
    simpa only [(hj j).1.deriv] using (hj j).2
  refine ⟨hF, ?_⟩
  rw [hF.deriv]
  change ‖∑ j, f j 0‖ + ‖∑ j, d j‖ ≤
    (Fintype.card ι : ℝ) * (p * de + M * dc)
  calc
    ‖∑ j, f j 0‖ + ‖∑ j, d j‖ ≤
        (∑ j, ‖f j 0‖) + ∑ j, ‖d j‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑ j, (‖f j 0‖ + ‖d j‖) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _j : ι, (p * de + M * dc) :=
      Finset.sum_le_sum (fun j _ => hb j)
    _ = (Fintype.card ι : ℝ) * (p * de + M * dc) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end RadialPower.ReducedEquations
