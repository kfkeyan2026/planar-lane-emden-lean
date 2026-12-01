import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff BigOperators

namespace RadialPower.ReducedEquations

def QuadraticTaylorAt
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (a : X) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ b in 𝓝 a,
      ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ C * ‖b - a‖ ^ 2

variable {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem QuadraticTaylorAt.of_ball
    {f : X → Y} {a : X} {r C : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C)
    (h : ∀ b ∈ ball a r,
      ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ C * ‖b - a‖ ^ 2) :
    QuadraticTaylorAt f a := by
  exact ⟨C, hC, Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, h⟩⟩

theorem QuadraticTaylorAt.congr
    {f g : X → Y} {a : X}
    (hf : QuadraticTaylorAt f a)
    (he : g =ᶠ[𝓝 a] f) :
    QuadraticTaylorAt g a := by
  rcases hf with ⟨C, hC, hbound⟩
  have ha : g a = f a := he.self_of_nhds
  have hd : fderiv ℝ g a = fderiv ℝ f a := he.fderiv_eq
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, hbound] with b hb hbb
  simpa only [hb, ha, hd] using hbb

private theorem quadraticTaylorAt_add
    {f g : X → Y} {a : X}
    (hf : QuadraticTaylorAt f a)
    (hg : QuadraticTaylorAt g a)
    (hfd : DifferentiableAt ℝ f a)
    (hgd : DifferentiableAt ℝ g a) :
    QuadraticTaylorAt (fun b => f b + g b) a := by
  rcases hf with ⟨C, hC, hfbound⟩
  rcases hg with ⟨D, hD, hgbound⟩
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hfbound, hgbound] with b hb hc
  have he :
      (f b + g b) - (f a + g a) -
          fderiv ℝ (fun x => f x + g x) a (b - a) =
        (f b - f a - fderiv ℝ f a (b - a)) +
          (g b - g a - fderiv ℝ g a (b - a)) := by
    rw [fderiv_fun_add hfd hgd, add_apply]
    abel
  calc
    ‖(f b + g b) - (f a + g a) -
        fderiv ℝ (fun x => f x + g x) a (b - a)‖ =
        ‖(f b - f a - fderiv ℝ f a (b - a)) +
          (g b - g a - fderiv ℝ g a (b - a))‖ := congrArg norm he
    _ ≤ ‖f b - f a - fderiv ℝ f a (b - a)‖ +
          ‖g b - g a - fderiv ℝ g a (b - a)‖ := norm_add_le _ _
    _ ≤ C * ‖b - a‖ ^ 2 + D * ‖b - a‖ ^ 2 := add_le_add hb hc
    _ = (C + D) * ‖b - a‖ ^ 2 := by ring

theorem QuadraticTaylorAt.sub
    {f g : X → Y} {a : X}
    (hf : QuadraticTaylorAt f a)
    (hg : QuadraticTaylorAt g a)
    (hfd : DifferentiableAt ℝ f a)
    (hgd : DifferentiableAt ℝ g a) :
    QuadraticTaylorAt (fun b => f b - g b) a := by
  rcases hf with ⟨C, hC, hfbound⟩
  rcases hg with ⟨D, hD, hgbound⟩
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hfbound, hgbound] with b hb hc
  have he :
      (f b - g b) - (f a - g a) -
          fderiv ℝ (fun x => f x - g x) a (b - a) =
        (f b - f a - fderiv ℝ f a (b - a)) -
          (g b - g a - fderiv ℝ g a (b - a)) := by
    rw [fderiv_fun_sub hfd hgd, sub_apply]
    abel
  calc
    ‖(f b - g b) - (f a - g a) -
        fderiv ℝ (fun x => f x - g x) a (b - a)‖ =
        ‖(f b - f a - fderiv ℝ f a (b - a)) -
          (g b - g a - fderiv ℝ g a (b - a))‖ := congrArg norm he
    _ ≤ ‖f b - f a - fderiv ℝ f a (b - a)‖ +
          ‖g b - g a - fderiv ℝ g a (b - a)‖ := norm_sub_le _ _
    _ ≤ C * ‖b - a‖ ^ 2 + D * ‖b - a‖ ^ 2 := add_le_add hb hc
    _ = (C + D) * ‖b - a‖ ^ 2 := by ring

theorem QuadraticTaylorAt.postcomp
    {f : X → Y} {a : X}
    (hf : QuadraticTaylorAt f a)
    (hfd : DifferentiableAt ℝ f a)
    (L : Y →L[ℝ] Z) :
    QuadraticTaylorAt (fun b => L (f b)) a := by
  rcases hf with ⟨C, hC, hbound⟩
  have hd :
      fderiv ℝ (fun b => L (f b)) a =
        L.comp (fderiv ℝ f a) :=
    (L.hasFDerivAt.comp a hfd.hasFDerivAt).fderiv
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hbound] with b hb
  have he :
      L (f b) - L (f a) -
          fderiv ℝ (fun x => L (f x)) a (b - a) =
        L (f b - f a - fderiv ℝ f a (b - a)) := by
    simp only [hd, ContinuousLinearMap.comp_apply, map_sub]
  calc
    ‖L (f b) - L (f a) -
        fderiv ℝ (fun x => L (f x)) a (b - a)‖ =
        ‖L (f b - f a - fderiv ℝ f a (b - a))‖ := congrArg norm he
    _ ≤ ‖L‖ * ‖f b - f a - fderiv ℝ f a (b - a)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * ‖b - a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (‖L‖ * C) * ‖b - a‖ ^ 2 := by ring

theorem QuadraticTaylorAt.precomp
    {f : Y → Z} {a : X}
    (L : X →L[ℝ] Y)
    (hf : QuadraticTaylorAt f (L a))
    (hfd : DifferentiableAt ℝ f (L a)) :
    QuadraticTaylorAt (fun b => f (L b)) a := by
  rcases hf with ⟨C, hC, hbound⟩
  have hd :
      fderiv ℝ (fun b => f (L b)) a =
        (fderiv ℝ f (L a)).comp L :=
    (hfd.hasFDerivAt.comp a L.hasFDerivAt).fderiv
  have hpull :
      ∀ᶠ b in 𝓝 a,
        ‖f (L b) - f (L a) -
            fderiv ℝ f (L a) (L b - L a)‖ ≤
          C * ‖L b - L a‖ ^ 2 :=
    L.continuous.continuousAt.tendsto.eventually hbound
  refine ⟨C * ‖L‖ ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  filter_upwards [hpull] with b hb
  have hs :
      ‖L (b - a)‖ ^ 2 ≤ (‖L‖ * ‖b - a‖) ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul (L.le_opNorm (b - a)) (L.le_opNorm (b - a))
        (norm_nonneg (L (b - a)))
        (mul_nonneg (norm_nonneg L) (norm_nonneg (b - a)))
  have hb' :
      ‖f (L b) - f (L a) -
          fderiv ℝ (fun x => f (L x)) a (b - a)‖ ≤
        C * ‖L (b - a)‖ ^ 2 := by
    simpa only [hd, ContinuousLinearMap.comp_apply, map_sub] using hb
  calc
    ‖f (L b) - f (L a) -
        fderiv ℝ (fun x => f (L x)) a (b - a)‖ ≤
        C * ‖L (b - a)‖ ^ 2 := hb'
    _ ≤ C * (‖L‖ * ‖b - a‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hs hC
    _ = (C * ‖L‖ ^ 2) * ‖b - a‖ ^ 2 := by ring

theorem QuadraticTaylorAt.finite_sum
    {ι : Type*} (s : Finset ι) (f : ι → X → Y) {a : X}
    (hf : ∀ i ∈ s, QuadraticTaylorAt (f i) a)
    (hfd : ∀ i ∈ s, DifferentiableAt ℝ (f i) a) :
    QuadraticTaylorAt (fun b => ∑ i ∈ s, f i b) a := by
  classical
  revert hf hfd
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards with b
    simp
  · intro i t hit ih hf hfd
    have hft : ∀ j ∈ t, QuadraticTaylorAt (f j) a :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfdt : ∀ j ∈ t, DifferentiableAt ℝ (f j) a :=
      fun j hj => hfd j (Finset.mem_insert_of_mem hj)
    have hsum :
        DifferentiableAt ℝ (fun b => ∑ j ∈ t, f j b) a := by
      exact DifferentiableAt.fun_sum hfdt
    have h :=
      quadraticTaylorAt_add
        (hf i (Finset.mem_insert_self i t))
        (ih hft hfdt)
        (hfd i (Finset.mem_insert_self i t))
        hsum
    simpa only [Finset.sum_insert hit] using h

theorem QuadraticTaylorAt.pi
    {ι : Type*} [Fintype ι]
    (f : ι → X → Y) {a : X}
    (hf : ∀ i, QuadraticTaylorAt (f i) a)
    (hfd : ∀ i, DifferentiableAt ℝ (f i) a) :
    QuadraticTaylorAt (fun b i => f i b) a := by
  classical
  have hc :
      ∀ i, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ b in 𝓝 a,
          ‖f i b - f i a - fderiv ℝ (f i) a (b - a)‖ ≤
            C * ‖b - a‖ ^ 2 :=
    fun i => hf i
  choose C hC hbound using hc
  have hCsum : 0 ≤ ∑ i, C i :=
    Finset.sum_nonneg fun i _ => hC i
  have hCall :
      ∀ i, C i ≤ ∑ j, C j := by
    intro i
    exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
  have hall :
      ∀ᶠ b in 𝓝 a, ∀ i,
        ‖f i b - f i a - fderiv ℝ (f i) a (b - a)‖ ≤
          C i * ‖b - a‖ ^ 2 :=
    Filter.eventually_all.mpr hbound
  refine ⟨∑ i, C i, hCsum, ?_⟩
  filter_upwards [hall] with b hb
  rw [fderiv_pi hfd]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hCsum (sq_nonneg ‖b - a‖))).mpr
  intro i
  change
    ‖f i b - f i a - fderiv ℝ (f i) a (b - a)‖ ≤
      (∑ j, C j) * ‖b - a‖ ^ 2
  exact (hb i).trans
    (mul_le_mul_of_nonneg_right (hCall i) (sq_nonneg ‖b - a‖))

theorem QuadraticTaylorAt.exists_ball
    {f : X → Y} {a : X}
    (hf : QuadraticTaylorAt f a) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ b ∈ ball a r,
        ‖f b - f a - fderiv ℝ f a (b - a)‖ ≤ C * ‖b - a‖ ^ 2 := by
  rcases hf with ⟨C, hC, hbound⟩
  rcases Metric.eventually_nhds_iff_ball.mp hbound with ⟨r, hr, hball⟩
  refine ⟨r, C + 1, hr, by linarith, ?_⟩
  intro b hb
  exact (hball b hb).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖b - a‖))

end RadialPower.ReducedEquations
