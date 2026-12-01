import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators
namespace RadialPower.Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def scaledBubbleWeight (σ δ : ℝ) (ξ x : Plane) : ℝ :=
  1/(δ^2*(1+‖x-ξ‖/δ)^(2+σ))

def residualWeight {n : ℕ} (σ : ℝ) (δ : Fin n → ℝ) (ξ : Fin n → Plane) (x : Plane) : ℝ :=
  1+∑ i,scaledBubbleWeight σ (δ i) (ξ i) x

def starGauge (Ω : Set Plane) (w f : Plane → ℝ) : ℝ :=
  sSup ((fun x => |f x|/w x) '' Ω)

theorem scaledBubbleWeight_pos (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ x : Plane) :
    0 < scaledBubbleWeight σ δ ξ x := by
  dsimp [scaledBubbleWeight]
  positivity

theorem residualWeight_bounds {n : ℕ} (σ : ℝ) (δ : Fin n → ℝ) (ξ : Fin n → Plane)
    (hδ : ∀ i, 0 < δ i) (x : Plane) :
    1 ≤ residualWeight σ δ ξ x ∧
      ∀ i,scaledBubbleWeight σ (δ i) (ξ i) x ≤ residualWeight σ δ ξ x := by
  have hn (i : Fin n) : 0 ≤ scaledBubbleWeight σ (δ i) (ξ i) x :=
    (scaledBubbleWeight_pos σ (hδ i) (ξ i) x).le
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hn i))
  · intro i
    have hs := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    exact hs.trans (le_add_of_nonneg_left (by norm_num))

theorem weighted_pair_split {u v a b c d w wi A B : ℝ}
    (hu : u=a+c) (hv : v=b+d) (hw : 1 ≤ w) (hwi : 0 < wi) (hiw : wi ≤ w)
    (hlocal : (|a|+|b|)/wi ≤ A) (htail : |c|+|d| ≤ B) :
    (|u|+|v|)/w ≤ A+B := by
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hin : (|a|+|b|)/w ≤ A :=
    (div_le_div_of_nonneg_left (by positivity) hwi hiw).trans hlocal
  have hout : (|c|+|d|)/w ≤ B := by
    calc
      _ ≤ (|c|+|d|)/1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hw
      _ ≤ B := by simpa using htail
  have ht : |u|+|v| ≤ (|a|+|b|)+(|c|+|d|) := by
    rw [hu,hv]
    linarith [abs_add_le a c,abs_add_le b d]
  calc
    _ ≤ ((|a|+|b|)+(|c|+|d|))/w := div_le_div_of_nonneg_right ht hw0.le
    _ = (|a|+|b|)/w+(|c|+|d|)/w := add_div _ _ _
    _ ≤ A+B := add_le_add hin hout

theorem starGauge_bound {Ω : Set Plane} {w f : Plane → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x ∈ Ω, |f x|/w x ≤ C) :
    BddAbove ((fun x => |f x|/w x) '' Ω) ∧ starGauge Ω w f ≤ C := by
  have hb : BddAbove ((fun x => |f x|/w x) '' Ω) :=
    ⟨C,by rintro y ⟨x,hx,rfl⟩; exact hbound x hx⟩
  refine ⟨hb,?_⟩
  by_cases hΩ : Ω.Nonempty
  · exact csSup_le (hΩ.image _) (by rintro y ⟨x,hx,rfl⟩; exact hbound x hx)
  · have he : Ω=∅ := Set.not_nonempty_iff_eq_empty.mp hΩ
    simpa [starGauge,he] using hC

/-- The original pair norm is the sum of two separate suprema. A paired
pointwise estimate therefore yields the safe factor two, with boundedness
of both sets established before invoking the conditional supremum. -/
theorem paired_starGauge_bound {Ω : Set Plane} {w f g : Plane → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ x ∈ Ω, 0 < w x)
    (hbound : ∀ x ∈ Ω, (|f x|+|g x|)/w x ≤ C) :
    BddAbove ((fun x => |f x|/w x) '' Ω) ∧
    BddAbove ((fun x => |g x|/w x) '' Ω) ∧
    starGauge Ω w f+starGauge Ω w g ≤ 2*C := by
  have hf := starGauge_bound hC (fun x hx =>
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (hw x hx).le).trans (hbound x hx))
  have hg := starGauge_bound hC (fun x hx =>
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (hw x hx).le).trans (hbound x hx))
  exact ⟨hf.1,hg.1,by linarith [hf.2,hg.2]⟩

end RadialPower.Residual
