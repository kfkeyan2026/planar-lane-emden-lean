import TransportResidualCalculus
import ResidualWeightFacts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric
open scoped BigOperators
namespace RadialPower.Residual
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem source_residual_deriv_sum {n : ℕ} {p t₀ : ℝ} (hp : 1 < p)
    {u : Fin n → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : ∀ j, DifferentiableAt ℝ (u j) t₀) (hv : DifferentiableAt ℝ v t₀) :
    deriv (fun t => (∑ j,(max (u j t) 0)^p)-(v t)^p) t₀ =
      (∑ j,deriv (fun t => (max (u j t) 0)^p) t₀)-deriv (fun t => (v t)^p) t₀ := by
  have hd (j : Fin n) := ((positive_part_power_hasDerivAt hp (u j t₀)).comp t₀
    (hu j).hasDerivAt).differentiableAt.hasDerivAt
  have hs := HasDerivAt.sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => hd j)
  have hvp := (hv.hasDerivAt.rpow_const (Or.inr hp.le)).differentiableAt.hasDerivAt
  convert! (hs.sub hvp).deriv using 1
  apply congrArg (fun f : ℝ → ℝ => deriv f t₀)
  funext t
  simp only [Finset.sum_apply,Pi.sub_apply,Function.comp_apply]

/-- Actual source-curve differentiation can be assembled over the whole
domain from the proved core increment, individual far sources, and exterior
projected-power estimates. Both conditional suprema are justified. -/
theorem global_transported_source_star_bound {n : ℕ} {Ω : Set Plane}
    {p q ρ σ ε m η A B D : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hρ : 0 < ρ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hηm : η ≤ m-2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ξ : Fin n → Plane) (δ : Fin n → ℝ) (hδ : ∀ i,0 < δ i)
    (hsep : ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (u v : Fin n → Plane → ℝ → ℝ) (U V : Plane → ℝ → ℝ)
    (hu : ∀ x ∈ Ω,∀ i,DifferentiableAt ℝ (u i x) 0)
    (hv : ∀ x ∈ Ω,∀ i,DifferentiableAt ℝ (v i x) 0)
    (hU : ∀ x ∈ Ω,DifferentiableAt ℝ (U x) 0)
    (hV : ∀ x ∈ Ω,DifferentiableAt ℝ (V x) 0)
    (hcore : ∀ x ∈ Ω,∀ i,x ∈ ball (ξ i) (3*ρ) →
      (|deriv (fun t => (V x t)^p-(max (v i x t) 0)^p) 0|+
        |deriv (fun t => (U x t)^q-(max (u i x t) 0)^q) 0|)/
        scaledBubbleWeight σ (δ i) (ξ i) x ≤ A*ε^η/p)
    (hfar : ∀ x ∈ Ω,∀ i,ρ ≤ ‖x-ξ i‖ →
      |deriv (fun t => (max (v i x t) 0)^p) 0|+
        |deriv (fun t => (max (u i x t) 0)^q) 0| ≤ B*ε^(m-2)/p)
    (hext : ∀ x ∈ Ω,(∀ i,ρ ≤ ‖x-ξ i‖) →
      |deriv (fun t => (V x t)^p) 0|+|deriv (fun t => (U x t)^q) 0| ≤ D*ε^η/p) :
    let w := residualWeight σ δ ξ
    let f := fun x => deriv (fun t => (∑ j,(max (v j x t) 0)^p)-(V x t)^p) 0
    let g := fun x => deriv (fun t => (∑ j,(max (u j x t) 0)^q)-(U x t)^q) 0
    BddAbove ((fun x => |f x|/w x) '' Ω) ∧
    BddAbove ((fun x => |g x|/w x) '' Ω) ∧
    starGauge Ω w f+starGauge Ω w g ≤ 2*(A+(n:ℝ)*B+D)*ε^η/p := by
  classical
  dsimp only
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgain : 0 ≤ ε^η/p := by positivity
  have hpow : ε^(m-2) ≤ ε^η := Real.rpow_le_rpow_of_exponent_ge hε hε1 hηm
  have htail (x : Plane) (hx : x ∈ Ω) (S : Finset (Fin n))
      (hd : ∀ j ∈ S,ρ ≤ ‖x-ξ j‖) :
      |∑ j ∈ S,deriv (fun t => (max (v j x t) 0)^p) 0|+
        |∑ j ∈ S,deriv (fun t => (max (u j x t) 0)^q) 0| ≤
          ((n:ℝ)*B)*ε^η/p := by
    have hh := paired_finite_sum_bound S
      (fun j => deriv (fun t => (max (v j x t) 0)^p) 0)
      (fun j => deriv (fun t => (max (u j x t) 0)^q) 0)
      (fun j hj => hfar x hx j (hd j hj))
    have hcard : (S.card:ℝ) ≤ (n:ℝ) := by
      have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
      exact_mod_cast hc
    calc
      _ ≤ (S.card:ℝ)*(B*ε^(m-2)/p) := hh
      _ ≤ (n:ℝ)*(B*ε^(m-2)/p) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (n:ℝ)*(B*ε^η/p) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hB) hp0.le) (by positivity)
      _ = _ := by ring
  have hbound (x : Plane) (hx : x ∈ Ω) :
      (|deriv (fun t => (∑ j,(max (v j x t) 0)^p)-(V x t)^p) 0|+
        |deriv (fun t => (∑ j,(max (u j x t) 0)^q)-(U x t)^q) 0|)/
        residualWeight σ δ ξ x ≤ (A+(n:ℝ)*B+D)*ε^η/p := by
    have hw := residualWeight_bounds σ δ ξ hδ x
    by_cases hc : ∃ i,x ∈ ball (ξ i) (3*ρ)
    · obtain ⟨i,hi⟩ := hc
      have ht := htail x hx (Finset.univ.erase i) (by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hxi : x ∈ ball (ξ i) (4*ρ) := by
          rw [mem_ball,dist_eq_norm] at hi ⊢
          linarith
        have hn : x ∉ ball (ξ j) (4*ρ) := fun hjx =>
          Set.disjoint_left.mp (hsep i j hji.symm) hxi hjx
        have hd : 4*ρ ≤ ‖x-ξ j‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
        linarith)
      have hsU := source_residual_deriv_split hp (hv x hx) (hV x hx) i
      have hsV := source_residual_deriv_split hq (hu x hx) (hU x hx) i
      have hb := weighted_pair_split hsU hsV hw.1 (scaledBubbleWeight_pos σ (hδ i) (ξ i) x)
        (hw.2 i) (by simpa only [abs_neg] using hcore x hx i hi) ht
      calc
        _ ≤ A*ε^η/p+((n:ℝ)*B)*ε^η/p := hb
        _ = (A+(n:ℝ)*B)*(ε^η/p) := by ring
        _ ≤ (A+(n:ℝ)*B+D)*(ε^η/p) :=
          mul_le_mul_of_nonneg_right (by linarith) hgain
        _ = _ := by ring
    · have hd (i : Fin n) : ρ ≤ ‖x-ξ i‖ := by
        have hn : x ∉ ball (ξ i) (3*ρ) := fun hi => hc ⟨i,hi⟩
        have hh : 3*ρ ≤ ‖x-ξ i‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
        linarith
      have ht := htail x hx Finset.univ (fun j _ => hd j)
      have hf := source_residual_deriv_sum hp (hv x hx) (hV x hx)
      have hg := source_residual_deriv_sum hq (hu x hx) (hU x hx)
      have hf' : deriv (fun t => (∑ j,(max (v j x t) 0)^p)-(V x t)^p) 0 =
          -deriv (fun t => (V x t)^p) 0+∑ j,deriv (fun t => (max (v j x t) 0)^p) 0 := by rw [hf]; ring
      have hg' : deriv (fun t => (∑ j,(max (u j x t) 0)^q)-(U x t)^q) 0 =
          -deriv (fun t => (U x t)^q) 0+∑ j,deriv (fun t => (max (u j x t) 0)^q) 0 := by rw [hg]; ring
      have hb := weighted_pair_split hf' hg' hw.1 (show (0:ℝ) < 1 by norm_num) hw.1
        (by simpa only [abs_neg,div_one] using hext x hx hd) ht
      calc
        _ ≤ D*ε^η/p+((n:ℝ)*B)*ε^η/p := hb
        _ = (D+(n:ℝ)*B)*(ε^η/p) := by ring
        _ ≤ (A+(n:ℝ)*B+D)*(ε^η/p) :=
          mul_le_mul_of_nonneg_right (by linarith) hgain
        _ = _ := by ring
  have hh := paired_starGauge_bound (show 0 ≤ (A+(n:ℝ)*B+D)*ε^η/p by positivity)
    (fun x _ => zero_lt_one.trans_le (residualWeight_bounds σ δ ξ hδ x).1) hbound
  refine ⟨hh.1,hh.2.1,?_⟩
  convert! hh.2.2 using 1
  ring

end RadialPower.Residual
