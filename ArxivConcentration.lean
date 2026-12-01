import Mathlib

/- Consequences of the paper's Green and Pohozaev estimates. Every input
   supplied by the analysis is an explicit hypothesis of the statement. -/
set_option autoImplicit false
namespace PlanarArxiv
open Filter Finset
open scoped Topology BigOperators

noncomputable def P (p q : ℝ) : ℝ := 2*p*q/(p+q)
noncomputable def sigma (p q : ℝ) : ℝ := 1/(p+1)+1/(q+1)
noncomputable def atomMass : ℝ := 8*Real.pi*Real.exp 1

theorem atomMass_pos : 0 < atomMass := by unfold atomMass; positivity

/-- The normalization in the conformal Pohozaev estimate, for real exponents. -/
theorem normalized_sigma_le_two {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    P p q * sigma p q ≤ 2 := by
  unfold P sigma
  field_simp
  nlinarith [sq_nonneg p,sq_nonneg q]

/-- Proposition 2.12, from the two integral estimates supplied by its PDE proof. -/
theorem conformal_energy_bound {p q energy M N α β C : ℝ}
    (hp : 0<p) (hq : 0<q) (hE : 0<energy)
    (hM : 0≤M) (hN : 0≤N) (hC : 0≤C)
    (hpeak : energy^2 ≤ M*N*(α*β))
    (hflux : α*β ≤ C*sigma p q*energy) :
    P p q*energy ≤ 2*C*M*N := by
  have hP : 0 ≤ P p q := by unfold P; positivity
  have h := hpeak.trans (mul_le_mul_of_nonneg_left hflux (mul_nonneg hM hN))
  have h1 : energy ≤ M*N*(C*sigma p q) := by
    apply (mul_le_mul_iff_left₀ hE).mp
    nlinarith only [h]
  calc
    P p q*energy ≤ P p q*(M*N*(C*sigma p q)) := mul_le_mul_of_nonneg_left h1 hP
    _ = (P p q*sigma p q)*(C*M*N) := by ring
    _ ≤ 2*(C*M*N) := mul_le_mul_of_nonneg_right (normalized_sigma_le_two hp hq) (by positivity)
    _ = _ := by ring

/-- A nonempty atomic limit with each mass at least 8πe has one atom below 16πe. -/
theorem single_peak_below_threshold {k : ℕ} (hk : 0<k) (θ : Fin k → ℝ)
    (hm : ∀ i, atomMass ≤ θ i) (ht : ∑ i, θ i < 2*atomMass) : k=1 := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  have hle : (k : ℝ)*atomMass ≤ ∑ i, θ i := by simpa using hs
  by_contra h
  have hk2 : 2≤k := by omega
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk2
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hkR atomMass_pos.le)) (hle.trans_lt ht)

/-- Multiplying the rescaled, comparable-ratio mass by P/p removes the ratio. -/
theorem normalized_peak_mass {p κ : ℝ} (hp : 0<p) (hκ : 0<κ) :
    (P p (κ*p)/p) * (2*Real.pi*Real.exp 1*(2*(1+1/κ))) = atomMass := by
  unfold P atomMass
  field_simp
  ring

/-- Positive endpoint mass permits cancellation in the weighted balance relation. -/
theorem endpoint_weights {γ η θ : ℝ} (hθ : 0<θ) (hη : η=θ)
    (hbalance : γ*η=8*Real.pi*θ) : γ=8*Real.pi ∧ η=θ := by
  subst η
  exact ⟨mul_right_cancel₀ hθ.ne' hbalance,rfl⟩

/-- For an actual limiting source pair the product and mass ratio fix both slopes. -/
theorem matching_slopes {a b κ : ℝ} (hb : 0<b) (hκ : 0<κ)
    (hprod : a*b=2*(a+b)) (hratio : a/b=κ) :
    a=2*(1+κ) ∧ b=2*(1+1/κ) := by
  have h := (div_eq_iff hb.ne').mp hratio
  have ha : a=2*(1+κ) := by
    exact mul_right_cancel₀ hb.ne' (show a*b=2*(1+κ)*b by nlinarith only [h,hprod])
  refine ⟨ha,?_⟩
  field_simp
  linarith

/-- Positive and negative exponent corrections reconstruct the exact matching pair. -/
theorem matching_constants {a b da db ju jv : ℝ} (hb : b≠0) (hd : a*db-b*da≠0) :
    let d := a*db-b*da
    let Λ := (ju*db-jv*da)/d
    let T := b*(a*jv-b*ju)/d
    (a*Λ+(da/b)*T=ju ∧ b*Λ+(db/b)*T=jv) ∧
      ∀ l t : ℝ, a*l+(da/b)*t=ju → b*l+(db/b)*t=jv → l=Λ ∧ t=T := by
  dsimp
  generalize he : a*db-b*da = det at *
  constructor
  · constructor <;> field_simp [hd,hb] <;> rw [← he] <;> ring
  · intro l t hu hv
    rw [←hu,←hv]
    constructor <;> field_simp [hd,hb] <;> rw [← he] <;> ring

/-- The sharp negative logarithmic correction implies a positive energy deficit.
    G is the actual normalized energy, once its logarithmic estimate is proved. -/
theorem deficit_from_log_upper {G x : ℝ} (hG : 0<G) (hx : 0≤x) (hx1 : x≤1)
    (hlog : Real.log (G/atomMass) ≤ -x) :
    atomMass*x/2 ≤ atomMass-G := by
  have hrat : G/atomMass ≤ Real.exp (-x) := by
    simpa [Real.exp_log (div_pos hG atomMass_pos)] using Real.exp_le_exp.mpr hlog
  have hpos : 0 < 1+x := by linarith
  have hsmall : Real.exp (-x) ≤ (1+x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp x])
  have hlin : (1+x)⁻¹ ≤ 1-x/2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have := (div_le_iff₀ atomMass_pos).mp (hrat.trans (hsmall.trans hlin))
  linarith

/-- The limiting gap inequality forces Robin minimality at vanishing gap. -/
theorem minimum_of_vanishing_gap {X : Type*} (R : X → ℝ) (a b : X)
    (hb : ∀ y, R b≤R y)
    (hgap : 64*Real.pi^2*Real.exp 1*(R a-R b) ≤ 0) :
    ∀ y, R a≤R y := by
  have hc : 0 < 64*Real.pi^2*Real.exp 1 := by positivity
  have h := nonpos_of_mul_nonpos_right hgap hc
  exact fun y => (sub_nonpos.mp h).trans (hb y)

end PlanarArxiv
