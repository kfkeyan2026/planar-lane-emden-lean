import FiniteTailUniformParameterJets
import FiniteTailOriginalTransportIntegrated
import FiniteExpansionActualCoefficientExpansion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Filter MeasureTheory RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

open TailOriginalCoordinates

def originalValueTailU (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ := finiteValueTailU (originalToReciprocal z) r
def originalValueTailV (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ := finiteValueTailV (originalToReciprocal z) r
def originalRadialTailU (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ := finiteRadialTailU (originalToReciprocal z) r
def originalRadialTailV (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ := finiteRadialTailV (originalToReciprocal z) r

/-- The original-coordinate maps are exactly the stated finite-IVP
remainders, including the genuine radial derivative. -/
theorem original_tail_maps_eq_actual (p κ s : ℝ) (hp : 1 < p) (hq : 1 < κ*p) :
    let a := globalPowerSolution p (κ*p) s hp hq
    ∀ r : ℝ,
      originalValueTailU (p,(κ,s)) r=a.u r+massA a*Real.log r-tailC a ∧
      originalValueTailV (p,(κ,s)) r=a.v r+massB a*Real.log r-tailD a ∧
      originalRadialTailU (p,(κ,s)) r=deriv a.u r+massA a/r ∧
      originalRadialTailV (p,(κ,s)) r=deriv a.v r+massB a/r := by
  let a := globalPowerSolution p (κ*p) s hp hq
  have hp' : 1 < 1/(1/p) := by simpa using hp
  have hq' : 1 < κ/(1/p) := by simpa [div_div] using hq
  have ht (x y : ℝ) (hx : x=p) (hy : y=κ*p) (hx1 : 1<x) (hy1 : 1<y) (r : ℝ) :
      ((globalPowerSolution x y s hx1 hy1).u r,(globalPowerSolution x y s hx1 hy1).v r)=
        (a.u r,a.v r) := by
    subst x
    subst y
    rfl
  have hprofile (r : ℝ) : finiteProfileMap (1/p) κ s r=(a.u r,a.v r) :=
    (finiteProfileMap_eq (1/p) κ s r hp' hq').trans
      (ht _ _ (by simp) (by simp) hp' hq' r)
  have hcoeff := finiteCoefficientMap_eq_power_named p κ s hp hq
  dsimp only
  intro r
  simp only [originalValueTailU,originalValueTailV,originalRadialTailU,originalRadialTailV,
    originalToReciprocal,finiteValueTailU,finiteValueTailV,finiteRadialTailU,finiteRadialTailV]
  simp_rw [←one_div p,hprofile,hcoeff]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- All mixed derivatives in the original p,kappa,s parameters have
common finite-order far-field bounds on the same original closed J. -/
theorem ExpansionParameterInterval.uniform_original_tail_parameter_jets
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (N : ℕ) :
    ∃ P C : ℝ, 1 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ r ≥ 1,
      ContDiffAt ℝ N (fun y => originalValueTailU y r) (p,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => originalValueTailV y r) (p,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => originalRadialTailU y r) (p,(κ,s)) ∧
      ContDiffAt ℝ N (fun y => originalRadialTailV y r) (p,(κ,s)) ∧
      ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => originalValueTailU y r) (p,(κ,s))‖+
        ‖iteratedFDeriv ℝ n (fun y => originalValueTailV y r) (p,(κ,s))‖ ≤ C*r^(2-m) ∧
      ‖iteratedFDeriv ℝ n (fun y => originalRadialTailU y r) (p,(κ,s))‖+
        ‖iteratedFDeriv ℝ n (fun y => originalRadialTailV y r) (p,(κ,s))‖ ≤ C*r^(1-m) := by
  obtain ⟨δ,D,hδ,hD,hrec⟩ := hJ.uniform_tail_parameter_jets hk₀ hk hm N
  obtain ⟨P,hP,hcut⟩ := expansion_uniform_power_cutoff hk₀ hδ l
  obtain ⟨K,hK,htransport⟩ := original_parameter_jet_transport (E := ℝ) N
  refine ⟨max P 2,2*K*D,lt_of_lt_of_le (by norm_num) (le_max_right _ _),by positivity,?_⟩
  intro p κ s hp hκ hs
  have hpP : P ≤ p := (le_max_left P 2).trans hp
  have hp2 : 2 ≤ p := (le_max_right P 2).trans hp
  have hp0 : 0 < p := by linarith
  obtain ⟨hp1,hq1,hρδ,_hqδ,hstart⟩ := hcut p κ s hpP hκ.1 hs.1
  have hh := hrec κ hκ s hs (1/p) ⟨one_div_pos.mpr hp0,hρδ⟩
  refine ⟨hp1,hq1,hstart,?_⟩
  intro r hr
  obtain ⟨hu,hv,hdu,hdv,hb⟩ := hh.2.2.2 r hr
  have hpoint : originalToReciprocal (p,(κ,s))=(1/p,(κ,s)) := by simp [originalToReciprocal,one_div]
  have hA : 0 ≤ D*r^(2-m) := mul_nonneg hD.le (Real.rpow_nonneg (zero_le_one.trans hr) _)
  have hB : 0 ≤ D*r^(1-m) := mul_nonneg hD.le (Real.rpow_nonneg (zero_le_one.trans hr) _)
  have hU := htransport (fun y => finiteValueTailU y r) (p,(κ,s)) (by linarith)
    (by simpa only [hpoint] using hu) (D*r^(2-m)) hA (by
      intro n hn
      rw [hpoint]
      have he := (hb n hn).1
      linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteValueTailV y r) (1/p,(κ,s)))])
  have hV := htransport (fun y => finiteValueTailV y r) (p,(κ,s)) (by linarith)
    (by simpa only [hpoint] using hv) (D*r^(2-m)) hA (by
      intro n hn
      rw [hpoint]
      have he := (hb n hn).1
      linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteValueTailU y r) (1/p,(κ,s)))])
  have hDU := htransport (fun y => finiteRadialTailU y r) (p,(κ,s)) (by linarith)
    (by simpa only [hpoint] using hdu) (D*r^(1-m)) hB (by
      intro n hn
      rw [hpoint]
      have he := (hb n hn).2
      linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteRadialTailV y r) (1/p,(κ,s)))])
  have hDV := htransport (fun y => finiteRadialTailV y r) (p,(κ,s)) (by linarith)
    (by simpa only [hpoint] using hdv) (D*r^(1-m)) hB (by
      intro n hn
      rw [hpoint]
      have he := (hb n hn).2
      linarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => finiteRadialTailU y r) (1/p,(κ,s)))])
  refine ⟨hU.1,hV.1,hDU.1,hDV.1,?_⟩
  intro n hn
  constructor
  · have h₁ := hU.2 n hn
    have h₂ := hV.2 n hn
    change ‖iteratedFDeriv ℝ n (fun y => originalValueTailU y r) (p,(κ,s))‖ ≤ K*(D*r^(2-m)) at h₁
    change ‖iteratedFDeriv ℝ n (fun y => originalValueTailV y r) (p,(κ,s))‖ ≤ K*(D*r^(2-m)) at h₂
    nlinarith
  · have h₁ := hDU.2 n hn
    have h₂ := hDV.2 n hn
    change ‖iteratedFDeriv ℝ n (fun y => originalRadialTailU y r) (p,(κ,s))‖ ≤ K*(D*r^(1-m)) at h₁
    change ‖iteratedFDeriv ℝ n (fun y => originalRadialTailV y r) (p,(κ,s))‖ ≤ K*(D*r^(1-m)) at h₂
    nlinarith

end RadialPower

#print axioms RadialPower.original_tail_maps_eq_actual
#print axioms RadialPower.ExpansionParameterInterval.uniform_original_tail_parameter_jets
