import ReducedHarmonicFirstJetTaylor
import ProjectionPhysicalFourthRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open ProjectionCell ProjectionSpatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- True second spatial jets of the finite physical tail minus its harmonic
remainder. The harmonic Hessian estimate is derived from its value bound. -/
theorem uniform_actual_far_remainder_two_jets
    {k₀ k₁ m l u d R M r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hd : 0 < d) (hM : 0 ≤ M) (hr : 0 < r) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s ell:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤M →
      ∀a:PowerSolution p (κ*p) s,∀ξ:E,∀Ω:Set E,∀RU RV:E→ℝ,∀Cr:ℝ,0≤Cr →
      HarmonicOnNhd RU Ω → HarmonicOnNhd RV Ω →
      (∀y∈Ω,|RU y|+|RV y|≤Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
      ∀x:E,ball x r⊆Ω → d≤‖x-ξ‖ → ‖x-ξ‖≤R →
        ContDiffAt ℝ 2 (fun y=>physicalRemainderU a ell ξ y-RU y) x ∧
        ContDiffAt ℝ 2 (fun y=>physicalRemainderV a ell ξ y-RV y) x ∧
        ∀n:ℕ,n≤2 →
          ‖iteratedFDeriv ℝ n (fun y=>physicalRemainderU a ell ξ y-RU y) x‖+
          ‖iteratedFDeriv ℝ n (fun y=>physicalRemainderV a ell ξ y-RV y) x‖≤
          C*(1+Cr)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,A,hP,hA,hraw⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hM
  obtain ⟨B,hB,harm⟩ := harmonic_interior_two_jets hr
  refine ⟨P,A+2*B,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell a ξ Ω RU RV Cr hCr hRU hRV hbound x hx hdx hxR
  obtain ⟨hp2,_hq2,_hst,hjets⟩ := hraw p κ s ell hp hκ hs hell
  have hp0 : 0<p := by linarith
  let e := (Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have he : 0≤e := by dsimp [e]; positivity
  have hU := harm Ω RU (Cr*e) (mul_nonneg hCr he) hRU
    (fun y hy=>(le_add_of_nonneg_right (abs_nonneg _)).trans (by
      simpa only [e,mul_div_assoc] using hbound y hy)) x hx
  have hV := harm Ω RV (Cr*e) (mul_nonneg hCr he) hRV
    (fun y hy=>(le_add_of_nonneg_left (abs_nonneg _)).trans (by
      simpa only [e,mul_div_assoc] using hbound y hy)) x hx
  have ht := hjets a ξ x hdx hxR
  change ContDiffAt ℝ 4 (physicalRemainderU a ell ξ) x ∧
    ContDiffAt ℝ 4 (physicalRemainderV a ell ξ) x ∧
    ∀n:ℕ,n≤4 → ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
      ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖≤
      A*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p at ht
  refine ⟨(ht.1.of_le (by norm_num)).sub hU.1,(ht.2.1.of_le (by norm_num)).sub hV.1,?_⟩
  intro n hn
  have hn2 : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
  have hn4 : (n:ℕ∞ω)≤4 := by exact_mod_cast (show n≤4 by omega)
  rw [fun_iteratedFDeriv_sub_apply (ht.1.of_le hn4) (hU.1.of_le hn2),
    fun_iteratedFDeriv_sub_apply (ht.2.1.of_le hn4) (hV.1.of_le hn2)]
  have htB := ht.2.2 n (by omega)
  have hUB := hU.2 n hn
  have hVB := hV.2 n hn
  have hbnd : A*e+2*B*(Cr*e)≤(A+2*B)*(1+Cr)*e := by
    nlinarith [mul_nonneg hA.le hCr,mul_nonneg (mul_nonneg hA.le hCr) he,
      mul_nonneg hB.le he]
  calc
    _≤A*e+2*B*(Cr*e) := by
      have hnu := norm_sub_le (iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x)
        (iteratedFDeriv ℝ n RU x)
      have hnv := norm_sub_le (iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x)
        (iteratedFDeriv ℝ n RV x)
      have htB' : ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
          ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖≤A*e := by
        simpa only [e,mul_div_assoc] using htB
      nlinarith
    _≤(A+2*B)*(1+Cr)*e := hbnd
    _=_ := by dsimp [e]; ring

end RadialPower.ReducedEquations
