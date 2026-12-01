import PaperConstructionCorrectedCoreNormalization
import LinearActualAmplitudeLimits
import FiniteExpansionArgumentDecayUniform
import ResidualPhysicalPower

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual corrected core values retain the amplitude upper bound. The true
scaled nonlinear source and energy have an integrable radial majorant. -/
theorem actual_corrected_core_bounds {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr η M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hη : 0 < η) (hM : 0 < M)
    {K : Set (Fin N → E)} :
    ∃ P B C : ℝ, 0 < P ∧ 0 < B ∧ 0 < C ∧
      ∀ d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K, P ≤ d.p →
      ∀ z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),
      ‖z‖ ≤ M*(Real.exp (-(d.p*concentrationRate d.κ)))^η →
      ∀ i x, x ∈ ball (d.ξ i) (3*ρ) → x ∈ Ω →
        let L := d.p*concentrationRate d.κ+(d.z i).1
        let δ := Real.exp (-L)
        let U := d.sumU x+closedDatumExtension z.1 x
        let V := d.sumV x+closedDatumExtension z.2 x
        U ≤ amplitudeU d.p (d.κ*d.p) L+B/d.p ∧
        V ≤ amplitudeV d.p (d.κ*d.p) L+B/d.p ∧
        max U 0+max V 0 ≤ B ∧
        δ^2*d.p*((max V 0)^d.p+(max U 0)^(d.κ*d.p)) ≤
          C*(1+δ⁻¹*‖x-d.ξ i‖)^(-m) ∧
        δ^2*d.p*((max V 0)^(d.p+1)+(max U 0)^(d.κ*d.p+1)) ≤
          C*(1+δ⁻¹*‖x-d.ξ i‖)^(-m) := by
  obtain ⟨D,hD,hnorm⟩ := actual_corrected_normalized_core_data
    (K := K) hΩ hb hgraph hk₀ hk hρ hH hCg hCr hm hη hM
  obtain ⟨P₀,hP₀,hamp⟩ := actual_amplitudes_uniform_limit hk₀ hk hH 1 (by norm_num)
  obtain ⟨P₁,hP₁,hshift⟩ := hJ.uniform_shift hk₀ hk hH
  obtain ⟨P₂,T,hP₂,hT,hdec⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 0 hD.le
  let F : ℝ := Real.exp 1+1
  let J : ℝ := F*(|u|+D)*(1+1/k₀)
  let B : ℝ := 2*(F+J)+1
  let C : ℝ := F*(1+1/k₀)*T*(B+1)
  have hF : 0 < F := by dsimp [F]; positivity
  have hJ0 : 0 < J := by dsimp [J]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨P₀+P₁+P₂,B,C,by positivity,hB,hC,?_⟩
  intro d hpP z hz i x hx hxΩ L δ U V
  have hp₀ : P₀ ≤ d.p := by linarith
  have hp₁ : P₁ ≤ d.p := by linarith
  have hp₂ : P₂ ≤ d.p := by linarith
  obtain ⟨hp2,hq2,hamp'⟩ := hamp d.p d.κ (d.z i).1 hp₀ d.hκ (d.hz i).1
  have hp : 0 < d.p := by linarith
  have hκ : 0 < d.κ := hk₀.trans_le d.hκ.1
  have hq : 0 < d.κ*d.p := by positivity
  let A := amplitudeU d.p (d.κ*d.p) L
  let Bv := amplitudeV d.p (d.κ*d.p) L
  have hA : 0 < A := Real.exp_pos _
  have hBv : 0 < Bv := Real.exp_pos _
  have heU : Real.exp (1/(1+d.κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have heV : Real.exp (d.κ/(1+d.κ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hAF : A ≤ F := by dsimp [A,L,F]; linarith [le_abs_self (A-Real.exp (1/(1+d.κ))),abs_nonneg (Bv-Real.exp (d.κ/(1+d.κ)))]
  have hBF : Bv ≤ F := by dsimp [Bv,L,F]; linarith [le_abs_self (Bv-Real.exp (d.κ/(1+d.κ))),abs_nonneg (A-Real.exp (1/(1+d.κ)))]
  let r := δ⁻¹*‖x-d.ξ i‖
  have hr : 0 ≤ r := by dsimp [r,δ]; positivity
  let sol := matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  let eU := actualNormalizedU hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RU i x+
    (d.κ*d.p/A)*closedDatumExtension z.1 x
  let eV := actualNormalizedV hΩ hb hgraph d.p d.κ d.hp d.hq d.ξ d.z d.RV i x+
    (d.p/Bv)*closedDatumExtension z.2 x
  have hn := hnorm d hp2 hq2 z hz i x hx hxΩ
  change |eU|+|eV| ≤ D ∧ U=(A/(d.κ*d.p))*(d.κ*d.p+sol.u r+eU) ∧
    V=(Bv/d.p)*(d.p+sol.v r+eV) at hn
  have heu : |eU| ≤ D := by linarith [abs_nonneg eV]
  have hev : |eV| ≤ D := by linarith [abs_nonneg eU]
  have hs := hshift d.p d.κ (d.z i).2 hp₁ d.hκ (d.hz i).2
  have hcentral := sol.central_bounds r hr
  have hargU : sol.u r+eU ≤ |u|+D := by linarith [hs.2,le_abs_self u,le_abs_self eU]
  have hargV : sol.v r+eV ≤ |u|+D := by linarith [le_abs_self eV,abs_nonneg u]
  have hcoefU : A/d.κ ≤ F*(1+1/k₀) := by
    calc
      A/d.κ ≤ A/k₀ := div_le_div_of_nonneg_left hA.le hk₀ d.hκ.1
      _ ≤ F/k₀ := div_le_div_of_nonneg_right hAF hk₀.le
      _ ≤ F*(1+1/k₀) := by rw [mul_add,mul_one,mul_one_div]; linarith
  have hcoefV : Bv ≤ F*(1+1/k₀) := hBF.trans (by rw [mul_add,mul_one,mul_one_div]; linarith [div_nonneg hF.le hk₀.le])
  have hupperU : U ≤ A+J/d.p := by
    rw [hn.2.1]
    calc
      _ = A+(A/d.κ)*(sol.u r+eU)/d.p := by field_simp; ring
      _ ≤ A+(F*(1+1/k₀))*(|u|+D)/d.p :=
        add_le_add_right (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hargU (div_nonneg hA.le hκ.le)).trans (mul_le_mul_of_nonneg_right hcoefU (by positivity))) hp.le) _
      _ = _ := by dsimp [J]; ring
  have hupperV : V ≤ Bv+J/d.p := by
    rw [hn.2.2]
    calc
      _ = Bv+Bv*(sol.v r+eV)/d.p := by field_simp; ring
      _ ≤ Bv+(F*(1+1/k₀))*(|u|+D)/d.p :=
        add_le_add_right (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hargV hBv.le).trans (mul_le_mul_of_nonneg_right hcoefV (by positivity))) hp.le) _
      _ = _ := by dsimp [J]; ring
  have hJB : J ≤ B := by dsimp [B]; linarith
  have hJBp : J/d.p ≤ J := (div_le_self hJ0.le (by linarith))
  have hUV : max U 0+max V 0 ≤ B := by
    have hUmax : max U 0 ≤ F+J := max_le (by linarith) (by positivity)
    have hVmax : max V 0 ≤ F+J := max_le (by linarith) (by positivity)
    dsimp [B]
    linarith
  have hdec' := (hdec d.p d.κ _ hp₂ d.hκ hs).2.2.2.2.2.2 sol 0 le_rfl r hr eV eU hev heu
  simp only [iteratedDeriv_zero,abs_of_nonneg (powerSource_nonneg _ _)] at hdec'
  have hfac := actual_physical_power_factors d.hp d.hq L (sol.v r+eV) (sol.u r+eU)
  change (max ((Bv/d.p)*(d.p+(sol.v r+eV))) 0)^d.p=A/((d.κ*d.p)*δ^2)*powerSource d.p (sol.v r+eV) ∧
    (max ((A/(d.κ*d.p))*(d.κ*d.p+(sol.u r+eU))) 0)^(d.κ*d.p)=Bv/(d.p*δ^2)*powerSource (d.κ*d.p) (sol.u r+eU) ∧ _ at hfac
  have hid : δ^2*d.p*((max V 0)^d.p+(max U 0)^(d.κ*d.p))=
      (A/d.κ)*powerSource d.p (sol.v r+eV)+Bv*powerSource (d.κ*d.p) (sol.u r+eU) := by
    rw [hn.2.1,hn.2.2]
    simp only [add_assoc] at hfac ⊢
    rw [hfac.1,hfac.2.1]
    dsimp [δ]
    field_simp
  let Z := F*(1+1/k₀)*T
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have htail : 0 ≤ (1+r)^(-m) := Real.rpow_nonneg (by positivity) _
  have hsource : δ^2*d.p*((max V 0)^d.p+(max U 0)^(d.κ*d.p)) ≤ Z*(1+r)^(-m) := by
    rw [hid]
    calc
      _ ≤ (F*(1+1/k₀))*(powerSource d.p (sol.v r+eV)+powerSource (d.κ*d.p) (sol.u r+eU)) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoefU (powerSource_nonneg d.p (sol.v r+eV)),
          mul_le_mul_of_nonneg_right hcoefV (powerSource_nonneg (d.κ*d.p) (sol.u r+eU))]
      _ ≤ (F*(1+1/k₀))*(T*(1+r)^(-m)) := mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ = _ := by dsimp [Z]; ring
  have henergy : δ^2*d.p*((max V 0)^(d.p+1)+(max U 0)^(d.κ*d.p+1)) ≤ (Z*B)*(1+r)^(-m) := by
    rw [Real.rpow_add_one' (le_max_right V 0) (by linarith : d.p+1≠0),
      Real.rpow_add_one' (le_max_right U 0) (by linarith : d.κ*d.p+1≠0)]
    have hvp : 0 ≤ (max V 0)^d.p := Real.rpow_nonneg (le_max_right _ _) _
    have hup : 0 ≤ (max U 0)^(d.κ*d.p) := Real.rpow_nonneg (le_max_right _ _) _
    have hh : (max V 0)^d.p*max V 0+(max U 0)^(d.κ*d.p)*max U 0 ≤
        ((max V 0)^d.p+(max U 0)^(d.κ*d.p))*B := by
      nlinarith [mul_le_mul_of_nonneg_left hUV hvp,mul_le_mul_of_nonneg_left hUV hup,
        mul_nonneg hvp (le_max_right U 0),mul_nonneg hup (le_max_right V 0)]
    calc
      _ ≤ δ^2*d.p*(((max V 0)^d.p+(max U 0)^(d.κ*d.p))*B) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (δ^2*d.p*((max V 0)^d.p+(max U 0)^(d.κ*d.p)))*B := by ring
      _ ≤ (Z*(1+r)^(-m))*B := mul_le_mul_of_nonneg_right hsource hB.le
      _ = _ := by ring
  refine ⟨hupperU.trans (add_le_add_right (div_le_div_of_nonneg_right hJB hp.le) _),
    hupperV.trans (add_le_add_right (div_le_div_of_nonneg_right hJB hp.le) _),hUV,?_,?_⟩
  · exact hsource.trans (mul_le_mul_of_nonneg_right (by dsimp [C,Z]; nlinarith) htail)
  · exact henergy.trans (mul_le_mul_of_nonneg_right (by dsimp [C,Z]; nlinarith) htail)

end PlanarArxiv.Construction
