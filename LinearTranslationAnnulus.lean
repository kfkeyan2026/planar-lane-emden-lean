import LinearTranslationAnnulusTools
import LinearTranslationJetTransfer
import LinearPhysicalTranslationIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial LinearInverse
local notation "Plane" => RadialLaplacian.Plane

/-- The actual physical first and second jets are O(1/p) on every fixed
physical annulus. Large additive constants are differentiated away. -/
theorem actual_physical_cells_positive_jets {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
    2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s, ∀ ξ x : Plane,
    d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R → ∀ n : ℕ, 1 ≤ n → n ≤ 2 →
    let L := p*concentrationRate κ+ell
    let δ := Real.exp (-L)
    ‖iteratedFDeriv ℝ n (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u) x‖+
    ‖iteratedFDeriv ℝ n (physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v) x‖ ≤ C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hrem⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₁,D,F,hP₁,_hD,hF,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  obtain ⟨P₂,M,hP₂,hM,hmass⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨K,hK,hlog⟩ := translated_log_jets_on_annulus (R:=R) hd
  refine ⟨max P₀ (max P₁ P₂),F*M*K+C₀,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hp
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  obtain ⟨hp2,hq2,_,hr⟩ := hrem p κ s ell hp₀ hκ hs hell
  obtain ⟨_,_,hA,hB,_,_,hAF,hBF⟩ := hamp p κ (concentrationRate κ) ell hp₁ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  obtain ⟨_,_,_,hMactual⟩ := hmass p κ s hp₂ hκ hs
  refine ⟨hp2,hq2,?_⟩
  intro a ξ x hdx hxR n hn hn2
  dsimp only
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < κ*p := by linarith
  have hn4 : (n : ℕ∞ω) ≤ 4 := by exact_mod_cast (show n≤4 by omega)
  have hn3 : (n : ℕ∞ω) ≤ 3 := by exact_mod_cast (show n≤3 by omega)
  obtain ⟨hRU,hRV,hRjets⟩ := hr a ξ x hdx hxR
  obtain ⟨hlogC,hlogK⟩ := hlog ξ x hdx hxR
  obtain ⟨hma,hmb,hab,_⟩ := hMactual a
  have hxne : x ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hdx))
  have hU := physical_cell_positive_jet_bound (w:=a.u) (A:=amplitudeU p (κ*p) (p*concentrationRate κ+ell))
    (q:=κ*p) (b:=massA a) (c:=tailC a) (Real.exp_pos (-(p*concentrationRate κ+ell))) ξ x hxne
    (by omega : 0<n) (hlogC.of_le hn3) (hRU.of_le hn4)
  have hV := physical_cell_positive_jet_bound (w:=a.v) (A:=amplitudeV p (κ*p) (p*concentrationRate κ+ell))
    (q:=p) (b:=massB a) (c:=tailD a) (Real.exp_pos (-(p*concentrationRate κ+ell))) ξ x hxne
    (by omega : 0<n) (hlogC.of_le hn3) (hRV.of_le hn4)
  rw [abs_of_nonneg (mul_nonneg (div_pos hA hq0).le hma)] at hU
  rw [abs_of_nonneg (mul_nonneg (div_pos hB hp0).le hmb)] at hV
  have hcu := mul_le_mul_of_nonneg_right hAF hma
  have hcv := mul_le_mul_of_nonneg_right hBF hmb
  have hlu := mul_le_mul hcu (hlogK n hn2) (norm_nonneg _) (by positivity : 0 ≤ (F/p)*massA a)
  have hlv := mul_le_mul hcv (hlogK n hn2) (norm_nonneg _) (by positivity : 0 ≤ (F/p)*massB a)
  have hmK : (F/p)*(massA a+massB a)*K ≤ (F/p)*M*K :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by positivity)) (by linarith)
  have hlam : 0 < concentrationRate κ :=
    (concentrationRate_compact_bounds hk₀ hκ).1.trans_le (concentrationRate_compact_bounds hk₀ hκ).2.1
  have heps : Real.exp (-(p*concentrationRate κ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : (Real.exp (-(p*concentrationRate κ)))^(m-2) ≤ 1 :=
    Real.rpow_le_one (Real.exp_pos _).le heps (by linarith)
  have hrr := hRjets n (by omega)
  have hrbound : C₀*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p ≤ C₀/p :=
    div_le_div_of_nonneg_right (by nlinarith) hp0.le
  change ‖iteratedFDeriv ℝ n (fun y : Plane => (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/(κ*p)) *
      (κ*p+a.u ((Real.exp (-(p*concentrationRate κ+ell)))⁻¹*‖y-ξ‖))) x‖ +
    ‖iteratedFDeriv ℝ n (fun y : Plane => (amplitudeV p (κ*p) (p*concentrationRate κ+ell)/p) *
      (p+a.v ((Real.exp (-(p*concentrationRate κ+ell)))⁻¹*‖y-ξ‖))) x‖ ≤ _
  calc
    _ ≤ (F/p)*M*K+C₀/p := by nlinarith [hrr.trans hrbound]
    _ = (F*M*K+C₀)/p := by ring

/-- Both actual translations and their first spatial derivatives are uniformly
O(epsilon) on a fixed physical annulus. The same constants precede every
physical centre, exponent, central datum and unit testing direction. -/
theorem actual_physical_translations_annulus {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
    2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s, ∀ ξ x e : Plane,
    ‖e‖ ≤ 1 → d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
    let L := p*concentrationRate κ+ell
    let δ := Real.exp (-L)
    let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
    let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
    let Tu := fun y => (p*δ)*fderiv ℝ U y e
    let Tv := fun y => (p*δ)*fderiv ℝ V y e
    |Tu x|+|Tv x|+‖fderiv ℝ Tu x‖+‖fderiv ℝ Tv x‖ ≤
      C*Real.exp (-(p*concentrationRate κ)) := by
  obtain ⟨P,C,hP,hC,hjets⟩ := actual_physical_cells_positive_jets (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,2*C*Real.exp E,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,hj⟩ := hjets p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a ξ x e he hdx hxR
  dsimp only
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
  let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := Real.exp_pos _
  have hC3 := actual_physical_cells_C3 a hp2 hq2 (amplitudeU p (κ*p) L)
    (amplitudeV p (κ*p) L) hδ ξ
  have hU3 : ContDiffAt ℝ 3 U x := hC3.1.contDiffAt
  have hV3 : ContDiffAt ℝ 3 V x := hC3.2.contDiffAt
  have hU := scaled_directional_derivative_bound (c:=p*δ) hU3 (by positivity) he
  have hV := scaled_directional_derivative_bound (c:=p*δ) hV3 (by positivity) he
  have h1 : ‖iteratedFDeriv ℝ 1 U x‖+‖iteratedFDeriv ℝ 1 V x‖ ≤ C/p :=
    hj a ξ x hdx hxR 1 (by omega) (by omega)
  have h2 : ‖iteratedFDeriv ℝ 2 U x‖+‖iteratedFDeriv ℝ 2 V x‖ ≤ C/p :=
    hj a ξ x hdx hxR 2 (by omega) (by omega)
  have hscale : δ ≤ Real.exp E*Real.exp (-(p*concentrationRate κ)) :=
    (physical_scale_ratio (p:=p) (lam:=concentrationRate κ) hell).2
  change |(p*δ)*fderiv ℝ U x e|+|(p*δ)*fderiv ℝ V x e|+
    ‖fderiv ℝ (fun y => (p*δ)*fderiv ℝ U y e) x‖+
    ‖fderiv ℝ (fun y => (p*δ)*fderiv ℝ V y e) x‖ ≤ _
  calc
    _ ≤ (p*δ)*(2*(C/p)) := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0≤p*δ)]
    _ = 2*C*δ := by field_simp
    _ ≤ (2*C*Real.exp E)*Real.exp (-(p*concentrationRate κ)) := by nlinarith

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.actual_physical_cells_positive_jets
#print axioms RadialPower.ProjectedLinear.actual_physical_translations_annulus
