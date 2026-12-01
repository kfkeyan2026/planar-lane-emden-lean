import PaperNonlinearExteriorHolderProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen ProjectionWeak
open BoundaryGeometry.HolderGeometry DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

/-- Both actual corrected positive-part powers admit exponentially small
Holder extensions after the inner cutoff. No derivative of the correction
is used in taking these powers. -/
theorem actual_truncated_powered_fields_holder {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) (hα : 0 < α) (hα1 : α < 1) (hle : α ≤ α₀)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc)
    (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),∀c : Fin N × Fin 2 → ℝ,
      let a := (Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∃U V : BoundedHolderSpace (X:=closure Ω) (F:=ℝ) α,
        (∀x : closure Ω,U x=(max (finiteExteriorCutoff d.ξ r hr x*
          (d.sumU x+closedDatumExtension z.1 x)) 0)^(d.κ*d.p)) ∧
        (∀x : closure Ω,V x=(max (finiteExteriorCutoff d.ξ r hr x*
          (d.sumV x+closedDatumExtension z.2 x)) 0)^d.p) ∧
        ‖U‖+‖V‖ ≤ C*a := by
  obtain ⟨PB,B,hPB,hB,hbase⟩ := actual_truncated_background_holder hΩ hb hne hg
    hholder hα₀ hα₀1 hα hα1 hle hJ hk₀ hk (by linarith) hρ hH hr hrρ hK hinside hsep
  obtain ⟨PZ,Z,hPZ,hZ,hcor⟩ := actual_truncated_correction_holder hΩ hb hne hg
    hholder hα₀ hα₀1 hα hα1 hle hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hr hrρ
  obtain ⟨PT,hPT,ht⟩ := actual_concentration_contraction_threshold
    (M:=1) (D:=0) (C₀:=1) hk₀ hk hη (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨PP,A,hPP,hA,hpow⟩ := uniform_small_power_holder_pair_common
    (X:=closure Ω) (C:=B+Z) (H:=B+Z) (M:=1) (α:=(α:ℝ)) (k₁:=k₁)
    (by positivity) (by positivity) hk₀ (by norm_num)
  refine ⟨PB+PZ+PT+PP,4*A,by positivity,by positivity,?_⟩
  intro d hp z c a F hs hz hc
  obtain ⟨Ub,Vb,hUb,hVb,hnb⟩ := hbase d (by linarith)
  obtain ⟨Uz,Vz,hUz,hVz,hnz⟩ := hcor d (by linarith) z c hs hz hc
  have hp0 : 0 < d.p := by linarith [d.hp]
  have ha : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hat : a ≤ 1/d.p := by simpa only [one_mul] using (ht d.p d.κ (by linarith) d.hκ).2.1
  have hn : ‖Ub+Uz‖+‖Vb+Vz‖ ≤ (B+Z)/d.p := by
    have ht1 := add_le_add (norm_add_le Ub Uz) (norm_add_le Vb Vz)
    have ht2 := mul_le_mul_of_nonneg_left hat hZ.le
    calc
      _ ≤ B/d.p+Z*a := by linarith
      _ ≤ B/d.p+Z*(1/d.p) := add_le_add_right ht2 _
      _ = _ := by ring
  obtain ⟨hval,hhol⟩ := boundedHolder_pair_bounds (Ub+Uz) (Vb+Vz) hn
  have hn1 : (B+Z)/d.p ≤ B+Z := (div_le_iff₀ hp0).mpr (by
    have hh := mul_le_mul_of_nonneg_left d.hp.le (show 0 ≤ B+Z by positivity)
    simpa only [mul_one] using hh)
  obtain ⟨_hp2,_hq2,hh⟩ := hpow d.p d.κ (by linarith) d.hκ
  obtain ⟨hv,hH⟩ := hh (Ub+Uz) (Vb+Vz) hval (fun x y=>
    (hhol x y).trans (mul_le_mul_of_nonneg_right hn1 (Real.rpow_nonneg dist_nonneg _)))
  have hexp : Real.exp (-d.p) ≤ a := exp_neg_le_concentration_power hp0.le hk₀ d.hκ hη.le hη1.le
  let fu : E→ℝ := fun x=>(max (finiteExteriorCutoff d.ξ r hr x*
    (d.sumU x+closedDatumExtension z.1 x)) 0)^(d.κ*d.p)
  let fv : E→ℝ := fun x=>(max (finiteExteriorCutoff d.ξ r hr x*
    (d.sumV x+closedDatumExtension z.2 x)) 0)^d.p
  have hv' (x : E) (hx : x∈closure Ω) : |fu x|+|fv x| ≤ A*a := by
    have hh := hv ⟨x,hx⟩
    simp only [Pi.add_apply,hUb,hUz,hVb,hVz,←mul_add,neg_mul,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hexp hA.le)
  have hh' (x : E) (hx : x∈closure Ω) (y : E) (hy : y∈closure Ω) :
      |fu x-fu y|+|fv x-fv y| ≤ A*a*dist x y^(α:ℝ) := by
    have hh := hH ⟨x,hx⟩ ⟨y,hy⟩
    simp only [Pi.add_apply,hUb,hUz,hVb,hVz,←mul_add,neg_mul,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA.le)
      (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨U,hU,hUn⟩ := holder_data_of_pair_bound (mul_nonneg hA.le ha.le)
    (fun x hx=>(le_add_of_nonneg_right (abs_nonneg (fv x))).trans (hv' x hx))
    (fun x hx y hy=>(le_add_of_nonneg_right (abs_nonneg (fv x-fv y))).trans (hh' x hx y hy))
  obtain ⟨V,hV,hVn⟩ := holder_data_of_pair_bound (mul_nonneg hA.le ha.le)
    (fun x hx=>(le_add_of_nonneg_left (abs_nonneg (fu x))).trans (hv' x hx))
    (fun x hx y hy=>(le_add_of_nonneg_left (abs_nonneg (fu x-fu y))).trans (hh' x hx y hy))
  refine ⟨U,V,hU,hV,?_⟩
  calc
    _ ≤ 2*(A*a)+2*(A*a) := add_le_add hUn hVn
    _ = _ := by ring

end PlanarArxiv.Construction
