import FiniteExpansionQuantitativeEvenTaylor
import FiniteExpansionSourceJetEnvelopes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

/-- A common integrable pointwise bound for the genuine source Taylor
remainder along any smooth even source curve through the limiting profile. -/
theorem squaredSource_curve_quadratic_remainder (d : ComplexPotentialData)
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀)
    (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {γ : ℝ → SquaredProfileParameter} (hγ : ContDiffAt ℝ 4 γ 0)
    (hzero : γ 0=0)
    (he : ∀ r : Ioi (0:ℝ),
      (fun t => d.squaredSource (γ (-t)) r) =ᶠ[𝓝 0]
        (fun t => d.squaredSource (γ t) r)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : Ioi (0:ℝ) → ℝ,
      Integrable G positiveRadiusMeasure ∧ (∀ r, 0 ≤ G r) ∧
      ∀ ρ ∈ Icc 0 δ, ∀ r : Ioi (0:ℝ),
        radialSourceWeight r * |d.squaredSource (γ (Real.sqrt ρ)) r-
          d.squaredSource 0 r-ρ*((1/2:ℝ)*
            iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0)| ≤ G r*ρ^2 := by
  classical
  obtain ⟨ε,hε,_,hN,hG⟩ := d.squaredSource_jet_envelopes 4 hK hbase hη₀ hupper
  let G : ℕ → Ioi (0:ℝ) → ℝ := fun n => if hn : n ≤ 4 then (hG n hn).choose else 0
  let B : Ioi (0:ℝ) → ℝ := fun r => ∑ i ∈ Finset.range 5, G i r
  have hGi (n : ℕ) (hn : n ≤ 4) : Integrable (G n) positiveRadiusMeasure := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.1
  have hG0 (n : ℕ) (hn : n ≤ 4) (r : Ioi (0:ℝ)) : 0 ≤ G n r := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.2.1 r
  have hBi : Integrable B positiveRadiusMeasure :=
    integrable_finsetSum _ (fun i hi => hGi i (by have := Finset.mem_range.mp hi; omega))
  have hB0 (r : Ioi (0:ℝ)) : 0 ≤ B r :=
    Finset.sum_nonneg (fun i hi => hG0 i (by have := Finset.mem_range.mp hi; omega) r)
  obtain ⟨b,D,hb,hD,hγb⟩ := RadialPower.local_finite_jet_bounds hγ hzero hε
  have hpN (n : ℕ) (hn : n ≤ 4) {p : SquaredProfileParameter} (hp : ‖p‖ ≤ ε) :
      (n:ℝ)*p.1^2 < 1 := by
    have ht : |p.1| ≤ ε := (norm_fst_le p).trans hp
    have ht2 : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht2 (sq_nonneg p.1)
      (by norm_num : (0:ℝ)≤4)).trans_lt (by exact_mod_cast hN)
  let F : Ioi (0:ℝ) → SquaredProfileParameter → ℝ :=
    fun r p => d.squaredSource p r • radialSourceWeight r
  have hFc (r : Ioi (0:ℝ)) (p : SquaredProfileParameter) (hp : ‖p‖ ≤ ε) :
      ContDiffAt ℝ 4 (F r) p :=
    (d.squaredSource_parameter_contDiffAt 4 r (hpN 4 le_rfl hp)).smul contDiffAt_const
  have hFn (r : Ioi (0:ℝ)) (p : SquaredProfileParameter) (hp : ‖p‖ ≤ ε)
      (i : ℕ) (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i (F r) p‖ ≤ B r := by
    have heq : iteratedFDeriv ℝ i (F r) p=
        (iteratedFDeriv ℝ i (fun q => d.squaredSource q r) p).smulRight (radialSourceWeight r) := by
      dsimp only [F]
      rw [iteratedFDeriv_smul_const_apply (d.squaredSource_parameter_contDiffAt i r (hpN i hi hp))]
      ext h
      rfl
    rw [heq,ContinuousMultilinearMap.norm_smulRight,Real.norm_eq_abs,
      abs_of_nonneg (radialSourceWeight_nonneg r.property.le)]
    have hh : radialSourceWeight r*
        ‖iteratedFDeriv ℝ i (fun q => d.squaredSource q r) p‖ ≤ G i r := by
      simpa only [G,dif_pos hi] using (hG i hi).choose_spec.2.2 p hp r
    have hh' : ‖iteratedFDeriv ℝ i (fun q => d.squaredSource q r) p‖ * radialSourceWeight r ≤ G i r := by
      simpa only [mul_comm] using hh
    exact hh'.trans
      (Finset.single_le_sum (fun j hj => hG0 j (by have := Finset.mem_range.mp hj; omega) r)
        (show i ∈ Finset.range 5 from Finset.mem_range.mpr (by omega)))
  let T : Ioi (0:ℝ) → ℝ := fun r => (24:ℝ)*B r*D^4
  have hT0 (r : Ioi (0:ℝ)) : 0 ≤ T r := by
    exact mul_nonneg (mul_nonneg (by norm_num) (hB0 r)) (pow_nonneg (by linarith) 4)
  refine ⟨b^2,sq_pos_of_pos hb,T,(hBi.const_mul 24).mul_const (D^4),hT0,?_⟩
  intro ρ hρ r
  have hγt (t : ℝ) (ht : t ∈ Icc 0 b) := hγb t (by simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2)
  have hc (t : ℝ) (ht : t ∈ Icc 0 b) :
      ContDiffAt ℝ 4 (fun u => F r (γ u)) t :=
    (hFc r (γ t) (hγt t ht).2.1.le).comp t (hγt t ht).1
  have hj (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖iteratedDeriv 4 (fun u => F r (γ u)) t‖ ≤ T r := by
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hh := RadialPower.norm_iteratedFDeriv_comp_at_le (hγt t ht).1
      (hFc r (γ t) (hγt t ht).2.1.le)
      (fun i hi => hFn r (γ t) (hγt t ht).2.1.le i hi) (hγt t ht).2.2
    simpa only [T,show (4:ℕ).factorial=24 by decide,Nat.cast_ofNat,Function.comp_def] using hh
  have hev : (fun t => F r (γ (-t))) =ᶠ[𝓝 0] (fun t => F r (γ t)) := by
    filter_upwards [he r] with t ht
    dsimp [F]
    rw [ht]
  have hh := RadialPower.locally_even_sqrt_remainder_bound hb hc hev hj hρ
  have hc0 : ContDiffAt ℝ 2 (fun t => d.squaredSource (γ t) r) 0 := by
    have hs : ContDiffAt ℝ 2 (fun p => d.squaredSource p r) (γ 0) := by
      rw [hzero]
      exact d.squaredSource_parameter_contDiffAt 2 r (by norm_num)
    exact hs.comp 0 (hγ.of_le (by norm_num))
  have hder : iteratedDeriv 2 (fun t => F r (γ t)) 0=
      iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0 * radialSourceWeight r := by
    dsimp only [F]
    simpa only [smul_eq_mul] using iteratedDeriv_smul_const hc0 (radialSourceWeight r)
  rw [hder] at hh
  have heq : F r (γ (Real.sqrt ρ))-F r (γ 0)-ρ • ((1/2:ℝ) •
        (iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0*radialSourceWeight r))=
      radialSourceWeight r*(d.squaredSource (γ (Real.sqrt ρ)) r-d.squaredSource 0 r-
        ρ*((1/2:ℝ)*iteratedDeriv 2 (fun t => d.squaredSource (γ t) r) 0)) := by
    dsimp [F]
    rw [hzero]
    ring
  rw [heq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (radialSourceWeight_nonneg r.property.le)] at hh
  exact hh.trans (by nlinarith [mul_nonneg (hT0 r) (sq_nonneg ρ)])

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_curve_quadratic_remainder
