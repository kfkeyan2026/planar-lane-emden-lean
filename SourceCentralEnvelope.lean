import SourceCentralJets
import FiniteExpansionSourceJetEnvelopes

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting.ComplexPotentialData

theorem squaredSource_joint_fifth_envelope (d : ComplexPotentialData)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K η₀ C₀ : ℝ} (hK : 0 ≤ K)
    (hbase : ∀ r > 0, |d.base r| ≤ K*globalLogWeight d.B r)
    (hη₀ : 0 < η₀) (hupper : ∀ r > 0, d.base r+η₀*globalLogWeight d.B r ≤ C₀)
    {Γ : E → SquaredProfileParameter} (hΓ : ContDiffAt ℝ 5 Γ 0) (hzero : Γ 0=0) :
    ∃ b : ℝ, 0 < b ∧ ∃ G : Ioi (0:ℝ) → ℝ,
      Integrable G positiveRadiusMeasure ∧ (∀ r, 0 ≤ G r) ∧
      ∀ z, ‖z‖ ≤ b → ∀ r : Ioi (0:ℝ),
        ContDiffAt ℝ 5 (fun x => d.squaredSource (Γ x) r) z ∧
        ∀ n ≤ 5, ‖iteratedFDeriv ℝ n (fun x => d.squaredSource (Γ x) r*radialSourceWeight r) z‖ ≤ G r := by
  classical
  obtain ⟨ε,hε,_,hN,hG⟩ := d.squaredSource_jet_envelopes 5 hK hbase hη₀ hupper
  let G : ℕ → Ioi (0:ℝ) → ℝ := fun n => if hn : n ≤ 5 then (hG n hn).choose else 0
  let B : Ioi (0:ℝ) → ℝ := fun r => ∑ i ∈ Finset.range 6, G i r
  have hGi (n : ℕ) (hn : n ≤ 5) : Integrable (G n) positiveRadiusMeasure := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.1
  have hG0 (n : ℕ) (hn : n ≤ 5) (r : Ioi (0:ℝ)) : 0 ≤ G n r := by
    simpa only [G,dif_pos hn] using (hG n hn).choose_spec.2.1 r
  have hBi : Integrable B positiveRadiusMeasure :=
    integrable_finsetSum _ (fun i hi => hGi i (by have := Finset.mem_range.mp hi; omega))
  have hB0 (r : Ioi (0:ℝ)) : 0 ≤ B r :=
    Finset.sum_nonneg (fun i hi => hG0 i (by have := Finset.mem_range.mp hi; omega) r)
  obtain ⟨b,D,hb,hD,hΓb⟩ := RadialPower.local_finite_jet_bounds hΓ hzero hε
  have hpN (n : ℕ) (hn : n ≤ 5) {p : SquaredProfileParameter} (hp : ‖p‖ ≤ ε) :
      (n:ℝ)*p.1^2 < 1 := by
    have ht : |p.1| ≤ ε := (norm_fst_le p).trans hp
    have ht2 : p.1^2 ≤ ε^2 := by nlinarith [sq_abs p.1,abs_nonneg p.1]
    exact (mul_le_mul (by exact_mod_cast hn) ht2 (sq_nonneg p.1)
      (by norm_num : (0:ℝ)≤5)).trans_lt (by exact_mod_cast hN)
  let F : Ioi (0:ℝ) → SquaredProfileParameter → ℝ :=
    fun r p => d.squaredSource p r • radialSourceWeight r
  have hFc (r : Ioi (0:ℝ)) (p : SquaredProfileParameter) (hp : ‖p‖ ≤ ε) :
      ContDiffAt ℝ 5 (F r) p :=
    (d.squaredSource_parameter_contDiffAt 5 r (hpN 5 le_rfl hp)).smul contDiffAt_const
  have hFn (r : Ioi (0:ℝ)) (p : SquaredProfileParameter) (hp : ‖p‖ ≤ ε)
      (i : ℕ) (hi : i ≤ 5) : ‖iteratedFDeriv ℝ i (F r) p‖ ≤ B r := by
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
        (show i ∈ Finset.range 6 from Finset.mem_range.mpr (by omega)))
  refine ⟨b,hb,fun r => (120:ℝ)*B r*D^5,(hBi.const_mul 120).mul_const (D^5),?_,?_⟩
  · intro r
    exact mul_nonneg (mul_nonneg (by norm_num) (hB0 r)) (pow_nonneg (by linarith) 5)
  intro z hz r
  have hg := hΓb z hz
  refine ⟨(d.squaredSource_parameter_contDiffAt 5 r (hpN 5 le_rfl hg.2.1.le)).comp z hg.1,?_⟩
  intro n hn
  have hgn : ContDiffAt ℝ n Γ z := hg.1.of_le (by exact_mod_cast hn)
  have hfn : ContDiffAt ℝ n (F r) (Γ z) := (hFc r (Γ z) hg.2.1.le).of_le (by exact_mod_cast hn)
  have hh := RadialPower.norm_iteratedFDeriv_comp_at_le hgn hfn
    (fun i hi => hFn r (Γ z) hg.2.1.le i (hi.trans hn))
    (fun i hi hin => hg.2.2 i hi (hin.trans hn))
  have hfac : (n.factorial:ℝ) ≤ 120 := by
    exact_mod_cast (show n.factorial ≤ 120 from (Nat.factorial_le hn))
  have hpow : D^n ≤ D^5 := pow_le_pow_right₀ hD hn
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac (hB0 r)) hpow
    (pow_nonneg (by linarith) n) (mul_nonneg (by norm_num) (hB0 r)))

end RadialShooting.ComplexPotentialData

#print axioms RadialShooting.ComplexPotentialData.squaredSource_joint_fifth_envelope
