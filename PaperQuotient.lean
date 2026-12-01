import PaperGreenLp
import PaperGreenTrial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open PlanarPDE.GreenQuotient
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region

/-- The full signed source-space infimum in (2.3), for the Green kernel
constructed from the manuscript's boundary charts. -/
def quotient (p q : ℝ) (hp : 2≤p) (hq : 2≤q) :=
  letI : Fact (1≤ENNReal.ofReal ((p+1)/p)) := ⟨quotient_source_exponent hp⟩
  letI : Fact (1≤ENNReal.ofReal (q+1)) := ⟨quotient_target_exponent hq⟩
  normQuotientInf (operator D hg hp hq)

private theorem sandwich {c : P} {R p q : ℝ} (hR : 0<R) (hin : closedBall c (4*R)⊆D.region)
    (hp : 2≤p) (hq : 2≤q) :
    let σ := 1/(p+1)+1/(q+1)
    4*Real.pi/(Real.pi*(radius D)^2*Real.Gamma (1+1/σ))^σ ≤ quotient D hg p q hp hq ∧
      quotient D hg p q hp hq ≤ 4*Real.pi*Real.exp 1*σ*(Real.pi*R^2)^(-σ) := by
  dsimp only
  let σ := 1/(p+1)+1/(q+1)
  let r := (p+1)/p
  let s := q+1
  let L := 1/(2*σ)
  let ε := R*Real.exp (-L)
  have hσ : 0<σ := (exponent_sigma_bounds hp hq).1
  have hL : 0<L := by dsimp [L]; positivity
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεR : ε≤R := by
    simpa only [ε,mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL.le)) hR.le
  have hsub : ball c ε ⊆ D.region :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hin
  have hr := zero_lt_one.trans_le (original_young_exponents hp hq).1
  have hs := zero_lt_one.trans (original_young_exponents hp hq).2.1
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  let : Fact (1≤ENNReal.ofReal r) := ⟨quotient_source_exponent hp⟩
  let : Fact (1≤ENNReal.ofReal s) := ⟨quotient_target_exponent hq⟩
  let f := normalizedBallSource c ε
  have hf : MemLp f (ENNReal.ofReal r) μ := (normalizedBallSource_memLp_top c ε D.region).mono_exponent le_top
  let F := hf.toLp f
  let T := operator D hg hp hq
  have hFn : ‖F‖ = (eLpNorm f (ENNReal.ofReal r) μ).toReal := Lp.norm_toLp f hf
  have hne : F≠0 := by
    apply norm_pos_iff.mp
    rw [hFn,normalizedBallSource_realLpNorm hε hr hsub]
    positivity
  have hΓ : 0<Real.Gamma (1+1/σ) := Real.Gamma_pos_of_pos (by positivity)
  have hG : gammaConstant D p q = (Real.pi*(radius D)^2*Real.Gamma (1+1/σ))^σ/(4*Real.pi) := by
    simp only [gammaConstant,one_div_one_div,σ,add_comm (1/(1/(p+1)+1/(q+1))) 1]
  have hC : 0<gammaConstant D p q := by
    rw [hG]
    have := radius_pos D
    positivity
  constructor
  · have hh := normQuotientInf_lower T (operator_injective D hg hp hq) hC (sharp_norm D hg hp hq) hne
    rw [hG] at hh
    have he : 1/((Real.pi*(radius D)^2*Real.Gamma (1+1/σ))^σ/(4*Real.pi)) =
        4*Real.pi/(Real.pi*(radius D)^2*Real.Gamma (1+1/σ))^σ := by field_simp
    exact he ▸ hh
  · have hm : Measurable f := measurable_const.indicator measurableSet_ball
    have hu := (potential_norm D hg hp hq hm hf).1
    have hlog : Real.log (R/ε)=L := by
      rw [Real.log_div hR.ne' hε.ne',Real.log_mul hR.ne' (Real.exp_ne_zero _),Real.log_exp]
      ring
    have hl (x : P) (hx : x∈ball c ε) : L/(2*Real.pi)≤potential D hg f x := by
      rw [←hlog]
      exact potential_ball_lower D hg hR hε hεR hin hx
    have ht := ball_trial_norm_quotient hε hr hs hL hsub hu hl
    rw [←quotient_sigma_identity hp hq,optimized_ball_trial_factor hR hσ] at ht
    have he : ((T F : Lp ℝ (ENNReal.ofReal s) μ) : P→ℝ) =ᵐ[μ] potential D hg f :=
      (operator_ae D hg hp hq F).trans (.of_forall fun x=>potential_congr D hg hf.coeFn_toLp x)
    apply (normQuotientInf_le_trial T hne).trans
    rw [hFn,Lp.norm_def,eLpNorm_congr_ae he]
    exact ht

/-- Lemma 2.3 for all p,q≥2, including the unrestricted path limit. -/
theorem lemma_2_3 :
    ∃ C : ℝ, 0<C ∧
      (∀ p q : ℝ, ∀ hp : 2≤p, ∀ hq : 2≤q,
        let σ := 1/(p+1)+1/(q+1)
        0<quotient D hg p q hp hq ∧
        |Real.log (quotient D hg p q hp hq/(4*Real.pi*Real.exp 1*σ))|≤C*σ*Real.log (Real.exp 1/σ)) ∧
      (∀ p q : ℕ→ℝ, ∀hp : ∀n,2≤p n, ∀hq : ∀n,2≤q n,
        Tendsto p atTop atTop → Tendsto q atTop atTop →
        Tendsto (fun n=>quotient D hg (p n) (q n) (hp n) (hq n)/(1/(p n+1)+1/(q n+1))) atTop
          (𝓝 (4*Real.pi*Real.exp 1))) := by
  obtain ⟨c,hc⟩ := D.nonempty
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp D.isOpen c hc
  let R := δ/8
  have hR : 0<R := by dsimp [R]; positivity
  have hin : closedBall c (4*R)⊆D.region :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hball
  have hd := radius_pos D
  obtain ⟨C,hC,hbudget⟩ := quotient_log_budget_from_bounds (by positivity : 0<Real.pi*(radius D)^2)
    (by positivity : 0<Real.pi*R^2)
  have hall (p q : ℝ) (hp : 2≤p) (hq : 2≤q) := by
    let σ := 1/(p+1)+1/(q+1)
    obtain ⟨hσ,hσu⟩ := exponent_sigma_bounds hp hq
    obtain ⟨hl,hu⟩ := sandwich D hg hR hin hp hq
    have hΓ : 0<Real.Gamma (1+1/σ) := Real.Gamma_pos_of_pos (by change 0<1+1/(1/(p+1)+1/(q+1)); positivity)
    have hz : 0<quotient D hg p q hp hq := lt_of_lt_of_le (by
      change 0<4*Real.pi/(Real.pi*(radius D)^2*Real.Gamma (1+1/σ))^σ
      positivity) hl
    exact And.intro hz (hbudget hσ hσu hz hl hu)
  refine ⟨C,hC,hall,?_⟩
  intro p q hp hq hpt hqt
  apply normalized_quotient_tendsto
    (.of_forall fun n=>(exponent_sigma_bounds (hp n) (hq n)).1)
    (.of_forall fun n=>(hall _ _ (hp n) (hq n)).1) (exponent_sigma_tendsto_zero hpt hqt)
  exact .of_forall fun n=>(hall _ _ (hp n) (hq n)).2

/-- One fixed trial disk works simultaneously for every exponent pair. -/
theorem uniform_trial_upper :
    ∃ d : ℝ, 0 < d ∧ ∀ p q : ℝ, ∀ hp : 2≤p, ∀ hq : 2≤q,
      let σ := 1/(p+1)+1/(q+1)
      quotient D hg p q hp hq ≤ 4*Real.pi*Real.exp 1*σ*d^(-σ) := by
  obtain ⟨c,hc⟩ := D.nonempty
  obtain ⟨ε,hε,hin⟩ := Metric.isOpen_iff.mp D.isOpen c hc
  let R := ε/8
  have hR : 0<R := by dsimp [R]; positivity
  have hd : closedBall c (4*R) ⊆ D.region :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hin
  exact ⟨Real.pi*R^2,by positivity,fun _ _ hp hq=>(sandwich D hg hR hd hp hq).2⟩

end PlanarArxiv.GreenOperator
