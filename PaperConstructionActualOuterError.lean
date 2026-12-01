import PaperConstructionOuterClosedBackground
import PaperActualReducedFamilyData
import PaperNonlinearActualExteriorJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same corrected family has a genuine outer C1 error on the original
closure. Its two sources are the projected-cell error and the actual nonlinear
correction. All constants are chosen before p and the member of the family. -/
theorem actual_family_outer_closed_error {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K,
        let d := a.d t
        let ε := Real.exp (-(p*concentrationRate t.1))
        let AU := fun i => 2*Real.pi*amplitudeU d.p (d.κ*d.p)
          (d.p*concentrationRate d.κ+(d.z i).1)*
          massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
        let AV := fun i => 2*Real.pi*amplitudeV d.p (d.κ*d.p)
          (d.p*concentrationRate d.κ+(d.z i).1)*
          massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
        let eU := fun x : E => a.correctedU t x-∑ i, AU i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        let eV := fun x : E => a.correctedV t x-∑ i, AV i*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-d.ξ i‖) →
          ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
          ∀ n : ℕ, n ≤ 1 →
            ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
              ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ ≤ C*(ε^(m-2)/p+ε^η) := by
  obtain ⟨Pb,B,hPb,hB,hbackground⟩ := uniform_actual_projected_sum_outer_closed_C1
    (Cg := Cg) (Cr := Cg) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hinside hr
  have hαR : (0 : ℝ) < (α₀ : ℝ) := by exact_mod_cast hα₀
  have hαR1 : (α₀ : ℝ) < 1 := by exact_mod_cast hα₀1
  obtain ⟨Pc,D,hPc,hD,hcorrection⟩ := actual_nonlinear_exterior_spatial_jets
    (Cr := Cg) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hr
    (show (0 : ℝ) < (α₀:ℝ)/2 by linarith)
    (by linarith) (by linarith)
  refine ⟨Pb+Pc,B+D,by positivity,by positivity,?_⟩
  intro p hp a t d ε AU AV eU eV x hx hfar
  have hp0 : 0 < p := by linarith
  have hbg := hbackground d (by change Pb ≤ (a.d t).p; rw [a.hdp]; linarith) x hx hfar
  have hco := hcorrection d (by change Pc ≤ (a.d t).p; rw [a.hdp]; linarith)
    (a.z t) (a.c t) (a.solution t) (a.small t) (a.multiplierSmall t)
  let f := fun y : E => d.sumU y-∑ i, AU i*canonicalGreen hΩ hb hgraph (y,d.ξ i)
  let g := fun y : E => d.sumV y-∑ i, AV i*canonicalGreen hΩ hb hgraph (y,d.ξ i)
  let v := closedDatumExtension (a.z t).1
  let w := closedDatumExtension (a.z t).2
  have hε : Real.exp (-(d.p*concentrationRate d.κ)) = ε := by
    simp only [d,ε,a.hdp,a.hdk]
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 →
      ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
        ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ ≤
          B*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p at hbg
  have hv := (hco.hclosed x hx hfar).1
  have hw := (hco.hclosed x hx hfar).2
  have heU : eU = fun y => f y+v y := by
    funext y
    dsimp [eU,f,v,ActualReducedFamily.correctedU,d]
    ring
  have heV : eV = fun y => g y+w y := by
    funext y
    dsimp [eV,g,w,ActualReducedFamily.correctedV,d]
    ring
  rw [heU,heV]
  refine ⟨hbg.1.add (hv.of_le (by norm_num)),hbg.2.1.add (hw.of_le (by norm_num)),?_⟩
  intro n hn
  have hn1 : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  have hn2 : (n : ℕ∞ω) ≤ 2 := hn1.trans (by norm_num)
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  rw [fun_iteratedFDerivWithin_add_apply (hbg.1.of_le hn1) (hv.of_le hn2) huniq hx,
    fun_iteratedFDerivWithin_add_apply (hbg.2.1.of_le hn1) (hw.of_le hn2) huniq hx]
  have hbnd := hbg.2.2 n hn
  have hcbnd := hco.closed_size x hx hfar n (by omega)
  rw [hε] at hbnd hcbnd
  have hdp : d.p = p := a.hdp t
  rw [hdp] at hbnd
  have hem : 0 ≤ ε^(m-2)/p := div_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) hp0.le
  have heη : 0 ≤ ε^η := Real.rpow_nonneg (Real.exp_pos _).le _
  calc
    _ ≤ (‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+‖iteratedFDerivWithin ℝ n v (closure Ω) x‖)+
        (‖iteratedFDerivWithin ℝ n g (closure Ω) x‖+‖iteratedFDerivWithin ℝ n w (closure Ω) x‖) :=
      add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (B+D)*(ε^(m-2)/p+ε^η) := by
      change ‖iteratedFDerivWithin ℝ n v (closure Ω) x‖+
        ‖iteratedFDerivWithin ℝ n w (closure Ω) x‖ ≤ D*ε^η at hcbnd
      have hhB : 0 ≤ B*ε^η := mul_nonneg hB.le heη
      have hhD : 0 ≤ D*(ε^(m-2)/p) := mul_nonneg hD.le hem
      rw [mul_div_assoc] at hbnd
      nlinarith only [hbnd,hcbnd,hhB,hhD]

end PlanarArxiv.Construction
