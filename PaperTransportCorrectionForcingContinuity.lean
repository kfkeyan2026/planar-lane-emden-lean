import TransportCorrectionForcingContinuity
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperTransportCorrectionEquationActual

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open Residual Residual.Spatial ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem compact_cutoff_partial_continuous {Ω : Set E} (hΩ : IsOpen Ω)
    {f ζ : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hζ : Continuous ζ)
    (hs : tsupport ζ ⊆ Ω) (i : Fin 2) :
    Continuous (fun x => ζ x*classicalPartial f i x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈tsupport ζ
  · have hd : ContinuousAt (classicalPartial f i) x :=
      ((hf.contDiffAt (hΩ.mem_nhds (hs hx))).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact hζ.continuousAt.mul hd
  · apply (continuousAt_const : ContinuousAt (fun _ : E => (0:ℝ)) x).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy,Pi.zero_apply,zero_mul]

theorem compact_transportCommutator_continuous {Ω : Set E} (hΩ : IsOpen Ω)
    {u ζ : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hζ : ContDiff ℝ ∞ ζ)
    (hc : HasCompactSupport ζ) (hs : tsupport ζ⊆Ω) (i : Fin 2) :
    Continuous (transportCommutator ζ u i) := by
  have hg := (compact_transport_derivative_data hΩ hu
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E => (0:ℝ)) Ω) hζ hc hs i).2.2.2.1
  convert hg.neg using 1
  funext x
  simp [classicalPartial]

/-- Continuity of the literal transported forcing follows from the true
ordinary derivative data and localized spatial C1 data. In particular no
continuity of the target forcing is assumed for the inverse theorem. -/
theorem transport_forcing_continuousOn {ι : Type*} [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) {A A₀ B R u ζ dB dR : E → ℝ}
    (Q DQ : ι → E → ℝ) (c : ι → ℝ)
    (hA : ContinuousOn A (closure Ω)) (hA₀ : ContinuousOn A₀ (closure Ω))
    (hB : ContDiffOn ℝ 1 B Ω) (hR : ContDiffOn ℝ 1 R Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hQ : ∀j,ContDiffOn ℝ 1 (Q j) Ω)
    (hdB : ContinuousOn dB (closure Ω)) (hdR : ContinuousOn dR (closure Ω))
    (hDQ : ∀j,ContinuousOn (DQ j) (closure Ω))
    (hζ : ContDiff ℝ ∞ ζ) (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ⊆Ω) (i : Fin 2) :
    ContinuousOn (fun x => (A x-A₀ x)*(dB x+ζ x*classicalPartial B i x)-
      (dR x+ζ x*classicalPartial R i x)-transportCommutator ζ u i x+
      ∑j,c j*(DQ j x+ζ x*classicalPartial (Q j) i x)) (closure Ω) := by
  have hBz := (compact_cutoff_partial_continuous hΩ hB hζ.continuous hsζ i).continuousOn (s:=closure Ω)
  have hRz := (compact_cutoff_partial_continuous hΩ hR hζ.continuous hsζ i).continuousOn (s:=closure Ω)
  have hcomm := (compact_transportCommutator_continuous hΩ hu hζ hcζ hsζ i).continuousOn (s:=closure Ω)
  exact ((((hA.sub hA₀).mul (hdB.add hBz)).sub (hdR.add hRz)).sub hcomm).add
    (continuousOn_finsetSum _ (fun j _ => ((hDQ j).add
      (compact_cutoff_partial_continuous hΩ (hQ j) hζ.continuous hsζ i).continuousOn).const_mul (c j)))

theorem actual_transport_forcing_continuousOn {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
    {K : Set (Fin N → E)} {d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {η C : ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (a : ActualNonlinearCorrection d χ η C)
    (ζ dU dV dR dS : E → ℝ) (DQ : Fin N×Fin 2 → E → ℝ)
    (hdU : ContinuousOn dU (closure Ω)) (hdV : ContinuousOn dV (closure Ω))
    (hdR : ContinuousOn dR (closure Ω)) (hdS : ContinuousOn dS (closure Ω))
    (hDQ : ∀j,ContinuousOn (DQ j) (closure Ω))
    (hζ : ContDiff ℝ ∞ ζ) (hcζ : HasCompactSupport ζ) (hsζ : tsupport ζ⊆Ω) (i : Fin 2) :
    let A := fun x => d.p*(max (d.sumV x+a.ψ x) 0)^(d.p-1)
    let B := fun x => (d.κ*d.p)*(max (d.sumU x+a.φ x) 0)^(d.κ*d.p-1)
    let HU := fun x => (A x-d.potentialU x)*(dV x+ζ x*classicalPartial d.sumV i x)-
      (dR x+ζ x*classicalPartial d.residualU i x)-transportCommutator ζ a.φ i x+
      ∑j,a.c j*(DQ j x+ζ x*classicalPartial (d.testingWeight χ j) i x)
    let HV := fun x => (B x-d.potentialV x)*(dU x+ζ x*classicalPartial d.sumU i x)-
      (dS x+ζ x*classicalPartial d.residualV i x)-transportCommutator ζ a.ψ i x+
      ∑j,a.c j*(DQ j x+ζ x*classicalPartial (d.testingWeight χ j) i x)
    ContinuousOn HU (closure Ω) ∧ ContinuousOn HV (closure Ω) := by
  intro A B HU HV
  obtain ⟨hU,hV,hR,hS⟩ := actual_background_residual_C1 d
  obtain ⟨hφ,hψ⟩ := actual_nonlinear_correction_interior_C2 hχ hnear a
  have hQ (j : Fin N×Fin 2) : ContDiffOn ℝ 1 (d.testingWeight χ j) Ω :=
    (translationTestingWeight_contDiff hχ hnear _ _ _).contDiffOn
  have hA : ContinuousOn A (closure Ω) :=
    (((continuous_id.max continuous_const).comp_continuousOn
      (d.sumV_continuous.add a.hψ.continuousOn)).rpow_const
      (fun _ _ => Or.inr (sub_nonneg.mpr d.hp.le))).const_mul d.p
  have hB : ContinuousOn B (closure Ω) :=
    (((continuous_id.max continuous_const).comp_continuousOn
      (d.sumU_continuous.add a.hφ.continuousOn)).rpow_const
      (fun _ _ => Or.inr (sub_nonneg.mpr d.hq.le))).const_mul (d.κ*d.p)
  have hA₀ : ContinuousOn d.potentialU (closure Ω) :=
    (d.sumV_continuous.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr d.hp.le))).const_mul d.p
  have hB₀ : ContinuousOn d.potentialV (closure Ω) :=
    (d.sumU_continuous.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr d.hq.le))).const_mul (d.κ*d.p)
  exact ⟨transport_forcing_continuousOn hΩ (d.testingWeight χ) DQ a.c hA hA₀
      hV hR hφ hQ hdV hdR hDQ hζ hcζ hsζ i,
    transport_forcing_continuousOn hΩ (d.testingWeight χ) DQ a.c hB hB₀
      hU hS hψ hQ hdU hdS hDQ hζ hcζ hsζ i⟩

end PlanarArxiv.Construction
