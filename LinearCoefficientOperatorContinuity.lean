import LinearClosedIntegralOperator
import LinearBorderedFredholm
import Mathlib.Analysis.Normed.Operator.Mul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 4
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {X T:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace T]

def finiteSourceOperator {n:ℕ} (q:Fin n→X) : (Fin n→ℝ) →L[ℝ] X :=
  ∑j,(ContinuousLinearMap.smulRightL ℝ (Fin n→ℝ) X
    (ContinuousLinearMap.proj j)) (q j)

theorem finiteSourceOperator_apply {n:ℕ} (q:Fin n→X) (c:Fin n→ℝ) :
    finiteSourceOperator q c=∑j,c j • q j := by
  simp [finiteSourceOperator,ContinuousLinearMap.smulRightL]

theorem finiteSourceOperator_continuousAt {n:ℕ} {q:T→Fin n→X} {t:T}
    (hq:∀j,ContinuousAt (fun s=>q s j) t) : ContinuousAt (fun s=>finiteSourceOperator (q s)) t := by
  apply tendsto_finsetSum
  intro j _
  exact (ContinuousLinearMap.smulRightL ℝ (Fin n→ℝ) X
    (ContinuousLinearMap.proj j)).continuous.continuousAt.comp (hq j)

/-- The literal finite orthogonality integrals on Omega, using the same q
weights as the common multiplier source. -/
def closedOrthogonalityOperator {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {n:ℕ} (q:Fin n→closure Ω →ᵇ ℝ) :
    ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ] (Fin n→ℝ) :=
  ∑j,(ContinuousLinearMap.single ℝ (fun _ : Fin n=>ℝ) j).comp ((closedWeightedIntegralCLM hΩ hb (q j)).comp
    (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)+
      ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)))

theorem closedOrthogonalityOperator_apply {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {n:ℕ} (q:Fin n→closure Ω →ᵇ ℝ) (u v:closure Ω →ᵇ ℝ) (j:Fin n) :
    closedOrthogonalityOperator hΩ hb q (u,v) j=
      ∫x in Ω,closedDatumExtension (q j) x*(closedDatumExtension u x+closedDatumExtension v x) := by
  have he : closedOrthogonalityOperator hΩ hb q (u,v) j=closedWeightedIntegralCLM hΩ hb (q j) (u+v) := by
    simp [closedOrthogonalityOperator,ContinuousLinearMap.single_apply,Finset.sum_add_distrib,Pi.single_apply]
  rw [he]
  rw [closedWeightedIntegralCLM_apply]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  simp only [closedDatumExtension_apply _ x (subset_closure hx)]
  rfl

theorem closedOrthogonalityOperator_continuousAt {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {n:ℕ} {q:T→Fin n→closure Ω →ᵇ ℝ} {t:T}
    (hq:∀j,ContinuousAt (fun s=>q s j) t) :
    ContinuousAt (fun s=>closedOrthogonalityOperator hΩ hb (q s)) t := by
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_const.clm_comp
  exact ((closedWeightedIntegralCLM hΩ hb).continuous.continuousAt.comp (hq j)).clm_comp continuousAt_const

private theorem clm_prod_continuousAt {Y Z:Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A:T→X→L[ℝ]Y} {B:T→X→L[ℝ]Z} {t:T}
    (hA:ContinuousAt A t) (hB:ContinuousAt B t) :
    ContinuousAt (fun s=>(A s).prod (B s)) t :=
  (ContinuousLinearMap.prodₗᵢ (E:=X) (F:=Y) (G:=Z) ℝ).continuous.continuousAt.comp (hA.prodMk hB)

/-- All coefficients enter the true bordered compact map in operator norm. -/
theorem borderedCompactPart_continuousAt {n:ℕ} (G:X→L[ℝ]X)
    {A B:T→X→L[ℝ]X} {Q:T→(Fin n→ℝ)→L[ℝ]X} {O:T→(X×X)→L[ℝ](Fin n→ℝ)} {t:T}
    (hA:ContinuousAt A t) (hB:ContinuousAt B t) (hQ:ContinuousAt Q t) (hO:ContinuousAt O t) :
    ContinuousAt (fun s=>borderedCompactPart G (A s) (B s) (Q s) (O s)) t := by
  dsimp only [borderedCompactPart]
  apply clm_prod_continuousAt
  · apply clm_prod_continuousAt
    · exact continuousAt_const.clm_comp
        ((hA.clm_comp continuousAt_const).add (hQ.clm_comp continuousAt_const))
    · exact continuousAt_const.clm_comp
        ((hB.clm_comp continuousAt_const).add (hQ.clm_comp continuousAt_const))
  · exact continuousAt_const.sub (hO.clm_comp continuousAt_const)

/-- Actual closed-domain coefficient multiplication, literal finite source,
and true integral orthogonality produce a norm-continuous bordered family. -/
theorem closed_bordered_family_continuousAt {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {n:ℕ} (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    {a b:T→closure Ω →ᵇ ℝ} {q:T→Fin n→closure Ω →ᵇ ℝ} {t:T}
    (ha:ContinuousAt a t) (hb':ContinuousAt b t) (hq:∀j,ContinuousAt (fun s=>q s j) t) :
    ContinuousAt (fun s=>borderedCompactPart G
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (a s))
      (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ) (b s))
      (finiteSourceOperator (q s)) (closedOrthogonalityOperator hΩ hb (q s))) t := by
  apply borderedCompactPart_continuousAt
  · exact (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ)).continuous.continuousAt.comp ha
  · exact (ContinuousLinearMap.mul ℝ (closure Ω →ᵇ ℝ)).continuous.continuousAt.comp hb'
  · exact finiteSourceOperator_continuousAt hq
  · exact closedOrthogonalityOperator_continuousAt hΩ hb hq

end RadialPower.ProjectedLinear
