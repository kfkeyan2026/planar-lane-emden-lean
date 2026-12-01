import PaperConstructionMatching
import ReducedFixedPoleStress
import PaperGeometricGreenCentered

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem canonical_regular_harmonic {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ : E} (hξ : ξ∈Ω) : HarmonicOnNhd (fun x=>regularPartJoint hΩ hb hg (x,ξ)) Ω := by
  have he : (fun x=>regularPartJoint hΩ hb hg (x,ξ))=greenRegularPart hΩ hb hg ξ hξ :=
    funext (regularPartJoint_eq_greenRegularPart hΩ hb hg hξ)
  rw [he]
  exact (greenRegularPart_spec hΩ hb hg ξ hξ).2.1

theorem canonical_green_harmonicAt {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ξ x : E} (hξ : ξ∈Ω) (hx : x∈Ω) (hne : x≠ξ) :
    HarmonicAt (fun y=>canonicalGreen hΩ hb hg (y,ξ)) x := by
  have hlog : HarmonicAt (fun y:E=>Real.log ‖y-ξ‖) x := by
    refine ⟨PlaneLiouville.log_norm_C2 hne,?_⟩
    filter_upwards [isOpen_ne.mem_nhds hne] with y hy
    exact PlaneLiouville.laplacian_log_norm hy
  have hH := canonical_regular_harmonic hΩ hb hg hξ x hx
  convert! (hlog.const_smul (c:=(-(2*Real.pi)⁻¹))).sub hH using 1
  funext y
  simp only [canonicalGreen,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem harmonicOnNhd_finset_sum {ι : Type*} (S : Finset ι) {Ω : Set E}
    (f : ι→E→ℝ) (hf : ∀i∈S,HarmonicOnNhd (f i) Ω) :
    HarmonicOnNhd (fun x=>∑i∈S,f i x) Ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi)))

def canonicalGreenSum {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : Fin N→E) (x : E) : ℝ := ∑j,canonicalGreen hΩ hb hg (x,ξ j)

def canonicalLocalRegularPart {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : Fin N→E) (i : Fin N) (x : E) : ℝ :=
  -regularPartJoint hΩ hb hg (x,ξ i)+∑j∈Finset.univ.erase i,canonicalGreen hΩ hb hg (x,ξ j)

theorem canonicalGreenSum_eq_logPole {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (ξ : Fin N→E) (i : Fin N) (c : ℝ) :
    (fun x=>c*canonicalGreenSum hΩ hb hg ξ x)=
      logPolePotential (ξ i) c (fun x=>c*canonicalLocalRegularPart hΩ hb hg ξ i x) := by
  funext x
  have he := Finset.add_sum_erase Finset.univ (fun j=>canonicalGreen hΩ hb hg (x,ξ j))
    (Finset.mem_univ i)
  unfold canonicalGreenSum
  rw [←he]
  simp only [canonicalLocalRegularPart,logPolePotential,canonicalGreen]
  ring

theorem canonicalLocalRegularPart_harmonic {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ : ℝ} (hρ : 0<ρ) (ξ : Fin N→E)
    (hinside : ∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) (i : Fin N) :
    HarmonicOnNhd (canonicalLocalRegularPart hΩ hb hg ξ i) (ball (ξ i) (4*ρ)) := by
  have hξ (j:Fin N) : ξ j∈Ω := hinside j (mem_ball_self (by positivity))
  apply ((canonical_regular_harmonic hΩ hb hg (hξ i)).mono (hinside i)).neg.add
  apply harmonicOnNhd_finset_sum
  intro j hj x hx
  have hji : j≠i := (Finset.mem_erase.mp hj).1
  have hne : x≠ξ j := by
    intro he
    exact Set.disjoint_left.mp (hsep i j hji.symm) hx (he ▸ mem_ball_self (by positivity))
  exact canonical_green_harmonicAt hΩ hb hg (hξ j) (hinside i hx) hne

/-- The actual canonical Green sum on the original fixed circle has its
exact pole-stress value. Harmonicity and the logarithmic pole are derived
from the canonical Dirichlet Green construction, with no flux premise. -/
theorem canonical_green_fixed_circle_stress {N : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {ρ : ℝ} (hρ : 0<ρ) (ξ : Fin N→E)
    (hinside : ∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (i : Fin N) (cu cv : ℝ) :
    circleStressFlux (ξ i) (3*ρ)
      (DeGiorgi.smoothGradField (fun x=>cu*canonicalGreenSum hΩ hb hg ξ x))
      (DeGiorgi.smoothGradField (fun x=>cv*canonicalGreenSum hΩ hb hg ξ x))=
      (-2*cu*cv) • DeGiorgi.smoothGradField (canonicalLocalRegularPart hΩ hb hg ξ i) (ξ i) := by
  have hh := canonicalLocalRegularPart_harmonic hΩ hb hg hρ ξ hinside hsep i
  have hcu : HarmonicOnNhd (fun x=>cu*canonicalLocalRegularPart hΩ hb hg ξ i x)
      (ball (ξ i) (4*ρ)) := hh.const_smul
  have hcv : HarmonicOnNhd (fun x=>cv*canonicalLocalRegularPart hΩ hb hg ξ i x)
      (ball (ξ i) (4*ρ)) := hh.const_smul
  rw [canonicalGreenSum_eq_logPole hΩ hb hg ξ i cu,
    canonicalGreenSum_eq_logPole hΩ hb hg ξ i cv]
  rw [actual_log_pole_stress_fixed_radius (by positivity : 0<3*ρ) (by linarith : 3*ρ<4*ρ)
    hcu.contDiffOn hcv.contDiffOn
    (fun x hx=>(hcu x hx).2.eq_of_nhds) (fun x hx=>(hcv x hx).2.eq_of_nhds)]
  rw [DeGiorgi.smoothGradField_smul,DeGiorgi.smoothGradField_smul,smul_smul,smul_smul,←add_smul]
  congr 1
  ring

end PlanarArxiv.Construction
