import PaperProposition211
import PaperEnergyBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- Every convergent subsequence stays strictly below a strict upper bound
for the limsup of a bounded real sequence. -/
theorem subsequence_limit_lt_of_limsup_lt {f:ℕ→ℝ} {L T B:ℝ}
    (hB:∀n,f n≤B) {j:ℕ→ℕ} (hj:StrictMono j)
    (hL:Tendsto (f∘j) atTop (𝓝 L)) (hlim:limsup f atTop<T) : L<T := by
  obtain ⟨b,hb,hbT⟩ := exists_between hlim
  have hbound : atTop.IsBoundedUnder (·≤·) f := by
    refine ⟨B,?_⟩
    change ∀ᶠn in atTop,f n≤B
    exact Eventually.of_forall hB
  have he := eventually_lt_of_limsup_lt hb hbound
  have hLb : L≤b := le_of_tendsto hL
    ((hj.tendsto_atTop.eventually he).mono fun _ hn=>hn.le)
  exact hLb.trans_lt hbT

/-- Literal o(P^-2) excess energy forces the full harmonic-scale energy
limit, without any restriction on a finite prefix of the exponent paths. -/
theorem near_minimum_energy_scaled_tendsto (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n))
    (hsmall:Asymptotics.IsLittleO atTop
      (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
      (fun n=>(P (p n) (q n)^2)⁻¹)) :
    Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass) := by
  have hgap:=scaled_gap_zero_of_littleO p q (fun n=>solutionEnergy (Z n))
    (fun n=>minimumEnergy D (p n) (q n)) hsmall
  have hP:Tendsto (fun n=>P (p n) (q n)) atTop atTop :=
    PlanarPDE.EnergyBoundary.harmonic_parameter_tendsto hpt hqt
  have hz:=hgap.mul hP.inv_tendsto_atTop
  rw [zero_mul] at hz
  have ht:=(minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt).add hz
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hP.eventually_gt_atTop 0] with n hn
  have hn0:P (p n) (q n)≠0:=hn.ne'
  dsimp
  field_simp
  ring

/-- Every prescribed energy concentration germ of a near-minimal original
path is a global minimum of the genuine Robin function. -/
theorem near_minimum_every_concentration_point (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n))
    (hsmall:Asymptotics.IsLittleO atTop
      (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
      (fun n=>(P (p n) (q n)^2)⁻¹))
    (a:closure D.region) (hconc:EnergyConcentrationGerm D p q Z a) :
    (a:PlanarPDE.Plane)∈D.region ∧
      IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  have he:=near_minimum_energy_scaled_tendsto D hg hconn p q hpt hqt Z hsmall
  have hh:=proposition_2_11 D hg hconn p q hpt hqt Z he a hconc
  exact ⟨hh.1,hh.2.2 hsmall⟩

end PlanarArxiv.Concentration
