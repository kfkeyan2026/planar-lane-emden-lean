import PaperGreenBounds
import PDEEnergyKernelInterface
import GreenQuotientPotentialNorm
import GreenQuotientExponentGeometry

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric Filter
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator

local notation "P" => EuclideanSpace ℝ (Fin 2)
private abbrev J := complexPlaneIsometry
variable (D : PlanarPDE.Domain)
variable (hg : ∀ x∈frontier D.region, C2GraphBoundaryAt D.region x)

def offDiagonal := {w : P×P | w.1∈D.region ∧ w.2∈D.region ∧ w.1≠w.2}

theorem isOpen_offDiagonal : IsOpen (offDiagonal D) :=
  (D.isOpen.preimage continuous_fst).inter
    ((D.isOpen.preimage continuous_snd).inter (isOpen_ne_fun continuous_fst continuous_snd))

/-- Measurable representative, with zero values outside the domain and at
the diagonal. The diagonal is negligible in each pole integral. -/
def K (w : P×P) := (offDiagonal D).indicator (fun z => Perron.green D hg z.1 z.2) w

theorem measurable_K : Measurable (K D hg) := by
  have hc : ContinuousOn (fun w : P×P=>Perron.green D hg w.1 w.2) (offDiagonal D) :=
    fun w hw=>(Perron.green_C1 D hg hw.1 hw.2.1 hw.2.2).continuousAt.continuousWithinAt
  apply measurable_of_restrict_of_restrict_compl (isOpen_offDiagonal D).measurableSet
  · have he : (offDiagonal D).domRestrict (K D hg) =
        (offDiagonal D).domRestrict (fun w=>Perron.green D hg w.1 w.2) := by
      funext w
      simp only [Set.domRestrict,K,indicator_of_mem w.property]
    rw [he]
    exact hc.domRestrict.measurable
  · have he : (offDiagonal D)ᶜ.domRestrict (K D hg) = (fun _ => (0:ℝ)) := by
      funext w
      simp only [Set.domRestrict,K,indicator_of_notMem w.property]
    rw [he]
    exact measurable_const

def radius := diam (closure D.region)+1

theorem radius_pos : 0<radius D := by unfold radius; positivity

theorem dist_lt_radius {x y : P} (hx : x∈closure D.region) (hy : y∈closure D.region) :
    ‖x-y‖ < radius D := by
  have h := dist_le_diam_of_mem D.compact.isBounded hx hy
  rw [dist_eq_norm] at h
  unfold radius
  linarith

theorem kernel_bounds {x y : P} (hx : x∈D.region) (hy : y∈D.region) :
    0≤K D hg (x,y) ∧ K D hg (x,y) ≤ Real.log (radius D/‖x-y‖)/(2*Real.pi) := by
  by_cases he : x=y
  · subst y
    simp [K,offDiagonal]
  have hw : (x,y)∈offDiagonal D := ⟨hx,hy,he⟩
  rw [K,indicator_of_mem hw]
  let A := Perron.domain D hg
  have hm {z : P} (hz : z∈D.region) : J.symm z∈A.region := by
    change J (J.symm z)∈D.region
    rwa [J.apply_symm_apply]
  have hn : J.symm x≠J.symm y := fun h=>he (J.symm.injective h)
  obtain ⟨r,hr,hsep⟩ := PDELibNextR9.HarmonicCenterC1.exists_separated_of_mem (hm hy)
  have hb z (hz : z∈frontier A.region) : ‖z-J.symm y‖ ≤ radius D := by
    have hfront : J z∈frontier D.region := by
      change z∈J.toHomeomorph ⁻¹' frontier D.region
      rwa [J.toHomeomorph.preimage_frontier]
    rw [←dist_eq_norm,←J.isometry.dist_eq z (J.symm y),J.apply_symm_apply,dist_eq_norm]
    exact (dist_lt_radius D (frontier_subset_closure hfront) (subset_closure hy)).le
  have h := (GreenBounds.two_sided A hr (radius_pos D) hsep hb (subset_closure (hm hx)) hn).2
  have heq : ‖J.symm x - J.symm y‖ = ‖x-y‖ := by
    simpa only [dist_eq_norm] using J.symm.isometry.dist_eq x y
  exact ⟨GreenBounds.nonneg A (hm hy) (subset_closure (hm hx)) hn,heq ▸ h⟩

def potential (f : P→ℝ) (x : P) := ∫ y in D.region, K D hg (x,y)*f y

theorem measurable_potential {f : P→ℝ} (hf : Measurable f) :
    Measurable (potential D hg f) :=
  (((measurable_K D hg).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict D.region)).measurable

theorem potential_estimate {p : ℝ} (hp : 2≤p) {f : P→ℝ} (hf : Measurable f)
    (hLp : MemLp f (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region))
    {x : P} (hx : x∈D.region) :
    IntegrableOn (fun y=>K D hg (x,y)*f y) D.region ∧
    |potential D hg f x| ≤ ∫ y in D.region, (Real.log (radius D/‖x-y‖)/(2*Real.pi))*|f y| := by
  have hpp : 0<p+1 := by linarith
  have hp0 : 0<p := by linarith
  have hc : (p+1).HolderConjugate ((p+1)/p) := by
    apply Real.holderConjugate_iff.mpr
    exact ⟨by linarith,by field_simp; ring⟩
  let : (ENNReal.ofReal (p+1)).HolderTriple (ENNReal.ofReal ((p+1)/p)) 1 :=
    ENNReal.HolderConjugate.of_toReal (by
      simpa only [ENNReal.toReal_ofReal hpp.le, ENNReal.toReal_ofReal (div_pos hpp hp0).le] using hc)
  obtain ⟨_,_,hd⟩ := PlanarPDE.EnergyGrowth.logarithmic_kernel_holder_data (radius_pos D)
  have hraw := (hd D.region x (p+1) (by linarith) D.isOpen.measurableSet (by
    intro y hy
    simpa only [mem_ball,dist_eq_norm] using dist_lt_radius D (subset_closure hy) (subset_closure hx))).2.1
  have hi : IntegrableOn (fun y=>(Real.log (radius D/‖x-y‖)/(2*Real.pi))*|f y|) D.region := by
    have ht := (hraw.integrable_mul hLp.norm).div_const (2*Real.pi)
    simpa only [IntegrableOn,Pi.mul_apply,Real.norm_eq_abs,div_mul_eq_mul_div] using ht
  have hK : Measurable (fun y=>K D hg (x,y)*f y) :=
    ((measurable_K D hg).comp (measurable_const.prodMk measurable_id)).mul hf
  have hle : ∀ᵐ y ∂volume.restrict D.region, |K D hg (x,y)*f y| ≤
      (Real.log (radius D/‖x-y‖)/(2*Real.pi))*|f y| := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    obtain ⟨h0,hu⟩ := kernel_bounds D hg hx hy
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hprod := hi.mono' hK.aestronglyMeasurable hle
  exact ⟨hprod,(abs_integral_le_integral_abs).trans (integral_mono_ae hprod.abs hi hle)⟩

/-- Sharp Gamma-function bound for the actual Green potential on a bounded
C² domain, for all measurable representatives in the source Lʳ space. -/
theorem potential_norm {p q : ℝ} (hp : 2≤p) (hq : 2≤q) {f : P→ℝ} (hf : Measurable f)
    (hLp : MemLp f (ENNReal.ofReal ((p+1)/p)) (volume.restrict D.region)) :
    let r := (p+1)/p
    let s := q+1
    let h := 1/(1/(p+1)+1/(q+1))
    MemLp (potential D hg f) (ENNReal.ofReal s) (volume.restrict D.region) ∧
    lpNorm (potential D hg f) (ENNReal.ofReal s) (volume.restrict D.region) ≤
      ((Real.pi*(radius D)^2*Real.Gamma (h+1))^(1/h)/(4*Real.pi)) *
        lpNorm f (ENNReal.ofReal r) (volume.restrict D.region) := by
  obtain ⟨hr,hs,hh,hrs,hhs,he⟩ := GreenQuotient.original_young_exponents hp hq
  exact GreenQuotient.logarithmic_potential_norm_bound D.isOpen.measurableSet
    (radius_pos D) (zero_lt_one.trans_le hr) hh hs hrs hhs he
    (fun _ hx _ hy=>dist_lt_radius D (subset_closure hx) (subset_closure hy))
    hf hLp (measurable_potential D hg hf).aestronglyMeasurable
    (fun _ hx=>(potential_estimate D hg hp hf hLp hx).2)

end PlanarArxiv.GreenOperator
