import PaperRobinGapMovingCenters
import PaperProposition516
import EnergyBoundaryOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration PlanarArxiv.Multicore
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

def scaledGap {D:Domain} {p q:ℝ} (Z:Solution D p q) (k:ℕ):ℝ:=(P p q)^2*(solutionEnergy Z-k*minimumEnergy D p q)

def valueGap (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (k:ℕ) (v:ℝ):ℝ:=
  64*Real.pi^2*Real.exp 1*(v-k*sInf (Perron.robinValue D hg '' D.region))

/-- The subsequential identity for any fixed ordering of the actual
distinct interior energy atoms, also at degenerate critical configurations. -/
def SharpOnAtoms {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℕ→ℝ} (Z:∀n,Solution D (p n) (q n)):Prop:=
  ∀(j:ℕ→ℕ),StrictMono j→∀(hp:∀n,0<p (j n)) (hq:∀n,0<q (j n))
    (A:EnergyAtoms D (p∘j) (q∘j) hp hq (fun n=>Z (j n))) (k:ℕ) (a:Fin k→E),
    Function.Injective a → (∀i,a i∈D.region) →
    (∀z:closure D.region,z∈A.points ↔ ∃i,a i=z) →
    Tendsto (fun n=>scaledGap (Z (j n)) k) atTop (𝓝 (valueGap D hg k (actualInteractionEnergy D hg a)))

theorem valueGap_injective (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (k:ℕ):
    Function.Injective (valueGap D hg k):=by
  intro a b h
  have hc:64*Real.pi^2*Real.exp 1≠0:=by positivity
  exact sub_left_inj.mp (mul_left_cancel₀ hc h)

theorem leading_energy_of_finite_gap {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k:ℕ} {l:ℝ} (h:Tendsto (fun n=>scaledGap (Z n) k) atTop (𝓝 l)):
    Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 (atomMass*(k:ℝ))):=by
  have hP:Tendsto (fun n=>P (p n) (q n)) atTop atTop:=PlanarPDE.EnergyBoundary.harmonic_parameter_tendsto hp hq
  have hmin:=minimumEnergy_scaled_tendsto D hg hconn p q hp hq
  have H:=(h.mul (tendsto_inv_atTop_zero.comp hP)).add (hmin.mul_const (k:ℝ))
  rw [mul_zero,zero_add] at H
  apply H.congr'
  filter_upwards [hP.eventually_gt_atTop 0] with n hn
  change scaledGap (Z n) k*(P (p n) (q n))⁻¹+(P (p n) (q n)*minimumEnergy D (p n) (q n))*k=_
  unfold scaledGap
  field_simp [hn.ne']
  ring

theorem single_interaction_eq (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (a:E):
    actualInteractionEnergy D hg (fun _:Fin 1=>a)=Perron.robinValue D hg a:=by
  simp [actualInteractionEnergy,interactionEnergy,configurationPhi]

theorem sharp_single_gap {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)} (hgap:SharpOnAtoms hg Z)
    (j:ℕ→ℕ) (hj:StrictMono j) (hp:∀n,0<p (j n)) (hq:∀n,0<q (j n))
    (A:EnergyAtoms D (p∘j) (q∘j) hp hq (fun n=>Z (j n))) {a:closure D.region} (ha:A.points={a}):
    Tendsto (fun n=>scaledGap (Z (j n)) 1) atTop (𝓝 (valueGap D hg 1 (Perron.robinValue D hg a))):=by
  have hmem:a∈A.points:=by simp [ha]
  have henum (z:closure D.region):z∈A.points ↔ ∃_:Fin 1,(a:E)=z:=by
    rw [ha,Finset.mem_singleton]
    exact ⟨fun e=>⟨0,congrArg Subtype.val e.symm⟩,fun ⟨_,he⟩=>Subtype.ext he.symm⟩
  simpa only [single_interaction_eq] using hgap j hj hp hq A 1 (fun _=>a.val)
    (fun i j _=>Subsingleton.elim i j) (fun _=>A.inside a hmem) henum

/-- For one core, little-o of the reciprocal squared harmonic exponent
is equivalent to global Robin minimality for every concentration point. -/
theorem single_gap_iff {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (he:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass)) (hgap:SharpOnAtoms hg Z):
    Tendsto (fun n=>scaledGap (Z n) 1) atTop (𝓝 0) ↔
      ∀j:ℕ→ℕ,StrictMono j→∀(hp':∀n,0<p (j n)) (hq':∀n,0<q (j n))
      (A:EnergyAtoms D (p∘j) (q∘j) hp' hq' (fun n=>Z (j n))) (a:closure D.region),
      A.points={a} → IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a):=by
  let m:=sInf (Perron.robinValue D hg '' D.region)
  have hm:valueGap D hg 1 m=0:=by simp [valueGap,m]
  constructor
  · intro hz j hj hp' hq' A a ha
    have h:=tendsto_nhds_unique (sharp_single_gap hgap j hj hp' hq' A ha) (hz.comp hj.tendsto_atTop)
    have hv:Perron.robinValue D hg a=m:=valueGap_injective D hg 1 (h.trans hm.symm)
    have hi:=A.inside a (show a∈A.points by simp [ha])
    exact ⟨mem_image_of_mem _ hi,fun _ ⟨y,hy,hyv⟩=>hyv ▸ hv ▸ Perron.robinValue_sInf_le D hg hy⟩
  · intro hmin
    apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨C,hC⟩:=he.bddAbove_range
    obtain ⟨l,hl,hp',hq',⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hp hq Z hk₀ hr
      ⟨C,fun n=>hC (mem_range_self n)⟩ j hj
    let J:=j∘l
    have hJ:=hj.comp hl
    have hc:=Q.card_of_energy_limit (N:=1) (by simpa [atomMass,Function.comp_def] using he.comp hJ.tendsto_atTop)
    obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hc
    have hval: Perron.robinValue D hg a=m:=(hmin J hJ hp' hq' Q.atoms a ha).csInf_eq.symm
    have hz:=sharp_single_gap hgap J hJ hp' hq' Q.atoms ha
    rw [hval,hm] at hz
    exact ⟨l,hl,hz⟩

end PlanarArxiv.RobinGap
