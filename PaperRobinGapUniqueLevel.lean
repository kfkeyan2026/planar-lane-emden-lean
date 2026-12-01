import PaperRobinGapSingle
import PaperBranchSelectedIsolation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter PlanarPDE
open scoped Topology BigOperators
namespace PlanarArxiv.RobinGap
open PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration PlanarArxiv.Multicore
open BranchSeparation
local notation "E" => PlanarPDE.Plane

/-- Uniqueness is imposed on the unordered critical configuration at the
one specified energy level, leaving other critical values unrestricted. -/
def UniqueCriticalLevel {k:ℕ} (D:Domain) (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (a:Fin k→E) (l:ℝ):Prop:=∀b:Fin k→E,Function.Injective b→(∀i,b i∈D.region)→
      (∀i,DeGiorgi.smoothGradField (fun y=>actualInteractionEnergy D hg (Function.update b i y)) (b i)=0) →
      actualInteractionEnergy D hg b=l → Finset.univ.image b=Finset.univ.image a

theorem atom_image_of_enumeration {D:Domain} (A:Finset (closure D.region)) {k:ℕ} (b:Fin k→E)
    (hi:∀i,b i∈D.region) (he:∀z:closure D.region,z∈A ↔ ∃i,b i=z):
    A.image Subtype.val=Finset.univ.image b:=by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨i,hi⟩:=(he z).mp hz
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    let z:closure D.region:=⟨b i,subset_closure (hi i)⟩
    exact Finset.mem_image.mpr ⟨z,(he z).mpr ⟨i,rfl⟩,rfl⟩

theorem eventual_branch_at_unique_level {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {k:ℕ} [NeZero k] {a:Fin k→E} {l k₀ k₁:ℝ}
    (hk₀:0<k₀) (F:SelectedPhysicalBranch D hg k₀ k₁ a) (hid:F.identifies)
    (hunique:UniqueCriticalLevel D hg a l)
    (p:ℕ→ℝ) (hp:∀n,F.P ≤ p n) (hpt:Tendsto p atTop atTop) (κ:ℕ→Icc k₀ k₁)
    (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n)) (hsharp:SharpOnAtoms hg Z)
    (hgap:Tendsto (fun n=>scaledGap (Z n) k) atTop (𝓝 (valueGap D hg k l))):
    ∀ᶠn in atTop,sameFields (Z n) (F.W (p n) (hp n) (κ n)):=by
  classical
  let q n:ℝ:=(κ n:ℝ)*p n
  have hp₀ n:0<p n:=F.constants.2.2.2.2.2.2.trans_le (hp n)
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hp₀ n).le) (hpt.const_mul_atTop hk₀)
  have hratio n:q n/p n∈Icc k₀ k₁:=by
    rw [show q n/p n=κ n from mul_div_cancel_right₀ _ (hp₀ n).ne']
    exact (κ n).property
  have hE:=leading_energy_of_finite_gap hg hconn hpt hqt Z hgap
  obtain ⟨C,hC⟩:=hE.bddAbove_range
  by_contra hn
  obtain ⟨j,hj,hbad⟩:=extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨m,hm,hp',hq',⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt Z hk₀ hratio
    ⟨C,fun n=>hC (mem_range_self n)⟩ j hj
  let J:=j∘m
  have hJ:StrictMono J:=hj.comp hm
  have hc:=Q.card_of_energy_limit (N:=k) (by simpa only [atomMass,J,q,Function.comp_def] using hE.comp hJ.tendsto_atTop)
  have hcrit:=Q.critical
  rw [hc] at hcrit
  obtain ⟨b,hinj,hi,hen,hb⟩:=hcrit
  have hlim:=hsharp J hJ hp' hq' Q.atoms k b hinj hi hen
  have hv:=valueGap_injective D hg k (tendsto_nhds_unique hlim (hgap.comp hJ.tendsto_atTop))
  have hpts:Q.atoms.points.image Subtype.val=Finset.univ.image a:=
    (atom_image_of_enumeration Q.atoms.points b hi hen).trans (hunique b hinj hi hb hv)
  obtain ⟨n,he⟩:=(hid (p∘J) (fun n=>hp (J n)) (hpt.comp hJ.tendsto_atTop) (κ∘J) hp' hq'
    (fun n=>Z (J n)) Q.atoms hpts).exists
  exact hbad (m n) he

end PlanarArxiv.RobinGap
