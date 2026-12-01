import PaperGroundStateSchurPhysicalForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionWeak ProjectedSchur
local notation "E" => PlanarPDE.Plane

theorem average_weight_poisson (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (g:Energy D.isOpen):
    let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region (fun x=>((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*j g x) (j (C g)):=by
  let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
  have he:(1/2:ℝ) • weightU D Z hq g+(1/2:ℝ) • weightV D Z hp g=C g:=by
    simp only[C,smul_apply,add_apply]
    module
  have hh:=weighted_combination_poisson D Z hp hq (1/2) (1/2) g g
  rw[he] at hh
  apply Construction.poisson_source_congr_ae hh
  exact Eventually.of_forall fun x=>by ring

theorem difference_weight_poisson (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (g:Energy D.isOpen):
    let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region (fun x=>((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*j g x) (j (Dlt g)):=by
  let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
  have he:(1/2:ℝ) • weightU D Z hq g+(-1/2:ℝ) • weightV D Z hp g=Dlt g:=by
    simp only[Dlt,smul_apply,sub_apply]
    module
  have hh:=weighted_combination_poisson D Z hp hq (1/2) (-1/2) g g
  rw[he] at hh
  apply Construction.poisson_source_congr_ae hh
  exact Eventually.of_forall fun x=>by ring

/-- The shifted inverse in the original Q form is unique among all H01
weak representatives, not just the chosen energy representative. -/
theorem shifted_poisson_unique (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (s:Energy D.isOpen) (w:E→ℝ)
    (hw:IsH01Poisson D.region
      (fun x=>((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*
        valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s x-
        ((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*w x) w):
    let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
    let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    w=ᵐ[volume.restrict D.region]j (Ring.inverse (1+C) (Dlt s)):=by
  let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
  let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let c:=fun x=>(q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2
  let d:=fun x=>(q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2
  let z:=Ring.inverse (1+C) (Dlt s)
  let ww:=hw.1.1.someWitness
  obtain ⟨g,_,hg⟩:=h01_energy_representation (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) hw.1 ww
  have hgw:j g=ᵐ[volume.restrict D.region]w:=by
    change valueMap _ _ _ g=ᵐ[volume.restrict D.region]w
    rw[hg]
    exact ww.memLp.coeFn_toLp
  have hPg:IsH01Poisson D.region (fun x=>d x*j s x-c x*j g x) (j g):=by
    apply Construction.poisson_source_congr_ae (hw.congr_ae hgw.symm)
    exact hgw.symm.mono fun x hx=>by change d x*j s x-c x*w x=_;rw[hx]
  have he:g+C g=Dlt s:=by
    apply ext_inner_right ℝ
    intro k
    obtain ⟨_,hM⟩:=energy_poisson_pairing D g k _ hPg
    obtain ⟨hCi,hC⟩:=energy_poisson_pairing D (C g) k _ (average_weight_poisson D Z hp hq g)
    obtain ⟨hDi,hD⟩:=energy_poisson_pairing D (Dlt s) k _ (difference_weight_poisson D Z hp hq s)
    have hm:(∫x in D.region,(d x*j s x-c x*j g x)*j k x)=
        inner ℝ (Dlt s) k-inner ℝ (C g) k:=by
      rw[hD,hC,←integral_sub hDi hCi]
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by ring
    rw[inner_add_left,hM,hm]
    ring
  have hCnon:∀x,0≤ inner ℝ (C x) x:=
    average_nonneg _ _ (weights_nonnegative D Z hp hq).1 (weights_nonnegative D Z hp hq).2
  have hz:z+C z=Dlt s:=positive_inverse_equation C hCnon _
  have hgz:g=z:=(positiveEquiv C hCnon).injective (by
    rw[positiveEquiv_apply,positiveEquiv_apply]
    exact he.trans hz.symm)
  change w=ᵐ[volume.restrict D.region]j z
  rw[←hgz]
  exact hgw.symm

end PlanarArxiv.GroundStateEnergy
