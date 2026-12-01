import PaperGroundStatePhysicalOperators

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionWeak RadialPower.ProjectedLinear RadialPower.SignedGreen
open ProjectedSchur
local notation "E" => PlanarPDE.Plane

/-- The true weak equation identifies every energy pairing, independently
of the chosen weak-gradient witnesses. -/
theorem energy_poisson_pairing (D:Domain) (g k:Energy D.isOpen) (f:E→ℝ)
    (h:IsH01Poisson D.region f (valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure) g)):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    Integrable (fun x=>f x*j k x) (volume.restrict D.region) ∧
      inner ℝ g k=∫x in D.region,f x*j k x:=by
  obtain ⟨wg,_,hg⟩:=valueMap_spec (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) g
  obtain ⟨wk,hk,hke⟩:=valueMap_spec (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) k
  obtain ⟨hi,he⟩:=h.2 wg _ hk wk
  exact ⟨hi,(energy_inner_eq D.isOpen wg wk g k hg.symm hke.symm).trans he⟩

/-- Linear combinations of the two true potential solves, at potentially
 different energy inputs. Only equality almost everywhere of L2 values is used. -/
theorem weighted_combination_poisson (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (a b:ℝ) (g k:Energy D.isOpen):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    IsH01Poisson D.region
      (fun x=>a*(q*(Z.u x)^(q-1)*j g x)+b*(p*(Z.v x)^(p-1)*j k x))
      (j (a • weightU D Z hq g+b • weightV D Z hp k)):=by
  let μ:=volume.restrict D.region
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hh:=isH01Poisson_add D.isOpen
    (isH01Poisson_smul D.isOpen (weightU_poisson D Z hq g) a)
    (isH01Poisson_smul D.isOpen (weightV_poisson D Z hp k) b)
  apply hh.congr_ae
  have he:j (a • weightU D Z hq g+b • weightV D Z hp k)=
      a • j (weightU D Z hq g)+b • j (weightV D Z hp k):=by rw[map_add,map_smul,map_smul]
  rw[he]
  filter_upwards [Lp.coeFn_add (a • j (weightU D Z hq g)) (b • j (weightV D Z hp k)),
    Lp.coeFn_smul a (j (weightU D Z hq g)),Lp.coeFn_smul b (j (weightV D Z hp k))] with x ha hu hv
  simp only[ha,Pi.add_apply,hu,hv,Pi.smul_apply,smul_eq_mul]
  rfl

/-- The eliminated variable is the actual weak shifted Dirichlet solve
-Δw+cw=ds, where c=(a+b)/2 and d=(a-b)/2 are the physical coefficients. -/
theorem schur_shifted_poisson (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (s:Energy D.isOpen):
    let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
    let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let z:=Ring.inverse (1+C) (Dlt s)
    IsH01Poisson D.region
      (fun x=>((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*j s x-
        ((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*j z x) (j z):=by
  let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
  let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let z:=Ring.inverse (1+C) (Dlt s)
  have hz:z+C z=Dlt s:=positive_inverse_equation C
    (average_nonneg _ _ (weights_nonnegative D Z hp hq).1 (weights_nonnegative D Z hp hq).2) _
  have he:(1/2:ℝ) • weightU D Z hq (s-z)+(-1/2:ℝ) • weightV D Z hp (s+z)=z:=by
    calc
      _=Dlt s-C z:=by simp only[C,Dlt,smul_apply,add_apply,sub_apply,map_add,map_sub];module
      _=z:=by rw[←hz];abel
  have hh:=weighted_combination_poisson D Z hp hq (1/2) (-1/2) (s-z) (s+z)
  rw[he] at hh
  apply Construction.poisson_source_congr_ae hh
  filter_upwards [Lp.coeFn_sub (j s) (j z),Lp.coeFn_add (j s) (j z)] with x hs ha
  change (1/2:ℝ)*(q*(Z.u x)^(q-1)*j (s-z) x)+
    (-1/2:ℝ)*(p*(Z.v x)^(p-1)*j (s+z) x)=_
  rw[map_sub,map_add,hs,ha]
  simp only[Pi.sub_apply,Pi.add_apply]
  ring

set_option maxHeartbeats 16000000 in
/-- Exact original Schur quadratic form, including the actual shifted
Dirichlet correction identified in `schur_shifted_poisson`. -/
theorem schur_physical_integral (D:Domain) {p q:ℝ} (Z:Solution D p q)
    (hp:2≤p) (hq:2≤q) (s:Energy D.isOpen):
    let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
    let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let z:=Ring.inverse (1+C) (Dlt s)
    inner ℝ (schur C Dlt s) s=‖s‖^2-
      (∫x in D.region,((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*(j s x)^2)+
      (∫x in D.region,((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*j z x*j s x):=by
  let C:=(1/2:ℝ) • (weightV D Z hp+weightU D Z hq)
  let Dlt:=(1/2:ℝ) • (weightU D Z hq-weightV D Z hp)
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let z:=Ring.inverse (1+C) (Dlt s)
  obtain ⟨hU,hUs⟩:=energy_poisson_pairing D (weightU D Z hq s) s _ (weightU_poisson D Z hq s)
  obtain ⟨hV,hVs⟩:=energy_poisson_pairing D (weightV D Z hp s) s _ (weightV_poisson D Z hp s)
  obtain ⟨hUz,hUzs⟩:=energy_poisson_pairing D (weightU D Z hq z) s _ (weightU_poisson D Z hq z)
  obtain ⟨hVz,hVzs⟩:=energy_poisson_pairing D (weightV D Z hp z) s _ (weightV_poisson D Z hp z)
  have hc:(∫x in D.region,((q*(Z.u x)^(q-1)+p*(Z.v x)^(p-1))/2)*(j s x)^2)=
      (1/2:ℝ)*(inner ℝ (weightU D Z hq s) s+inner ℝ (weightV D Z hp s) s):=by
    rw[hUs,hVs,←integral_add hU hV,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by ring
  have hd:(∫x in D.region,((q*(Z.u x)^(q-1)-p*(Z.v x)^(p-1))/2)*j z x*j s x)=
      (1/2:ℝ)*(inner ℝ (weightU D Z hq z) s-inner ℝ (weightV D Z hp z) s):=by
    rw[hUzs,hVzs,←integral_sub hUz hVz,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by ring
  change inner ℝ (s-C s+Dlt z) s=_
  rw[inner_add_left,inner_sub_left,real_inner_self_eq_norm_sq,hc,hd]
  simp only[C,Dlt,smul_apply,add_apply,sub_apply,inner_smul_left,inner_add_left,inner_sub_left,RCLike.conj_to_real]
  ring

end PlanarArxiv.GroundStateEnergy
