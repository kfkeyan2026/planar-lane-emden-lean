import PaperMorseScalarEigenfunction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionWeak Construction
local notation "E" => PlanarPDE.Plane

/-- A real H01 solution of the scalar linearized equation gives the exact
Hessian pairing with every energy vector. This applies to genuine center
tangents whose forcing is the finite multiplier derivative. -/
theorem scalar_forced_form (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    {φ f:E→ℝ}
    (hφ:IsH01Poisson D.region (fun x=>p*(Z.u x)^(p-1)*φ x+f x) φ):
    ∃s:Energy D.isOpen,
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s:E→ℝ)
        =ᵐ[volume.restrict D.region]φ ∧
      ∀k:Energy D.isOpen,inner ℝ (groundStateSchur D Z hp hp s) k=
        ∫x in D.region,f x*valueMap (by norm_num) D.isOpen
          (D.compact.isBounded.subset subset_closure) k x:=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let w:=hφ.1.1.someWitness
  obtain ⟨s,_,hs⟩:=h01_energy_representation (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) hφ.1 w
  have hv:j s=ᵐ[volume.restrict D.region]φ:=by
    change valueMap _ _ _ s=ᵐ[volume.restrict D.region]φ
    rw[hs]
    exact w.memLp.coeFn_toLp
  have hsw:IsH01Poisson D.region (fun x=>p*(Z.u x)^(p-1)*j s x+f x) (j s):=by
    apply poisson_source_congr_ae (hφ.congr_ae hv.symm)
    exact hv.symm.mono fun x hx=>by dsimp only; rw[hx]
  refine ⟨s,hv,?_⟩
  intro k
  obtain ⟨hsi,hpair⟩:=energy_poisson_pairing D s k _ hsw
  obtain ⟨hpi,hpot⟩:=energy_poisson_pairing D (weightU D Z hp s) k _ (weightU_poisson D Z hp s)
  rw[scalar_schur_operator D hp Z,sub_apply,one_apply_eq_self,inner_sub_left,hpair,hpot,
    ←integral_sub hsi hpi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by dsimp only[j]; ring

/-- Finite common sources pair with the actual moments, with their exact
sign. The moment-zero space is therefore form-orthogonal to all such tangents. -/
theorem scalar_multiplier_form (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    {ι:Type*} [Fintype ι] (Q:ι→E→ℝ) (hQ:∀i,MemLp (Q i) 2 (volume.restrict D.region))
    (c:ι→ℝ) {φ:E→ℝ}
    (hφ:IsH01Poisson D.region (fun x=>p*(Z.u x)^(p-1)*φ x+∑i,c i*Q i x) φ):
    ∃s:Energy D.isOpen,
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s:E→ℝ)
        =ᵐ[volume.restrict D.region]φ ∧
      ∀k:Energy D.isOpen,inner ℝ (groundStateSchur D Z hp hp s) k=
        ∑i,c i*(∫x in D.region,Q i x*valueMap (by norm_num) D.isOpen
          (D.compact.isBounded.subset subset_closure) k x):=by
  classical
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  obtain ⟨s,hs,hpair⟩:=scalar_forced_form D hp Z hφ
  refine ⟨s,hs,?_⟩
  intro k
  rw[hpair]
  simp only[Finset.sum_mul]
  have hint(i:ι):Integrable (fun x=>c i*Q i x*j k x) (volume.restrict D.region):=by
    simpa only[Pi.mul_apply,mul_assoc] using
      ((hQ i).integrable_mul (Lp.memLp (j k))).const_mul (c i)
  rw[integral_finsetSum _ (fun i _=>hint i)]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[mul_assoc,integral_const_mul]
  rfl

end PlanarArxiv.GroundStateEnergy
