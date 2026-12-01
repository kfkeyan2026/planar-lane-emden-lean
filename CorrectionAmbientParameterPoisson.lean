import CorrectionParameterPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open NonlinearFixedPoint ProjectedLinear ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem contDiff_direction_hasDerivAt
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : X → Y) {a : X} (v : X) (hF : ContDiffAt ℝ 1 F a) :
    HasDerivAt (fun t : ℝ => F (a+t • v)) (fderiv ℝ F a v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => a+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hf : HasFDerivAt F (fderiv ℝ F a) (a+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using (hF.differentiableAt (by norm_num)).hasFDerivAt
  exact hf.comp_hasDerivAt 0 hγ

/-- Differentiate a C1 ambient representative of the actual augmented zero
equation in any configuration direction. The result is a genuine H01
Poisson equation for the correction derivative, with both multiplier terms. -/
theorem ambient_correction_parameter_poisson
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {Ω : Set E} [CompactSpace (closure Ω)] (hΩ : IsOpen Ω)
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (I : (closure Ω →ᵇ ℝ) →L[ℝ] ℝ)
    (B : X → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : X → ι → closure Ω →ᵇ ℝ)
    (Z : X → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (SU SV : X → closure Ω →ᵇ ℝ)
    {a : X} (v : X)
    (hB : ContDiffAt ℝ 1 B a) (hQ : ContDiffAt ℝ 1 Q a)
    (hZ : ContDiffAt ℝ 1 Z a) (hSU : ContDiffAt ℝ 1 SU a) (hSV : ContDiffAt ℝ 1 SV a)
    (hback : ∀ᶠ b in 𝓝 a, B b = (G (SU b),G (SV b)))
    (hzero : ∀ᶠ b in 𝓝 a, bcfAugmentedMap p q hp hq G I (B b) (Q b)
      (B b+(Z b).1,(Z b).2) = 0) :
    let DZ := fderiv ℝ Z a v
    let DB := fderiv ℝ B a v
    let DQ := fderiv ℝ Q a v
    let DSU := fderiv ℝ SU a v
    let DSV := fderiv ℝ SV a v
    HasDerivAt (fun t : ℝ => Z (a+t • v)) DZ 0 ∧
    HasDerivAt (fun t : ℝ => B (a+t • v)) DB 0 ∧
    HasDerivAt (fun t : ℝ => Q (a+t • v)) DQ 0 ∧
    HasDerivAt (fun t : ℝ => SU (a+t • v)) DSU 0 ∧
    HasDerivAt (fun t : ℝ => SV (a+t • v)) DSV 0 ∧
    IsH01Poisson Ω
      (fun x => p*(max (closedDatumExtension ((B a).2+(Z a).1.2) x) 0)^(p-1)*
        (closedDatumExtension DZ.1.2 x+closedDatumExtension DB.2 x)+
        ∑ i,DZ.2 i*closedDatumExtension (Q a i) x+
        ∑ i,(Z a).2 i*closedDatumExtension (DQ i) x-closedDatumExtension DSU x)
      (closedDatumExtension DZ.1.1) ∧
    IsH01Poisson Ω
      (fun x => q*(max (closedDatumExtension ((B a).1+(Z a).1.1) x) 0)^(q-1)*
        (closedDatumExtension DZ.1.1 x+closedDatumExtension DB.1 x)+
        ∑ i,DZ.2 i*closedDatumExtension (Q a i) x+
        ∑ i,(Z a).2 i*closedDatumExtension (DQ i) x-closedDatumExtension DSV x)
      (closedDatumExtension DZ.1.2) := by
  intro DZ DB DQ DSU DSV
  let γ : ℝ → X := fun t => a+t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ,id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hDB := contDiff_direction_hasDerivAt B v hB
  have hDQ := contDiff_direction_hasDerivAt Q v hQ
  have hDZ := contDiff_direction_hasDerivAt Z v hZ
  have hDSU := contDiff_direction_hasDerivAt SU v hSU
  have hDSV := contDiff_direction_hasDerivAt SV v hSV
  have ht : Tendsto γ (𝓝 0) (𝓝 a) := by
    simpa only [ContinuousAt,γ,zero_smul,add_zero] using hγ.continuousAt
  have hback' := ht.eventually hback
  have hzero' := ht.eventually hzero
  have hQU (i : ι) : HasDerivAt (fun t => Q (γ t) i) (DQ i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => closure Ω →ᵇ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hDQ
  have hDB1 : HasDerivAt (fun t => (B (γ t)).1) DB.1 0 :=
    (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDB
  have hDB2 : HasDerivAt (fun t => (B (γ t)).2) DB.2 0 :=
    (ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDB
  have hDZw : HasDerivAt (fun t => (Z (γ t)).1) DZ.1 0 :=
    (ContinuousLinearMap.fst ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZ
  have hDZ1 : HasDerivAt (fun t => (Z (γ t)).1.1) DZ.1.1 0 :=
    (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZw
  have hDZ2 : HasDerivAt (fun t => (Z (γ t)).1.2) DZ.1.2 0 :=
    (ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZw
  have hDZc : HasDerivAt (fun t => (Z (γ t)).2) DZ.2 0 :=
    (ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZ
  have hc (i : ι) : HasDerivAt (fun t => (Z (γ t)).2 i) (DZ.2 i) 0 :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hDZc
  have hUeq : ∀ᶠ t in 𝓝 (0:ℝ), (B (γ t)).1+(Z (γ t)).1.1 =
      G (bcfPositivePower p hp ((B (γ t)).2+(Z (γ t)).1.2)+
        bcfFiniteSource (Q (γ t)) (Z (γ t)).2) := by
    filter_upwards [hzero'] with t ht
    have hh := congrArg (fun w => w.1.1) ht
    exact sub_eq_zero.mp hh
  have hVeq : ∀ᶠ t in 𝓝 (0:ℝ), (B (γ t)).2+(Z (γ t)).1.2 =
      G (bcfPositivePower q hq ((B (γ t)).1+(Z (γ t)).1.1)+
        bcfFiniteSource (Q (γ t)) (Z (γ t)).2) := by
    filter_upwards [hzero'] with t ht
    have hh := congrArg (fun w => w.1.2) ht
    exact sub_eq_zero.mp hh
  have hU := (differentiated_correction_isH01Poisson p hp G hG
    (fun t => (B (γ t)).1+(Z (γ t)).1.1)
    (fun t => (B (γ t)).2+(Z (γ t)).1.2)
    (fun t => (B (γ t)).1) (fun t => SU (γ t)) (fun t => Q (γ t))
    (fun t => (Z (γ t)).2) (DB.1+DZ.1.1) (DB.2+DZ.1.2) DB.1 DSU DQ DZ.2 0
    (hDB1.add hDZ1) (hDB2.add hDZ2) hDB1 hDSU hQU hc hUeq
    (hback'.mono (fun _ h => congrArg Prod.fst h))).2
  have hV := (differentiated_correction_isH01Poisson q hq G hG
    (fun t => (B (γ t)).2+(Z (γ t)).1.2)
    (fun t => (B (γ t)).1+(Z (γ t)).1.1)
    (fun t => (B (γ t)).2) (fun t => SV (γ t)) (fun t => Q (γ t))
    (fun t => (Z (γ t)).2) (DB.2+DZ.1.2) (DB.1+DZ.1.1) DB.2 DSV DQ DZ.2 0
    (hDB2.add hDZ2) (hDB1.add hDZ1) hDB2 hDSV hQU hc hVeq
    (hback'.mono (fun _ h => congrArg Prod.snd h))).2
  refine ⟨hDZ,hDB,hDQ,hDSU,hDSV,?_,?_⟩
  · have huu : IsH01Poisson Ω _ (closedDatumExtension DZ.1.1) := hU.congr_ae (by
      filter_upwards [MeasureTheory.self_mem_ae_restrict hΩ.measurableSet] with x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,add_sub_cancel_left])
    apply isH01Poisson_source_congr hΩ huu
    intro x hx
    have he : closedDatumExtension (DB.2+DZ.1.2) x =
        closedDatumExtension DZ.1.2 x+closedDatumExtension DB.2 x := by
      simp only [closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
      exact add_comm _ _
    simp only [γ,zero_smul,add_zero,he]
  · have hvv : IsH01Poisson Ω _ (closedDatumExtension DZ.1.2) := hV.congr_ae (by
      filter_upwards [MeasureTheory.self_mem_ae_restrict hΩ.measurableSet] with x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,add_sub_cancel_left])
    apply isH01Poisson_source_congr hΩ hvv
    intro x hx
    have he : closedDatumExtension (DB.1+DZ.1.1) x =
        closedDatumExtension DZ.1.1 x+closedDatumExtension DB.1 x := by
      simp only [closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply]
      exact add_comm _ _
    simp only [γ,zero_smul,add_zero,he]

end RadialPower.TransportCorrection
