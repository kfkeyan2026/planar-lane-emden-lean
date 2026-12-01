import ConstructedNondegenerateWeakFredholm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace RadialPower.Nondegenerate
open ProjectionWeak ProjectedLinear NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The kernel conclusion has the original physical coefficients p V^(p-1)
and q U^(q-1), for all genuine H01 weak representatives. -/
theorem physical_weak_kernel_zero {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω) (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (hGc:IsCompactOperator G) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (U V:E→ℝ)
    (ha:∀x:closure Ω,a.1 x=U x ∧a.2 x=V x)
    (hpos:∀x∈Ω,0≤U x ∧0≤V x)
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0)
    {f g:E→ℝ} (hf:IsH01Poisson Ω (fun x=>p*(V x)^(p-1)*g x) f)
    (hg:IsH01Poisson Ω (fun x=>q*(U x)^(q-1)*f x) g) :
    f=ᵐ[volume.restrict Ω]0 ∧g=ᵐ[volume.restrict Ω]0 := by
  apply positive_power_weak_kernel_zero hΩ hb p q hp hq G hGc hG a hker
  · apply isH01Poisson_source_congr hΩ hf
    intro x hx
    dsimp only
    rw [closedDatumExtension_apply _ x (subset_closure hx),(ha ⟨x,subset_closure hx⟩).2,
      max_eq_left (hpos x hx).2]
  · apply isH01Poisson_source_congr hΩ hg
    intro x hx
    dsimp only
    rw [closedDatumExtension_apply _ x (subset_closure hx),(ha ⟨x,subset_closure hx⟩).1,
      max_eq_left (hpos x hx).1]

theorem continuous_kernel_pointwise_zero {Ω:Set E} (hΩ:IsOpen Ω)
    {f g:E→ℝ} (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (he:f=ᵐ[volume.restrict Ω]0 ∧g=ᵐ[volume.restrict Ω]0) :
    EqOn f (fun _=>0) (closure Ω) ∧EqOn g (fun _=>0) (closure Ω) := by
  constructor
  · exact (Measure.eqOn_open_of_ae_eq he.1 hΩ (hf.mono subset_closure) continuousOn_const).of_subset_closure
      hf continuousOn_const subset_closure (Subset.refl _)
  · exact (Measure.eqOn_open_of_ae_eq he.2 hΩ (hg.mono subset_closure) continuousOn_const).of_subset_closure
      hg continuousOn_const subset_closure (Subset.refl _)

/-- The real Dirichlet graph identifies actual positive-part PDE solutions
with zeros of the residual used in the genuine Banach-space IFT. -/
theorem physical_positive_part_residual_zero {Ω:Set E} [CompactSpace (closure Ω)]
    (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (U V:E→ℝ)
    (ha:∀x:closure Ω,a.1 x=U x ∧a.2 x=V x)
    (hU:ContinuousOn U (closure Ω)) (hV:ContinuousOn V (closure Ω))
    (hPU:IsH01Poisson Ω (fun x=>(max (V x) 0)^p) U)
    (hPV:IsH01Poisson Ω (fun x=>(max (U x) 0)^q) V) :
    bcfDirichletResidual p q hp hq G a=0 := by
  have hu:a.1=G (bcfPositivePower p hp a.2):=by
    ext x
    rw [(ha x).1]
    apply (hG (bcfPositivePower p hp a.2) _ U ?_ hU).mpr hPU x
    intro y hy
    change (max (V y) 0)^p=(max (a.2 ⟨y,subset_closure hy⟩) 0)^p
    rw [(ha ⟨y,subset_closure hy⟩).2]
  have hv:a.2=G (bcfPositivePower q hq a.1):=by
    ext x
    rw [(ha x).2]
    apply (hG (bcfPositivePower q hq a.1) _ V ?_ hV).mpr hPV x
    intro y hy
    change (max (U y) 0)^q=(max (a.1 ⟨y,subset_closure hy⟩) 0)^q
    rw [(ha ⟨y,subset_closure hy⟩).1]
  apply Prod.ext
  · exact sub_eq_zero.mpr hu
  · exact sub_eq_zero.mpr hv

/-- At fixed p,q, the same physical solution is isolated among all actual
positive-part Dirichlet solutions, in the supremum norm on the closed domain. -/
theorem physical_positive_part_solution_isolated {Ω:Set E} [CompactSpace (closure Ω)]
    (hb:Bornology.IsBounded Ω) (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (hGc:IsCompactOperator G) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (U V:E→ℝ)
    (ha:∀x:closure Ω,a.1 x=U x ∧a.2 x=V x)
    (hU:ContinuousOn U (closure Ω)) (hV:ContinuousOn V (closure Ω))
    (hPU:IsH01Poisson Ω (fun x=>(max (V x) 0)^p) U)
    (hPV:IsH01Poisson Ω (fun x=>(max (U x) 0)^q) V)
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0) :
    ∃r:ℝ,0<r ∧∀u v:E→ℝ,∀hu:ContinuousOn u (closure Ω),∀hv:ContinuousOn v (closure Ω),
      ‖(closedContinuousDatum hb u hu,closedContinuousDatum hb v hv)-a‖<r →
      IsH01Poisson Ω (fun x=>(max (v x) 0)^p) u →
      IsH01Poisson Ω (fun x=>(max (u x) 0)^q) v →
      EqOn u U (closure Ω) ∧EqOn v V (closure Ω) := by
  obtain ⟨r,hr,hiso⟩:=bcfDirichlet_solution_isolated p q hp hq G hGc a hker
  have ha0:=physical_positive_part_residual_zero p q hp hq G hG a U V ha hU hV hPU hPV
  refine ⟨r,hr,?_⟩
  intro u v hu hv hnorm hpu hpv
  let b:=(closedContinuousDatum hb u hu,closedContinuousDatum hb v hv)
  have hb0:=physical_positive_part_residual_zero p q hp hq G hG b u v
    (fun _=>⟨rfl,rfl⟩) hu hv hpu hpv
  have he:b=a:=hiso b (by simpa only [mem_ball,dist_eq_norm,b] using hnorm) (hb0.trans ha0.symm)
  constructor
  · intro x hx
    have hh:=congrArg (fun z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>z.1 ⟨x,hx⟩) he
    exact hh.trans (ha ⟨x,hx⟩).1
  · intro x hx
    have hh:=congrArg (fun z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>z.2 ⟨x,hx⟩) he
    exact hh.trans (ha ⟨x,hx⟩).2

end RadialPower.Nondegenerate
