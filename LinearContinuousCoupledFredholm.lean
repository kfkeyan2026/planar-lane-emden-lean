import LinearFiniteClosedMaps
import LinearFiniteSolutionOperator
import LinearActualKernelOperator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A literal continuous weak coupled solution, including its true domain
orthogonality and a single multiplier shared by both equations. -/
structure ContinuousCoupledSolution {ι : Type*} [Fintype ι]
    (Ω : Set E) (a b : E → ℝ) (q : ι → E → ℝ) (f g u v : E → ℝ)
    (c : ι → ℝ) : Prop where
  hu : ContinuousOn u (closure Ω)
  hv : ContinuousOn v (closure Ω)
  hPu : IsH01Poisson Ω (fun x => a x*v x+(f x+∑i,c i*q i x)) u
  hPv : IsH01Poisson Ω (fun x => b x*u x+(g x+∑i,c i*q i x)) v
  horth : ∀i,(∫x in Ω,q i x*(u x+v x))=0

/-- The compact Dirichlet graph and Fredholm alternative solve the actual
continuous coupled PDE once its genuine homogeneous weak kernel is zero. -/
theorem continuous_coupled_solution_operator {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {ι : Type*} [Fintype ι] (a b : E → ℝ) (q : ι → E → ℝ)
    (ha : ContinuousOn a (closure Ω)) (hb' : ContinuousOn b (closure Ω))
    (hq : ∀i,ContinuousOn (q i) (closure Ω))
    (hker : ∀u v c,ContinuousCoupledSolution Ω a b q (fun _=>0) (fun _=>0) u v c →
      EqOn u (fun _=>0) (closure Ω) ∧ EqOn v (fun _=>0) (closure Ω) ∧ c=0)
    : ∃S : ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(ι→ℝ)),
      ∀(f g : E → ℝ) (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω)),
        let z:=S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
        ContinuousCoupledSolution Ω a b q f g (closedDatumExtension z.1.1) (closedDatumExtension z.1.2) z.2 ∧
          ∀u' v' c',ContinuousCoupledSolution Ω a b q f g u' v' c' →
            EqOn u' (closedDatumExtension z.1.1) (closure Ω) ∧
            EqOn v' (closedDatumExtension z.1.2) (closure Ω) ∧ c'=z.2 := by
  let X := closure Ω →ᵇ ℝ
  let A : X →L[ℝ] X := ContinuousLinearMap.mul ℝ X (closedContinuousDatum hb a ha)
  let B : X →L[ℝ] X := ContinuousLinearMap.mul ℝ X (closedContinuousDatum hb b hb')
  let Q := finiteClosedSource (fun i=>closedContinuousDatum hb (q i) (hq i))
  let O := finiteClosedOrthogonality hΩ hb (fun i=>closedContinuousDatum hb (q i) (hq i))
  obtain ⟨G,hGc,hG⟩ := exists_compact_dirichlet_operator_graph hΩ hb hgraph
  have hbridge (a' : E → ℝ) (ha' : ContinuousOn a' (closure Ω))
      (u v f' : E → ℝ) (hu : ContinuousOn u (closure Ω))
      (hv : ContinuousOn v (closure Ω)) (hf' : ContinuousOn f' (closure Ω)) (c : ι→ℝ) :
      closedContinuousDatum hb u hu=
        G (closedContinuousDatum hb a' ha'*closedContinuousDatum hb v hv+
          (closedContinuousDatum hb f' hf'+Q c)) ↔
        IsH01Poisson Ω (fun x=>a' x*v x+(f' x+∑i,c i*q i x)) u := by
    have he := hG (closedContinuousDatum hb a' ha'*closedContinuousDatum hb v hv+
      (closedContinuousDatum hb f' hf'+Q c))
      (fun x=>a' x*v x+(f' x+∑i,c i*q i x)) u (by
        intro x hx
        simp [Q,finiteClosedSource_apply,closedContinuousDatum_apply]) hu
    constructor
    · intro h
      apply he.mp
      intro x
      exact congrArg (fun w : X=>w x) h
    · intro h
      ext x
      exact he.mpr h x
  have horth (u v : E → ℝ) (hu : ContinuousOn u (closure Ω))
      (hv : ContinuousOn v (closure Ω)) :
      O (closedContinuousDatum hb u hu,closedContinuousDatum hb v hv)=0 ↔
        ∀i,(∫x in Ω,q i x*(u x+v x))=0 := by
    have he (i : ι) : O (closedContinuousDatum hb u hu,closedContinuousDatum hb v hv) i=
        ∫x in Ω,q i x*(u x+v x) := by
      rw [finiteClosedOrthogonality_apply]
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),closedContinuousDatum_apply]
    constructor
    · intro h i
      rw [←he,h]
      rfl
    · intro h
      funext i
      exact (he i).trans (h i)
  have hk : ∀u v c,u=G (A v+Q c) → v=G (B u+Q c) → O (u,v)=0 →
      u=0 ∧ v=0 ∧ c=0 := by
    intro u v c h1 h2 h3
    have hu : ContinuousOn (closedDatumExtension u) (closure Ω) := (closedDatumExtension u).continuous.continuousOn
    have hv : ContinuousOn (closedDatumExtension v) (closure Ω) := (closedDatumExtension v).continuous.continuousOn
    have hp1 : IsH01Poisson Ω
        (fun x=>a x*closedDatumExtension v x+((0:ℝ)+∑i,c i*q i x)) (closedDatumExtension u) := by
      apply (hbridge a ha _ _ _ hu hv continuousOn_const c).mp
      simpa [A,closedContinuousDatum_extension,closedContinuousDatum_zero] using h1
    have hp2 : IsH01Poisson Ω
        (fun x=>b x*closedDatumExtension u x+((0:ℝ)+∑i,c i*q i x)) (closedDatumExtension v) := by
      apply (hbridge b hb' _ _ _ hv hu continuousOn_const c).mp
      simpa [B,closedContinuousDatum_extension,closedContinuousDatum_zero] using h2
    have ho : ∀i,(∫x in Ω,q i x*(closedDatumExtension u x+closedDatumExtension v x))=0 := by
      apply (horth _ _ hu hv).mp
      simpa only [closedContinuousDatum_extension] using h3
    obtain ⟨hu0,hv0,hc0⟩:=hker _ _ c ⟨hu,hv,hp1,hp2,ho⟩
    refine ⟨?_,?_,hc0⟩
    · ext x
      change u x=0
      simpa only [closedDatumExtension_apply u x x.property] using hu0 x.property
    · ext x
      change v x=0
      simpa only [closedDatumExtension_apply v x x.property] using hv0 x.property
  let S := finiteSolutionOperator G A B Q O
  refine ⟨S,?_⟩
  intro f g hf hg
  let F := closedContinuousDatum hb f hf
  let H := closedContinuousDatum hb g hg
  let z := S (F,H)
  have hS := finite_solution_operator_spec G A B Q O hGc hk F H
  have hz : z.1.1=G (A z.1.2+Q z.2)+G F ∧
      z.1.2=G (B z.1.1+Q z.2)+G H ∧ O z.1=0 := hS.1
  have hunique (w : (X×X)×(ι→ℝ))
      (hw : w.1.1=G (A w.1.2+Q w.2)+G F ∧
        w.1.2=G (B w.1.1+Q w.2)+G H ∧ O w.1=0) : w=z :=
    hS.2 w hw.1 hw.2.1 hw.2.2
  let u := closedDatumExtension z.1.1
  let v := closedDatumExtension z.1.2
  have hu : ContinuousOn u (closure Ω) := u.continuous.continuousOn
  have hv : ContinuousOn v (closure Ω) := v.continuous.continuousOn
  have hz1 : z.1.1=G (A z.1.2+(F+Q z.2)) := by
    rw [hz.1,←map_add]
    congr 1
    abel
  have hz2 : z.1.2=G (B z.1.1+(H+Q z.2)) := by
    rw [hz.2.1,←map_add]
    congr 1
    abel
  have hs : ContinuousCoupledSolution Ω a b q f g u v z.2 := by
    refine ⟨hu,hv,?_,?_,?_⟩
    · apply (hbridge a ha u v f hu hv hf z.2).mp
      simpa [A,F,u,v,closedContinuousDatum_extension] using hz1
    · apply (hbridge b hb' v u g hv hu hg z.2).mp
      simpa [B,H,u,v,closedContinuousDatum_extension] using hz2
    · apply (horth u v hu hv).mp
      simpa only [u,v,closedContinuousDatum_extension] using hz.2.2
  refine ⟨hs,?_⟩
  intro u' v' c' hs'
  let U := closedContinuousDatum hb u' hs'.hu
  let V := closedContinuousDatum hb v' hs'.hv
  have hh : ((U,V),c')=z := by
    apply hunique
    refine ⟨?_,?_,(horth _ _ hs'.hu hs'.hv).mpr hs'.horth⟩
    · have hh := (hbridge a ha u' v' f hs'.hu hs'.hv hf c').mpr hs'.hPu
      change U=G (A V+(F+Q c')) at hh
      rw [hh,←map_add]
      exact congrArg G (by abel)
    · have hh := (hbridge b hb' v' u' g hs'.hv hs'.hu hg c').mpr hs'.hPv
      change V=G (B U+(H+Q c')) at hh
      rw [hh,←map_add]
      exact congrArg G (by abel)
  have hu' : U=z.1.1 := congrArg (fun w : (X×X)×(ι→ℝ)=>w.1.1) hh
  have hv' : V=z.1.2 := congrArg (fun w : (X×X)×(ι→ℝ)=>w.1.2) hh
  refine ⟨?_,?_,congrArg (fun w : (X×X)×(ι→ℝ)=>w.2) hh⟩
  · intro x hx
    change U ⟨x,hx⟩=closedDatumExtension z.1.1 x
    rw [hu',closedDatumExtension_apply]
  · intro x hx
    change V ⟨x,hx⟩=closedDatumExtension z.1.2 x
    rw [hv',closedDatumExtension_apply]

end RadialPower.ProjectedLinear


