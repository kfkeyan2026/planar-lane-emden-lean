import RobinMinimumLocalVector
import RobinMinimumConnectedTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

def coordinateTranslation (a : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := z+a
  invFun z := z-a
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

theorem smoothArea_coordinateTranslation (a : ℝ × ℝ) :
    SmoothAreaProperties (coordinateTranslation a) := by
  refine ⟨?_,contDiff_id.add contDiff_const,
    contDiff_id.sub contDiff_const,⟨_,LipschitzWith.id.add (LipschitzWith.const a)⟩,
    ⟨_,LipschitzWith.id.sub (LipschitzWith.const a)⟩⟩
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right (volume : Measure ℝ) a.1).prod
    (measurePreserving_add_right (volume : Measure ℝ) a.2)

def HasLocalAreaTransport (Ω : Set (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  ∃T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),SmoothAreaProperties T ∧
    ∃K : Set (ℝ × ℝ),IsCompact K ∧ K ⊆ Ω ∧
      (∀x,x ∉ K → T x=x) ∧ ∀ᶠx in 𝓝 a,T x=x+(b-a)

theorem HasLocalAreaTransport.symm {Ω : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (h : HasLocalAreaTransport Ω a b) : HasLocalAreaTransport Ω b a := by
  obtain ⟨T,hT,K,hK,hKΩ,hfar,hnear⟩ := h
  have hab : T a=b := by
    have hx := mem_of_mem_nhds hnear
    change T a=a+(b-a) at hx
    calc T a=a+(b-a) := hx
      _=b := by abel
  have hba : T.symm b=a := T.symm_apply_eq.mpr hab.symm
  refine ⟨T.symm,hT.symm,K,hK,hKΩ,?_,?_⟩
  · intro x hx
    exact T.symm_apply_eq.mpr (hfar x hx).symm
  · have hc : Tendsto T.symm (𝓝 b) (𝓝 a) := by
      rw [←hba]
      exact T.symm.continuous.tendsto b
    filter_upwards [hc.eventually hnear] with x hx
    rw [T.apply_symm_apply] at hx
    calc T.symm x=(T.symm x+(b-a))+(a-b) := by abel
      _=x+(a-b) := congrArg (fun z => z+(a-b)) hx.symm

theorem HasLocalAreaTransport.trans {Ω : Set (ℝ × ℝ)} {a b c : ℝ × ℝ}
    (h : HasLocalAreaTransport Ω a b) (h' : HasLocalAreaTransport Ω b c) :
    HasLocalAreaTransport Ω a c := by
  obtain ⟨T,hT,K,hK,hKΩ,hfar,hnear⟩ := h
  obtain ⟨S,hS,L,hL,hLΩ,hfar',hnear'⟩ := h'
  have hab : T a=b := by
    have hx := mem_of_mem_nhds hnear
    change T a=a+(b-a) at hx
    calc T a=a+(b-a) := hx
      _=b := by abel
  refine ⟨T.trans S,hT.trans hS,K∪L,hK.union hL,union_subset hKΩ hLΩ,?_,?_⟩
  · intro x hx
    have hx' := not_or.mp hx
    change S (T x)=x
    rw [hfar x hx'.1,hfar' x hx'.2]
  · have hc : Tendsto T (𝓝 a) (𝓝 b) := by
      rw [←hab]
      exact T.continuous.tendsto a
    filter_upwards [hnear,hc.eventually hnear'] with x hx hSx
    change S (T x)=x+(c-a)
    rw [hSx,hx]
    abel

theorem exists_coordinate_transport_locally {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {a : ℝ × ℝ} (ha : a∈Ω) :
    ∃r>0,∀b∈ball a r,HasLocalAreaTransport Ω a b := by
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hΩ a ha
  let e := R/8
  have he : 0 < e := by dsimp [e];positivity
  refine ⟨e/8,by positivity,?_⟩
  intro b hb
  obtain ⟨T,hT,hnear,hfar,_,_⟩ := exists_local_vector_transport he
    (d := b-a) (by simpa only [mem_ball,dist_eq_norm] using hb)
  let A := coordinateTranslation a
  let S := (A.symm.trans T).trans A
  refine ⟨S,((smoothArea_coordinateTranslation a).symm.trans hT).trans
    (smoothArea_coordinateTranslation a),closedBall a (4*e),isCompact_closedBall _ _,?_,?_,?_⟩
  · intro x hx
    apply hball
    simp only [mem_closedBall] at hx
    exact hx.trans_lt (by dsimp [e];linarith)
  · intro x hx
    change T (x-a)+a=x
    rw [hfar]
    · exact sub_add_cancel x a
    · simpa only [mem_closedBall,dist_eq_norm,not_le] using (not_le.mp hx).le
  · filter_upwards [ball_mem_nhds a (show 0 < e/8 by positivity)] with x hx
    change T (x-a)+a=x+(b-a)
    rw [hnear (x-a) (by simpa only [mem_ball,dist_eq_norm] using hx)]
    abel

/-- Actual local bump constructions and connectedness yield a global
smooth area-preserving transport between any two prescribed interior points. -/
theorem exists_coordinate_transport {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) {a b : ℝ × ℝ} (ha : a∈Ω) (hb : b∈Ω) :
    HasLocalAreaTransport Ω a b := by
  apply transport_relation_of_local hconn (HasLocalAreaTransport Ω) _ _ _ ha hb
  · intro x hx
    obtain ⟨r,hr,hl⟩ := exists_coordinate_transport_locally hΩ hx
    exact ⟨r,hr,fun y hy _ => hl y hy⟩
  · intro x y z _ _ _ hxy hyz
    exact hxy.trans hyz
  · intro x y _ _ hxy
    exact hxy.symm

end PlanarPDE.RobinMinimum
