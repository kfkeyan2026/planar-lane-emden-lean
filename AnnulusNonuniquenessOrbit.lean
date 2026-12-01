import AnnulusNonuniquenessProbability
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Separation.Connected

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarPDE.AnnulusNonuniqueness

variable (D : Domain) (hrot : ∀θ x,x∈D.region ↔ planeRotation θ x∈D.region)
include hrot

/-- The orbit uses the actual continuous functions on the original closure. -/
def rotationOrbit (w : Plane→ℝ) (hw : ContinuousOn w (closure D.region))
    (θ : ℝ) : C(closure D.region,ℝ) :=
  ⟨fun x=>w (planeRotation θ x),hw.comp_continuous
    ((planeRotation θ).continuous.comp continuous_subtype_val)
    (fun x=>symmetry_closure_maps (planeRotation θ) (hrot θ) x.property)⟩

theorem rotationOrbit_continuous (w : Plane→ℝ) (hw : ContinuousOn w (closure D.region)) :
    Continuous (rotationOrbit D hrot w hw) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun t : ℝ×closure D.region => w (planeRotation t.1 t.2))
  let F : ℝ×closure D.region→Plane := fun t=>planeRotation t.1 t.2
  have hp : Continuous (fun t : ℝ×closure D.region => (t.1,(t.2:Plane))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F := by
    convert! planeRotation_joint_continuous.comp hp using 1
  have hm : ∀t,F t∈closure D.region := fun t=>
    symmetry_closure_maps (planeRotation t.1) (hrot t.1) t.2.property
  exact hw.comp_continuous (f := F) hF hm

/-- A nontrivial half turn forces genuinely nontrivial arbitrarily small
rotations, by finitely composing a step of size pi/n. -/
theorem small_rotation_not_fixed {Y : Type*} (f : Plane→Y)
    (hhalf : ¬EqOn (fun x=>f (-x)) f (closure D.region)) {ε : ℝ} (hε : 0<ε) :
    ∃θ : ℝ,|θ|<ε ∧ ¬EqOn (fun x=>f (planeRotation θ x)) f (closure D.region) := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.pi/ε)
  have hnpos : (0:ℝ)<n := (div_pos Real.pi_pos hε).trans hn
  let θ := Real.pi/(n:ℝ)
  have hθ : |θ|<ε := by
    rw [abs_of_pos (div_pos Real.pi_pos hnpos)]
    apply (div_lt_iff₀ hnpos).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith
  have hstep := h θ hθ
  have hi : ∀k : ℕ,EqOn (fun x=>f (planeRotation ((k:ℝ)*θ) x)) f (closure D.region) := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero,zero_mul,planeRotation_zero]; exact eqOn_refl _ _
    | succ k ih =>
      intro x hx
      change f (planeRotation ((↑(k+1):ℝ)*θ) x)=f x
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,planeRotation_add]
      exact (ih (symmetry_closure_maps (planeRotation θ) (hrot θ) hx)).trans (hstep hx)
  apply hhalf
  have he : (n:ℝ)*θ=Real.pi := by dsimp [θ]; field_simp
  simpa only [he,planeRotation_pi] using hi n

omit hrot in
/-- The exact closed-pair norm used in the manuscript is the sum of the two
supremum norms, rather than the native maximum product norm. -/
def pairSumNorm [CompactSpace (closure D.region)] (F G : C(closure D.region,ℝ)×C(closure D.region,ℝ)) : ℝ :=
  ‖F.1-G.1‖+‖F.2-G.2‖

/-- Small different rotations can be selected with an arbitrary angle bound
and arbitrary original sum-norm error. -/
theorem small_rotation_sum_close [CompactSpace (closure D.region)]
    (u v : Plane→ℝ) (hu : ContinuousOn u (closure D.region)) (hv : ContinuousOn v (closure D.region))
    (hhalf : ¬EqOn (fun x=>(u (-x),v (-x))) (fun x=>(u x,v x)) (closure D.region))
    {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃θ : ℝ,|θ|<η ∧
      ¬EqOn (fun x=>(u (planeRotation θ x),v (planeRotation θ x))) (fun x=>(u x,v x)) (closure D.region) ∧
      ‖rotationOrbit D hrot u hu θ-rotationOrbit D hrot u hu 0‖+
        ‖rotationOrbit D hrot v hv θ-rotationOrbit D hrot v hv 0‖<ε := by
  have hc : Continuous (fun θ=>‖rotationOrbit D hrot u hu θ-rotationOrbit D hrot u hu 0‖+
      ‖rotationOrbit D hrot v hv θ-rotationOrbit D hrot v hv 0‖) :=
    ((rotationOrbit_continuous D hrot u hu).sub continuous_const).norm.add
      ((rotationOrbit_continuous D hrot v hv).sub continuous_const).norm
  have hnear : ∀ᶠθ in 𝓝 (0:ℝ),‖rotationOrbit D hrot u hu θ-rotationOrbit D hrot u hu 0‖+
      ‖rotationOrbit D hrot v hv θ-rotationOrbit D hrot v hv 0‖<ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨θ,hθ,hdiff⟩ := small_rotation_not_fixed D hrot (fun x=>(u x,v x)) hhalf (lt_min hδ hη)
  refine ⟨θ,hθ.trans_le (min_le_right _ _),hdiff,hball ?_⟩
  simpa only [mem_ball,Real.dist_eq,sub_zero] using hθ.trans_le (min_le_left δ η)

/-- The true continuous rotation orbit is infinite whenever the half turn is
nontrivial; no classification of closed subgroups is used. -/
theorem rotation_orbit_infinite (u v : Plane→ℝ)
    (hu : ContinuousOn u (closure D.region)) (hv : ContinuousOn v (closure D.region))
    (hhalf : ¬EqOn (fun x=>(u (-x),v (-x))) (fun x=>(u x,v x)) (closure D.region)) :
    (range (fun θ=>(rotationOrbit D hrot u hu θ,rotationOrbit D hrot v hv θ))).Infinite := by
  have hc := (rotationOrbit_continuous D hrot u hu).prodMk (rotationOrbit_continuous D hrot v hv)
  apply (isPreconnected_range hc).infinite_of_nontrivial
  refine ⟨_,mem_range_self Real.pi,_,mem_range_self 0,?_⟩
  intro he
  apply hhalf
  intro x hx
  have hU := congrArg (fun F : C(closure D.region,ℝ)×C(closure D.region,ℝ)=>F.1 ⟨x,hx⟩) he
  have hV := congrArg (fun F : C(closure D.region,ℝ)×C(closure D.region,ℝ)=>F.2 ⟨x,hx⟩) he
  exact Prod.ext (by simpa only [rotationOrbit,ContinuousMap.coe_mk,planeRotation_pi,planeRotation_zero] using hU)
    (by simpa only [rotationOrbit,ContinuousMap.coe_mk,planeRotation_pi,planeRotation_zero] using hV)

end PlanarPDE.AnnulusNonuniqueness
