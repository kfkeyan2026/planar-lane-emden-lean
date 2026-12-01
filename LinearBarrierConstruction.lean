import LinearBarrierRadial
import LinearBarrierPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff BigOperators
namespace RadialPower.LinearBarrier
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge

def barrier {n : ℕ} (w : Plane→ℝ) (σ R : ℝ) (δ : Fin n→ℝ)
    (ξ : Fin n→Plane) (x : Plane) : ℝ :=
  1+w x+∑ i,radialBracket σ (R*δ i) (ξ i) x

def exteriorDomain {n : ℕ} (Ω : Set Plane) (R : ℝ) (δ : Fin n→ℝ)
    (ξ : Fin n→Plane) : Set Plane :=
  {x | x∈Ω ∧ ∀i,R*δ i<‖x-ξ i‖}

theorem laplacian_finite_sum {n : ℕ} {f : Fin n→Plane→ℝ} {x : Plane}
    (hf : ∀i,ContDiffAt ℝ 2 (f i) x) :
    Laplacian.laplacian (fun y=>∑ i,f i y) x = ∑i,Laplacian.laplacian (f i) x := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  rw [iteratedFDeriv_fun_sum_apply (fun i _=>hf i)]
  simp only [sum_apply]
  exact Finset.sum_comm

theorem barrier_bounds {n : ℕ} {w : Plane→ℝ} {σ R C : ℝ}
    {δ : Fin n→ℝ} {ξ : Fin n→Plane} {x : Plane}
    (hw : 0≤w x) (hW : w x≤C) (hσ : 0≤σ) (hR : 0<R)
    (hδ : ∀i,0<δ i) (hx : ∀i,R*δ i≤‖x-ξ i‖) :
    1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤1+C+n := by
  have hl : 0≤∑i,radialBracket σ (R*δ i) (ξ i) x :=
    Finset.sum_nonneg (fun i _=>(radialBracket_bounds hσ (mul_pos hR (hδ i)) (hx i)).1)
  have hu : (∑i,radialBracket σ (R*δ i) (ξ i) x)≤n := by
    calc
      _ ≤ ∑ _i : Fin n,(1:ℝ) := Finset.sum_le_sum
        (fun i _=>(radialBracket_bounds hσ (mul_pos hR (hδ i)) (hx i)).2)
      _ = n := by simp
  dsimp [barrier]
  constructor <;> linarith

theorem barrier_contDiffAt {n : ℕ} {w : Plane→ℝ} {σ R : ℝ}
    {δ : Fin n→ℝ} {ξ : Fin n→Plane} {x : Plane}
    (hw : ContDiffAt ℝ 2 w x) (hR : 0<R) (hδ : ∀i,0<δ i)
    (hx : ∀i,x≠ξ i) : ContDiffAt ℝ 2 (barrier w σ R δ ξ) x := by
  apply (contDiffAt_const.add hw).add
  exact ContDiffAt.sum (fun i _=>radialBracket_contDiffAt (mul_pos hR (hδ i)) (hx i))

theorem barrier_negative_laplacian {n : ℕ} {w : Plane→ℝ} {σ R : ℝ}
    {δ : Fin n→ℝ} {ξ : Fin n→Plane} {x : Plane}
    (hw : ContDiffAt ℝ 2 w x) (hLap : -Laplacian.laplacian w x=1)
    (hR : 0<R) (hδ : ∀i,0<δ i) (hx : ∀i,x≠ξ i) :
    -Laplacian.laplacian (barrier w σ R δ ξ) x =
      1+∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ) := by
  have hc (i : Fin n) := radialBracket_contDiffAt (σ:=σ) (mul_pos hR (hδ i)) (hx i)
  have hs := ((contDiffAt_const (c:=(1:ℝ))).add hw).laplacian_add
    (ContDiffAt.sum (s:=Finset.univ) (fun i _=>hc i))
  change Laplacian.laplacian (barrier w σ R δ ξ) x =
    Laplacian.laplacian (fun y : Plane=>1+w y) x+
      Laplacian.laplacian (fun y=>∑i,radialBracket σ (R*δ i) (ξ i) y) x at hs
  have ha := (contDiffAt_const (c:=(1:ℝ))).laplacian_add hw
  change Laplacian.laplacian (fun y : Plane=>1+w y) x = _ at ha
  rw [hs,ha,laplacian_const,Pi.zero_apply,zero_add,laplacian_finite_sum hc,
    neg_add_rev,←Finset.sum_neg_distrib,hLap,add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>radialBracket_negative_laplacian
    (mul_pos hR (hδ i)) (hx i))

/-- The actual classical barrier on the punctured domain, with its exact
Laplacian and bounds independent of the radii and centres. -/
theorem exists_barrier_base {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) (n : ℕ) :
    ∃ (w : Plane→ℝ) (C : ℝ),0<C ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀ (σ R : ℝ) (δ : Fin n→ℝ) (ξ : Fin n→Plane),0≤σ→0<R→
        (∀i,0<δ i)→∀x∈exteriorDomain Ω R δ ξ,
          ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
          1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤C ∧
          -Laplacian.laplacian (barrier w σ R δ ξ) x=
            1+∑i,σ^2*(R*δ i)^σ*‖x-ξ i‖^(-2-σ) := by
  obtain ⟨w,C,hC,hw,hP,hz,hLap,hb⟩ := exists_classical_torsion hΩ hΩb hgraph
  refine ⟨w,1+C+n,by positivity,hw,hP,hz,?_⟩
  intro σ R δ ξ hσ hR hδ x hx
  have hxΩ := hx.1
  have hxn (i : Fin n) : x≠ξ i := by
    have hh : 0<‖x-ξ i‖ := (mul_pos hR (hδ i)).trans (hx.2 i)
    exact sub_ne_zero.mp (norm_pos_iff.mp hh)
  have hwx : ContDiffAt ℝ 2 w x := (hw x (subset_closure hxΩ)).contDiffAt
    (mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)
  have hbds := barrier_bounds (hb x (subset_closure hxΩ)).1
    (hb x (subset_closure hxΩ)).2 hσ hR hδ (fun i=>(hx.2 i).le)
  exact ⟨barrier_contDiffAt hwx hR hδ hxn,hbds.1,hbds.2,
    barrier_negative_laplacian hwx (hLap x hxΩ) hR hδ hxn⟩

end RadialPower.LinearBarrier
