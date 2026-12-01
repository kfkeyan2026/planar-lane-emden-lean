import ProjectionH4AllClassicalNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace RadialPower.ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Bounds on genuine classical within derivatives, including every point
of the closed half-ball. The Hessian is the actual iterated within derivative. -/
def ClassicalHalfBallC2Bound (q : ℝ) (c : E) (r : ℝ) (v : E → ℝ) (N : ℝ) : Prop :=
  let S := Metric.closedBall c r ∩ {x : E | 0 ≤ x 1}
  ContDiffOn ℝ 2 v S ∧
    (∀ x ∈ S,|v x| ≤ N) ∧
    (∀ i : Fin 2,∀ x ∈ S,|fderivWithin ℝ v S x (EuclideanSpace.single i 1)| ≤ N) ∧
    (∀ i j : Fin 2,∀ x ∈ S,
      |iteratedFDerivWithin ℝ 2 v S x ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]| ≤ N) ∧
    (∀ x ∈ S,∀ y ∈ S,|v x-v y| ≤ N*dist x y^(1-2/q)) ∧
    (∀ i : Fin 2,∀ x ∈ S,∀ y ∈ S,
      |fderivWithin ℝ v S x (EuclideanSpace.single i 1)-
        fderivWithin ℝ v S y (EuclideanSpace.single i 1)| ≤ N*dist x y^(1-2/q)) ∧
    (∀ i j : Fin 2,∀ x ∈ S,∀ y ∈ S,
      |iteratedFDerivWithin ℝ 2 v S x ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]-
        iteratedFDerivWithin ℝ 2 v S y ![EuclideanSpace.single i 1,EuclideanSpace.single j 1]| ≤
        N*dist x y^(1-2/q))

theorem compactH4_uniform_classical_halfBall_bound {q : ℝ} (hq : 2 < q)
    {K : Set E} (hK : IsCompact K) {c : E} (hc : 0 ≤ c 1) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ,0 < C ∧ ∀ {f : E → ℝ}
      (w : DeGiorgi.MemW1pWitness 2 f UpperHalfPlane)
      (wd : ∀ i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) UpperHalfPlane)
      (wdd : ∀ i j : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wd i).weakGrad x j) UpperHalfPlane)
      (wddd : ∀ i j k : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => (wdd i j).weakGrad x k) UpperHalfPlane)
      (N : ℝ),0 ≤ N → w22Size w wd ≤ N →
      (∀ i : Fin 2,w22Size (wd i) (wdd i) ≤ N) →
      (∀ i j : Fin 2,w22Size (wdd i j) (wddd i j) ≤ N) →
      f =ᵐ[volume.restrict UpperHalfPlane] K.indicator f →
      ∃ v : E → ℝ,Continuous v ∧
        (v =ᵐ[volume.restrict (Metric.ball c r ∩ UpperHalfPlane)] f) ∧
        ClassicalHalfBallC2Bound q c r v (C*N) := by
  obtain ⟨CH,CS,hCH,hCS,hb⟩ := halfPlane_compactH4_all_classical_norms_uniform hq hK hc hr
  let C := 1+CH+CS
  have hC : 0 < C := by dsimp [C]; linarith
  have hH : CH ≤ C := by dsimp [C]; linarith
  have hS : CS ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro f w wd wdd wddd N hN hv hg hess hs
  obtain ⟨v,hvC,hva,hreg,hgh,hgs,hvh,hhh,hhs,hvs⟩ := hb w wd wdd wddd hs
  have hsup {a B : ℝ} (ha : a ≤ CS*B) (hB : B ≤ N) : a ≤ C*N :=
    ha.trans ((mul_le_mul_of_nonneg_left hB hCS).trans (mul_le_mul_of_nonneg_right hS hN))
  have hhold {a B : ℝ} (x y : E) (ha : a ≤ CH*dist x y^(1-2/q)*B) (hB : B ≤ N) :
      a ≤ (C*N)*dist x y^(1-2/q) := by
    have hd : 0 ≤ dist x y^(1-2/q) := Real.rpow_nonneg dist_nonneg _
    calc
      a ≤ CH*dist x y^(1-2/q)*N := ha.trans (mul_le_mul_of_nonneg_left hB (mul_nonneg hCH hd))
      _ = (CH*N)*dist x y^(1-2/q) := by ring
      _ ≤ (C*N)*dist x y^(1-2/q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH hN) hd
  exact ⟨v,hvC,hva,hreg,fun x hx => hsup (hvs x hx) hv,
    fun i x hx => hsup (hgs i x hx) (hg i),
    fun i j x hx => hsup (hhs i j x hx) (hess j i),
    fun x hx y hy => hhold x y (hvh x hx y hy) hv,
    fun i x hx y hy => hhold x y (hgh i x hx y hy) (hg i),
    fun i j x hx y hy => hhold x y (hhh i j x hx y hy) (hess j i)⟩

end RadialPower.ProjectionBoundaryRegularity
