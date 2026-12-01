import PaperNonlinearExteriorCompactGradient
import PaperNonlinearExteriorHolderAlgebra
import PaperNonlinearExteriorCutoffPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

/-- The commutator is insensitive to the derivative assigned outside the
domain, since all derivatives of the cutoff vanish there. -/
theorem closedCutoffCommutator_eq_of_supported {Ω S : Set E} (hΩ : IsOpen Ω)
    (hS : S⊆Ω) (η u : E→ℝ)
    (hz : ∀x∉S,fderiv ℝ η x=0 ∧ Laplacian.laplacian η x=0) :
    closedCutoffCommutator Ω η u=cutoffCommutator η u := by
  funext x
  by_cases hx:x∈Ω
  · exact closedCutoffCommutator_interior hΩ η u hx
  · have hxS:x∉S := fun h=>hx (hS h)
    obtain ⟨hD,hΔ⟩:=hz x hxS
    simp [closedCutoffCommutator,cutoffCommutator,gradient,hD,hΔ]

/-- Quantitative Holder control of the genuine cutoff commutator follows
only from bounded values and Laplacians on fixed-radius interior balls.
The target sets, cutoff, solution and source bound are selected afterwards. -/
theorem exterior_commutator_holder_of_balls {R d α K : ℝ}
    (hR : 0<R) (hR1 : R≤1) (hd : 0<d) (hα : 0<α) (hα1 : α<1) (hK : 0≤K) :
    ∃C>0,∀O S T : Set E,IsOpen O → S⊆T →
      (∀x∈S,∀y,dist x y≤d→y∈T) → (∀x∈T,ball x (8*R)⊆O) →
      ∀η : E→ℝ,
      (∀x∉S,fderiv ℝ η x=0 ∧ Laplacian.laplacian η x=0) →
      (∀x,‖fderiv ℝ η x‖+|Laplacian.laplacian η x|≤K) →
      (∀x y,‖fderiv ℝ η x-fderiv ℝ η y‖+
        |Laplacian.laplacian η x-Laplacian.laplacian η y|≤K*dist x y^α) →
      ∀u : E→ℝ,∀M : ℝ,0≤M → ContDiffOn ℝ 2 u O →
      (∀x∈O,|u x|≤M) → (∀x∈O,|Laplacian.laplacian u x|≤M) →
      (∀x,|cutoffCommutator η u x|≤C*M) ∧
      ∀x y,|cutoffCommutator η u x-cutoffCommutator η u y|≤C*M*dist x y^α := by
  obtain ⟨B,hB,hlocal⟩:=interior_poisson_C1_holder_of_balls hR hR1 hα hα1
  let C:=2*K*B+6*K*B+4*K*B/d^α+1
  have hC : 0<C := by dsimp [C]; positivity
  have hCval : 2*K*B≤C := by
    have hrest : 0≤6*K*B+4*K*B/d^α+1 := by positivity
    dsimp [C]
    linarith
  have hChold : 6*K*B+4*K*B/d^α≤C := by
    have hk : 0≤2*K*B := by positivity
    dsimp [C]
    linarith
  refine ⟨C,hC,?_⟩
  intro O S T hO hST hneigh hball η hzero hcoef hcoefH u M hM hu hv hΔ
  obtain ⟨hus,huh⟩:=hlocal O T hO hball u M hM hu hv hΔ
  have hBM : 0≤B*M := mul_nonneg hB.le hM
  have hgrad (x:E) : ‖gradient η x‖=‖fderiv ℝ η x‖ := by simp [gradient]
  have hgradDiff (x y:E) : ‖gradient η x-gradient η y‖=‖fderiv ℝ η x-fderiv ℝ η y‖ := by
    simp only [gradient,←map_sub,LinearIsometryEquiv.norm_map]
  have hFzero (x:E) (hx:x∉S) : cutoffCommutator η u x=0 := by
    obtain ⟨hD,hL⟩:=hzero x hx
    simp [cutoffCommutator,gradient,hD,hL]
  have hFs (x:E) (hx:x∈T) : |cutoffCommutator η u x|≤2*K*B*M := by
    have hc : 2*‖fderiv ℝ η x‖+|Laplacian.laplacian η x|≤2*K := by
      have hh:=hcoef x
      nlinarith [abs_nonneg (Laplacian.laplacian η x)]
    calc
      _ ≤ (2*‖fderiv ℝ η x‖+|Laplacian.laplacian η x|)*(|u x|+‖fderiv ℝ u x‖) :=
        cutoffCommutator_bound η u x
      _ ≤ (2*K)*(B*M) := mul_le_mul hc (hus x hx)
        (by positivity) (by positivity)
      _ = _ := by ring
  have hFh (x:E) (hx:x∈T) (y:E) (hy:y∈T) :
      |cutoffCommutator η u x-cutoffCommutator η u y|≤6*K*B*M*dist x y^α := by
    let t:=dist x y^α
    have ht : 0≤t := Real.rpow_nonneg dist_nonneg _
    have hD (z:E) (hz:z∈T) : ‖fderiv ℝ u z‖≤B*M :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hus z hz)
    have hU (z:E) (hz:z∈T) : |u z|≤B*M :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hus z hz)
    have hDx : ‖fderiv ℝ u x-fderiv ℝ u y‖≤(B*M)*t :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans (huh x hx y hy)
    have hUx : |u x-u y|≤(B*M)*t :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans (huh x hx y hy)
    have hg (z:E) : ‖gradient η z‖≤K := by
      rw [hgrad]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hcoef z)
    have hl (z:E) : |Laplacian.laplacian η z|≤K :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hcoef z)
    have hgxy : ‖gradient η x-gradient η y‖≤K*t := by
      rw [hgradDiff]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hcoefH x y)
    have hlxy : |Laplacian.laplacian η x-Laplacian.laplacian η y|≤K*t :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hcoefH x y)
    have h1:=clm_pair_difference_bound hBM hK ht (hD x hx) (hD y hy) (hg x) (hg y) hDx hgxy
    have h2:=scalar_pair_difference_bound hK hBM ht (hl x) (hl y) (hU x hx) (hU y hy) hlxy hUx
    have he : cutoffCommutator η u x-cutoffCommutator η u y=
        -(2*(fderiv ℝ u x (gradient η x)-fderiv ℝ u y (gradient η y))+
          (Laplacian.laplacian η x*u x-Laplacian.laplacian η y*u y)) := by
      dsimp [cutoffCommutator]
      ring
    rw [he,abs_neg]
    have hsum:=abs_add_le
      (2*(fderiv ℝ u x (gradient η x)-fderiv ℝ u y (gradient η y)))
      (Laplacian.laplacian η x*u x-Laplacian.laplacian η y*u y)
    simp only [abs_mul] at hsum
    norm_num at hsum
    change _≤6*K*B*M*t
    nlinarith only [h1,h2,hsum]
  obtain ⟨hs,hh⟩:=supported_holder_from_neighborhood (V:=univ) hd hα.le
    (show 0≤2*K*B*M by positivity) (show 0≤6*K*B*M by positivity)
    (fun x _ hx=>hFzero x hx) (fun x hx y _ hy=>hneigh x hx y hy)
    (fun _ hx=>hST hx.1) (fun x hx=>hFs x hx.1) (fun x hx y hy=>hFh x hx.1 y hy.1)
  refine ⟨fun x=>(hs x (mem_univ _)).trans (mul_le_mul_of_nonneg_right hCval hM),?_⟩
  intro x y
  have hbound : 6*K*B*M+2*(2*K*B*M)/d^α≤C*M := by
    have hh:=mul_le_mul_of_nonneg_right hChold hM
    calc
      _ = (6*K*B+4*K*B/d^α)*M := by ring
      _ ≤ _ := hh
  exact (hh x (mem_univ _) y (mem_univ _)).trans
    (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg dist_nonneg _))

end PlanarArxiv.Construction
