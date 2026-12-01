import LinearDirichletData
import ProjectionPoissonEnergyNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem closed_dirichlet_difference_poisson {Ω : Set E} (hΩ : IsOpen Ω)
    (f g : closure Ω →ᵇ ℝ) (u v : E→ℝ)
    (hu : IsH01Poisson Ω (closedDatumExtension f) u)
    (hv : IsH01Poisson Ω (closedDatumExtension g) v) :
    IsH01Poisson Ω (closedDatumExtension (f-g)) (fun x=>u x-v x) := by
  have hs := isH01Poisson_add hΩ hu (isH01Poisson_smul hΩ hv (-1))
  have hs' : IsH01Poisson Ω (fun x=>closedDatumExtension f x-closedDatumExtension g x)
      (fun x=>u x-v x) := by simpa only [neg_one_mul,sub_eq_add_neg] using hs
  exact isH01Poisson_source_congr hΩ hs' (by
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx)]
    rfl)

/-- Every genuine weak-gradient witness of the solution difference satisfies
the H1 bound; no chosen derivative or zero trace is an extra assumption. -/
theorem closed_dirichlet_H1_stability {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0<C ∧ ∀ f g : closure Ω →ᵇ ℝ,∀ u v : E→ℝ,
      IsH01Poisson Ω (closedDatumExtension f) u →
      IsH01Poisson Ω (closedDatumExtension g) v →
      ∀ w : DeGiorgi.MemW1pWitness 2 (fun x=>u x-v x) Ω,w12Size w≤C*‖f-g‖ := by
  obtain ⟨C,hC,hbound⟩ := isH01Poisson_uniform_w12Size_of_source_bound hΩ hb
  refine ⟨C,hC,?_⟩
  intro f g u v hu hv w
  apply hbound (closedDatumExtension (f-g)) (fun x=>u x-v x)
    (continuous_memLp_two_bounded hΩ hb (closedDatumExtension (f-g)).continuous)
    (closed_dirichlet_difference_poisson hΩ f g u v hu hv) ‖f-g‖ (norm_nonneg _) ?_ w
  intro x _hx
  rw [←closedDatumExtension_norm (f-g)]
  exact (closedDatumExtension (f-g)).norm_coe_le_norm x

theorem closed_dirichlet_family_H1_continuousAt {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {T : Type*} [TopologicalSpace T] (F : T→closure Ω →ᵇ ℝ) (u : T→E→ℝ)
    (hP : ∀ t,IsH01Poisson Ω (closedDatumExtension (F t)) (u t))
    {t₀ : T} (hF : ContinuousAt F t₀) :
    (∀ t,DeGiorgi.MemH01 (fun x=>u t x-u t₀ x) Ω) ∧
    ∃ w : ∀ t,DeGiorgi.MemW1pWitness 2 (fun x=>u t x-u t₀ x) Ω,
      Tendsto (fun t=>w12Size (w t)) (𝓝 t₀) (𝓝 0) ∧
      ∀ w' : ∀ t,DeGiorgi.MemW1pWitness 2 (fun x=>u t x-u t₀ x) Ω,
        Tendsto (fun t=>w12Size (w' t)) (𝓝 t₀) (𝓝 0) := by
  have hd (t) := closed_dirichlet_difference_poisson hΩ (F t) (F t₀) (u t) (u t₀) (hP t) (hP t₀)
  obtain ⟨C,_hC,hbound⟩ := closed_dirichlet_H1_stability hΩ hb
  have ht : Tendsto (fun t=>C*‖F t-F t₀‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul ((hF.tendsto.sub (tendsto_const_nhds (x:=F t₀))).norm)
  have hall (w : ∀ t,DeGiorgi.MemW1pWitness 2 (fun x=>u t x-u t₀ x) Ω) :
      Tendsto (fun t=>w12Size (w t)) (𝓝 t₀) (𝓝 0) :=
    squeeze_zero (fun t=>w12Size_nonneg (w t))
      (fun t=>hbound (F t) (F t₀) (u t) (u t₀) (hP t) (hP t₀) (w t)) ht
  exact ⟨fun t=>(hd t).1,fun t=>DeGiorgi.MemW1p.someWitness (hd t).1.1,hall _,hall⟩

end RadialPower.ProjectedLinear
