import NonlinearExteriorMultiplierW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ProjectedLinear
open RadialPower.ProjectionSpatial RadialPower.Matching
local notation "E" => PlanarPDE.Plane

/-- The actual shared multiplier has a globally C2 exterior lifting with
uniform ambient jets, including as all concentration scales approach zero. -/
theorem exterior_multiplier_jets_uniform {N:ℕ} {Ω S:Set E}
    (hb:Bornology.IsBounded Ω) (hS:Bornology.IsBounded S)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {r:ℝ} (hr:0<r) :
    ∃C>0,∀δ:Fin N→ℝ,(∀i,0<δ i) → (∀i,δ i≤1) →
      ∀ξ:Fin N→E,(∀i,ξ i∈Ω) → ∀c:Fin N×Fin 2→ℝ,
      let W:=fun x:E=>∑j:Fin N×Fin 2,c j*exteriorTestingKernel χ r hr j.2 (δ j.1) (x-ξ j.1)
      ContDiff ℝ 2 W ∧
      (∀x∈S,∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n W x‖≤C*(∑j,|c j|)) ∧
      ∀x:E,(∀i,r≤‖x-ξ i‖) →
        W x=∑j:Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x := by
  obtain ⟨R,_hR,hRad⟩:=bounded_domain_uniform_radius (hb.union hS)
  obtain ⟨A,hA,hjets⟩:=exteriorTestingKernel_uniform_two_jets hχ hnear hr R
  refine ⟨A,hA,?_⟩
  intro δ hδ hd1 ξ hξ c W
  let F:=fun j:Fin N×Fin 2=>fun x:E=>exteriorTestingKernel χ r hr j.2 (δ j.1) (x-ξ j.1)
  have hF (j:Fin N×Fin 2) : ContDiff ℝ 2 (F j) :=
    ((hjets j.2 (δ j.1) ⟨(hδ j.1).le,hd1 j.1⟩).1).comp (contDiff_id.sub contDiff_const)
  have hW:ContDiff ℝ 2 W := ContDiff.sum (fun j _=>contDiff_const.mul (hF j))
  refine ⟨hW,?_,?_⟩
  · intro x hx n hn
    have hn' : (n:ℕ∞ω)≤2 := by exact_mod_cast hn
    have hj (j:Fin N×Fin 2) : ‖iteratedFDeriv ℝ n (F j) x‖≤A := by
      rw [show F j=(fun y:E=>exteriorTestingKernel χ r hr j.2 (δ j.1) (y-ξ j.1)) from rfl,
        iteratedFDeriv_comp_sub]
      exact (hjets j.2 (δ j.1) ⟨(hδ j.1).le,hd1 j.1⟩).2 (x-ξ j.1)
        (hRad (ξ j.1) (Or.inl (hξ j.1)) x (subset_closure (Or.inr hx))) n hn
    have hcF (j:Fin N×Fin 2) : ContDiffAt ℝ n (fun y:E=>c j*F j y) x :=
      (contDiffAt_const.mul (hF j).contDiffAt).of_le hn'
    rw [show W=(fun y:E=>∑j:Fin N×Fin 2,c j*F j y) from rfl,
      iteratedFDeriv_fun_sum_apply (fun j _=>hcF j)]
    calc
      _ ≤ ∑j,‖iteratedFDeriv ℝ n (fun y:E=>c j*F j y) x‖ := norm_sum_le _ _
      _ ≤ ∑j,|c j| * A := by
        apply Finset.sum_le_sum
        intro j _
        have he:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=c j) (x:=x) ((hF j).contDiffAt.of_le hn')
        simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs] using
          (show ‖iteratedFDeriv ℝ n (fun y:E=>c j • F j y) x‖≤|c j| * A from
            he ▸ (by simpa only [norm_smul,Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hj j) (abs_nonneg (c j))))
      _ = _ := by rw [←Finset.sum_mul]; ring
  · intro x hfar
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [exteriorTestingKernel,exteriorCutoff_eq_one hr (by
      simpa only [sub_zero] using (show r/2≤‖x-ξ j.1‖ by linarith [hfar j.1])),one_mul]
    exact (translationTestingWeight_physical_rational χ (hδ j.1) (ξ j.1) x j.2).symm

end PlanarArxiv.Construction
