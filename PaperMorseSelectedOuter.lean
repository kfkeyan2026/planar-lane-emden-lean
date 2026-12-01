import PaperConstructionSelectedOuter
import PaperResidualExteriorGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction RadialPower.ReducedEquations
open RadialPower.Matching
local notation "E" => PlanarPDE.Plane

/-- The actual selected outer Green expansion gives unscaled uniform
decay on every closed-domain compact set avoiding the centers. -/
theorem selected_outer_unscaled_zero (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→E)
    (ha:a∈admissibleConfigurations N D.region) (hout:SelectedOuterLimit A Ξ a)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁):
    ∀T:Set E,IsCompact T→T⊆closure D.region\Set.range a→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|(A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ) x|<ε:=by
  classical
  intro T hT hsub ε hε
  obtain ⟨r,hr,hth⟩:=hT.exists_thickening_subset_open
    (Set.finite_range a).isClosed.isOpen_compl (fun x hx=>(hsub hx).2)
  have hfar:∀x∈T,∀i,r≤‖x-a i‖:=by
    intro x hx i
    apply le_of_not_gt
    intro hd
    have ht:a i∈thickening r T:=mem_thickening_iff.mpr ⟨x,hx,by
      simpa only[dist_eq_norm,norm_sub_rev] using hd⟩
    exact hth ht (mem_range_self i)
  obtain ⟨B,hB,hbound⟩:=canonical_green_closed_exterior_bound D.isOpen hb hg
    (Set.finite_range a).isCompact (by rintro y ⟨i,rfl⟩;exact ha.1 i) hr
  let C:=1+∑i:Fin N,|canonicalOuterCoefficientU κ| * B
  have hC:0<C:=by dsimp[C];positivity
  obtain ⟨Q,_hPQ,hQ⟩:=hout.outer_C1 r hr 1 zero_lt_one
  have hlim:Tendsto (fun n=>C/p n) atTop (𝓝 0):=by
    simpa only[div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hpt).const_mul C
  filter_upwards[hpt.eventually (eventually_ge_atTop Q),hlim.eventually (eventually_lt_nhds hε)] with n hn hnε
  intro x hx
  have hpn:0<p n:=by have:=hp2 n;linarith
  have hh:=(hQ (p n) (hp n) hn κ x (hsub hx).1 (hfar x hx)).2.2 0 (by omega)
  simp only[norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hh
  have hgB:|(∑i,canonicalOuterCoefficientU κ*canonicalGreen D.isOpen hb hg (x,a i))|≤
      ∑i:Fin N,|canonicalOuterCoefficientU κ| * B:=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw[abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound (a i) (mem_range_self i) x (hsub hx).1 (hfar x hx i))
      (abs_nonneg _)
  have hu:|p n*(A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ) x|≤C:=by
    have htri:=abs_add_le
      (p n*(A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ) x-
        ∑i,canonicalOuterCoefficientU κ*canonicalGreen D.isOpen hb hg (x,a i))
      (∑i,canonicalOuterCoefficientU κ*canonicalGreen D.isOpen hb hg (x,a i))
    rw[sub_add_cancel] at htri
    dsimp[C]
    nlinarith only[hh,hgB,htri,abs_nonneg
      (p n*(A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ) x-
        ∑i,canonicalOuterCoefficientV κ*canonicalGreen D.isOpen hb hg (x,a i))]
  apply lt_of_le_of_lt _ hnε
  apply (le_div_iff₀ hpn).mpr
  calc
    _=p n*|(A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ) x|:=mul_comm _ _
    _≤C:=by simpa only[abs_mul,abs_of_pos hpn] using hu

end PlanarArxiv.GroundStateEnergy
