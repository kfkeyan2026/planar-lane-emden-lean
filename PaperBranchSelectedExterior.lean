import PaperBranchComponentSeparation
import PaperConstructionSelectedOuterPath
import PaperResidualExteriorGreen

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators NNReal
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarArxiv.BoundaryGeometry.HolderGeometry RadialPower.Matching RadialPower.ReducedEquations
local notation "Plane" => PlanarPDE.Plane

theorem selected_components_vanish (D:Domain) (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) {α:ℝ≥0}
    (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1) {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→Plane)}
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (a:Fin N→Plane)
    (ha:∀i,a i∈D.region) (hout:SelectedOuterLimit A Ξ a) (hk₀:0<k₀)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hpt:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {k:ℝ} (hk:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 k)) :
    let S:=Finset.univ.image a
    VanishesOff D S (fun n=>(A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))) ∧
    VanishesOff D S (fun n=>(A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))) := by
  classical
  let u:=fun n=>(A (p n) (hp n)).correctedU (κ n,Ξ (p n) (hp n) (κ n))
  let v:=fun n=>(A (p n) (hp n)).correctedV (κ n,Ξ (p n) (hp n) (κ n))
  suffices hh:∀T:Set Plane,IsCompact T→T⊆closure D.region\((Finset.univ.image a:Finset Plane):Set Plane)→
      ∀ε>0,∀ᶠn in atTop,∀x∈T,|u n x|+|v n x|<ε by
    exact ⟨fun T hT hs ε he=>(hh T hT hs ε he).mono fun n hn x hx=>
      (le_add_of_nonneg_right (abs_nonneg _)).trans_lt (hn x hx),
      fun T hT hs ε he=>(hh T hT hs ε he).mono fun n hn x hx=>
      (le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hn x hx)⟩
  intro T hT hs ε he
  have hdis:T⊆(range a)ᶜ:=by
    intro x hx
    rintro ⟨i,rfl⟩
    exact (hs hx).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨r,hr,hth⟩:=hT.exists_thickening_subset_open (finite_range a).isClosed.isOpen_compl hdis
  have hfar (x:Plane) (hx:x∈T) (i:Fin N):r≤‖x-a i‖:=by
    apply le_of_not_gt
    intro hd
    exact hth (mem_thickening_iff.mpr ⟨x,hx,by simpa only [dist_eq_norm,norm_sub_rev] using hd⟩) (mem_range_self i)
  obtain ⟨B,_hB,hG⟩:=canonical_green_closed_exterior_bound D.isOpen hb hg (finite_range a).isCompact
    (by rintro x ⟨i,rfl⟩; exact ha i) hr
  let G:=fun x i=>canonicalGreen D.isOpen hb hg (x,a i)
  have hsum (c:ℝ) (x:Plane) (hx:x∈T):|∑i,c*G x i| ≤ ∑_i:Fin N,|c| * B:=by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hG _ (mem_range_self i) x (hs hx).1 (hfar x hx i)) (abs_nonneg _)
  let b:=canonicalOuterCoefficientU k
  let c:=canonicalOuterCoefficientV k
  let M₀:=1+(∑_i:Fin N,|b| * B)+(∑_i:Fin N,|c| * B)
  have hjet:=hout.path_outer_C1 hholder hα hα1 hk₀ ha hp hpt κ hk hr 1 zero_lt_one
  filter_upwards [hjet,hpt.eventually_gt_atTop (M₀/ε),hpt.eventually_gt_atTop 0] with n hn hnM hpn x hx
  have hh:=(hn x (hs hx).1 (hfar x hx)).2.2 0 (by norm_num)
  simp only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at hh
  change |p n*u n x-∑i,b*G x i|+|p n*v n x-∑i,c*G x i|<1 at hh
  have htri (d w:ℝ):|w|≤|w-d|+|d|:=by simpa only [sub_add_cancel] using abs_add_le (w-d) d
  have h1:=htri (∑i,b*G x i) (p n*u n x)
  have h2:=htri (∑i,c*G x i) (p n*v n x)
  rw [abs_mul,abs_of_pos hpn] at h1 h2
  have hnum:= (div_lt_iff₀ he).mp hnM
  dsimp only [M₀] at hnum
  by_contra! hbad
  have hh':=mul_le_mul_of_nonneg_left hbad hpn.le
  nlinarith only [hh,h1,h2,hsum b x hx,hsum c x hx,hnum,hh']

end PlanarArxiv.BranchSeparation
