import AllPathSourceRobinActualBoundaryGradient
import AllPathSourceRobinRigidDivergence
import ReversePohozaevRadialStress

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary RadialPower.ReducedEquations RadialPower.ReversePohozaev
open RadialPower

def closedPartial (Ω : Set Plane) (u : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderivWithin ℝ u (closure Ω) x (EuclideanSpace.single i 1)

def closedStressEntry (Ω : Set Plane) (p q : ℝ) (u v : Plane → ℝ)
    (i j : Fin 2) (x : Plane) : ℝ :=
  closedPartial Ω u i x * closedPartial Ω v j x +
    closedPartial Ω v i x * closedPartial Ω u j x -
    (if i=j then ∑ k : Fin 2, closedPartial Ω u k x * closedPartial Ω v k x else 0) +
    if i=j then nonlinearEnergy p q u v x else 0

def closedRadialStress (Ω : Set Plane) (p q : ℝ) (u v : Plane → ℝ)
    (ξ x : Plane) : Plane :=
  ∑ j : Fin 2, (∑ i : Fin 2, (x i-ξ i)*closedStressEntry Ω p q u v i j x) •
    EuclideanSpace.single j 1

theorem closedStressEntry_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (p q : ℝ) (u v : Plane → ℝ) {x : Plane} (hx : x ∈ Ω) (i j : Fin 2) :
    closedStressEntry Ω p q u v i j x = nonlinearStress p q u v i j x := by
  have hn := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  simp only [closedStressEntry,closedPartial,nonlinearStress,coordinateCrossStress,
    coordinatePartial,fderivWithin_of_mem_nhds hn]

theorem closedRadialStress_eq {Ω : Set Plane} (hΩ : IsOpen Ω)
    (p q : ℝ) (u v : Plane → ℝ) (ξ : Plane) {x : Plane} (hx : x ∈ Ω) :
    closedRadialStress Ω p q u v ξ x =
      ∑ j : Fin 2, radialNonlinearStress p q u v ξ j x • EuclideanSpace.single j 1 := by
  simp only [closedRadialStress,closedStressEntry_eq hΩ p q u v hx,radialNonlinearStress]

theorem closedRadialStress_continuousOn {Ω : Set Plane}
    (hΩd : UniqueDiffOn ℝ (closure Ω)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {u v : Plane → ℝ} (hu : ContDiffOn ℝ 1 u (closure Ω))
    (hv : ContDiffOn ℝ 1 v (closure Ω)) (ξ : Plane) :
    ContinuousOn (closedRadialStress Ω p q u v ξ) (closure Ω) := by
  have hdu (i : Fin 2) : ContinuousOn (closedPartial Ω u i) (closure Ω) :=
    (hu.continuousOn_fderivWithin hΩd (by norm_num)).clm_apply continuousOn_const
  have hdv (i : Fin 2) : ContinuousOn (closedPartial Ω v i) (closure Ω) :=
    (hv.continuousOn_fderivWithin hΩd (by norm_num)).clm_apply continuousOn_const
  have he : ContinuousOn (nonlinearEnergy p q u v) (closure Ω) := by
    exact (((ProjectedLinear.max_rpow_contDiff_one (p := q+1) (by linarith)).continuous.comp_continuousOn
      hu.continuousOn).div_const _).add
      (((ProjectedLinear.max_rpow_contDiff_one (p := p+1) (by linarith)).continuous.comp_continuousOn
      hv.continuousOn).div_const _)
  have hs (i j : Fin 2) : ContinuousOn (closedStressEntry Ω p q u v i j) (closure Ω) := by
    unfold closedStressEntry
    have hk : ContinuousOn (fun x => ∑ k : Fin 2, closedPartial Ω u k x * closedPartial Ω v k x)
        (closure Ω) := continuousOn_finsetSum _ (fun k _ => (hdu k).mul (hdv k))
    by_cases hij : i=j
    · simp only [hij,ite_true]
      exact (((hdu j).mul (hdv j)).add ((hdv j).mul (hdu j))).sub hk |>.add he
    · simp only [hij,ite_false,sub_zero,add_zero]
      exact ((hdu i).mul (hdv j)).add ((hdv i).mul (hdu j))
  apply continuousOn_finsetSum
  intro j _
  have hc : ContinuousOn (fun x : Plane => ∑ i : Fin 2, (x i-ξ i)*closedStressEntry Ω p q u v i j x)
      (closure Ω) := by
    apply continuousOn_finsetSum
    intro i _
    have hi : ContinuousOn (fun x : Plane => x i) (closure Ω) :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).continuous.continuousOn
    exact (hi.sub continuousOn_const).mul (hs i j)
  exact hc.smul (continuousOn_const (c := (EuclideanSpace.single j (1:ℝ) : Plane)))

theorem closedRadialStress_interior {Ω : Set Plane} (hΩ : IsOpen Ω)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {u v : Plane → ℝ} (ξ : Plane)
    {x : Plane} (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hpu : -Laplacian.laplacian u x = (max (v x) 0)^p)
    (hpv : -Laplacian.laplacian v x = (max (u x) 0)^q) :
    ContDiffAt ℝ 1 (closedRadialStress Ω p q u v ξ) x ∧
      planarDivergence (closedRadialStress Ω p q u v ξ) x = 2*nonlinearEnergy p q u v x := by
  let F : Plane → Plane := fun y => ∑ j : Fin 2, radialNonlinearStress p q u v ξ j y • EuclideanSpace.single j 1
  have hc : ContDiffAt ℝ 1 F x :=
    ContDiffAt.sum (fun j _ => (radialNonlinearStress_contDiffAt hp hq hu hv j).smul contDiffAt_const)
  have hg : closedRadialStress Ω p q u v ξ =ᶠ[𝓝 x] F :=
    Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy => closedRadialStress_eq hΩ p q u v ξ hy
  refine ⟨hc.congr_of_eventuallyEq hg,?_⟩
  have hcomponent (j : Fin 2) : (fun y => F y j) = radialNonlinearStress p q u v ξ j := by
    funext y
    dsimp only [F]
    simp [Fin.sum_univ_two,EuclideanSpace.single]
    fin_cases j <;> simp
  have hd (j : Fin 2) : (fderiv ℝ F x (EuclideanSpace.single j 1)) j =
      coordinatePartial (radialNonlinearStress p q u v ξ j) j x := by
    have hh := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) j).hasFDerivAt.comp x
      (hc.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt (fun y => F y j) _ x at hh
    rw [hcomponent] at hh
    rw [coordinatePartial,hh.fderiv]
    rfl
  unfold planarDivergence
  rw [hg.fderiv_eq,hd,hd]
  simpa only [Fin.sum_univ_two] using radialNonlinearStress_divergence hp hq hu hv hpu hpv

theorem closedRadialStress_boundary_bound (Ω : Set Plane) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (u v : Plane → ℝ) (ξ x : Plane)
    (hu0 : u x=0) (hv0 : v x=0) {U V : ℝ}
    (hU : ‖fderivWithin ℝ u (closure Ω) x‖ ≤ U)
    (hV : ‖fderivWithin ℝ v (closure Ω) x‖ ≤ V) :
    ‖closedRadialStress Ω p q u v ξ x‖ ≤ 16*‖x-ξ‖*U*V := by
  have hU0 : 0≤U := (norm_nonneg _).trans hU
  have hV0 : 0≤V := (norm_nonneg _).trans hV
  have hdu (i : Fin 2) : |closedPartial Ω u i x| ≤ U := by
    simpa only [closedPartial,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] using
      ((fderivWithin ℝ u (closure Ω) x).le_opNorm (EuclideanSpace.single i 1)).trans
        (by simpa only [PiLp.norm_single,norm_one,mul_one] using hU)
  have hdv (i : Fin 2) : |closedPartial Ω v i x| ≤ V := by
    simpa only [closedPartial,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs] using
      ((fderivWithin ℝ v (closure Ω) x).le_opNorm (EuclideanSpace.single i 1)).trans
        (by simpa only [PiLp.norm_single,norm_one,mul_one] using hV)
  have hpUV (i j : Fin 2) : |closedPartial Ω u i x * closedPartial Ω v j x| ≤ U*V := by
    rw [abs_mul]
    exact mul_le_mul (hdu i) (hdv j) (abs_nonneg _) hU0
  have hpVU (i j : Fin 2) : |closedPartial Ω v i x * closedPartial Ω u j x| ≤ U*V := by
    simpa only [mul_comm] using hpUV j i
  have hsum : |∑ k : Fin 2,closedPartial Ω u k x * closedPartial Ω v k x| ≤ 2*U*V := by
    calc
      _ ≤ ∑ k : Fin 2,|closedPartial Ω u k x * closedPartial Ω v k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 2,U*V := Finset.sum_le_sum (fun k _ => hpUV k k)
      _ = _ := by simp; ring
  have he : nonlinearEnergy p q u v x=0 := by
    simp [nonlinearEnergy,hu0,hv0,Real.zero_rpow (by linarith : q+1≠0),
      Real.zero_rpow (by linarith : p+1≠0)]
  have hs (i j : Fin 2) : |closedStressEntry Ω p q u v i j x| ≤ 4*U*V := by
    have ht : |if i=j then ∑ k : Fin 2,closedPartial Ω u k x * closedPartial Ω v k x else 0| ≤ 2*U*V := by
      split_ifs
      · exact hsum
      · simp only [abs_zero]; positivity
    simp only [closedStressEntry,he,ite_self,add_zero]
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (hpUV i j) (hpVU i j)) ht).trans_eq (by ring)))
  have hx (i : Fin 2) : |x i-ξ i| ≤ ‖x-ξ‖ := by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-ξ) i
  have hj (j : Fin 2) : |∑ i : Fin 2,(x i-ξ i)*closedStressEntry Ω p q u v i j x| ≤ 8*‖x-ξ‖*U*V := by
    calc
      _ ≤ ∑ i : Fin 2,|(x i-ξ i)*closedStressEntry Ω p q u v i j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2,‖x-ξ‖*(4*U*V) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hx i) (hs i j) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  calc
    _ ≤ ∑ j : Fin 2,‖(∑ i : Fin 2,(x i-ξ i)*closedStressEntry Ω p q u v i j x) •
        EuclideanSpace.single j (1:ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 2,|∑ i : Fin 2,(x i-ξ i)*closedStressEntry Ω p q u v i j x| := by
      simp only [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]
    _ ≤ ∑ _j : Fin 2,8*‖x-ξ‖*U*V := Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by simp; ring

end PlanarPDE.AllPathSourceRobin
