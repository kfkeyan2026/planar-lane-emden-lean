import AllPathSourceRobinGraphMeasure

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace PlanarPDE.AllPathSourceRobin

def graphBoundaryFlux (ψ : ℝ → ℝ) (P Q : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv ψ x*P (x,ψ x)-Q (x,ψ x)

/-- The three artificial edges disappear for a field localized inside a
boundary chart. The remaining integral is exactly the outward graph flux. -/
theorem localized_graph_rectangle_gauss {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {P Q : ℝ × ℝ → ℝ} {a b h : ℝ} (hab : a<b) (hh : 0<h)
    (hPc : ContinuousOn P (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hQc : ContinuousOn Q (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hPd : ∀ z∈Ioo a b ×ˢ Ioo 0 h,DifferentiableAt ℝ P (graphGaussLift ψ z))
    (hQd : ∀ z∈Ioo a b ×ˢ Ioo 0 h,DifferentiableAt ℝ Q (graphGaussLift ψ z))
    (hi : IntegrableOn (fun z => fderiv ℝ P z (1,0)+fderiv ℝ Q z (0,1))
      (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (htop : ∀ x∈Icc a b,P (x,h+ψ x)=0 ∧ Q (x,h+ψ x)=0)
    (hsides : ∀ y∈Icc 0 h,P (a,y+ψ a)=0 ∧ P (b,y+ψ b)=0) :
    (∫ z in graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h),
      fderiv ℝ P z (1,0)+fderiv ℝ Q z (0,1)) =
      ∫ x in a..b,graphBoundaryFlux ψ P Q x := by
  have ht : (∫ x in a..b,Q (x,h+ψ x)-deriv ψ x*P (x,h+ψ x))=0 := by
    calc
      _ = ∫ x in a..b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x∈Icc a b := by simpa only [uIcc_of_le hab.le] using hx
        dsimp only
        rw [(htop x hx').1,(htop x hx').2,mul_zero,sub_zero]
      _ = 0 := by simp
  have hl : (∫ y in (0:ℝ)..h,P (a,y+ψ a))=0 := by
    calc
      _ = ∫ y in (0:ℝ)..h,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hy' : y∈Icc 0 h := by simpa only [uIcc_of_le hh.le] using hy
        exact (hsides y hy').1
      _ = 0 := by simp
  have hr : (∫ y in (0:ℝ)..h,P (b,y+ψ b))=0 := by
    calc
      _ = ∫ y in (0:ℝ)..h,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        have hy' : y∈Icc 0 h := by simpa only [uIcc_of_le hh.le] using hy
        exact (hsides y hy').2
      _ = 0 := by simp
  rw [physical_graph_rectangle_gauss hψ hab hh hPc hQc hPd hQd hi,ht,hr,hl,
    zero_sub,add_zero,sub_zero,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _hx
  dsimp only [graphBoundaryFlux]
  ring

/-- A uniform boundary vector bound gives a finite chart-flux bound. All
geometric factors remain explicit for the later finite-cover assembly. -/
theorem graph_boundary_flux_integral_bound {ψ : ℝ → ℝ} {P Q : ℝ × ℝ → ℝ}
    {a b B K : ℝ} (hab : a≤b) (_hB : 0≤B) (hK : 0≤K)
    (hP : ∀ x∈Icc a b,|P (x,ψ x)|≤B)
    (hQ : ∀ x∈Icc a b,|Q (x,ψ x)|≤B)
    (hd : ∀ x∈Icc a b,|deriv ψ x|≤K) :
    |∫ x in a..b,graphBoundaryFlux ψ P Q x| ≤ (K+1)*B*(b-a) := by
  have he : ∀ x∈Icc a b,|graphBoundaryFlux ψ P Q x|≤(K+1)*B := by
    intro x hx
    calc
      _ ≤ |deriv ψ x*P (x,ψ x)|+|Q (x,ψ x)| := abs_sub _ _
      _ ≤ K*B+B := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul (hd x hx) (hP x hx) (abs_nonneg _) hK) (hQ x hx)
      _ = _ := by ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=a) (b:=b) (C:=(K+1)*B) (f:=graphBoundaryFlux ψ P Q) (by
      intro x hx
      rw [uIoc_of_le hab] at hx
      simpa only [Real.norm_eq_abs] using he x ⟨hx.1.le,hx.2⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using hh

end PlanarPDE.AllPathSourceRobin
