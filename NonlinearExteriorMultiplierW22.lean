import NonlinearExteriorTestingJets
import NonlinearExteriorTestingWeightAlgebra
import NonlinearExteriorCellSourceW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial
  Geometric Matching MatchingGreen ProjectionWeak ProjectionBoundaryRegularity
  ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

theorem actual_matching_scales_le_one {k₀ k₁ H:ℝ}
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hH:0 ≤ H) :
    ∃P:ℝ,0 < P ∧ ∀p κ ell:ℝ,P ≤ p→κ∈Icc k₀ k₁→|ell| ≤ H→
      Real.exp (-(p*concentrationRate κ+ell)) ≤ 1 := by
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0 := by
    have hk₁:0 < k₁:=hk₀.trans_le hk
    dsimp [lam0]; positivity
  refine ⟨H/lam0+1,by positivity,?_⟩
  intro p κ ell hp hκ hell
  have hp0:0 < p := lt_of_lt_of_le (by positivity : 0 < H/lam0+1) hp
  have hrate:lam0 ≤ concentrationRate κ := (concentrationRate_compact_bounds hk₀ hκ).2.1
  have hpl:H ≤ p*lam0 := (div_le_iff₀ hlam).mp (by linarith)
  apply Real.exp_le_one_iff.mpr
  have he : -H ≤ ell := (abs_le.mp hell).1
  nlinarith [mul_le_mul_of_nonneg_left hrate hp0.le]

/-- A common genuine W22 extension of the literal exterior multiplier sum.
The compact parameter interval includes zero scale: no inverse-scale norm
is hidden in the constant. On the uncut far patch this equals the actual Q. -/
theorem exterior_multiplier_pullback_w22_uniform {N:ℕ} {Ω:Set E}
    (hb:Bornology.IsBounded Ω)
    {χ:ℝ→ℝ} (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {r:ℝ} (hr:0 < r)
    {ηg:E→ℝ} (hηg:ContDiff ℝ 2 ηg) (hcηg:HasCompactSupport ηg)
    {Φ:E→E} (hΦ:ContDiff ℝ 2 Φ) :
    ∃C:ℝ,0 < C ∧ ∀δ:Fin N→ℝ,(∀i,0 < δ i)→(∀i,δ i ≤ 1)→
      ∀ξ:Fin N→E,(∀i,ξ i∈Ω)→∀c:Fin N×Fin 2→ℝ,
      let W:=fun x:E=>∑j:Fin N×Fin 2,c j*exteriorTestingKernel χ r hr j.2 (δ j.1) (x-ξ j.1)
      HasActualW22Bound (fun x=>ηg x*W (Φ x)) HP (C*(∑j,|c j|)) ∧
      ∀x:E,ηg x=1→(∀j,r ≤ ‖Φ x-ξ j‖)→
        ηg x*W (Φ x)=
          ∑j:Fin N×Fin 2,c j*translationTestingWeight χ (δ j.1) (ξ j.1) j.2 (Φ x) := by
  let S:=Φ '' tsupport ηg
  have hSb:Bornology.IsBounded S := (hcηg.image hΦ.continuous).isBounded
  obtain ⟨R,_hR,hRad⟩ := bounded_domain_uniform_radius (hb.union hSb)
  obtain ⟨A,hA,hjets⟩ := exteriorTestingKernel_uniform_two_jets hχ hnear hr R
  obtain ⟨L,hL,hbound⟩ := compact_cutoff_pullback_actual_w22 hηg hcηg hΦ
  have hHP:IsOpen HP := isOpen_lt continuous_const (by fun_prop)
  refine ⟨L*A,mul_pos hL hA,?_⟩
  intro δ hδ hd1 ξ hξ c W
  let F:=fun j:Fin N×Fin 2=>fun x:E=>exteriorTestingKernel χ r hr j.2 (δ j.1) (x-ξ j.1)
  have hF (j:Fin N×Fin 2) : ContDiff ℝ 2 (F j) :=
    ((hjets j.2 (δ j.1) ⟨(hδ j.1).le,hd1 j.1⟩).1).comp
      (contDiff_id.sub contDiff_const)
  have hW:ContDiff ℝ 2 W := ContDiff.sum
    (fun j _=>contDiff_const.mul (hF j))
  have hsum:0 ≤ ∑j:Fin N×Fin 2,|c j| := Finset.sum_nonneg (fun j _=>abs_nonneg _)
  have hWjets (x:E) (hx:x∈S) (n:ℕ) (hn:n ≤ 2) :
      ‖iteratedFDeriv ℝ n W x‖ ≤ A*(∑j,|c j|) := by
    have hn' : (n:ℕ∞ω) ≤ 2 := by exact_mod_cast hn
    have hj (j:Fin N×Fin 2) : ‖iteratedFDeriv ℝ n (F j) x‖ ≤ A := by
      rw [show (F j)=(fun y:E=>exteriorTestingKernel χ r hr j.2 (δ j.1) (y-ξ j.1)) from rfl,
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
        have he:=iteratedFDeriv_const_smul_apply' (𝕜:=ℝ) (a:=c j) (x:=x)
          ((hF j).contDiffAt.of_le hn')
        simpa only [smul_eq_mul,norm_smul,Real.norm_eq_abs] using
          (show ‖iteratedFDeriv ℝ n (fun y:E=>c j • F j y) x‖ ≤ |c j| * A from
            he ▸ (by simpa only [norm_smul,Real.norm_eq_abs] using
              mul_le_mul_of_nonneg_left (hj j) (abs_nonneg (c j))))
      _ = _ := by rw [←Finset.sum_mul]; ring
  have hw:=hbound W hW (A*(∑j,|c j|)) (mul_nonneg hA.le hsum) hWjets HP hHP
  refine ⟨by simpa only [mul_assoc] using hw,?_⟩
  intro x hx hfar
  rw [hx,one_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [exteriorTestingKernel,exteriorCutoff_eq_one hr (by
    simpa only [sub_zero] using (show r/2 ≤ ‖Φ x-ξ j.1‖ by linarith [hfar j.1])),one_mul]
  exact (translationTestingWeight_physical_rational χ (hδ j.1) (ξ j.1) (Φ x) j.2).symm

end RadialPower.NonlinearFixedPoint
