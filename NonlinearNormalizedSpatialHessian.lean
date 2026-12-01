import NonlinearSpatialHessianNorm
import FiniteExpansionArgumentDecayUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual.Spatial

def spatialIncrementJetSize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u w : E→ℝ) (x : E) : ℝ :=
  ‖iteratedFDeriv ℝ 2 w x‖+|w x| * ‖iteratedFDeriv ℝ 2 u x‖+
    (2*‖fderiv ℝ u x‖ * ‖fderiv ℝ w x‖+‖fderiv ℝ w x‖^2)+
    |w x| * ‖fderiv ℝ u x‖^2

theorem spatialIncrementJetSize_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u w : E→ℝ) (x : E) :
    0 ≤ spatialIncrementJetSize u w x := by
  unfold spatialIncrementJetSize
  positivity

private theorem spatial_increment_of_scalar_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ→ℝ} (hF : ContDiff ℝ 3 F) {H₀ H₁ D b e : ℝ}
    (hH₁ : 0≤H₁) (hD : 0≤D)
    (hjet : ∀n:ℕ,n≤3→∀t:ℝ,|t|≤H₀+H₁→|iteratedDeriv n F (b+t)|≤D)
    (he : |e|≤H₀) (u w : E→ℝ) (x : E)
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (hux : u x=b+e) (hsmall : |w x|≤H₁) :
    ‖iteratedFDeriv ℝ 2 (fun y => F (u y+w y)-F (u y)) x‖ ≤
      D*spatialIncrementJetSize u w x := by
  have hshift (t : ℝ) (ht : |t|≤H₁) : |e+t|≤H₀+H₁ :=
    (abs_add_le e t).trans (add_le_add he ht)
  have h₁ : |deriv F (u x+w x)|≤D := by
    have h := hjet 1 (by omega) (e+w x) (hshift (w x) hsmall)
    simpa only [iteratedDeriv_one,hux,add_assoc] using h
  have h₂ : ∀t,|t|≤H₁→|deriv (deriv F) (u x+t)|≤D := by
    intro t ht
    have h := hjet 2 (by omega) (e+t) (hshift t ht)
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,hux,add_assoc] using h
  have h₃ : ∀t,|t|≤H₁→|deriv (deriv (deriv F)) (u x+t)|≤D := by
    intro t ht
    have h := hjet 3 le_rfl (e+t) (hshift t ht)
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,hux,add_assoc] using h
  have h := scalar_composition_second_increment_norm x hF hu hw
    hH₁ hD hD hD h₁ h₂ h₃ hsmall
  convert! h using 1
  unfold spatialIncrementJetSize
  ring

/-- Actual finite profiles supply all first/second/third scalar bounds
on the full perturbation segments. Common constants precede the physical
parameters and all local spatial fields. This is the real nonlinear
source-Hessian input to the later quantitative Sobolev bootstrap. -/
theorem uniform_normalized_spatial_hessian_increment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k₀ k₁ m l upper H₀ H₁ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l upper)
    (hk₀ : 0 < k₀) (hm : 2 < m) (hH₀ : 0≤H₀) (hH₁ : 0≤H₁) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l upper →
      3<p ∧ 3<κ*p ∧ ∀a:PowerSolution p (κ*p) s,∀r≥0,∀eV eU:ℝ,
      |eV|≤H₀ → |eU|≤H₀ → ∀bV wV bU wU:E→ℝ,∀x:E,
      ContDiffAt ℝ 2 bV x → ContDiffAt ℝ 2 wV x →
      ContDiffAt ℝ 2 bU x → ContDiffAt ℝ 2 wU x →
      bV x=a.v r+eV → bU x=a.u r+eU → |wV x|≤H₁ → |wU x|≤H₁ →
      ‖iteratedFDeriv ℝ 2 (fun y => powerSource p (bV y+wV y)-powerSource p (bV y)) x‖+
        ‖iteratedFDeriv ℝ 2 (fun y => powerSource (κ*p) (bU y+wU y)-powerSource (κ*p) (bU y)) x‖ ≤
        C*(1+r)^(-m)*(spatialIncrementJetSize bV wV x+spatialIncrementJetSize bU wU x) := by
  obtain ⟨P,C,hP,hC,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 3
    (add_nonneg hH₀ hH₁)
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨_,_,hp3,hq3,hfp,hfq,hdec⟩ := hbound p κ s hp hκ hs
  refine ⟨by simpa using hp3,by simpa using hq3,?_⟩
  intro a r hr eV eU heV heU bV wV bU wU x hbV hwV hbU hwU hbxV hbxU hwxV hwxU
  have hzero : |(0:ℝ)|≤H₀+H₁ := by simpa using add_nonneg hH₀ hH₁
  have hD : 0≤C*(1+r)^(-m) := mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have hV := spatial_increment_of_scalar_jets hfp hH₁ hD
    (fun n hn t ht => (le_add_of_nonneg_right (abs_nonneg _)).trans
      (hdec a n hn r hr t 0 ht hzero)) heV bV wV x hbV hwV hbxV hwxV
  have hU := spatial_increment_of_scalar_jets hfq hH₁ hD
    (fun n hn t ht => (le_add_of_nonneg_left (abs_nonneg _)).trans
      (hdec a n hn r hr 0 t hzero ht)) heU bU wU x hbU hwU hbxU hwxU
  exact (add_le_add hV hU).trans_eq (by ring)

end RadialPower.Residual.Spatial
