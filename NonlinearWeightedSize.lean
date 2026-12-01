import NonlinearClosedEstimates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem closedWeightedSize_nonneg {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x) (f:closure Ω →ᵇ ℝ) :
    0 ≤ closedWeightedSize w f :=
  (continuous_datum_starGauge hb (closedDatumExtension f).continuous.continuousOn hw).2.1

theorem closedWeightedSize_neg_add {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x) (f g:closure Ω →ᵇ ℝ) :
    closedWeightedSize w (-f+g) ≤ closedWeightedSize w f+closedWeightedSize w g := by
  have hf:=continuous_datum_starGauge hb (closedDatumExtension f).continuous.continuousOn hw
  have hg:=continuous_datum_starGauge hb (closedDatumExtension g).continuous.continuousOn hw
  apply (starGauge_bound (add_nonneg hf.2.1 hg.2.1) ?_).2
  intro x hx
  apply (div_le_iff₀ (zero_lt_one.trans_le (hw x hx))).mpr
  have he:closedDatumExtension (-f+g) x= -closedDatumExtension f x+closedDatumExtension g x := by
    simp only [closedDatumExtension_apply _ x (subset_closure hx),BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.neg_apply]
  rw [he,add_mul]
  calc
    _ ≤ |closedDatumExtension f x|+|closedDatumExtension g x| := by
      simpa only [abs_neg] using abs_add_le (-closedDatumExtension f x) (closedDatumExtension g x)
    _ ≤ _:=add_le_add (hf.2.2 x hx) (hg.2.2 x hx)

theorem pairWeightedSize_nonneg {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x) (f:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    0 ≤ pairWeightedSize w f :=
  add_nonneg (closedWeightedSize_nonneg hb hw f.1) (closedWeightedSize_nonneg hb hw f.2)

theorem pairWeightedSize_neg_add {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x) (f g:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) :
    pairWeightedSize w (-f+g) ≤ pairWeightedSize w f+pairWeightedSize w g := by
  have h1:=closedWeightedSize_neg_add hb hw f.1 g.1
  have h2:=closedWeightedSize_neg_add hb hw f.2 g.2
  change closedWeightedSize w (-f.1+g.1)+closedWeightedSize w (-f.2+g.2) ≤ _
  dsimp only [pairWeightedSize]
  linarith

theorem closed_nonlinear_total_forcing {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {w:E→ℝ} (hw:∀x∈Ω,1 ≤ w x) {p q CN C₀ CR a r:ℝ}
    (hp:1 < p) (hq:1 < q) (hCN:0 ≤ CN) (b c:closure Ω →ᵇ ℝ)
    (hN:NonlinearRemainderEstimates Ω w (closedDatumExtension b) (closedDatumExtension c) p q CN C₀)
    (hr:0 < r) (hrad:2*r ≤ C₀/p)
    (R z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hR:pairWeightedSize w R ≤ CR*a/p) (hz:‖z‖ ≤ r) :
    pairWeightedSize w (-R+closedNonlinearPair hb p q hp hq b c z) ≤ CR*a/p+4*CN*p*r^2 := by
  apply (pairWeightedSize_neg_add hb hw R _).trans
  apply add_le_add hR
  apply (closed_nonlinear_pair_quadratic hb hp hq hCN b c hN hr hrad z hz).trans
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hr.le).mpr hz)
    (by positivity)

end RadialPower.NonlinearFixedPoint
