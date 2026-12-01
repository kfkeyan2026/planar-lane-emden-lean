import SharpNeumannInverse

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.SharpInverse
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace X] in
/-- The actual Neumann perturbation is small in the ordinary Banach norm
because the old inverse and the perturbation have genuine weighted bounds. -/
theorem weighted_composition_small (W:X→ℝ) (L D:X→L[ℝ] X)
    {A β:ℝ} (hA:0≤A) (hL:∀f,‖L f‖≤A*W f)
    (hD:∀u,W (D u)≤β*‖u‖) (hsmall:A*β≤1/2) :
    ‖L.comp D‖≤(1/2:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro u
  calc
    ‖(L.comp D) u‖ ≤ A*W (D u):=hL _
    _ ≤ A*(β*‖u‖):=mul_le_mul_of_nonneg_left (hD u) hA
    _ = (A*β)*‖u‖:=by ring
    _ ≤ (1/2)*‖u‖:=mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

/-- Keep the same old inverse S and therefore the same multiplier. The
weighted estimates are obtained from its real Neumann fixed-point equation. -/
theorem weighted_bordered_neumann_inverse (W:X→ℝ) (μ:Y→ℝ)
    (S:X→L[ℝ] X×Y) (L D:X→L[ℝ] X)
    (hLdef:L=(ContinuousLinearMap.fst ℝ X Y).comp S)
    {A B β γ:ℝ} (hA:0≤A) (hB:0≤B) (hβ:0≤β) (hγ:0≤γ)
    (hadd:∀f g,W (f+g)≤W f+W g)
    (hL:∀f,‖L f‖≤A*W f) (hD:∀u,W (D u)≤β*‖u‖)
    (hcoef:∀f,μ (S f).2≤B*(W f+γ*‖L f‖))
    (hsmall:A*β≤1/2) :
    ∃U:X→L[ℝ] X,∃J:X→L[ℝ] X×Y,
      J=S.comp (ContinuousLinearMap.id ℝ X+D.comp U) ∧
      ∀f, (J f).1=U f ∧ U f=L (f+D (U f)) ∧
        ‖U f‖≤2*A*W f ∧
        μ (J f).2≤B*(1+2*A*(β+γ))*W f ∧
        ∀v, v=L (f+D v)→v=U f := by
  obtain ⟨U,hU⟩:=closed_neumann_inverse L D
    (weighted_composition_small W L D hA hL hD hsmall)
  let J:=S.comp (ContinuousLinearMap.id ℝ X+D.comp U)
  refine ⟨U,J,rfl,?_⟩
  intro f
  have he:U f=L (f+D (U f)):=(hU f).1
  have heJ:(J f).1=U f:=by
    change (S (f+D (U f))).1=U f
    calc
      (S (f+D (U f))).1=L (f+D (U f)):=by rw [hLdef];rfl
      _=U f:=he.symm
  have hnorm:‖U f‖≤2*A*W f:=by
    calc
      ‖U f‖≤2*‖L f‖:=(hU f).2.1
      _≤2*(A*W f):=mul_le_mul_of_nonneg_left (hL f) (by norm_num)
      _=2*A*W f:=by ring
  refine ⟨heJ,he,hnorm,?_,(hU f).2.2⟩
  change μ (S (f+D (U f))).2≤_
  calc
    μ (S (f+D (U f))).2≤B*(W (f+D (U f))+γ*‖L (f+D (U f))‖):=hcoef _
    _=B*(W (f+D (U f))+γ*‖U f‖):=by rw [← he]
    _≤B*((W f+β*‖U f‖)+γ*‖U f‖):=by
      apply mul_le_mul_of_nonneg_left _ hB
      exact add_le_add ((hadd f (D (U f))).trans (add_le_add le_rfl (hD (U f)))) le_rfl
    _=B*(W f+(β+γ)*‖U f‖):=by ring
    _≤B*(W f+(β+γ)*(2*A*W f)):=by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm (add_nonneg hβ hγ))) hB
    _=B*(1+2*A*(β+γ))*W f:=by ring

end RadialPower.SharpInverse
