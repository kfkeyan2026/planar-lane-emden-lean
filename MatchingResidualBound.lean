import MatchingCoefficientJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
namespace RadialPower.Matching.C1Algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def residualRowConstant (N : ℕ) (D Q E M : ℝ) : ℝ :=
  1+2*D+2*D*E+4*Real.pi*D*M+2*Real.pi*N*(4*Q*D*M+2*D*M)

theorem residualRowConstant_pos {N : ℕ} {D Q E M : ℝ}
    (hD : 0≤D) (hQ : 0≤Q) (hE : 0≤E) (hM : 0≤M) :
    0<residualRowConstant N D Q E M := by unfold residualRowConstant; positivity

theorem residualRowConstant_mono {N N' : ℕ} {D Q E M : ℝ}
    (hN : N≤N') (hD : 0≤D) (hQ : 0≤Q) (hM : 0≤M) :
    residualRowConstant N D Q E M≤residualRowConstant N' D Q E M := by
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hN)
    (show 0≤2*Real.pi*(4*Q*D*M+2*D*M) by positivity)
  dsimp [residualRowConstant]
  nlinarith

/-- Quantitative C1 algebra for one literal matching row. Every input is
a genuine value/Frechet-derivative bound on a scalar factor. -/
theorem residual_row_bound {ι : Type*} (S : Finset ι)
    {p b D Q E M : ℝ} (hp : 0<p) (hb : 1≤b)
    (hD : 0≤D) (_hQ : 0≤Q) (_hE : 0≤E) (_hM : 0≤M)
    {dc da err ell R : X → ℝ} {rat mass delta geo : ι → X → ℝ} {x : X}
    (hdc : BoundAt dc x (D/p)) (hda : BoundAt da x (D/p))
    (herr : BoundAt err x (D/p^2)) (hell : BoundAt ell x E) (hR : BoundAt R x M)
    (hrat : ∀ j∈S,BoundAt (rat j) x (Q/p))
    (hmass : ∀ j∈S,BoundAt (mass j) x D)
    (hdelta : ∀ j∈S,BoundAt (delta j) x (D/p))
    (hgeo : ∀ j∈S,BoundAt (geo j) x M) :
    BoundAt (fun y=>dc y-da y*ell y-(p/b)*err y+2*Real.pi*(da y)*R y-
      2*Real.pi*∑ j∈S,(rat j y*mass j y+delta j y)*geo j y)
      x (residualRowConstant S.card D Q E M/p) := by
  have hb0 : 0<b := lt_of_lt_of_le zero_lt_one hb
  have he : BoundAt (fun y=>(p/b)*err y) x (D/p) := by
    apply (boundAt_const_mul (p/b) herr).mono
    rw [abs_of_pos (div_pos hp hb0)]
    have hpb : p/b≤p := div_le_self hp.le hb
    calc
      (p/b)*(D/p^2)≤p*(D/p^2) := mul_le_mul_of_nonneg_right hpb (by positivity)
      _ = D/p := by field_simp
  have hs := boundAt_sum S (fun j y=>(rat j y*mass j y+delta j y)*geo j y)
    (fun _=>2*(2*(Q/p)*D+D/p)*M) x
    (fun j hj=>boundAt_mul (boundAt_add (boundAt_mul (hrat j hj) (hmass j hj))
      (hdelta j hj)) (hgeo j hj))
  have hh := boundAt_sub
    (boundAt_add (boundAt_sub (boundAt_sub hdc (boundAt_mul hda hell)) he)
      (boundAt_const_mul (2*Real.pi) (boundAt_mul hda hR)))
    (boundAt_const_mul (2*Real.pi) hs)
  have hfun : (fun y=>dc y-da y*ell y-(p/b)*err y+(2*Real.pi)*(da y*R y)-
      (2*Real.pi)*∑ j∈S,(rat j y*mass j y+delta j y)*geo j y)=
    (fun y=>dc y-da y*ell y-(p/b)*err y+2*Real.pi*(da y)*R y-
      2*Real.pi*∑ j∈S,(rat j y*mass j y+delta j y)*geo j y) := by funext y; ring
  rw [hfun] at hh
  apply hh.mono
  simp only [Finset.sum_const,nsmul_eq_mul,
    abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)]
  dsimp [residualRowConstant]
  apply (le_div_iff₀ hp).mpr
  field_simp
  nlinarith

end RadialPower.Matching.C1Algebra
