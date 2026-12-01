import ResidualSourcePerturbation
import ResidualWeightedRadius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.Residual

/-- The physical core estimate bounds every intermediate perturbation by a
fixed number, independent of the scale and radius. -/
theorem core_perturbation_bounded {δ ε r R K s e:ℝ}
    (hδ:0 < δ) (_hr:0 ≤ r) (hrR:r ≤ R/δ) (hK:0 ≤ K)
    (hε:0 < ε) (hε1:ε ≤ 1) (hs:0 ≤ s)
    (he:|e| ≤ K*(δ*r+ε^s)) : |e| ≤ K*(R+1) := by
  have hr':δ*r ≤ R:=by nlinarith [(le_div_iff₀ hδ).mp hrR]
  have hεs:ε^s ≤ 1:=by simpa using Real.rpow_le_rpow hε.le hε1 hs
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hK)

/-- A true paired first/second-derivative application to the original finite
sources. The entire segment is justified by `core_perturbation_bounded`;
the weighted smallness follows from the actual source decay and radial
weight theorem, not from a residual or potential estimate assumed in advance. -/
theorem uniform_weighted_source_perturbation
    {k₀ k₁ m l u σ η R K D:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀)
    (hm:2  <  m) (hσ:0 ≤ σ) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    (hR:0 ≤ R) (hK:0 ≤ K) (hD:0 ≤ D) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ s:ℝ,P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → 
      1 < p ∧ 1 < κ*p ∧ ContDiff ℝ 2 (powerSource p) ∧
      ContDiff ℝ 2 (powerSource (κ*p)) ∧
      ∀a:PowerSolution p (κ*p) s,∀r δ ε eV eU:ℝ,
        0 ≤ r → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → δ ≤ D*ε → r ≤ R/δ → 
        |eV| ≤ K*(δ*r+ε^(m-2)) → |eU| ≤ K*(δ*r+ε^(m-2)) → 
        ∀n ≤ 1,
          (|iteratedDeriv n (powerSource p) (a.v r+eV)-iteratedDeriv n (powerSource p) (a.v r)|+
            |iteratedDeriv n (powerSource (κ*p)) (a.u r+eU)-iteratedDeriv n (powerSource (κ*p)) (a.u r)|)*
            (1+r)^(2+σ) ≤ C*ε^η := by
  obtain ⟨P,B,hP,hB,hsource⟩:=uniform_source_perturbation hJ hk₀ hm 1
    (show 0 ≤ K*(R+1) by positivity)
  let Q:ℝ:=(R+1)*D^η+1
  have hQ:0 ≤ Q:=by dsimp [Q]; positivity
  refine ⟨P,2*B*K*Q+1,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,hfp,hfq,ha⟩:=hsource p κ s hp hκ hs
  refine ⟨hp1,hq1,hfp,hfq,?_⟩
  intro a r δ ε eV eU hr hδ hδ1 hε hε1 hδε hrR heV heU n hn
  have hspos:0 ≤ m-2:=by linarith
  have hH₁:=core_perturbation_bounded hδ hr hrR hK hε hε1 hspos heV
  have hH₂:=core_perturbation_bounded hδ hr hrR hK hε hε1 hspos heU
  have hb:=ha a n hn r hr eV eU hH₁ hH₂
  have ht:0 < 1+r:=by linarith
  have htail:0 ≤ (1+r)^(-m):=(Real.rpow_pos_of_pos ht _).le
  have hweight:0 ≤ (1+r)^(2+σ):=(Real.rpow_pos_of_pos ht _).le
  have hepair:|eV|+|eU| ≤ 2*K*(δ*r+ε^(m-2)):=by linarith
  have hbp:=hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hepair hB.le) htail)
  have hweighted:=mul_le_mul_of_nonneg_right hbp hweight
  have hpow:(1+r)^(-m)*(1+r)^(2+σ)=1/(1+r)^(m-2-σ):=by
    rw [←Real.rpow_add ht,show -m+(2+σ)=-(m-2-σ) by ring,Real.rpow_neg ht.le,one_div]
  have heq:B*(2*K*(δ*r+ε^(m-2)))*(1+r)^(-m)*(1+r)^(2+σ)=
      (2*B*K)*(δ*r/(1+r)^(m-2-σ)+ε^(m-2)/(1+r)^(m-2-σ)):=by
    calc
      _=(2*B*K)*(δ*r+ε^(m-2))*((1+r)^(-m)*(1+r)^(2+σ)):=by ring
      _=_:=by rw [hpow]; ring
  rw [heq] at hweighted
  have hw:=residual_weighted_radius_sum hδ hδ1 hr hR hrR hη hη1 hηm
    (show η ≤ m-2 by linarith) hD hε hε1 hδε
  have hfinal:=hweighted.trans (mul_le_mul_of_nonneg_left hw (by positivity:0 ≤ 2*B*K))
  change _ ≤ (2*B*K*Q+1)*ε^η
  have heη:0 ≤ ε^η:=(Real.rpow_pos_of_pos hε _).le
  dsimp only [Q] at hfinal ⊢
  nlinarith

end RadialPower.Residual


