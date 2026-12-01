import PaperIdentificationMassCoordinateLipschitz

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace PlanarArxiv.Multicore

/-- Eliminating the common logarithmic scale from the two actual center
rows controls the finite radial mass-ratio defect before any bounded
matching state is known. -/
theorem mass_defect_of_two_rows {p k L a b E lam K:ℝ}
    (hp:0<p) (hlam:0<lam) (hk:0≤k) (hkK:k≤K) (hE:0≤E)
    (hL:lam*p≤L) (h1:|k*p-a*L|≤E) (h2:|p-b*L|≤E) :
    |a-k*b|≤(E*(1+K)/lam)/p := by
  have hL0:0<L:=lt_of_lt_of_le (mul_pos hlam hp) hL
  have he:(a-k*b)*L=-(k*p-a*L)+k*(p-b*L):=by ring
  have hmul:|a-k*b| *L≤E*(1+K):=by
    rw [←abs_of_pos hL0,←abs_mul,he]
    calc
      _ ≤ |-(k*p-a*L)|+|k*(p-b*L)| := abs_add_le _ _
      _ = |k*p-a*L|+k*|p-b*L| := by rw [abs_neg,abs_mul,abs_of_nonneg hk]
      _ ≤ E+k*E := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hk)
      _ ≤ E*(1+K) := by nlinarith [mul_le_mul_of_nonneg_right hkK hE]
  have hprod:|a-k*b| *(lam*p)≤E*(1+K):=
    (mul_le_mul_of_nonneg_left hL (abs_nonneg _)).trans hmul
  apply (le_div_iff₀ hp).mpr
  apply (le_div_iff₀ hlam).mpr
  nlinarith only [hprod]

theorem entire_mass_ratio_error {p k a b A B C D K:ℝ}
    (hp:0<p) (hk:0≤k) (hkK:k≤K) (hB:1≤B)
    (hdef:|a-k*b|≤C/p) (hA:|a-A|≤D/p) (hb:|b-B|≤D/p) :
    |A/B-k|≤(C+D*(1+K))/p := by
  have hD:0≤D:=by
    have ht:0≤D/p:=(abs_nonneg _).trans hA
    simpa only [zero_mul] using (le_div_iff₀ hp).mp ht
  have he:A-k*B=(a-k*b)-(a-A)+k*(b-B):=by ring
  have hnum:|A-k*B|≤(C+D*(1+K))/p:=by
    rw [he]
    calc
      _ ≤ |(a-k*b)-(a-A)|+|k*(b-B)| := abs_add_le _ _
      _ ≤ (|a-k*b|+|a-A|)+k*|b-B| := by
        rw [abs_mul,abs_of_nonneg hk]
        exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ (C/p+D/p)+k*(D/p) := add_le_add (add_le_add hdef hA)
        (mul_le_mul_of_nonneg_left hb hk)
      _ ≤ (C/p+D/p)+K*(D/p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hkK (div_nonneg hD hp.le))
      _ = _ := by ring
  have heq:A/B-k=(A-k*B)/B:=by field_simp [show B≠0 by linarith]
  rw [heq,abs_div,abs_of_pos (show 0<B by linarith)]
  exact (div_le_self (abs_nonneg _) hB).trans hnum

/-- Once the actual mass ratio is O(1/p) from the compact prescribed
ratio, the true inverse mass coordinate places the shooting parameter in
the O(1/p) matching window. -/
theorem shooting_window_of_ratio_error {p s s₀ r k C B:ℝ}
    (hC:0≤C) (hinv:|s-s₀|≤C*|r-k|) (hr:|r-k|≤B/p) :
    |s-s₀|≤(C*B)/p := by
  calc
    _ ≤ C*|r-k| := hinv
    _ ≤ C*(B/p) := mul_le_mul_of_nonneg_left hr hC
    _ = _ := by ring

/-- The second center row gives a bounded shift of the logarithmic
scale once the finite mass is within O(1/p) of the canonical mass. -/
theorem logarithmic_window_of_mass_error {p L b b₀ E D C:ℝ}
    (hp:0<p) (hb₀:0<b₀) (_hC:0≤C) (hL:|L|≤C*p)
    (hrow:|p-b*L|≤E) (hmass:|b-b₀|≤D/p) :
    |L-p/b₀|≤(E+D*C)/b₀ := by
  have hD:0≤D:=by
    have ht:0≤D/p:=(abs_nonneg _).trans hmass
    simpa only [zero_mul] using (le_div_iff₀ hp).mp ht
  have he:b₀*(L-p/b₀)=-(p-b*L)-(b-b₀)*L:=by field_simp; ring
  apply (le_div_iff₀ hb₀).mpr
  have hmul:|L-p/b₀| * b₀=|b₀*(L-p/b₀)|:=by
    rw [abs_mul,abs_of_pos hb₀]
    ring
  rw [hmul,he]
  calc
    _ ≤ |-(p-b*L)|+|(b-b₀)*L| := abs_sub _ _
    _ = |p-b*L|+|b-b₀| *|L| := by rw [abs_neg,abs_mul]
    _ ≤ E+(D/p)*(C*p) := add_le_add hrow (mul_le_mul hmass hL (abs_nonneg _) (div_nonneg hD hp.le))
    _ = E+D*C := by field_simp

end PlanarArxiv.Multicore
