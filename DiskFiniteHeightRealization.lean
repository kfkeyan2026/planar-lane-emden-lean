import DiskFiniteHeightClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter DiskRadialFamily
open scoped Topology
namespace PlanarPDE.DiskFiniteHeight

def CentralRealizable (M N:ℝ) : Prop :=
  ∃p q:ℕ→ℝ,Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
    ∃S:∀n,Solution unitDisk (p n) (q n),
      Tendsto (fun n=>(S n).u 0) atTop (𝓝 M) ∧ Tendsto (fun n=>(S n).v 0) atTop (𝓝 N)

theorem centralRealizable_exchange {M N:ℝ} (h:CentralRealizable M N) : CentralRealizable N M := by
  obtain ⟨p,q,hp,hq,S,hM,hN⟩ := h
  exact ⟨q,p,hq,hp,fun n=>(S n).exchange,hN,hM⟩

/-- Every point on the compact-ratio curve is realized by genuine disk
solutions; both exponents diverge on the constructed path. -/
theorem actual_fixed_ratio_realization {κ:ℝ} (hκ:0 < κ) :
    CentralRealizable (Real.exp (1/(1+κ))) (Real.exp (κ/(1+κ))) := by
  let p := fun n:ℕ=>(n:ℝ)+2+2/κ
  let q := fun n:ℕ=>κ*p n
  have hp1 (n:ℕ) : 1 < p n := by
    dsimp only [p]
    have hd : 0 < 2/κ := by positivity
    linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  have hq1 (n:ℕ) : 1 < q n := by
    have heq : q n=κ*(n:ℝ)+2*κ+2 := by dsimp only [q,p]; field_simp
    rw [heq]
    have hn := mul_nonneg hκ.le (Nat.cast_nonneg n : (0:ℝ)≤n)
    linarith
  let S := fun n=>selectedSolution (⟨(p n,q n),hp1 n,hq1 n⟩:Exponents)
  have hpt : Tendsto p atTop atTop := by
    simpa only [p,add_assoc] using
      tendsto_atTop_add_const_right atTop (2+2/κ) tendsto_natCast_atTop_atTop
  have hqt : Tendsto q atTop atTop := hpt.const_mul_atTop hκ
  have hr : Tendsto (fun n=>q n/p n) atTop (𝓝 κ) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n=>(mul_div_cancel_right₀ κ (ne_of_gt (zero_lt_one.trans (hp1 n)))).symm
  exact ⟨p,q,hpt,hqt,S,actual_positive_ratio_peak_limits p q
    (fun n=>zero_lt_one.trans (hp1 n)) hpt hκ hr S⟩

/-- Each height H>=e is realized on the first endpoint ray by actual
exact-height solutions, with both exponents tending to infinity. -/
theorem actual_endpoint_height_realization {H:ℝ} (hH:Real.exp 1 ≤ H) : CentralRealizable 1 H := by
  classical
  obtain ⟨P,hP,hex⟩ := DiskPrescribedHeight.actual_prescribed_height_exists hH
  let p := fun n:ℕ=>(n:ℝ)+P
  have hpn (n:ℕ) : P ≤ p n := by dsimp only [p]; linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)]
  choose q hq hheight using fun n:ℕ=>hex (p n) (hpn n)
  have hp1 (n:ℕ) : 1 < p n := by linarith [hpn n]
  have hq1 (n:ℕ) : 1 < q n := (hp1 n).trans_le (hq n).1
  let S := fun n=>selectedSolution (⟨(p n,q n),hp1 n,hq1 n⟩:Exponents)
  have hpt : Tendsto p atTop atTop := tendsto_atTop_add_const_right atTop P tendsto_natCast_atTop_atTop
  have horder : ∀ᶠn in atTop,p n ≤ q n := Eventually.of_forall fun n=>(hq n).1
  have hqt : Tendsto q atTop atTop := tendsto_atTop_mono' atTop horder hpt
  have hHn : ∀ᶠn in atTop,(S n).v 0=H := Eventually.of_forall fun n=>hheight n (S n)
  refine ⟨p,q,hpt,hqt,S,DiskPrescribedHeight.actual_exact_height_first_peak hH p q hpt S horder hHn,?_⟩
  exact tendsto_const_nhds.congr' (hHn.mono fun _ hn=>hn.symm)

theorem centralRealizable_iff_allowed (M N:ℝ) : CentralRealizable M N ↔ AllowedPair M N := by
  constructor
  · rintro ⟨p,q,hp,hq,S,hM,hN⟩
    exact actual_finite_peaks_classification p q hp hq S hM hN
  · rintro (⟨κ,hκ,rfl,rfl⟩|⟨rfl,hN⟩|⟨hM,rfl⟩)
    · exact actual_fixed_ratio_realization hκ
    · exact actual_endpoint_height_realization hN
    · exact centralRealizable_exchange (actual_endpoint_height_realization hM)

end PlanarPDE.DiskFiniteHeight
