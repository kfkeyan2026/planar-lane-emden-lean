import PaperIdentificationActualCoefficientDecay
import FiniteExpansionSameIntervalCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

theorem sameCenterRadial_coefficient_identity {D:Domain} {p q:ℕ→ℝ}
    (Z:∀n,Solution D (p n) (q n)) (ξ:ℕ→Plane) (hp:∀n,1<p n) (hq:∀n,1<q n) (n:ℕ) :
    finiteCoefficientMap (1/p n) (q n/p n) (peakNormalizedU Z ξ n 0)=
      ((massA (sameCenterRadial Z ξ hp hq n),massB (sameCenterRadial Z ξ hp hq n)),
        (tailC (sameCenterRadial Z ξ hp hq n),tailD (sameCenterRadial Z ξ hp hq n))) := by
  have hpn:p n≠0:=(zero_lt_one.trans (hp n)).ne'
  have hqn:1<q n/p n*p n:=by simpa only [div_mul_cancel₀ _ hpn] using hq n
  have htransport (t:ℝ) (ht:t=q n) (ht1:1<t):
      ((massA (globalPowerSolution (p n) t (peakNormalizedU Z ξ n 0) (hp n) ht1),
        massB (globalPowerSolution (p n) t (peakNormalizedU Z ξ n 0) (hp n) ht1)),
        (tailC (globalPowerSolution (p n) t (peakNormalizedU Z ξ n 0) (hp n) ht1),
        tailD (globalPowerSolution (p n) t (peakNormalizedU Z ξ n 0) (hp n) ht1)))=
      ((massA (sameCenterRadial Z ξ hp hq n),massB (sameCenterRadial Z ξ hp hq n)),
        (tailC (sameCenterRadial Z ξ hp hq n),tailD (sameCenterRadial Z ξ hp hq n))):=by
    subst t
    rfl
  exact (finiteCoefficientMap_eq_power_named (p n) (q n/p n) (peakNormalizedU Z ξ n 0) (hp n) hqn).trans
    (htransport _ (div_mul_cancel₀ _ hpn) hqn)

/-- The actual same-center IVP lies in the original shooting interval;
its four literal coefficients differ from their entire counterparts by
O(1/p), uniformly over the finite set of physical cores. -/
theorem MulticoreEntry.radial_coefficients_first_order {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) :
    ∃C>0,∀ᶠn in atTop,∀a∈F,
      ‖((massA (sameCenterRadial Z (ξ a) hp hq n),massB (sameCenterRadial Z (ξ a) hp hq n)),
        (tailC (sameCenterRadial Z (ξ a) hp hq n),tailD (sameCenterRadial Z (ξ a) hp hq n)))-
          entireCoefficientMap globalSolution (peakNormalizedU Z (ξ a) n 0)‖≤C/p n := by
  classical
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨P,C,D,_hP,_hC,hD,hbound⟩:=hJ.uniform_actual_coefficient_C1_p hk₀
  have hs:∀a:{a // a∈F},∀ᶠn in atTop,peakNormalizedU Z (ξ a) n 0∈Icc l u:=
    fun a=>H.shooting_parameter_in_interval hκ hk hkI hJ a.property
  refine ⟨D,hD,?_⟩
  filter_upwards [Filter.eventually_all.mpr hs,hpt.eventually_ge_atTop P] with n hs hn a ha
  obtain ⟨_hp,_hq,_hun,_hf,_hg,_hfl,_hgl,_he,_hfd,_hR,hL⟩:=
    hbound (p n) (q n/p n) (peakNormalizedU Z (ξ a) n 0) hn (hratio n) (hs ⟨a,ha⟩)
  have hh:‖finiteCoefficientMap (1/p n) (q n/p n) (peakNormalizedU Z (ξ a) n 0)-
      entireCoefficientMap globalSolution (peakNormalizedU Z (ξ a) n 0)‖≤D*(1/p n):=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hL
  rw [sameCenterRadial_coefficient_identity Z (ξ a) hp hq n] at hh
  simpa only [mul_one_div] using hh

theorem MulticoreEntry.radial_coefficients_bounded {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) :
    ∃C>0,∀ᶠn in atTop,∀a∈F,
      ‖((massA (sameCenterRadial Z (ξ a) hp hq n),massB (sameCenterRadial Z (ξ a) hp hq n)),
        (tailC (sameCenterRadial Z (ξ a) hp hq n),tailD (sameCenterRadial Z (ξ a) hp hq n)))‖≤C := by
  classical
  obtain ⟨C,hC,hfirst⟩:=H.radial_coefficients_first_order hp hq hpt hk₀ hratio hκ hJ
  have hc:ContinuousOn (entireCoefficientMap globalSolution) (Icc l u):=
    fun s hs=>(entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) 1).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn hc
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hs:∀a:{a // a∈F},∀ᶠn in atTop,peakNormalizedU Z (ξ a) n 0∈Icc l u:=
    fun a=>H.shooting_parameter_in_interval hκ (hk₀.trans_le hkI.1) hkI hJ a.property
  refine ⟨C+|B|+1,by positivity,?_⟩
  filter_upwards [hfirst,Filter.eventually_all.mpr hs] with n hn hs a ha
  have hCp:C/p n≤C:=(div_le_self hC.le (hp n).le)
  have hb:=hB (peakNormalizedU Z (ξ a) n 0) (hs ⟨a,ha⟩)
  have ht:=norm_le_norm_sub_add
    ((massA (sameCenterRadial Z (ξ a) hp hq n),massB (sameCenterRadial Z (ξ a) hp hq n)),
      (tailC (sameCenterRadial Z (ξ a) hp hq n),tailD (sameCenterRadial Z (ξ a) hp hq n)))
    (entireCoefficientMap globalSolution (peakNormalizedU Z (ξ a) n 0))
  linarith [hn a ha,le_abs_self B]

theorem MulticoreEntry.radial_coefficients_tendsto {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) {a:closure D.region} (ha:a∈F) :
    Tendsto (fun n=>
      ((massA (sameCenterRadial Z (ξ a) hp hq n),massB (sameCenterRadial Z (ξ a) hp hq n)),
        (tailC (sameCenterRadial Z (ξ a) hp hq n),tailD (sameCenterRadial Z (ξ a) hp hq n)))) atTop
      (𝓝 (entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))) := by
  obtain ⟨C,_hC,hfirst⟩:=H.radial_coefficients_first_order hp hq hpt hk₀ hratio hκ hJ
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  have hs:=(H.fixed_ratio_values hκ hk ha).2.2
  have hcont:=(entireCoefficientMap_contDiffAt globalSolution
    (massRatioParameter_spec globalSolution hk).1 1).continuousAt
  have hd:Tendsto (fun n=>
      ((massA (sameCenterRadial Z (ξ a) hp hq n),massB (sameCenterRadial Z (ξ a) hp hq n)),
        (tailC (sameCenterRadial Z (ξ a) hp hq n),tailD (sameCenterRadial Z (ξ a) hp hq n)))-
        entireCoefficientMap globalSolution (peakNormalizedU Z (ξ a) n 0)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
      (hfirst.mono (fun _ hn=>hn a ha)) (tendsto_const_nhds.div_atTop hpt)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hd.add (hcont.tendsto.comp hs)

end PlanarArxiv.Multicore
