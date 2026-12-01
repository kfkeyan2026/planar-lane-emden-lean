import PaperIdentificationFixedRatioEntry
import FiniteExpansionArgumentDecayUniform

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting
local notation "Plane" => PlanarPDE.Plane

theorem actual_radial_slope_decay {p q s:ℕ→ℝ} (hpt:Tendsto p atTop atTop)
    (hp:∀n,1<p n) (hq:∀n,1<q n) {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hm:2 < m)
    (hratio:∀n,q n/p n∈Icc k₀ k₁) (hs:∀ᶠn in atTop,s n∈Icc l u)
    (sol:∀n,PowerSolution (p n) (q n) (s n)) :
    ∃C>0,∀ᶠn in atTop,∀y:Plane,
      |(max (1+(sol n).v ‖y‖/p n) 0)^(p n-1)|+
      |(max (1+(sol n).u ‖y‖/q n) 0)^(q n-1)|≤C*(1+‖y‖)^(-m) := by
  obtain ⟨P,C,_hP,hC,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 1 (H:=0) le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [hpt.eventually_ge_atTop P,hs] with n hn hs y
  have hh := hbound (p n) (q n/p n) (s n) hn (hratio n) hs
  have he : q n/p n*p n=q n := div_mul_cancel₀ _ (by linarith [hp n])
  rw [he] at hh
  have hb := hh.2.2.2.2.2.2 (sol n) 1 le_rfl ‖y‖ (norm_nonneg _) 0 0 (by simp) (by simp)
  simpa only [iteratedDeriv_one,add_zero,Residual.deriv_powerSource (hp n),Residual.deriv_powerSource (hq n)] using hb

theorem MulticoreEntry.shooting_parameter_in_interval {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ κ m l u:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ)) (hk:0<κ) (hkI:κ∈Icc k₀ k₁)
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) {a:closure D.region} (ha:a∈F) :
    ∀ᶠn in atTop,peakNormalizedU Z (ξ a) n 0∈Icc l u := by
  have ht := (H.fixed_ratio_values hκ hk ha).2.2
  exact (ht.eventually (isOpen_Ioo.mem_nhds (hJ.contains κ hkI))).mono
    (fun n hn=>⟨hn.1.le,hn.2.le⟩)

theorem positive_shrinking_scale_radius {δ:ℕ→ℝ}
    (ht:Tendsto δ atTop (𝓝 (0:ℝ))) (hp:∀ᶠn in atTop,0<δ n) {r:ℝ} (hr:0<r) :
    Tendsto (fun n=>r/δ n) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  let T := max B 1
  have hT : 0<T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hp,ht.eventually (gt_mem_nhds (show (0:ℝ)<r/T by positivity))] with n hn hs
  have hh : T*δ n<r := by
    have hx := (lt_div_iff₀ hT).mp hs
    nlinarith
  exact (le_max_left B 1).trans ((le_div_iff₀ hn).mpr hh.le)

end PlanarArxiv.Multicore
