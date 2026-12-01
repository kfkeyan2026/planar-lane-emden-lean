import PaperMulticoreJointData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
local notation "Plane" => PlanarPDE.Plane

/-- Both genuine total physical sources have a uniform budget after
normalization by q/A and p/B. This uses energy concentration and the
actual peak scale, before any logarithmic tail estimate. -/
theorem actual_normalized_total_source_budget (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    ∃M>0,∀ᶠn in atTop,
      (q n/peakA Z ξ n)*(∫z in D.region,((Z n).v z)^(p n))≤M ∧
      (p n/peakB Z ξ n)*(∫z in D.region,((Z n).u z)^(q n))≤M := by
  have hBp n : 0<peakB Z ξ n := (Z n).positive_v (ξ n) (hball (hξ n))
  have hscale := actual_v_peak_scale D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hAp n : 0<peakA Z ξ n := (hscale.2 n).1
  have hdiv := actual_v_peak_density_diverges D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  have hfloor := peak_lower_of_density_divergence hp hpt (fun n=>(hBp n).le) hdiv
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  obtain ⟨Cb,hCb,hbudget⟩ := energy_limit_source_budget D p q hp hq hpt hqt Z hk₀
    (fun n=>(hratio n).1) A.limitV
  let K := max 1 k₁
  let a₀ := min 1 k₀*((1:ℝ)/2)^(max 1 k₀⁻¹)
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have ha₀ : 0<a₀ := by dsimp [a₀]; positivity
  let M := K*Cb/a₀+2*Cb
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  filter_upwards [hfloor,hbudget] with n hf hb
  have hAmin : a₀≤peakA Z ξ n :=
    normalization_amplitude_lower (hp n) (hq n) hf.le hk₀ (hratio n)
  have hu : (q n/peakA Z ξ n)*(Cb/p n)≤K*Cb/a₀ := by
    calc
      _ = (q n/p n)*Cb/peakA Z ξ n := by ring
      _ ≤ K*Cb/peakA Z ξ n := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hratio n).2.trans (le_max_right _ _)) hCb.le) (hAp n).le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hK.le hCb.le) ha₀ hAmin
  have hv : (p n/peakB Z ξ n)*(Cb/p n)≤2*Cb := by
    have he : (p n/peakB Z ξ n)*(Cb/p n)=Cb/peakB Z ξ n := by field_simp [(hp n).ne']
    rw [he]
    apply (div_le_iff₀ (hBp n)).mpr
    nlinarith
  exact ⟨((mul_le_mul_of_nonneg_left hb.1 (div_pos (hq n) (hAp n)).le).trans hu).trans
      (by dsimp [M]; linarith),
    ((mul_le_mul_of_nonneg_left hb.2 (div_pos (hp n) (hBp n)).le).trans hv).trans
      (by dsimp [M]; exact le_add_of_nonneg_left (by positivity))⟩

end PlanarArxiv.Multicore
