import PaperCommonConcentration
import EnergyNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Below twice the sharp mass threshold the actual nonempty atomic
energy support is a singleton, with both energy weights equal to the total. -/
theorem atomic_energy_singleton_below_threshold (D : Domain)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (hL : L < 16*Real.pi*Real.exp 1) :
    ∃ a : closure D.region, A.points={a} ∧ (a : Plane) ∈ K ∧
      A.weightU a=L ∧ A.weightV a=L ∧ atomMass ≤ L := by
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  have hs : (A.points.card : ℝ)*atomMass ≤ L := by
    have hh := Finset.sum_le_sum (s := A.points) (fun a ha => A.lowerU a ha)
    simpa only [Finset.sum_const,nsmul_eq_mul,A.sumU] using hh
  have hc : A.points.card=1 := by
    have hc0 := A.nonempty.card_pos
    by_contra hn
    have h2 : 2 ≤ A.points.card := by omega
    have h2r : (2 : ℝ) ≤ A.points.card := by exact_mod_cast h2
    have hh := mul_le_mul_of_nonneg_right h2r hmass.le
    have hlt : L < 2*atomMass := by unfold atomMass; linarith
    linarith
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have hai : a ∈ A.points := by rw [ha]; simp
  have hu : A.weightU a=L := by simpa only [ha,Finset.sum_singleton] using A.sumU
  have hv : A.weightV a=L := by simpa only [ha,Finset.sum_singleton] using A.sumV
  exact ⟨a,ha,A.centers a hai,hu,hv,hu ▸ A.lowerU a hai⟩

/-- Product limits are pure algebra after the actual source and energy
mass limits. The harmonic normalization has no exponent-ratio hypothesis. -/
theorem own_source_product_limits
    (p q E α β : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {L γ η : ℝ} (hL : 0 < L)
    (hE : Tendsto (fun n => P (p n) (q n)*E n) atTop (𝓝 L))
    (hα : Tendsto (fun n => P (p n) (q n)*α n) atTop (𝓝 γ))
    (hβ : Tendsto (fun n => P (p n) (q n)*β n) atTop (𝓝 η))
    (hprod : γ*η=8*Real.pi*L) :
    Tendsto (fun n => α n*β n/(sigma (p n) (q n)*E n)) atTop (𝓝 (4*Real.pi)) ∧
      Tendsto (fun n => α n*β n/(E n)^2) atTop (𝓝 (8*Real.pi/L)) := by
  have hP (n : ℕ) : P (p n) (q n) ≠ 0 := by
    apply ne_of_gt
    unfold P
    exact div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))
  have hσ : Tendsto (fun n => P (p n) (q n)*sigma (p n) (q n)) atTop (𝓝 2) :=
    PlanarEnergy.harmonic_times_sigma_tendsto_two p q hpt hqt
  have hid1 (n : ℕ) :
      (P (p n) (q n)*α n)*(P (p n) (q n)*β n)/
        ((P (p n) (q n)*sigma (p n) (q n))*(P (p n) (q n)*E n)) =
        α n*β n/(sigma (p n) (q n)*E n) := by
    rw [show (P (p n) (q n)*α n)*(P (p n) (q n)*β n)=
      (P (p n) (q n)*P (p n) (q n))*(α n*β n) by ring,
      show (P (p n) (q n)*sigma (p n) (q n))*(P (p n) (q n)*E n)=
        (P (p n) (q n)*P (p n) (q n))*(sigma (p n) (q n)*E n) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (hP n) (hP n))]
  have hid2 (n : ℕ) :
      (P (p n) (q n)*α n)*(P (p n) (q n)*β n)/(P (p n) (q n)*E n)^2 =
        α n*β n/(E n)^2 := by
    rw [show (P (p n) (q n)*α n)*(P (p n) (q n)*β n)=
      (P (p n) (q n))^2*(α n*β n) by ring,mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 (hP n))]
  constructor
  · have ht := (hα.mul hβ).div (hσ.mul hE) (mul_ne_zero (by norm_num) hL.ne')
    have he : γ*η/(2*L)=4*Real.pi := by rw [hprod]; field_simp; ring
    rw [he] at ht
    exact ht.congr' (Eventually.of_forall hid1)
  · have ht := (hα.mul hβ).div (hE.pow 2) (pow_ne_zero 2 hL.ne')
    have he : γ*η/L^2=8*Real.pi/L := by rw [hprod]; field_simp
    rw [he] at ht
    exact ht.congr' (Eventually.of_forall hid2)

end PlanarArxiv.Concentration
