import PaperTransportVariationalBound
import PaperTransportProbabilityLimit
import PaperRobinLowerBound

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual PlanarPDE.RobinMinimum
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

theorem lowest_scaled_source_product_tendsto (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass)) :
    Tendsto (fun n => (P (p n) (q n))^2 *
      ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))))
      atTop (𝓝 (64*Real.pi^2*Real.exp 1)) := by
  obtain ⟨_K,_hK,_hKD,hcor⟩ := corollary_2_9 D hg
  have hL : atomMass < 16*Real.pi*Real.exp 1 := by unfold atomMass; nlinarith [Real.pi_pos,Real.exp_pos 1]
  have hsrc := (hcor p q hpt hqt Z atomMass hEt hL).2.1
  have ht := (hEt.pow 2).mul hsrc
  have hc : atomMass^2*(8*Real.pi/atomMass)=64*Real.pi^2*Real.exp 1 := by
    unfold atomMass
    field_simp
    ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hm
  have he := (GreenOperator.positive_solution_quotient D hg hn hm (Z n)).1.ne'
  field_simp [he]

/-- The coefficient 64 pi² e comes from the full original scalar source
mass limit, while the normalized transport kernel uses the prescribed point. -/
theorem actual_transport_scaled_difference_limit (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (a : closure D.region) {b : Plane} (ha : (a:Plane)∈D.region) (hb : b∈D.region)
    (Φ : AreaTransport D.region a b)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (hp n)) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (hq n)) atTop (𝓝 (diracProba a))) :
    Tendsto (fun n => (P (p n) (q n))^2 *
      (∫x in D.region,∫y in D.region,
        (Perron.green D hg (Φ.map x) (Φ.map y)-Perron.green D hg x y)*
          ((Z n).v y)^(p n)*((Z n).u x)^(q n)))
      atTop (𝓝 (64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b))) := by
  have ht := (lowest_scaled_source_product_tendsto D hg p q hpt hqt Z hEt).mul
    (actual_transport_source_difference_limit D hg a ha hb Φ p q hp hq Z hV hU)
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  have hs := solution_source_integrals_pos D (hp n) (hq n) (Z n)
  dsimp only
  field_simp [hs.1.ne',hs.2.ne']

/-- The two-point energy-gap estimate under the original C2 boundary
hypothesis; the minimum is the infimum of actual positive-solution energies. -/
theorem actual_two_point_energy_gap_liminf (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (a : closure D.region) (ha : (a:Plane)∈D.region)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (by linarith [hp n])) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (by linarith [hq n])) atTop (𝓝 (diracProba a))) :
    ∀ b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal) ≤
        liminf (fun n => (((P (p n) (q n))^2 *
          (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal)) atTop := by
  intro b hb
  obtain ⟨Φ⟩ := exists_actual_area_transport D.isOpen hconn ha hb
  have ht := actual_transport_scaled_difference_limit D hg a ha hb Φ p q
    (fun n=>by linarith [hp n]) (fun n=>by linarith [hq n]) hpt hqt Z hEt hV hU
  have hr : Tendsto (fun n=>minimumEnergy D (p n) (q n)/solutionEnergy (Z n)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using
      (energy_div_minimumEnergy_tendsto_one D hg hconn p q hpt hqt Z hEt).inv₀ one_ne_zero
  have hl := EReal.tendsto_coe.mpr (hr.mul ht)
  simp only [one_mul] at hl
  rw [←hl.liminf_eq]
  have he : ∀ᶠ n in atTop,
      ((minimumEnergy D (p n) (q n)/solutionEnergy (Z n) *
        ((P (p n) (q n))^2 * (∫x in D.region,∫y in D.region,
          (Perron.green D hg (Φ.map x) (Φ.map y)-Perron.green D hg x y)*
            ((Z n).v y)^(p n)*((Z n).u x)^(q n))):ℝ):EReal) ≤
      (((P (p n) (q n))^2*(solutionEnergy (Z n)-minimumEnergy D (p n) (q n)):ℝ):EReal) := by
    apply Eventually.of_forall
    intro n
    have hM := minimumEnergy_pos D hg hconn (hp n) (hq n)
    have hE := (GreenOperator.positive_solution_quotient D hg (hp n) (hq n) (Z n)).1
    have hbound := actual_transport_energy_gap_bound D hg hconn (hp n) (hq n) (Z n) Φ
    have hh := mul_le_mul_of_nonneg_left hbound
      (mul_nonneg (div_nonneg hM.le hE.le) (sq_nonneg (P (p n) (q n))))
    have hcancel : (minimumEnergy D (p n) (q n)/solutionEnergy (Z n)) *
        (solutionEnergy (Z n)/minimumEnergy D (p n) (q n))=1 := by
      field_simp
    have hh' : minimumEnergy D (p n) (q n)/solutionEnergy (Z n) *
        ((P (p n) (q n))^2 * (∫x in D.region,∫y in D.region,
          (Perron.green D hg (Φ.map x) (Φ.map y)-Perron.green D hg x y)*
            ((Z n).v y)^(p n)*((Z n).u x)^(q n))) ≤
        (P (p n) (q n))^2*(solutionEnergy (Z n)-minimumEnergy D (p n) (q n)) := by
      calc
        _ ≤ (P (p n) (q n))^2 *
            ((minimumEnergy D (p n) (q n)/solutionEnergy (Z n)) *
             (solutionEnergy (Z n)/minimumEnergy D (p n) (q n))) *
             (solutionEnergy (Z n)-minimumEnergy D (p n) (q n)) := by nlinarith only [hh]
        _ = _ := by rw [hcancel]; ring
    exact_mod_cast hh'
  exact liminf_le_liminf he

/-- Taking the infimum over actual Robin values preserves the sharp
constant. A separate theorem below establishes that this infimum is attained. -/
theorem robin_gap_sInf_of_two_point (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (a : Plane) (H : EReal)
    (h : ∀b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal)≤H) :
    ((64*Real.pi^2*Real.exp 1*
      (Perron.robinValue D hg a-sInf (Perron.robinValue D hg '' D.region)):ℝ):EReal)≤H := by
  obtain ⟨v,_hv,hvt,hvm⟩ := exists_seq_tendsto_sInf
    (D.nonempty.image (Perron.robinValue D hg)) (Perron.robinValue_bddBelow D hg)
  have ht := EReal.tendsto_coe.mpr (((tendsto_const_nhds (x := Perron.robinValue D hg a)).sub hvt).const_mul (64*Real.pi^2*Real.exp 1))
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro n
  obtain ⟨b,hb,he⟩ := hvm n
  simpa only [←he] using h b hb

/-- Vanishing scaled excess energy forces the actual concentration point
to be a global Robin minimizer, rather than merely a critical point. -/
theorem robin_isLeast_of_zero_gap (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {a : Plane} (ha : a∈D.region)
    (h : ∀b∈D.region,
      ((64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b):ℝ):EReal)≤0) :
    IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a) := by
  refine ⟨mem_image_of_mem _ ha,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  have hh : 64*Real.pi^2*Real.exp 1*(Perron.robinValue D hg a-Perron.robinValue D hg b)≤0 := by
    exact_mod_cast h b hb
  have hc : 0<64*Real.pi^2*Real.exp 1 := by positivity
  nlinarith only [hh,hc]

end PlanarArxiv.Concentration
