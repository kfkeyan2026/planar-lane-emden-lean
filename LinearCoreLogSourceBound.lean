import LinearCoreLogMultiplierSource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionCell Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_core_log_source_bound {N:ℕ} {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {ρ H σ:ℝ} (hρ:0<ρ) (hH:0≤H) (hσ:0<σ)
    {χ:ℝ→ℝ} (hχ:Continuous χ) {B:ℝ} (hB:∀r,|χ r|≤B)
    (hcut:∀r,3*ρ≤r→χ r=0) :
    ∃C:ℝ,0<C ∧ ∀p κ:ℝ,1≤p→0<κ→∀ξ:Fin N→E,∀z:Fin N→ℝ×ℝ,
      (∀j,|(z j).1|≤H)→
      (∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))→
      ∀c:Fin N×Fin 2→ℝ,∀i:Fin N,ball (ξ i) (3*ρ)⊆Ω→
      ∀f:E→ℝ,ContinuousOn f (closure Ω)→
      let δ:=fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))
      let F:=fun x:E=>Real.log (‖x-ξ i‖/δ i)*(f x+matchedMultiplierSource χ p κ ξ z c x)
      IntegrableOn F (ball (ξ i) (3*ρ)) ∧
      |∫x in ball (ξ i) (3*ρ),F x|≤C*(p*starGauge Ω (residualWeight σ δ ξ) f+∑j,|c j|) := by
  obtain ⟨Cf,hCf,hfB⟩:=actual_core_forcing_log_bound (N:=N) hb hρ hH hσ
  obtain ⟨Cq,hCq,hqB⟩:=core_multiplier_source_log_bound (N:=N) hρ hχ hB hcut
  refine ⟨Cf+Cq,by positivity,?_⟩
  intro p κ hp hκ ξ z hz hsep c i hi f hf
  dsimp only
  let δ:=fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))
  let L:=fun x:E=>Real.log (‖x-ξ i‖/δ i)
  let S:=matchedMultiplierSource χ p κ ξ z c
  let T:=starGauge Ω (residualWeight σ δ ξ) f
  obtain ⟨hIf,hBf⟩:=hfB p κ hp hκ (fun j=>(z j).1) hz ξ hsep i hi f hf
  obtain ⟨hIq,hBq⟩:=hqB δ (fun _=>Real.exp_pos _) ξ hsep c i
  have hLm:Measurable L :=
    Real.measurable_log.comp ((continuous_id.sub continuous_const).norm.div_const (δ i)).measurable
  have hSc:Continuous S := continuous_finsetSum _ (fun j _=>
    (translationTestingWeight_continuous hχ (δ j.1) (ξ j.1) j.2).const_mul (c j))
  have hF:IntegrableOn (fun x:E=>L x*f x) (ball (ξ i) (3*ρ)) := by
    apply hIf.mono' (hLm.aestronglyMeasurable.mul
      ((hf.mono (hi.trans subset_closure)).aestronglyMeasurable measurableSet_ball))
    exact ae_of_all _ (fun x=>by change ‖L x*f x‖≤|L x| *|f x|; simp only [Real.norm_eq_abs,abs_mul,le_refl])
  have hS:IntegrableOn (fun x:E=>L x*S x) (ball (ξ i) (3*ρ)) := by
    apply hIq.mono' (hLm.aestronglyMeasurable.mul hSc.aestronglyMeasurable)
    exact ae_of_all _ (fun x=>by change ‖L x*S x‖≤|L x| *|S x|; simp only [Real.norm_eq_abs,abs_mul,le_refl])
  have hInt:IntegrableOn (fun x:E=>L x*(f x+S x)) (ball (ξ i) (3*ρ)) := by
    convert! hF.add hS using 1
    funext x
    simp only [Pi.add_apply,mul_add]
  have hTI:0≤T := (continuous_datum_starGauge hb hf
    (fun x _=>(residualWeight_bounds σ δ ξ (fun _=>Real.exp_pos _) x).1)).2.1
  refine ⟨hInt,?_⟩
  have hbound:|∫x in ball (ξ i) (3*ρ),L x*(f x+S x)|≤Cf*p*T+Cq*(∑j,|c j|) := by
    calc
      _ ≤ ∫x in ball (ξ i) (3*ρ),|L x*(f x+S x)| := abs_integral_le_integral_abs
      _ ≤ ∫x in ball (ξ i) (3*ρ),|L x| *|f x|+|L x| *|S x| := by
        apply integral_mono_ae hInt.abs (hIf.add hIq)
        exact ae_of_all _ (fun x=>by
          change |L x*(f x+S x)|≤|L x| *|f x|+|L x| *|S x|
          rw [abs_mul]
          simpa only [mul_add] using mul_le_mul_of_nonneg_left (abs_add_le (f x) (S x)) (abs_nonneg (L x)))
      _ = (∫x in ball (ξ i) (3*ρ),|L x| *|f x|)+(∫x in ball (ξ i) (3*ρ),|L x| *|S x|) :=
        integral_add hIf hIq
      _ ≤ _ := add_le_add hBf hBq
  dsimp only [T] at hbound
  apply hbound.trans
  have hn:0≤∑j,|c j| := Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hpT:0≤p*T := mul_nonneg (by linarith) hTI
  change Cf*p*T+Cq*(∑j,|c j|)≤(Cf+Cq)*(p*T+∑j,|c j|)
  nlinarith [mul_nonneg hCq.le hpT,mul_nonneg hCf.le hn]

theorem actual_core_log_source_tendsto_zero {N:ℕ} {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {ρ H σ:ℝ} (hρ:0<ρ) (hH:0≤H) (hσ:0<σ)
    {χ:ℝ→ℝ} (hχ:Continuous χ) {B:ℝ} (hB:∀r,|χ r|≤B)
    (hcut:∀r,3*ρ≤r→χ r=0)
    (p κ:ℕ→ℝ) (hp:∀n,1≤p n) (hk:∀n,0<κ n)
    (ξ:ℕ→Fin N→E) (z:ℕ→Fin N→ℝ×ℝ) (c:ℕ→Fin N×Fin 2→ℝ)
    (hz:∀n j,|(z n j).1|≤H)
    (hsep:∀n i j,i≠j→Disjoint (ball (ξ n i) (4*ρ)) (ball (ξ n j) (4*ρ)))
    (i:Fin N) (hi:∀n,ball (ξ n i) (3*ρ)⊆Ω)
    (f:ℕ→E→ℝ) (hf:∀n,ContinuousOn (f n) (closure Ω))
    (hs:Tendsto (fun n=>p n*starGauge Ω
      (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n))
      atTop (𝓝 0))
    (hc:Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0)) :
    (∀n,IntegrableOn (fun x:E=>Real.log (‖x-ξ n i‖/Real.exp (-(p n*concentrationRate (κ n)+(z n i).1)))*
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (ball (ξ n i) (3*ρ))) ∧
    Tendsto (fun n=>∫x in ball (ξ n i) (3*ρ),
      Real.log (‖x-ξ n i‖/Real.exp (-(p n*concentrationRate (κ n)+(z n i).1)))*
      (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hBnd⟩:=actual_core_log_source_bound (N:=N) hb hρ hH hσ hχ hB hcut
  have hbn (n:ℕ):=hBnd (p n) (κ n) (hp n) (hk n) (ξ n) (z n) (hz n) (hsep n) (c n) i (hi n) (f n) (hf n)
  refine ⟨fun n=>(hbn n).1,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    (Eventually.of_forall (fun n=>by simpa only [Real.norm_eq_abs] using (hbn n).2))
  simpa only [add_zero,mul_zero] using (hs.add hc).const_mul C

end RadialPower.ProjectedLinear
