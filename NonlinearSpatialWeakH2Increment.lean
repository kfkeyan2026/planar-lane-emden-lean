import NonlinearClassicalHessianLp
import NonlinearSpatialW22Scaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The correction's genuine weak H2 witnesses suffice. The normalization t
is explicit, so its large-p growth can be cancelled by the physical factor. -/
theorem nonlinear_increment_w22_scaled_weakH2
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : ℝ → ℝ} {u ψ : E → ℝ} (hF : ContDiff ℝ 3 F)
    (hu : ContDiffOn ℝ 2 u Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (w : DeGiorgi.MemW1pWitness 2 ψ Ω)
    (wd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    {K M a t : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hta : t*a ≤ 1)
    (hbase : ∀x∈Ω,‖fderiv ℝ u x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ M)
    (hsmall : ∀x∈Ω,|ψ x| ≤ a ∧ ‖fderiv ℝ ψ x‖ ≤ a)
    (hscalar : ∀x∈Ω,∀s : ℝ,|s| ≤ 1 →
      |deriv F (u x+s)| ≤ K ∧ |deriv (deriv F) (u x+s)| ≤ K ∧
        |deriv (deriv (deriv F)) (u x+s)| ≤ K) :
    HasActualW22Bound (fun x => F (u x+t*ψ x)-F (u x)) Ω
      ((K*t)*(16*w22Size w wd+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  let v := fun x => t*ψ x
  have hv : ContDiffOn ℝ 2 v Ω := contDiffOn_const.mul hψ
  let wt := w.smul t
  let wtd (i : Fin 2) := (wd i).smul t
  obtain ⟨hH,hHb⟩ := classical_hessian_memLp_of_w22 hΩ hv wt wtd
  have hs (x : E) (hx : x∈Ω) : |v x| ≤ t*a ∧ ‖fderiv ℝ v x‖ ≤ t*a := by
    constructor
    · simpa only [v,abs_mul,abs_of_nonneg ht] using
        mul_le_mul_of_nonneg_left (hsmall x hx).1 ht
    · have hd := (((hψ x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.const_smul t
      have he : fderiv ℝ v x=t • fderiv ℝ ψ x := hd.fderiv
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hsmall x hx).2 ht
  obtain ⟨vN,vdN,hN⟩ := nonlinear_increment_w22_bound hΩ hb hF hu hv hK hM
    (mul_nonneg ht ha) hta hbase hs hscalar hH
  have hW : w22Size wt wtd ≤ t*w22Size w wd := by
    simpa only [abs_of_nonneg ht] using w22Size_smul_le w wd t
  have hHfinal := hHb.trans (mul_le_mul_of_nonneg_left hW (by norm_num))
  refine ⟨vN,vdN,hN.trans ?_⟩
  calc
    _ ≤ K*(4*(4*(t*w22Size w wd))+(t*a)*(4*M^2+16*M+9)*
        (volume Ω).toReal^(1/2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- Exact physical prefactor cancellation: the small correction is not
silently replaced by its p-times-larger normalized version. -/
theorem actual_physical_source_increment_w22
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ℝ} (hp : 3 < p) (hq : 1 < q) (L : ℝ)
    {b ψ : E → ℝ} (hbC : ContDiffOn ℝ 2 b Ω) (hψ : ContDiffOn ℝ 2 ψ Ω)
    (w : DeGiorgi.MemW1pWitness 2 ψ Ω)
    (wd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    {K M a : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hsmallscale : (p/amplitudeV p q L)*a ≤ 1)
    (hbase : ∀x∈Ω,‖fderiv ℝ b x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 b x‖ ≤ M)
    (hsmall : ∀x∈Ω,|ψ x| ≤ a ∧ ‖fderiv ℝ ψ x‖ ≤ a)
    (hscalar : ∀x∈Ω,∀s : ℝ,|s| ≤ 1 →
      |deriv (powerSource p) (b x+s)| ≤ K ∧
      |deriv (deriv (powerSource p)) (b x+s)| ≤ K ∧
      |deriv (deriv (deriv (powerSource p))) (b x+s)| ≤ K) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    HasActualW22Bound
      (fun x => δ^2*((max ((B/p)*(p+b x)+ψ x) 0)^p-(max ((B/p)*(p+b x)) 0)^p)) Ω
      ((p*A/(q*B))*K*(16*w22Size w wd+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  dsimp only
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨hA,hB,_,_⟩ := actual_amplitude_balances hp1 hq L
  have hF : ContDiff ℝ 3 (powerSource p) := powerSource_argument_contDiff 3 hp0 (by simpa using hp)
  have hN := nonlinear_increment_w22_scaled_weakH2 hΩ hb hF hbC hψ w wd hK hM ha
    (div_nonneg hp0.le hB.le) hsmallscale hbase hsmall hscalar
  have hscaled := hN.smul (amplitudeU p q L/q)
  have he : (fun x => (Real.exp (-L))^2*
      ((max ((amplitudeV p q L/p)*(p+b x)+ψ x) 0)^p-
        (max ((amplitudeV p q L/p)*(p+b x)) 0)^p)) =
      (fun x => (amplitudeU p q L/q)*
        (powerSource p (b x+(p/amplitudeV p q L)*ψ x)-powerSource p (b x))) := by
    funext x
    exact (actual_physical_source_increment_factors hp1 hq L (b x) 0 (ψ x) 0).1
  rw [he]
  convert! hscaled using 1
  rw [abs_of_nonneg (div_nonneg hA.le hq0.le)]
  ring

theorem actual_physical_source_increment_w22_other
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q : ℝ} (hp : 1 < p) (hq : 3 < q) (L : ℝ)
    {b φ : E → ℝ} (hbC : ContDiffOn ℝ 2 b Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (w : DeGiorgi.MemW1pWitness 2 φ Ω)
    (wd : ∀i : Fin 2,DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    {K M a : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hsmallscale : (q/amplitudeU p q L)*a ≤ 1)
    (hbase : ∀x∈Ω,‖fderiv ℝ b x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 b x‖ ≤ M)
    (hsmall : ∀x∈Ω,|φ x| ≤ a ∧ ‖fderiv ℝ φ x‖ ≤ a)
    (hscalar : ∀x∈Ω,∀s : ℝ,|s| ≤ 1 →
      |deriv (powerSource q) (b x+s)| ≤ K ∧
      |deriv (deriv (powerSource q)) (b x+s)| ≤ K ∧
      |deriv (deriv (deriv (powerSource q))) (b x+s)| ≤ K) :
    let A := amplitudeU p q L
    let B := amplitudeV p q L
    let δ := Real.exp (-L)
    HasActualW22Bound
      (fun x => δ^2*((max ((A/q)*(q+b x)+φ x) 0)^q-(max ((A/q)*(q+b x)) 0)^q)) Ω
      ((q*B/(p*A))*K*(16*w22Size w wd+a*(4*M^2+16*M+9)*(volume Ω).toReal^(1/2 : ℝ))) := by
  have hsA : amplitudeU q p L=amplitudeV p q L := by
    simp only [amplitudeU,amplitudeV,mul_comm q p]
  have hsB : amplitudeV q p L=amplitudeU p q L := by
    simp only [amplitudeU,amplitudeV,mul_comm q p]
  have hs : (q/amplitudeV q p L)*a ≤ 1 := by simpa only [hsB] using hsmallscale
  have h := actual_physical_source_increment_w22 hΩ hb hq hp L hbC hφ w wd
    hK hM ha hs hbase hsmall hscalar
  simpa only [hsA,hsB] using h

end RadialPower.Residual.Spatial
