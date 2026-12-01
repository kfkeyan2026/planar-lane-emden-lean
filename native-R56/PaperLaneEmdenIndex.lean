import PaperPowerWeights
import PaperPhysicalIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open PDELib.FunctionSpaces.Sobolev
open PlanarArxiv.ProjectedSchur
open scoped Topology

namespace PlanarArxiv.PhysicalSchur

variable {Ω : Set Plane}

private theorem integral_weight_eqOn (ho : IsOpen Ω)
    {a c : Plane → ℝ} (he : EqOn a c Ω) (F G : Plane → ℝ) :
    (∫ x in Ω, a x * F x * G x) = ∫ x in Ω, c x * F x * G x := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
  rw [he hx]

/-- The physical weak-system kernel satisfies the original Lane–Emden
weak identities whenever the representatives agree with the powers on `Ω`. -/
theorem mem_physicalWeakSystem_ker_iff_lane_emden
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u v : Plane → ℝ} {p q : ℝ}
    (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
    {M N : ℝ} (hA : ∀ x, |a x| ≤ M) (hB : ∀ x, |b x| ≤ N)
    (ha_eq : EqOn a (fun x => p * (v x) ^ (p - 1)) Ω)
    (hb_eq : EqOn b (fun x => q * (u x) ^ (q - 1)) Ω)
    (f g : E ho) :
    (f, g) ∈ LinearMap.ker
        (physicalWeakSystem ho hb a b ha hb_cont hA hB).toLinearMap ↔
      ((∀ h : E ho, inner ℝ f h =
          ∫ x in Ω, (p * (v x) ^ (p - 1)) * j ho hb g x * j ho hb h x) ∧
       (∀ h : E ho, inner ℝ g h =
          ∫ x in Ω, (q * (u x) ^ (q - 1)) * j ho hb f x * j ho hb h x)) := by
  simpa only [integral_weight_eqOn ho ha_eq, integral_weight_eqOn ho hb_eq] using
    (mem_physicalWeakSystem_ker_iff ho hb a b ha hb_cont hA hB f g)

/-- For `p, q ≥ 1`, the Dirichlet Lane–Emden Hessian has eventually `n + d`
negative directions, where `d` is the greatest negative dimension of the
physical reduced operator for the chosen representatives. -/
theorem lane_emden_relative_index
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u v : Plane → ℝ} (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω))
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnondeg : ∀ f g : E ho,
      ((∀ h : E ho, inner ℝ f h =
          ∫ x in Ω, (p * (v x) ^ (p - 1)) * j ho hb g x * j ho hb h x) ∧
       (∀ h : E ho, inner ℝ g h =
          ∫ x in Ω, (q * (u x) ^ (q - 1)) * j ho hb f x * j ho hb h x)) →
      f = 0 ∧ g = 0)
    (basis : HilbertBasis ℕ ℝ (E ho)) :
    ∃ (a b : Plane → ℝ) (ha : Continuous a) (hb_cont : Continuous b)
      (M N : ℝ) (hA : ∀ x, |a x| ≤ M) (hB : ∀ x, |b x| ≤ N)
      (haΩ : ∀ x ∈ Ω, 0 ≤ a x) (hbΩ : ∀ x ∈ Ω, 0 ≤ b x),
      EqOn a (fun x => p * (v x) ^ (p - 1)) Ω ∧
      EqOn b (fun x => q * (u x) ^ (q - 1)) Ω ∧
      ∃ d : ℕ,
        IsGreatest (PaperRelativeIndex.negativeDimensions (fun x : E ho =>
          inner ℝ (physicalReducedOperator ho hb a b ha hb_cont hA hB haΩ hbΩ x) x)) d ∧
        ∀ᶠ n in atTop,
          IsGreatest (PaperRelativeIndex.negativeDimensions
            (fun z : PublicHilbertExhaustion.U basis n × PublicHilbertExhaustion.U basis n =>
              2 * inner ℝ (z.1 : E ho) (z.2 : E ho) -
              (∫ x in Ω, (q * (u x) ^ (q - 1)) * j ho hb z.1 x * j ho hb z.1 x) -
              (∫ x in Ω, (p * (v x) ^ (p - 1)) * j ho hb z.2 x * j ho hb z.2 x)))
            (n + d) := by
  have hvw := power_weight_representative (Ω := Ω) (w := v) (p := p) hb hv hv_pos hp
  obtain ⟨a, ha, ha_eq, haΩ, M, hA⟩ := hvw
  have huw := power_weight_representative (Ω := Ω) (w := u) (p := q) hb hu hu_pos hq
  obtain ⟨b, hb_cont, hb_eq, hbΩ, N, hB⟩ := huw
  have ha_on : EqOn a (fun x => p * (v x) ^ (p - 1)) Ω :=
    fun _ hx => ha_eq _ hx
  have hb_on : EqOn b (fun x => q * (u x) ^ (q - 1)) Ω :=
    fun _ hx => hb_eq _ hx
  have hnd : ∀ f g : E ho,
      ((∀ h : E ho, inner ℝ f h=∫ x in Ω, a x*j ho hb g x*j ho hb h x) ∧
       (∀ h : E ho, inner ℝ g h=∫ x in Ω, b x*j ho hb f x*j ho hb h x)) →
      f=0 ∧ g=0 := by
    intro f g hfg
    apply hnondeg f g
    constructor
    · intro h
      exact (hfg.1 h).trans (integral_weight_eqOn ho ha_on _ _)
    · intro h
      exact (hfg.2 h).trans (integral_weight_eqOn ho hb_on _ _)
  have hi := @physical_relative_index Ω ho hb a b ha hb_cont M N hA hB haΩ hbΩ hnd basis
  obtain ⟨d, hd, hevent⟩ := hi
  refine ⟨a, b, ha, hb_cont, M, N, hA, hB, haΩ, hbΩ, ha_on, hb_on, d, hd, ?_⟩
  filter_upwards [hevent] with n hn
  simpa only [integral_weight_eqOn ho ha_on, integral_weight_eqOn ho hb_on] using hn

end PlanarArxiv.PhysicalSchur
