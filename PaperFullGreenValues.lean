import PaperClassicalGreenIdentity
import PaperCompactSourceDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarArxiv.GreenOperator
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Removing the cutoff gives actual scaled solution values on every compact
closed-domain target separated from the cutoff support. The small complementary
source hypothesis is supplied by the compact source-decay theorem. -/
theorem actual_full_green_values (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set Plane} (hSc : IsCompact S) (hS : S ⊆ closure D.region)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) (hχb : ∀ y ∈ D.region, χ y ∈ Icc (0:ℝ) 1)
    (p q t : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n) (ht : ∀ n, 0 ≤ t n)
    (Z : ∀ n, Solution D (p n) (q n))
    (μ : FiniteMeasure (closure D.region))
    (hweak : Tendsto (fun n => Real.toNNReal (t n) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 μ))
    (F : Finset (closure D.region)) (c : closure D.region → ℝ)
    (hc : ∀ a ∈ F, 0 ≤ c a)
    (hμ : (μ : Measure (closure D.region))=∑ a ∈ F, ENNReal.ofReal (c a) • Measure.dirac a)
    (hχF : ∀ a ∈ F, χ a=1)
    (hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ D.region,
      χ y ≠ 1 → t n*((Z n).v y)^(p n) ≤ ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |t n*(Z n).u x-∑ a ∈ F, c a*Perron.green D hg x a| < ε := by
  let f : ℕ → Plane → ℝ := fun n y => t n*((Z n).v y)^(p n)
  have hfc (n : ℕ) : ContinuousOn (f n) (closure D.region) :=
    continuousOn_const.mul ((Z n).continuous_v.rpow_const (fun _ _ => Or.inr (hp n).le))
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) (volume.restrict D.region) :=
    ((hfc n).mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet
  have hfb (n : ℕ) : ∃ M : ℝ, ∀ᵐ y ∂volume.restrict D.region, |f n y| ≤ M := by
    obtain ⟨M,hM⟩ := D.compact.exists_bound_of_continuousOn (hfc n)
    refine ⟨M,?_⟩
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
    exact hM y (subset_closure hy)
  have hsm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ D.region, χ y ≠ 1 → |f n y| ≤ ε := by
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn y hy hχy
    rw [show |f n y|=f n y from abs_of_nonneg
      (mul_nonneg (ht n) (Real.rpow_nonneg ((Z n).positive_v y hy).le _))]
    exact hn y hy hχy
  have hrem := cutoff_remainder_potentials_vanish D hg χ hχ hχb f hfm hsm
  have hcut := actual_cutoff_green_C0_closure D hg hSc hS χ hχ hs hsep
    (fun n => (Z n).v) (fun n => (Z n).continuous_v) (fun n => (Z n).positive_v)
    p t hp ht μ hweak F c hc hμ hχF
  have hfull (n : ℕ) (x : Plane) (hx : x ∈ S) :
      t n*(Z n).u x=scaledCutoffPotential D hg χ (Z n).v (p n) (t n) x+
        potential D hg (fun y => (1-χ y)*f n y) x := by
    have hχx : x ∉ tsupport χ := Set.disjoint_left.mp hsep hx
    obtain ⟨M,hM⟩ := hfb n
    have hsol := (solution_green_identity D hg (hp n) (hq n) (Z n)).1 (hS hx)
    have hfirst : t n*(Z n).u x=potential D hg (f n) x := by
      rw [hsol,potential_const_mul]
    have hsplit := potential_cutoff_split D hg χ (f n) hχ hχb (hfm n) hM (hS hx)
    refine hfirst.trans (hsplit.trans ?_)
    apply congrArg (fun r : ℝ => r+potential D hg (fun y => (1-χ y)*f n y) x)
    rw [potential_cutoff_eq D hg χ (f n) (hS hx) hχx,scaledCutoffPotential,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp only [f]; ring
  intro ε hε
  filter_upwards [hrem (ε/2) (half_pos hε),hcut (ε/2) (half_pos hε)] with n hn hc' x hx
  rw [hfull n x hx]
  have hb := abs_add_le (scaledCutoffPotential D hg χ (Z n).v (p n) (t n) x-
      ∑ a ∈ F, c a*Perron.green D hg x a)
    (potential D hg (fun y => (1-χ y)*f n y) x)
  have he : scaledCutoffPotential D hg χ (Z n).v (p n) (t n) x+
      potential D hg (fun y => (1-χ y)*f n y) x-
        ∑ a ∈ F, c a*Perron.green D hg x a=
      (scaledCutoffPotential D hg χ (Z n).v (p n) (t n) x-
        ∑ a ∈ F, c a*Perron.green D hg x a)+
          potential D hg (fun y => (1-χ y)*f n y) x := by ring
  rw [he]
  exact hb.trans_lt (by linarith [hn x (hS hx),hc' x hx])

end PlanarArxiv.Concentration
