import ProjectionOuterGreen

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge

/-- The actual projected expression minus its literal outer Green term. -/
def projectionOuterErrorU {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H R : Plane → ℝ) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  projectionLeadingU a ell ξ H x-R x-
    (2*Real.pi*amplitudeU p (κ*p) L*massA a/(κ*p))*
      (Real.log (1/‖x-ξ‖)/(2*Real.pi)-H x)

def projectionOuterErrorV {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H R : Plane → ℝ) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  projectionLeadingV a ell ξ H x-R x-
    (2*Real.pi*amplitudeV p (κ*p) L*massB a/p)*
      (Real.log (1/‖x-ξ‖)/(2*Real.pi)-H x)

theorem projection_outer_error_exact {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H RU RV : Plane → ℝ) {x : Plane} (hx : x≠ξ) :
    projectionOuterErrorU a ell ξ H RU x=physicalRemainderU a ell ξ x-RU x ∧
    projectionOuterErrorV a ell ξ H RV x=physicalRemainderV a ell ξ x-RV x := by
  have hn : 0<‖x-ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  constructor
  · have h := radial_leading_green_remainder a.u (massA a) (tailC a)
      (p*concentrationRate κ+ell) (amplitudeU p (κ*p) (p*concentrationRate κ+ell)/(κ*p)) (H x) hn
    have he : projectionLeadingU a ell ξ H x-
        (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+ell)*massA a/(κ*p))*
          (Real.log (1/‖x-ξ‖)/(2*Real.pi)-H x)=physicalRemainderU a ell ξ x := by
      simpa only [projectionLeadingU,physicalRemainderU,
        div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
    dsimp only [projectionOuterErrorU]
    linarith
  · have h := radial_leading_green_remainder a.v (massB a) (tailD a)
      (p*concentrationRate κ+ell) (amplitudeV p (κ*p) (p*concentrationRate κ+ell)/p) (H x) hn
    have he : projectionLeadingV a ell ξ H x-
        (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+ell)*massB a/p)*
          (Real.log (1/‖x-ξ‖)/(2*Real.pi)-H x)=physicalRemainderV a ell ξ x := by
      simpa only [projectionLeadingV,physicalRemainderV,
        div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
    dsimp only [projectionOuterErrorV]
    linarith

/-- True local identities transfer the actual derivatives, including within
derivatives at boundary points. No arbitrary jets or derivative formulas enter. -/
theorem projection_outer_error_jets_le {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (H RU RV : Plane → ℝ)
    {S : Set Plane} (hS : UniqueDiffOn ℝ S) {x : Plane} (hx : x∈S) (hne : x≠ξ)
    (hU : ContDiffAt ℝ 1 (physicalRemainderU a ell ξ) x)
    (hV : ContDiffAt ℝ 1 (physicalRemainderV a ell ξ) x)
    (hRU : ContDiffWithinAt ℝ 1 RU S x) (hRV : ContDiffWithinAt ℝ 1 RV S x) :
    ContDiffWithinAt ℝ 1 (projectionOuterErrorU a ell ξ H RU) S x ∧
    ContDiffWithinAt ℝ 1 (projectionOuterErrorV a ell ξ H RV) S x ∧
    ∀ n : ℕ,n≤1 →
      ‖iteratedFDerivWithin ℝ n (projectionOuterErrorU a ell ξ H RU) S x‖+
        ‖iteratedFDerivWithin ℝ n (projectionOuterErrorV a ell ξ H RV) S x‖≤
      (‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
        ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖)+
      (‖iteratedFDerivWithin ℝ n RU S x‖+‖iteratedFDerivWithin ℝ n RV S x‖) := by
  have he := projection_outer_error_exact a ell ξ H RU RV hne
  have hn : {y : Plane | y≠ξ}∈𝓝 x := isOpen_ne.mem_nhds hne
  have hEU : projectionOuterErrorU a ell ξ H RU =ᶠ[𝓝[S] x]
      (physicalRemainderU a ell ξ-RU) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with y hy
    exact (projection_outer_error_exact a ell ξ H RU RV hy).1
  have hEV : projectionOuterErrorV a ell ξ H RV =ᶠ[𝓝[S] x]
      (physicalRemainderV a ell ξ-RV) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hn] with y hy
    exact (projection_outer_error_exact a ell ξ H RU RV hy).2
  refine ⟨(hU.contDiffWithinAt.sub hRU).congr_of_eventuallyEq hEU he.1,
    (hV.contDiffWithinAt.sub hRV).congr_of_eventuallyEq hEV he.2,?_⟩
  intro n hni
  have hn' : (n : WithTop ℕ∞)≤1 := by exact_mod_cast hni
  rw [hEU.iteratedFDerivWithin_eq he.1 n,hEV.iteratedFDerivWithin_eq he.2 n,
    iteratedFDerivWithin_sub_apply (hU.of_le hn').contDiffWithinAt (hRU.of_le hn') hS hx,
    iteratedFDerivWithin_sub_apply (hV.of_le hn').contDiffWithinAt (hRV.of_le hn') hS hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hS (hU.of_le hn') hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hS (hV.of_le hn') hx]
  have h1 := norm_sub_le (iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x)
    (iteratedFDerivWithin ℝ n RU S x)
  have h2 := norm_sub_le (iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x)
    (iteratedFDerivWithin ℝ n RV S x)
  linarith

/-- The actual physical part has the same common smallness constant for
every parameter and center. The separate harmonic remainder bound is added
without changing that uniformity; its genuine classical existence and global
smallness are supplied by the independent Dirichlet estimate. -/
theorem actual_outer_green_C1_transfer {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
      1<p ∧ 1<κ*p ∧ -(κ*p)<s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane,∀ hξ : ξ∈Ω,∀ RU RV : Plane → ℝ,
      ContDiffOn ℝ 1 RU (closure Ω) → ContDiffOn ℝ 1 RV (closure Ω) →
      ∀ D : ℝ,(∀ x∈closure Ω,∀ n : ℕ,n≤1 →
        ‖iteratedFDerivWithin ℝ n RU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n RV (closure Ω) x‖≤
            D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
      let H := greenRegularPart hΩ hΩb hgraph ξ hξ
      ∀ x∈closure Ω,d≤‖x-ξ‖ → ‖x-ξ‖≤R →
        ContDiffWithinAt ℝ 1 (projectionOuterErrorU a ell ξ H RU) (closure Ω) x ∧
        ContDiffWithinAt ℝ 1 (projectionOuterErrorV a ell ξ H RV) (closure Ω) x ∧
        ∀ n : ℕ,n≤1 →
          ‖iteratedFDerivWithin ℝ n (projectionOuterErrorU a ell ξ H RU) (closure Ω) x‖+
            ‖iteratedFDerivWithin ℝ n (projectionOuterErrorV a ell ξ H RV) (closure Ω) x‖≤
            (C+D)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hCb⟩ := actual_physical_remainder_three_jets (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,hstart,hb⟩ := hCb p κ s ell hp hκ hs hell
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ hξ RU RV hRU hRV D hD
  dsimp only
  intro x hx hdx hxR
  have hne : x≠ξ := fun he => by simpa [he] using hd.trans_le hdx
  obtain ⟨hU,hV,hphysical⟩ := hb a ξ x hdx hxR
  have hh := projection_outer_error_jets_le a ell ξ
    (greenRegularPart hΩ hΩb hgraph ξ hξ) RU RV
    (finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph) hx hne
    (hU.of_le (by norm_num)) (hV.of_le (by norm_num)) (hRU x hx) (hRV x hx)
  refine ⟨hh.1,hh.2.1,?_⟩
  intro n hn
  have hpbound : ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
      ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖≤
      C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := hphysical n (by omega)
  have hsmall := (hh.2.2 n hn).trans (add_le_add hpbound (hD x hx n hn))
  calc
    _ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
        D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := hsmall
    _ = _ := by ring

end RadialPower.ProjectionCell
