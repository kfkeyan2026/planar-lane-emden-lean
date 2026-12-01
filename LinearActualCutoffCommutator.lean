import LinearCutoffCommutatorIntegral
import LinearActualTranslationPDE

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell LinearInverse
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual finite physical translations give genuine integrable cutoff
commutators of size O(epsilon), uniformly in every centre and direction. -/
theorem actual_physical_cutoff_commutator_integral {Ω : Set Plane}
    (hb : Bornology.IsBounded Ω) {χ : Plane→ℝ} (hχ : ContDiff ℝ 2 χ)
    {k₀ k₁ m l u d R E : ℝ} (hin : ∀y,‖y‖<d→χ y=1)
    (hout : ∀y,R≤‖y‖→χ y=0)
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤E →
      2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s, ∀ ξ e : Plane,
      ‖e‖≤1 →
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      let Tu := fun x => (p*δ)*fderiv ℝ U x e
      let Tv := fun x => (p*δ)*fderiv ℝ V x e
      IntegrableOn (fun x=>|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
        |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) Ω ∧
      (∫x in Ω,|cutoffCommutator (fun y=>χ (y-ξ)) Tu x|+
        |cutoffCommutator (fun y=>χ (y-ξ)) Tv x|) ≤
          C*Real.exp (-(p*concentrationRate κ)) := by
  obtain ⟨K,hK,hcomm⟩ := fixed_cutoff_commutator_integral hb hχ hin hout
  obtain ⟨P,A,hP,hA,hann⟩ := actual_physical_translations_annulus (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,K*A,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,ha⟩ := hann p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a ξ e he
  dsimp only
  have hT := actual_physical_translations_PDE a hp2 hq2
    (p*concentrationRate κ+ell) ξ e
  dsimp only at hT
  have hi := hcomm ξ _ _ (A*Real.exp (-(p*concentrationRate κ)))
    (hT.1.of_le (by norm_num)) (hT.2.1.of_le (by norm_num)) (by positivity)
    (fun x hdx hxR=>ha a ξ x e he hdx hxR)
  exact ⟨hi.1,hi.2.trans_eq (mul_assoc K A _).symm⟩

end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.actual_physical_cutoff_commutator_integral



