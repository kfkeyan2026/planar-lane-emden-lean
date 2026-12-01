import PaperMorsePositivePairPath
import PaperMainPropertiesStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open RadialPower.TubeUniqueness Construction
local notation "E" => PlanarPDE.Plane

/-- Uniform value continuity is precisely enough for continuity in the
closed sup norm. The derivatives in the original C1-family are not needed. -/
theorem closed_pair_continuous_of_uniform {X Y:Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (z:X→(Y→ᵇℝ)×(Y→ᵇℝ))
    (hz:∀t₀,∀ε>0,∀ᶠt in 𝓝 t₀,∀x,
      |(z t).1 x-(z t₀).1 x|+|(z t).2 x-(z t₀).2 x|<ε):Continuous z:=by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hz t₀ (ε/2) (half_pos hε)] with t ht
  rw [dist_eq_norm,Prod.norm_def]
  apply lt_of_le_of_lt (max_le ?_ ?_) (half_lt_self hε)
  · apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change |(z t).1 x-(z t₀).1 x|≤ε/2
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (ht x).le
  · apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro x
    change |(z t).2 x-(z t₀).2 x|≤ε/2
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (ht x).le

/-- The very same selected construction family has constant actual Schur
index across its connected ratio interval. The hypotheses here are fields
already returned by the original Theorem 1.4 construction, not spectral data. -/
theorem constructed_path_index (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {N:ℕ} {k₀ k₁ ρ H Cg m η Ccorr Cforce p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K)
    (Ξ:Icc k₀ k₁→K) (hΞ:Continuous Ξ)
    (hp:2≤p) (hq:∀κ:Icc k₀ k₁,2≤(κ:ℝ)*p)
    (ξstar:Fin N→E) (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (ρs cI Cloc Csingle c:ℝ)
    (hprops:∀κ,ActualMainProperties A κ (Ξ κ) ξstar L ρs cI Cloc Csingle c):
    ∃Z:∀κ:Icc k₀ k₁,Solution D p ((κ:ℝ)*p),
      (∀κ,EqOn (Z κ).u (fun x=>(A.d (κ,Ξ κ)).sumU x+(A.a (κ,Ξ κ)).φ x) (closure D.region) ∧
        EqOn (Z κ).v (fun x=>(A.d (κ,Ξ κ)).sumV x+(A.a (κ,Ξ κ)).ψ x) (closure D.region)) ∧
      ∃d:ℕ,∀κ,IsGreatest (PaperRelativeIndex.negativeDimensions
        (physicalQ D (Z κ) hp (hq κ))) d:=by
  classical
  let : PreconnectedSpace (Icc k₀ k₁) := Subtype.preconnectedSpace isPreconnected_Icc
  let z:=fun κ=>((A.d (κ,Ξ κ)).closedU,(A.d (κ,Ξ κ)).closedV)+(A.a (κ,Ξ κ)).closedPair
  let U:=fun κ x=>(A.d (κ,Ξ κ)).sumU x+(A.a (κ,Ξ κ)).φ x
  let V:=fun κ x=>(A.d (κ,Ξ κ)).sumV x+(A.a (κ,Ξ κ)).ψ x
  have he:∀κ,∀x:closure D.region,(z κ).1 x=U κ x ∧(z κ).2 x=V κ x:=by
    intro κ x
    exact ⟨rfl,rfl⟩
  have hz:Continuous z:=by
    apply closed_pair_continuous_of_uniform
    intro κ₀ ε hε
    have hsel:Continuous (fun κ:Icc k₀ k₁=>(κ,Ξ κ)):=continuous_id.prodMk hΞ
    have ht:∀ᶠκ in 𝓝 κ₀,∀x∈closure D.region,
      |U κ x-U κ₀ x|+
      ‖fderivWithin ℝ (U κ) (closure D.region) x-fderivWithin ℝ (U κ₀) (closure D.region) x‖+
      (|V κ x-V κ₀ x|+
      ‖fderivWithin ℝ (V κ) (closure D.region) x-fderivWithin ℝ (V κ₀) (closure D.region) x‖)<ε:=
      hsel.continuousAt (A.solution_C1_continuous (κ₀,Ξ κ₀) ε hε)
    filter_upwards [ht] with κ hκ
    intro x
    rw[(he κ x).1,(he κ₀ x).1,(he κ x).2,(he κ₀ x).2]
    have hh:=hκ x x.property
    nlinarith only [hh,norm_nonneg (fderivWithin ℝ (U κ) (closure D.region) x-
      fderivWithin ℝ (U κ₀) (closure D.region) x),
      norm_nonneg (fderivWithin ℝ (V κ) (closure D.region) x-
      fderivWithin ℝ (V κ₀) (closure D.region) x)]
  obtain ⟨Z,hZ,d,hd⟩:=positive_pair_connected_index D hg (fun _=>p) (fun κ:Icc k₀ k₁=>(κ:ℝ)*p)
    (fun _=>hp) hq continuous_const (continuous_subtype_val.mul continuous_const) z hz
    (fun κ=>(hprops κ).1) U V he (fun κ=>(hprops κ).2.2.2.1)
  refine ⟨Z,?_,d,hd⟩
  intro κ
  constructor
  · intro x hx
    exact (hZ κ ⟨x,hx⟩).1.symm.trans (he κ ⟨x,hx⟩).1
  · intro x hx
    exact (hZ κ ⟨x,hx⟩).2.symm.trans (he κ ⟨x,hx⟩).2

end PlanarArxiv.GroundStateEnergy
