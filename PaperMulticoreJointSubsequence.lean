import PaperMulticoreJointData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Every already constructed component of the common limit data is
preserved under further extraction, including the actual source fields. -/
def JointPeakLimit.subsequence {D : Domain}
    {hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ → ℝ} {hp : ∀ n,0<p n} {hq : ∀ n,0<q n}
    {Z : ∀ n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ → Plane} {k₀ k₁ : ℝ}
    (J : JointPeakLimit D hg p q hp hq Z A ξ k₀ k₁) (l : ℕ → ℕ) (hl : StrictMono l) :
    JointPeakLimit D hg p q hp hq Z A ξ k₀ k₁ := {
  J with
  j := J.j∘l
  strictMono := J.strictMono.comp hl
  source := J.source.subsequence l hl
  ratio_tendsto := J.ratio_tendsto.comp hl.tendsto_atTop
  amplitudeU_tendsto := J.amplitudeU_tendsto.comp hl.tendsto_atTop
  amplitudeV_tendsto := J.amplitudeV_tendsto.comp hl.tendsto_atTop
  firstJets := fun T => ⟨(J.firstJets T).1.seq_tendstoUniformlyOn l hl.tendsto_atTop,
    (J.firstJets T).2.1.seq_tendstoUniformlyOn l hl.tendsto_atTop,
    (J.firstJets T).2.2.1.seq_tendstoUniformlyOn l hl.tendsto_atTop,
    (J.firstJets T).2.2.2.seq_tendstoUniformlyOn l hl.tendsto_atTop⟩
  secondJets := fun T hT => ⟨(J.secondJets T hT).1.seq_tendstoUniformlyOn l hl.tendsto_atTop,
    (J.secondJets T hT).2.seq_tendstoUniformlyOn l hl.tendsto_atTop⟩
}

end PlanarArxiv.Multicore
