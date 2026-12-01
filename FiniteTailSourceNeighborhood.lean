import FiniteTailExpandedRectangle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

/-- A genuine open convex source-parameter neighborhood containing every
point of the original compact rectangle, including all its endpoints.
All orders through N share the same pointwise spatial envelope. -/
theorem ExpansionParameterInterval.uniform_source_parameter_jets_neighborhood
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (N : ℕ) :
    ∃ Ω : Set (ℝ×(ℝ×ℝ)), IsOpen Ω ∧ Convex ℝ Ω ∧
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      (∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ ρ ∈ Ioc 0 δ, (ρ,(κ,s)) ∈ Ω) ∧
      (∀ z ∈ Ω, 1 < 1/z.1 ∧ 1 < z.2.1/z.1) ∧
      ∀ r ≥ 1,
        ContDiffOn ℝ N (fun z => finiteSourceMapU z r) Ω ∧
        ContDiffOn ℝ N (fun z => finiteSourceMapV z r) Ω ∧
        ∀ n ≤ N, ∀ z ∈ Ω,
          ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapU y r) z‖+
            ‖iteratedFDeriv ℝ n (fun y => finiteSourceMapV y r) z‖ ≤ C*r^(-m) := by
  obtain ⟨a,b,L,U,ha,hak,hkb,hLl,huU,hI⟩ := hJ.enlarge_rectangle hk₀ hk
  obtain ⟨D,C,hD,hC,hbound⟩ := hI.uniform_source_parameter_jets ha hm N
  let Ω := Ioo (0:ℝ) D ×ˢ (Ioo a b ×ˢ Ioo L U)
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hconvex : Convex ℝ Ω := (convex_Ioo (0:ℝ) D).prod ((convex_Ioo a b).prod (convex_Ioo L U))
  have hpoint (z : ℝ×(ℝ×ℝ)) (hz : z ∈ Ω) := hbound z.2.1
    ⟨hz.2.1.1.le,hz.2.1.2.le⟩ z.2.2 ⟨hz.2.2.1.le,hz.2.2.2.le⟩ z.1 ⟨hz.1.1,hz.1.2.le⟩
  refine ⟨Ω,hΩ,hconvex,D/2,C,half_pos hD,hC,?_,?_,?_⟩
  · intro κ hκ s hs ρ hρ
    exact ⟨⟨hρ.1,hρ.2.trans_lt (by linarith)⟩,
      ⟨⟨hak.trans_le hκ.1,hκ.2.trans_lt hkb⟩,⟨hLl.trans_le hs.1,hs.2.trans_lt huU⟩⟩⟩
  · intro z hz
    exact ⟨(hpoint z hz).1,(hpoint z hz).2.1⟩
  · intro r hr
    refine ⟨fun z hz => ((hpoint z hz).2.2 r hr).1.contDiffWithinAt,
      fun z hz => ((hpoint z hz).2.2 r hr).2.1.contDiffWithinAt,?_⟩
    intro n hn z hz
    exact ((hpoint z hz).2.2 r hr).2.2 n hn

end RadialPower

#print axioms RadialPower.ExpansionParameterInterval.uniform_source_parameter_jets_neighborhood
