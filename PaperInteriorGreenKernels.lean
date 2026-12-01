import PaperMatching
import PaperFiniteKernelConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology
namespace PlanarArxiv.Concentration

theorem continuous_interior_cutoff_kernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω S : Set PlanarPDE.Plane} (hS : S ⊆ Ω)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ Ω)
    (hsep : Disjoint S (tsupport χ)) (k : PlanarPDE.Plane × PlanarPDE.Plane → E)
    (hk : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ContinuousAt k (x,y)) :
    Continuous (fun z : S × closure Ω => χ z.2 • k (z.1,z.2)) := by
  let x : S × closure Ω → PlanarPDE.Plane := fun z => z.1
  let y : S × closure Ω → PlanarPDE.Plane := fun z => z.2
  have hx : Continuous x := continuous_subtype_val.comp continuous_fst
  have hy : Continuous y := continuous_subtype_val.comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : y z ∈ tsupport χ
  · have hne : x z ≠ y z := by
      intro he
      have hxs : x z ∈ tsupport χ := he.symm ▸ hz
      exact Set.disjoint_left.mp hsep z.1.property hxs
    have hc : ContinuousAt (fun w : S × closure Ω => k (x w,y w)) z :=
      (hk (x z) (hS z.1.property) (y z) (hs hz) hne).comp₂ hx.continuousAt hy.continuousAt
    exact (hχ.comp hy).continuousAt.smul hc
  · have hnear : ∀ᶠ w in 𝓝 z, y w ∉ tsupport χ :=
      ((isClosed_tsupport χ).isOpen_compl.preimage hy).mem_nhds hz
    have hzero (v : PlanarPDE.Plane) (hv : v ∉ tsupport χ) : χ v=0 :=
      image_eq_zero_of_notMem_tsupport hv
    have heq : (fun w : S × closure Ω => χ (y w) • k (x w,y w)) =ᶠ[𝓝 z] (fun _ => (0:E)) := by
      filter_upwards [hnear] with w hw
      rw [hzero (y w) hw,zero_smul]
    have hval : χ (y z) • k (x z,y z)=0 := by rw [hzero (y z) hz,zero_smul]
    change Tendsto (fun w : S × closure Ω => χ (y w) • k (x w,y w)) (𝓝 z) (𝓝 (χ (y z) • k (x z,y z)))
    rw [hval]
    exact tendsto_const_nhds.congr' heq.symm

def greenSpatialDerivative (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (x y : PlanarPDE.Plane) : PlanarPDE.Plane →L[ℝ] ℝ :=
  (fderiv ℝ (fun z : PlanarPDE.Plane × PlanarPDE.Plane => Perron.green D hg z.1 z.2) (x,y)).comp
    (ContinuousLinearMap.inl ℝ PlanarPDE.Plane PlanarPDE.Plane)

theorem greenSpatialDerivative_eq (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : PlanarPDE.Plane} (hx : x ∈ D.region) (hy : y ∈ D.region) (hne : x ≠ y) :
    greenSpatialDerivative D hg x y=fderiv ℝ (fun z => Perron.green D hg z y) x := by
  have hG := (Perron.green_C1 D hg hx hy hne).differentiableAt (by norm_num)
  have hj : HasFDerivAt (fun z : PlanarPDE.Plane => (z,y))
      (ContinuousLinearMap.inl ℝ PlanarPDE.Plane PlanarPDE.Plane) x := by
    have he : (ContinuousLinearMap.id ℝ PlanarPDE.Plane).prod
        (0 : PlanarPDE.Plane →L[ℝ] PlanarPDE.Plane)=
        ContinuousLinearMap.inl ℝ PlanarPDE.Plane PlanarPDE.Plane := by ext z <;> rfl
    rw [←he]
    exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  exact (hG.hasFDerivAt.comp x hj).fderiv.symm

theorem greenSpatialDerivative_continuousAt (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x y : PlanarPDE.Plane} (hx : x ∈ D.region) (hy : y ∈ D.region) (hne : x ≠ y) :
    ContinuousAt (fun z : PlanarPDE.Plane × PlanarPDE.Plane => greenSpatialDerivative D hg z.1 z.2) (x,y) := by
  have hG := (Perron.green_C1 D hg hx hy hne).continuousAt_fderiv (by norm_num)
  exact hG.clm_comp continuousAt_const

theorem interior_cutoff_green_continuous (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) :
    Continuous (fun z : S × closure D.region => χ z.2*Perron.green D hg z.1 z.2) := by
  exact continuous_interior_cutoff_kernel hS χ hχ hs hsep
    (fun z => Perron.green D hg z.1 z.2)
    (fun _ hx _ hy hn => (Perron.green_C1 D hg hx hy hn).continuousAt)

theorem interior_cutoff_gradient_continuous (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) :
    Continuous (fun z : S × closure D.region => χ z.2 • greenSpatialDerivative D hg z.1 z.2) := by
  exact continuous_interior_cutoff_kernel hS χ hχ hs hsep
    (fun z => greenSpatialDerivative D hg z.1 z.2)
    (fun _ hx _ hy hn => greenSpatialDerivative_continuousAt D hg hx hy hn)

theorem interior_cutoff_green_weak_uniform (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ))
    {μn : ℕ → FiniteMeasure (closure D.region)} {μ : FiniteMeasure (closure D.region)}
    (hw : Tendsto μn atTop (𝓝 μ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S,
      |(∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μn n : Measure (closure D.region)))-
        (∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μ : Measure (closure D.region)))| < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  intro ε hε
  have h := finite_weak_kernel_uniform hw _ (interior_cutoff_green_continuous D hg hS χ hχ hs hsep) ε hε
  filter_upwards [h] with n hn x hx
  exact hn ⟨x,hx⟩

theorem interior_cutoff_gradient_weak_uniform (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ))
    {μn : ℕ → FiniteMeasure (closure D.region)} {μ : FiniteMeasure (closure D.region)}
    (hw : Tendsto μn atTop (𝓝 μ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ S, ∀ v : PlanarPDE.Plane, ‖v‖ ≤ 1 →
      |(∫ y : closure D.region, χ y*greenSpatialDerivative D hg x y v
          ∂(μn n : Measure (closure D.region)))-
        (∫ y : closure D.region, χ y*greenSpatialDerivative D hg x y v
          ∂(μ : Measure (closure D.region)))| < ε := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hSc
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let : CompactSpace (closedBall (0 : PlanarPDE.Plane) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let Y := S × closedBall (0 : PlanarPDE.Plane) 1
  have hc : Continuous (fun z : Y × closure D.region => (z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hv : Continuous (fun z : Y × closure D.region => (z.1.2 : PlanarPDE.Plane)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hk := ((interior_cutoff_gradient_continuous D hg hS χ hχ hs hsep).comp hc).clm_apply hv
  intro ε hε
  have h := finite_weak_kernel_uniform hw _ hk ε hε
  filter_upwards [h] with n hn x hx v hv
  exact hn (⟨x,hx⟩,⟨v,by simpa only [mem_closedBall,dist_zero_right] using hv⟩)

end PlanarArxiv.Concentration
