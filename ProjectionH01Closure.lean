import ProjectionGraphL2Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
noncomputable section

namespace RadialPower.ProjectionBoundaryGeometry

theorem memH01_approx_with_witness {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {u : EuclideanPlane → ℝ} (hu : DeGiorgi.MemH01 u Ω)
    (hw : DeGiorgi.MemW1pWitness 2 u Ω) :
    ∃ φ : ℕ → EuclideanPlane → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x-u x) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ i : Fin 2, Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-hw.weakGrad x i)
        2 (volume.restrict Ω)) atTop (𝓝 0) := by
  obtain ⟨_,hw₀,φ,hs,hc,hsub,hf,hg⟩ := hu
  refine ⟨φ,hs,hc,hsub,hf,?_⟩
  intro i
  have he : (fun x => hw₀.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hw.weakGrad x i) :=
    (hw₀.isWeakGrad i).ae_eq hΩ (hw.isWeakGrad i)
      ((hw₀.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  have hn (n : ℕ) : eLpNorm
      (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-hw₀.weakGrad x i)
      2 (volume.restrict Ω) = eLpNorm
      (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)-hw.weakGrad x i)
      2 (volume.restrict Ω) := by
    apply eLpNorm_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  exact (hg i).congr' (Eventually.of_forall hn)

theorem eLpNorm_sub_le_via {μ : Measure EuclideanPlane} {f g h : EuclideanPlane → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    eLpNorm (fun x => f x-h x) 2 μ ≤
      eLpNorm (fun x => f x-g x) 2 μ+eLpNorm (fun x => g x-h x) 2 μ := by
  have he : (fun x => f x-h x) = (fun x => (f x-g x)+(g x-h x)) := by
    funext x
    ring
  rw [he]
  exact eLpNorm_add_le (hf.sub hg).aestronglyMeasurable (hg.sub hh).aestronglyMeasurable
    (by norm_num : (1 : ENNReal) ≤ 2)

/-- The literal H01 smooth-approximation predicate is closed under simultaneous
function and weak-gradient L2 convergence. -/
theorem memH01_of_l2_witness_limit {Ω : Set EuclideanPlane} (hΩ : IsOpen Ω)
    {u : EuclideanPlane → ℝ} (hw : DeGiorgi.MemW1pWitness 2 u Ω)
    {f : ℕ → EuclideanPlane → ℝ} (hf : ∀ n, DeGiorgi.MemH01 (f n) Ω)
    (hwf : ∀ n, DeGiorgi.MemW1pWitness 2 (f n) Ω)
    (hfun : Tendsto (fun n => eLpNorm (fun x => f n x-u x) 2 (volume.restrict Ω)) atTop (𝓝 0))
    (hgrad : ∀ i : Fin 2, Tendsto (fun n => eLpNorm
      (fun x => (hwf n).weakGrad x i-hw.weakGrad x i) 2 (volume.restrict Ω)) atTop (𝓝 0)) :
    DeGiorgi.MemH01 u Ω := by
  classical
  choose φ hφs hφc hφsub hφfun hφgrad using
    fun n => memH01_approx_with_witness hΩ (hf n) (hwf n)
  let ε : ℕ → ENNReal := fun n => ENNReal.ofReal (1/((n : ℝ)+1))
  have hεpos (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex (n : ℕ) : ∃ m : ℕ,
      eLpNorm (fun x => φ n m x-f n x) 2 (volume.restrict Ω) < ε n ∧
      ∀ i : Fin 2, eLpNorm
        (fun x => fderiv ℝ (φ n m) x (EuclideanSpace.single i 1)-(hwf n).weakGrad x i)
        2 (volume.restrict Ω) < ε n := by
    exact ((hφfun n).eventually_lt_const (hεpos n)).and
      (Filter.eventually_all.mpr (fun i => (hφgrad n i).eventually_lt_const (hεpos n))) |>.exists
  choose m hm using hex
  let ψ : ℕ → EuclideanPlane → ℝ := fun n => φ n (m n)
  have hψmem (n : ℕ) : MemLp (ψ n) 2 (volume.restrict Ω) :=
    ((hφs n (m n)).continuous.memLp_of_hasCompactSupport (hφc n (m n))).restrict Ω
  have hψgradmem (n : ℕ) (i : Fin 2) : MemLp
      (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) := by
    let ht : DeGiorgi.IsSmoothTestOn Ω (ψ n) := ⟨hφs n (m n),hφc n (m n),hφsub n (m n)⟩
    exact (DeGiorgi.smoothTestWitness hΩ ht).weakGrad_component_memLp i
  refine ⟨hw.memW1p,hw,ψ,fun n => hφs n (m n),fun n => hφc n (m n),
    fun n => hφsub n (m n),?_,?_⟩
  · have htop : Tendsto (fun n => ε n+eLpNorm (fun x => f n x-u x) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by simpa only [add_zero] using hεlim.add hfun
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => bot_le)
    intro n
    exact (eLpNorm_sub_le_via (hψmem n) (hwf n).memLp hw.memLp).trans
      (add_le_add (hm n).1.le le_rfl)
  · intro i
    have htop : Tendsto (fun n => ε n+eLpNorm
        (fun x => (hwf n).weakGrad x i-hw.weakGrad x i) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by simpa only [add_zero] using hεlim.add (hgrad i)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => bot_le)
    intro n
    exact (eLpNorm_sub_le_via (hψgradmem n i) ((hwf n).weakGrad_component_memLp i)
      (hw.weakGrad_component_memLp i)).trans (add_le_add ((hm n).2 i).le le_rfl)

end RadialPower.ProjectionBoundaryGeometry
