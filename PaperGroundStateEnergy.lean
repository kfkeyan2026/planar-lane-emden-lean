import DifferentialGeometry.External.DeGiorgi.WeakFormulation.ExistenceTheory

/-! The actual Dirichlet gradient Hilbert space in the main Lean 4.33.1
toolchain. The value-map construction below is adapted from the local
DeGiorgi ExistenceTheory proof (Apache-2.0); only its previously private
construction is exposed, and the representative is pinned to the value map.
Original source hash and copied sections are recorded separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

private theorem smoothFunToLp_norm_le
    {Ω : Set E} (hΩ : IsOpen Ω) {Cp : ENNReal}
    (hCp_top : Cp < (⊤ : ENNReal))
    (hPoinc : ∀ {u : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u →
      HasCompactSupport u → tsupport u ⊆ Ω →
        eLpNorm u 2 (volume.restrict Ω) ≤
          Cp * eLpNorm (smoothGradNorm u) 2 (volume.restrict Ω))
    {u : E → ℝ} (hu : IsSmoothTestOn Ω u) :
    ‖smoothFunToLp hΩ hu‖ ≤ Cp.toReal * ‖smoothGradToLp hΩ hu‖ := by
  let μ : Measure E := volume.restrict Ω
  have hgradNorm_memLp : MemLp (smoothGradNorm u) 2 μ := by
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      change ‖smoothGradField u x‖ = smoothGradNorm u x
      exact norm_smoothGradField_eq_smoothGradNorm) <|
        (smoothTestWitness hΩ hu).weakGrad_memLp.norm
  have hP :
      eLpNorm u 2 μ ≤ Cp * eLpNorm (smoothGradNorm u) 2 μ := by
    simpa [μ] using hPoinc hu.1 hu.2.1 hu.2.2
  have hleft_top : eLpNorm u 2 μ ≠ ⊤ :=
    (smoothTestWitness hΩ hu).memLp.eLpNorm_lt_top.ne
  have hright_top : Cp * eLpNorm (smoothGradNorm u) 2 μ ≠ ⊤ := by
    exact (ENNReal.mul_lt_top hCp_top hgradNorm_memLp.eLpNorm_lt_top).ne
  have hToReal :
      (eLpNorm u 2 μ).toReal ≤ (Cp * eLpNorm (smoothGradNorm u) 2 μ).toReal :=
    (ENNReal.toReal_le_toReal hleft_top hright_top).2 hP
  have hfunEq : ‖smoothFunToLp hΩ hu‖ = (eLpNorm u 2 μ).toReal := by
    rw [smoothFunToLp, Lp.norm_toLp]
  have hgradEq : ‖smoothGradToLp hΩ hu‖ = (eLpNorm (smoothGradNorm u) 2 μ).toReal := by
    have hgrad_memLp : MemLp (smoothGradField u) 2 μ :=
      (smoothTestWitness hΩ hu).weakGrad_memLp
    calc
      ‖smoothGradToLp hΩ hu‖ =
          (∫ x, ‖smoothGradField u x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
            simpa [μ] using (norm_smoothGradToLp_eq hΩ hu)
      _ = (eLpNorm (smoothGradField u) 2 μ).toReal := by
            symm
            rw [MeasureTheory.toReal_eLpNorm hgrad_memLp.aestronglyMeasurable]
            simpa using
              (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
                (μ := μ) (f := smoothGradField u) (p := (2 : ENNReal))
                (by norm_num) (by simp) hgrad_memLp.aestronglyMeasurable)
      _ = (eLpNorm (smoothGradNorm u) 2 μ).toReal := by
        congr 1
        calc
          eLpNorm (smoothGradField u) 2 μ = eLpNorm (fun x => ‖smoothGradField u x‖) 2 μ := by
            symm
            exact eLpNorm_norm (μ := μ) (p := (2 : ENNReal)) (smoothGradField u)
          _ = eLpNorm (smoothGradNorm u) 2 μ := by
                simp [norm_smoothGradField_eq_smoothGradNorm]
  rw [hfunEq, hgradEq]
  convert hToReal using 1
  rw [ENNReal.toReal_mul]

private theorem smoothFunToLp_eq_of_sameGrad
    {Ω : Set E} (hΩ : IsOpen Ω) (C : ℝ)
    (hbound : ∀ {u : E → ℝ} (hu : IsSmoothTestOn Ω u),
      ‖smoothFunToLp hΩ hu‖ ≤ C * ‖smoothGradToLp hΩ hu‖)
    {u v : E → ℝ} (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v)
    (hgradEq : smoothGradToLp hΩ hu = smoothGradToLp hΩ hv) :
    smoothFunToLp hΩ hu = smoothFunToLp hΩ hv := by
  have huv : IsSmoothTestOn Ω (fun x => u x - v x) := hu.sub hv
  have hgradZero : smoothGradToLp hΩ huv = 0 := by
    calc
      smoothGradToLp hΩ huv = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by
        simpa using smoothGradToLp_sub hΩ hu hv
      _ = 0 := by rw [hgradEq, sub_self]
  have hfunZeroNorm : ‖smoothFunToLp hΩ huv‖ = 0 := by
    have hupper : ‖smoothFunToLp hΩ huv‖ ≤ 0 := by
      simpa [hgradZero] using hbound huv
    exact le_antisymm hupper (norm_nonneg _)
  have hfunZero : smoothFunToLp hΩ huv = 0 := norm_eq_zero.mp hfunZeroNorm
  have hsub :
      smoothFunToLp hΩ huv = smoothFunToLp hΩ hu - smoothFunToLp hΩ hv := by
    simpa using smoothFunToLp_sub hΩ hu hv
  rw [hsub] at hfunZero
  exact sub_eq_zero.mp hfunZero

omit [NeZero d] in
private theorem gradLpOfWitness_eq_of_ae
    {Ω : Set E} {u : E → ℝ}
    (hwu : MemW1pWitness 2 u Ω)
    (G : MeasureTheory.Lp E 2 (volume.restrict Ω))
    (hgrad_ae : hwu.weakGrad =ᵐ[volume.restrict Ω] fun x => G x) :
    gradLpOfWitness hwu = G := by
  calc
    gradLpOfWitness hwu =
        (Lp.memLp G).toLp (fun x => G x) := by
          simpa [gradLpOfWitness] using
            (MemLp.toLp_congr hwu.weakGrad_memLp (Lp.memLp G) hgrad_ae)
    _ = G := Lp.toLp_coeFn _ _

omit [NeZero d] in
private theorem weakPartialDerivs_of_smoothApprox
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} {G : E → E}
    (hu_memLp : MemLp u (ENNReal.ofReal 2) (volume.restrict Ω))
    (hG_memLp : ∀ i : Fin d,
      MemLp (fun x => G x i) (ENNReal.ofReal 2) (volume.restrict Ω))
    (ψ : ℕ → E → ℝ)
    (hψ : ∀ n, IsSmoothTestOn Ω (ψ n))
    (hψ_fun_memLp : ∀ n,
      MemLp (fun x => ψ n x - u x) (ENNReal.ofReal 2) (volume.restrict Ω))
    (hψ_fun_tendsto :
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal 2) (volume.restrict Ω))
        atTop (nhds 0))
    (hψ_grad_memLp : ∀ n i,
      MemLp
        (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - G x i)
        (ENNReal.ofReal 2) (volume.restrict Ω))
    (hψ_grad_tendsto : ∀ i : Fin d,
      Tendsto
        (fun n => eLpNorm
          (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - G x i)
          (ENNReal.ofReal 2) (volume.restrict Ω))
        atTop (nhds 0)) :
    ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) u Ω := by
  intro i
  exact HasWeakPartialDeriv.of_eLpNormApprox_p hΩ (p := 2) (by norm_num)
    hu_memLp (hG_memLp i)
    (fun n => (smoothTestWitness hΩ (hψ n)).isWeakGrad i)
    hψ_fun_memLp hψ_fun_tendsto
    (fun n => hψ_grad_memLp n i) (hψ_grad_tendsto i)

private theorem exists_h01Representative_of_smoothGradLimit
    {Ω : Set E} (hΩ : IsOpen Ω)
    (repFun : smoothGradSubmodule hΩ → E → ℝ)
    (repSmooth : ∀ g : smoothGradSubmodule hΩ,
      IsSmoothTestOn Ω (repFun g))
    (repEq : ∀ g : smoothGradSubmodule hΩ,
      smoothGradToLp hΩ (repSmooth g) =
        (g : MeasureTheory.Lp E 2 (volume.restrict Ω)))
    (U : (smoothGradSubmodule hΩ).topologicalClosure →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict Ω))
    (hU_eq : ∀ g : smoothGradSubmodule hΩ,
      U (Submodule.inclusion
        (smoothGradSubmodule hΩ).le_topologicalClosure g) =
          smoothFunToLp hΩ (repSmooth g))
    (gsol : (smoothGradSubmodule hΩ).topologicalClosure) :
    ∃ hwu : MemW1pWitness 2 (U gsol) Ω,
      MemH01 (U gsol) Ω ∧
        gradLpOfWitness hwu =
          (gsol : MeasureTheory.Lp E 2 (volume.restrict Ω)) := by
  let μ : Measure E := volume.restrict Ω
  let S : Submodule ℝ (MeasureTheory.Lp E 2 μ) := smoothGradSubmodule hΩ
  let H : Submodule ℝ (MeasureTheory.Lp E 2 μ) := S.topologicalClosure
  let e : S →ₗ[ℝ] H := Submodule.inclusion S.le_topologicalClosure
  let Gsol : MeasureTheory.Lp E 2 μ := gsol
  have hgsol_mem :
      (gsol : MeasureTheory.Lp E 2 μ) ∈ closure (S : Set (MeasureTheory.Lp E 2 μ)) := by
    change (gsol : MeasureTheory.Lp E 2 μ) ∈ (H : Set (MeasureTheory.Lp E 2 μ))
    exact gsol.2
  rw [mem_closure_iff_seq_limit] at hgsol_mem
  rcases hgsol_mem with ⟨Gseq, hGseq_mem, hGseq_tendsto⟩
  let ψ : ℕ → E → ℝ := fun n => repFun ⟨Gseq n, hGseq_mem n⟩
  let hψ : ∀ n : ℕ, IsSmoothTestOn Ω (ψ n) := fun n =>
    repSmooth ⟨Gseq n, hGseq_mem n⟩
  have hψ_eq : ∀ n : ℕ, smoothGradToLp hΩ (hψ n) = Gseq n := by
    intro n
    exact repEq ⟨Gseq n, hGseq_mem n⟩
  let Gbar : ℕ → H := fun n => e ⟨Gseq n, hGseq_mem n⟩
  have hGbar_tendsto : Tendsto Gbar atTop (nhds gsol) := by
    rw [tendsto_subtype_rng]
    simpa [Gbar, e] using hGseq_tendsto
  let uLp : MeasureTheory.Lp ℝ 2 μ := U gsol
  let u : E → ℝ := uLp
  have hu_memLp : MemLp u 2 μ := Lp.memLp uLp
  have hu_toLp : hu_memLp.toLp u = uLp := by
    change hu_memLp.toLp (uLp : E → ℝ) = uLp
    exact Lp.toLp_coeFn uLp hu_memLp
  have hU_tendsto : Tendsto (fun n => U (Gbar n)) atTop (nhds uLp) := by
    unfold uLp
    exact Tendsto.congr' (Filter.Eventually.of_forall fun _ => rfl)
      ((U.continuous.continuousAt).tendsto.comp hGbar_tendsto)
  have hψLp_tendsto : Tendsto (fun n => smoothFunToLp hΩ (hψ n)) atTop (nhds uLp) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall ?_) hU_tendsto
    intro n
    exact hU_eq ⟨Gseq n, hGseq_mem n⟩
  let this : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hψ_fun_tendsto :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (nhds 0) := by
    have hψLp_tendsto' :
        Tendsto
          (fun n => ((smoothTestWitness hΩ (hψ n)).memLp).toLp (ψ n))
          atTop (nhds (hu_memLp.toLp u)) := by
      simpa [smoothFunToLp, hu_toLp] using hψLp_tendsto
    exact
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := ψ)
        (f_ℒp := fun n => (smoothTestWitness hΩ (hψ n)).memLp)
        (f_lim := u) (f_lim_ℒp := hu_memLp)).1 hψLp_tendsto'
  have hgradLp_tendsto :
      Tendsto (fun n => smoothGradToLp hΩ (hψ n))
        atTop (nhds Gsol) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall fun n => (hψ_eq n).symm) ?_
    simpa [Gsol] using hGseq_tendsto
  have hgrad_vec_tendsto :
      Tendsto
        (fun n => eLpNorm (fun x => (smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) 2 μ)
        atTop (nhds 0) := by
    have hgradLp_tendsto' :
        Tendsto
          (fun n => ((smoothTestWitness hΩ (hψ n)).weakGrad_memLp).toLp
            ((smoothTestWitness hΩ (hψ n)).weakGrad))
          atTop (nhds ((Lp.memLp Gsol).toLp Gsol)) := by
      simpa [smoothGradToLp, gradLpOfWitness] using hgradLp_tendsto
    exact
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := fun n => (smoothTestWitness hΩ (hψ n)).weakGrad)
        (f_ℒp := fun n => (smoothTestWitness hΩ (hψ n)).weakGrad_memLp)
        (f_lim := Gsol) (f_lim_ℒp := Lp.memLp Gsol)).1 hgradLp_tendsto'
  have hgsol_comp_memLp : ∀ i : Fin d, MemLp (fun x => Gsol x i) 2 μ := by
    intro i
    exact (Lp.memLp Gsol).eval_piLp i
  have hψ_grad_comp_memLp :
      ∀ n : ℕ, ∀ i : Fin d,
        MemLp
          (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
          2 μ := by
    intro n i
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      change ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i =
        ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i
      rfl) <|
        ((smoothTestWitness hΩ (hψ n)).weakGrad_component_memLp i).sub
          (hgsol_comp_memLp i)
  have hgrad_comp_tendsto :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              2 μ)
          atTop (nhds 0) := by
    intro i
    have hupper :
        ∀ n,
          eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              2 μ ≤
            eLpNorm (fun x => (smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) 2 μ := by
      intro n
      exact eLpNorm_mono_ae <|
        Filter.Eventually.of_forall fun x => by
          simpa [PiLp.toLp_apply] using
            (PiLp.norm_apply_le ((smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) i)
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad_vec_tendsto
        (fun n => bot_le) hupper
  have hp : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
  have hu_memLp' : MemLp u (ENNReal.ofReal 2) (volume.restrict Ω) := by
    rw [hp]
    exact hu_memLp
  have hgsol_comp_memLp' :
      ∀ i : Fin d, MemLp (fun x => Gsol x i) (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro i
    rw [hp]
    exact hgsol_comp_memLp i
  have hψ_fun_memLp' :
      ∀ n, MemLp (fun x => ψ n x - u x) (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro n
    rw [hp]
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => by
      change ψ n x - u x = ψ n x - u x
      rfl) (((smoothTestWitness hΩ (hψ n)).memLp).sub hu_memLp)
  have hψ_fun_tendsto' :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal 2) (volume.restrict Ω))
        atTop (nhds 0) := by
    rw [hp]
    exact hψ_fun_tendsto
  have hψ_grad_comp_memLp' :
      ∀ n : ℕ, ∀ i : Fin d,
        MemLp
          (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
          (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro n i
    rw [hp]
    exact hψ_grad_comp_memLp n i
  have hgrad_comp_tendsto' :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              (ENNReal.ofReal 2) (volume.restrict Ω))
          atTop (nhds 0) := by
    intro i
    rw [hp]
    exact hgrad_comp_tendsto i
  have hu_isWeakGrad : ∀ i : Fin d, HasWeakPartialDeriv i (fun x => Gsol x i) u Ω := by
    exact weakPartialDerivs_of_smoothApprox hΩ hu_memLp' hgsol_comp_memLp'
      ψ hψ hψ_fun_memLp' hψ_fun_tendsto' hψ_grad_comp_memLp'
      hgrad_comp_tendsto'
  let hwu : MemW1pWitness 2 u Ω := {
    memLp := hu_memLp
    weakGrad := fun x => WithLp.toLp 2 fun i => Gsol x i
    weakGrad_component_memLp := hgsol_comp_memLp
    isWeakGrad := hu_isWeakGrad }
  have hwu_gradEq : gradLpOfWitness hwu = Gsol := by
    have hgrad_ae :
        hwu.weakGrad =ᵐ[μ] fun x => Gsol x := by
      filter_upwards with x
      change WithLp.toLp 2 (WithLp.ofLp (Gsol x)) = Gsol x
      exact WithLp.toLp_ofLp (p := 2) (x := Gsol x)
    exact gradLpOfWitness_eq_of_ae hwu Gsol hgrad_ae
  have hu0 : MemH01 u Ω := by
    refine ⟨hwu.memW1p, ⟨hwu, ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro n
      exact (hψ n).1
    · intro n
      exact (hψ n).2.1
    · intro n
      exact (hψ n).2.2
    · simpa [μ] using hψ_fun_tendsto
    · intro i
      refine Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
        (hgrad_comp_tendsto i)
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [smoothTestWitness, smoothGradField, hwu, PiLp.toLp_apply]
  exact ⟨hwu, hu0, hwu_gradEq⟩

/-- The energy space is the closure of actual smooth compactly supported
gradients, with its inherited L² inner product. -/
abbrev Energy {Ω : Set E} (hΩ : IsOpen Ω) :=
  (smoothGradSubmodule hΩ).topologicalClosure

/-- The bounded-domain Poincaré estimate constructs the genuine value map
and every energy vector has that exact H01 representative. -/
theorem exists_value_map {Ω : Set E} (hd : 2≤d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ U : Energy hΩ →L[ℝ] Lp ℝ 2 (volume.restrict Ω),
      (∀ (u:E→ℝ) (hu:IsSmoothTestOn Ω u),
        U ⟨smoothGradToLp hΩ hu,
          (smoothGradSubmodule hΩ).le_topologicalClosure ⟨u,hu,rfl⟩⟩=smoothFunToLp hΩ hu) ∧
      ∀g : Energy hΩ,∃ hw : MemW1pWitness 2 (U g) Ω,
        MemH01 (U g) Ω ∧ gradLpOfWitness hw=(g:Lp E 2 (volume.restrict Ω)) := by
  classical
  let μ : Measure E := volume.restrict Ω
  let S : Submodule ℝ (MeasureTheory.Lp E 2 μ) := smoothGradSubmodule hΩ
  let H : Submodule ℝ (MeasureTheory.Lp E 2 μ) := S.topologicalClosure
  let e : S →ₗ[ℝ] H := Submodule.inclusion S.le_topologicalClosure
  obtain ⟨Cp, hCp_top, hPoinc⟩ := smoothCompactSupport_L2_bound_on_bounded_ge_two hd hΩ_bdd
  let repFun : S → E → ℝ := fun g => Classical.choose g.2
  let repSmooth : ∀ g : S, IsSmoothTestOn Ω (repFun g) := by
    intro g
    exact Classical.choose (Classical.choose_spec g.2)
  have repEq : ∀ g : S, smoothGradToLp hΩ (repSmooth g) = (g : MeasureTheory.Lp E 2 μ) := by
    intro g
    exact Classical.choose_spec (Classical.choose_spec g.2)
  have smoothFunToLp_bound :
      ∀ {u : E → ℝ} (hu : IsSmoothTestOn Ω u),
        ‖smoothFunToLp hΩ hu‖ ≤ Cp.toReal * ‖smoothGradToLp hΩ hu‖ := by
    intro u hu
    exact smoothFunToLp_norm_le hΩ hCp_top hPoinc (u := u) hu
  have smoothFunToLp_eq_of_sameGrad :
      ∀ {u v : E → ℝ} (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v),
        smoothGradToLp hΩ hu = smoothGradToLp hΩ hv →
          smoothFunToLp hΩ hu = smoothFunToLp hΩ hv := by
    intro u v hu hv hgradEq
    exact smoothFunToLp_eq_of_sameGrad hΩ Cp.toReal smoothFunToLp_bound
      (u := u) (v := v) hu hv hgradEq
  have hDense : DenseRange e := by
    have hSH : (S : Set (MeasureTheory.Lp E 2 μ)) ⊆
        (H : Set (MeasureTheory.Lp E 2 μ)) := fun x hx =>
      Submodule.le_topologicalClosure S hx
    have hDenseInclusion :
        DenseRange
          (Set.inclusion hSH) := by
      rw [denseRange_inclusion_iff]
      intro x hx
      change x ∈ S.topologicalClosure at hx
      exact hx
    change DenseRange (Set.inclusion hSH)
    exact hDenseInclusion
  let U0 : S →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ := {
    toFun := fun g => smoothFunToLp hΩ (repSmooth g)
    map_add' := by
      intro g h
      have hEq :
          smoothFunToLp hΩ (repSmooth (g + h)) =
            smoothFunToLp hΩ ((repSmooth g).add (repSmooth h)) := by
        apply smoothFunToLp_eq_of_sameGrad (repSmooth (g + h)) ((repSmooth g).add (repSmooth h))
        calc
          smoothGradToLp hΩ (repSmooth (g + h)) = (g + h : S) := repEq (g + h)
          _ = (g : MeasureTheory.Lp E 2 μ) + (h : MeasureTheory.Lp E 2 μ) := by rfl
          _ = smoothGradToLp hΩ (repSmooth g) + smoothGradToLp hΩ (repSmooth h) := by
                rw [repEq g, repEq h]
          _ = smoothGradToLp hΩ ((repSmooth g).add (repSmooth h)) := by
                symm
                exact smoothGradToLp_add hΩ (repSmooth g) (repSmooth h)
      rw [hEq, smoothFunToLp_add hΩ (repSmooth g) (repSmooth h)]
    map_smul' := by
      intro c g
      have hEq :
          smoothFunToLp hΩ (repSmooth (c • g)) =
            smoothFunToLp hΩ ((repSmooth g).smul c) := by
        apply smoothFunToLp_eq_of_sameGrad (repSmooth (c • g)) ((repSmooth g).smul c)
        calc
          smoothGradToLp hΩ (repSmooth (c • g)) = (c • g : S) := repEq (c • g)
          _ = c • (g : MeasureTheory.Lp E 2 μ) := by rfl
          _ = c • smoothGradToLp hΩ (repSmooth g) := by rw [repEq g]
          _ = smoothGradToLp hΩ ((repSmooth g).smul c) := by
                symm
                exact smoothGradToLp_smul hΩ c (repSmooth g)
      calc
        smoothFunToLp hΩ (repSmooth (c • g)) =
            smoothFunToLp hΩ ((repSmooth g).smul c) := hEq
        _ = c • smoothFunToLp hΩ (repSmooth g) := smoothFunToLp_smul hΩ c (repSmooth g)
        _ = (RingHom.id ℝ) c • smoothFunToLp hΩ (repSmooth g) := by simp }
  have hU0_bound : ∃ C, ∀ g : S, ‖U0 g‖ ≤ C * ‖e g‖ := by
    refine ⟨Cp.toReal, ?_⟩
    intro g
    calc
      ‖U0 g‖ = ‖smoothFunToLp hΩ (repSmooth g)‖ := by rfl
      _ ≤ Cp.toReal * ‖smoothGradToLp hΩ (repSmooth g)‖ := by
            exact smoothFunToLp_bound (repSmooth g)
      _ = Cp.toReal * ‖(g : MeasureTheory.Lp E 2 μ)‖ := by rw [repEq g]
      _ = Cp.toReal * ‖g‖ := by rfl
      _ = Cp.toReal * ‖e g‖ := by simp [e]
  let U : H →L[ℝ] Lp ℝ 2 μ := U0.extendOfNorm e
  have hU_eq : ∀g:S,U (e g)=U0 g := fun g=>LinearMap.extendOfNorm_eq hDense hU0_bound g
  refine ⟨U,?_,?_⟩
  · intro u hu
    let g:S := ⟨smoothGradToLp hΩ hu,⟨u,hu,rfl⟩⟩
    change U (e g)=smoothFunToLp hΩ hu
    rw [hU_eq]
    apply smoothFunToLp_eq_of_sameGrad (repSmooth g) hu
    exact repEq g
  · intro g
    exact exists_h01Representative_of_smoothGradLimit hΩ repFun repSmooth repEq U hU_eq g

end PlanarArxiv.GroundStateEnergy
