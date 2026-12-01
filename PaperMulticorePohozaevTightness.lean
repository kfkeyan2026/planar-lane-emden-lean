import PaperMulticoreHeightMass
import PaperMulticoreOuterMassAlgebra
import PaperMulticoreSourceSubsequence
import PaperMulticoreEntireClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration RadialPower.LocalDefects RadialPower.ReversePohozaev
local notation "Plane" => PlanarPDE.Plane

/-- The genuine Section 2 source/energy Pohozaev identity supplies the
outer-mass inequality for the very same physical sequence. The inner
finite-mass identity then gives no additional source mass and tightness. -/
theorem source_robin_gives_actual_tightness {D : Domain}
    (s : PositiveLocalSequence D)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (E : AtomicEnergyData D K L)
    (α β : FiniteMeasure (closure D.region))
    (H : SourceRobinConclusion D hg E s.p s.q s.p_pos s.q_pos s.solution α β)
    (hEV : Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).v (s.solution n).continuous_v (s.p n+1) (by linarith [s.p_pos n]))
      atTop (𝓝 E.measureV))
    (hEU : Tendsto (fun n=>Real.toNNReal (P (s.p n) (s.q n)) •
      domainPowerClosureFinite D (s.solution n).u (s.solution n).continuous_u (s.q n+1) (by linarith [s.q_pos n]))
      atTop (𝓝 E.measureU))
    {a : closure D.region} (ha : a∈E.points)
    (hξ : Tendsto s.ξ atTop (𝓝 (a:Plane)))
    (hball : closedBall (a:Plane) (2*s.ρ)⊆D.region)
    (hsep : ∀ z∈E.points,z≠a → 2*s.ρ<dist z a)
    {κ A₀ B₀ : ℝ} (hk : 0<κ) (hA : 0<A₀) (hB : 0<B₀)
    (hκ : Tendsto (fun n=>s.q n/s.p n) atTop (𝓝 κ))
    (hAt : Tendsto s.A atTop (𝓝 A₀)) (hBt : Tendsto s.B atTop (𝓝 B₀))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hupper : ∀ᶠ n in atTop,∀ x∈ball (s.ξ n) s.ρ,
      (s.solution n).u x/s.A n≤1+e n ∧ (s.solution n).v x/s.B n≤1+e n)
    {U V : Plane → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hpu : ∀ x,-Laplacian.laplacian U x=Real.exp (V x))
    (hpv : ∀ x,-Laplacian.laplacian V x=Real.exp (U x))
    (hiU : Integrable (fun x=>Real.exp (U x))) (hiV : Integrable (fun x=>Real.exp (V x)))
    (hV0 : V 0=0) (hVmax : ∀ x,V x≤0)
    (hu : ∀ R:ℝ,TendstoUniformlyOn s.U U atTop (closedBall 0 R))
    (hv : ∀ R:ℝ,TendstoUniformlyOn s.V V atTop (closedBall 0 R)) :
    s.OrdinaryTightness ∧
      (∫ x,Real.exp (V x))=(κ+1)*(α : Measure (closure D.region)).real {a}/(2*A₀) ∧
      (∫ x,Real.exp (U x))=(κ+1)*(β : Measure (closure D.region)).real {a}/(2*κ*B₀) := by
  let γ := (α : Measure (closure D.region)).real {a}
  let η := (β : Measure (closure D.region)).real {a}
  let θ := E.weightU a
  have hP n : 0≤P (s.p n) (s.q n) := by
    unfold P
    exact (div_pos (mul_pos (mul_pos (by norm_num) (s.p_pos n)) (s.q_pos n))
      (add_pos (s.p_pos n) (s.q_pos n))).le
  have hγ := scaled_power_movingBall_limit D (fun n=>(s.solution n).v)
    (fun n=>(s.solution n).continuous_v) (fun n=>(s.solution n).positive_v)
    s.p (fun n=>P (s.p n) (s.q n)) s.p_pos hP H.weakV E.points _ H.atomicV
    ha (show 0≤γ from measureReal_nonneg) s.ρ_pos hball hsep s.ξ hξ
  have hη := scaled_power_movingBall_limit D (fun n=>(s.solution n).u)
    (fun n=>(s.solution n).continuous_u) (fun n=>(s.solution n).positive_u)
    s.q (fun n=>P (s.p n) (s.q n)) s.q_pos hP H.weakU E.points _ H.atomicU
    ha (show 0≤η from measureReal_nonneg) s.ρ_pos hball hsep s.ξ hξ
  have hmpos : 0<atomMass := by unfold atomMass; positivity
  have hθU := scaled_power_movingBall_limit D (fun n=>(s.solution n).u)
    (fun n=>(s.solution n).continuous_u) (fun n=>(s.solution n).positive_u)
    (fun n=>s.q n+1) (fun n=>P (s.p n) (s.q n)) (fun n=>by linarith [s.q_pos n]) hP hEU
    E.points E.weightU E.atomicU ha (hmpos.trans_le (E.lowerU a ha)).le s.ρ_pos hball hsep s.ξ hξ
  have hθV := scaled_power_movingBall_limit D (fun n=>(s.solution n).v)
    (fun n=>(s.solution n).continuous_v) (fun n=>(s.solution n).positive_v)
    (fun n=>s.p n+1) (fun n=>P (s.p n) (s.q n)) (fun n=>by linarith [s.p_pos n]) hP hEV
    E.points E.weightV E.atomicV ha (hmpos.trans_le (E.lowerV a ha)).le s.ρ_pos hball hsep s.ξ hξ
  rw [←H.weights_equal a ha] at hθV
  have hAU : θ≤A₀*η := limiting_energy_le_height_source D (fun n=>(s.solution n).u)
    (fun n=>(s.solution n).continuous_u) (fun n=>(s.solution n).positive_u)
    s.q (fun n=>P (s.p n) (s.q n)) (fun n=>s.A n*(1+e n)) s.q_pos hP
    (fun n=>ball (s.ξ n) s.ρ) (fun _=>measurableSet_ball) (by
      filter_upwards [hupper] with n hn
      exact ⟨ball_subset_closedBall.trans (s.local_interior n),fun x hx=>
        by simpa only [mul_comm] using (div_le_iff₀ (s.A_pos n)).mp (hn x hx).1⟩)
    (by simpa using hAt.mul ((tendsto_const_nhds (x:=(1:ℝ))).add he)) hθU hη
  have hBV : θ≤B₀*γ := limiting_energy_le_height_source D (fun n=>(s.solution n).v)
    (fun n=>(s.solution n).continuous_v) (fun n=>(s.solution n).positive_v)
    s.p (fun n=>P (s.p n) (s.q n)) (fun n=>s.B n*(1+e n)) s.p_pos hP
    (fun n=>ball (s.ξ n) s.ρ) (fun _=>measurableSet_ball) (by
      filter_upwards [hupper] with n hn
      exact ⟨ball_subset_closedBall.trans (s.local_interior n),fun x hx=>
        by simpa only [mul_comm] using (div_le_iff₀ (s.B_pos n)).mp (hn x hx).2⟩)
    (by simpa using hBt.mul ((tendsto_const_nhds (x:=(1:ℝ))).add he)) hθV hγ
  have hout := outer_source_mass_hyperbola hk hA hB (H.product a ha) hBV hAU
  have hn := normalized_physical_source_mass_limits s.p_pos s.q_pos hk hA hB hκ hAt hBt s.A_pos s.B_pos hγ hη
  let aout := (κ+1)*γ/(4*Real.pi*A₀)
  let bout := (κ+1)*η/(4*Real.pi*κ*B₀)
  have hma : Tendsto (fun n=>∫ x,s.sourceU n x) atTop (𝓝 (2*Real.pi*aout)) := by
    have hh := hn.1.congr (fun n=>(actual_sources_physical_integrals s n).1.symm)
    have heq : 2*Real.pi*aout=(κ+1)*γ/(2*A₀) := by
      dsimp [aout]
      field_simp [Real.pi_ne_zero,hA.ne']
      ring
    rw [heq]
    exact hh
  have hmb : Tendsto (fun n=>∫ x,s.sourceV n x) atTop (𝓝 (2*Real.pi*bout)) := by
    have hh := hn.2.congr (fun n=>(actual_sources_physical_integrals s n).2.symm)
    have heq : 2*Real.pi*bout=(κ+1)*η/(2*κ*B₀) := by
      dsimp [bout]
      field_simp [Real.pi_ne_zero,hB.ne',hk.ne']
      ring
    rw [heq]
    exact hh
  have hinner := (finite_mass_limit_centered_at_origin hU hV hpu hpv hiU hiV hV0 hVmax).2.2
  obtain ⟨hea,heb,htight⟩ := original_no_additional_mass s hU.continuous hV.continuous hu hv
    rfl rfl hinner.1 hinner.2.1 hinner.2.2 hma hmb hout
  refine ⟨htight,?_,?_⟩
  · have hh := (div_eq_iff (by positivity : (2:ℝ)*Real.pi≠0)).mp hea.symm
    calc
      _ = aout*(2*Real.pi) := hh
      _ = _ := by dsimp [aout,γ]; field_simp; ring
  · have hh := (div_eq_iff (by positivity : (2:ℝ)*Real.pi≠0)).mp heb.symm
    calc
      _ = bout*(2*Real.pi) := hh
      _ = _ := by dsimp [bout,η]; field_simp; ring

end PlanarArxiv.Multicore
