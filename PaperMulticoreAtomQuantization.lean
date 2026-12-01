import PaperMulticoreActualTightLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarArxiv.Concentration RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- On the actual common tight subsequence, the local necessary energy
limit and the original moving-ball energy mass are the same quantity. -/
theorem TightPeakLimit.atom_quantization {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R)
    {a : closure D.region} (ha : a∈A.points)
    (hξ : Tendsto ξ atTop (𝓝 (a:Plane)))
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a) :
    A.weightV a=8*Real.pi*Real.exp 1 ∧ A.weightU a=8*Real.pi*Real.exp 1 := by
  let s := T.localSequence
  have hsa : a∈T.energy.points := T.points_eq.symm ▸ ha
  have hsξ : Tendsto s.ξ atTop (𝓝 (a:Plane)) := by
    rw [show s.ξ=ξ∘T.j from T.center_eq]
    exact hξ.comp T.strictMono.tendsto_atTop
  have hsball : closedBall (a:Plane) (2*s.ρ)⊆D.region := by
    rw [show s.ρ=R/2 from T.radius_eq,show 2*(R/2)=R by ring]
    exact hball
  have hssep : ∀b∈T.energy.points,b≠a→2*s.ρ<dist b a := by
    rw [show s.ρ=R/2 from T.radius_eq,show 2*(R/2)=R by ring,T.points_eq]
    exact hsep
  have hP n : 0≤P (s.p n) (s.q n) := by
    have hp' := s.p_pos n
    have hq' := s.q_pos n
    unfold P
    positivity
  have hm : 0<atomMass := by unfold atomMass; positivity
  have hV := scaled_power_movingBall_limit D (fun n=>(s.solution n).v)
    (fun n=>(s.solution n).continuous_v) (fun n=>(s.solution n).positive_v)
    (fun n=>s.p n+1) (fun n=>P (s.p n) (s.q n)) (fun n=>by linarith [s.p_pos n]) hP
    T.localEnergyV T.energy.points T.energy.weightV T.energy.atomicV hsa
    (hm.trans_le (T.energy.lowerV a hsa)).le s.ρ_pos hsball hssep s.ξ hsξ
  have hU := scaled_power_movingBall_limit D (fun n=>(s.solution n).u)
    (fun n=>(s.solution n).continuous_u) (fun n=>(s.solution n).positive_u)
    (fun n=>s.q n+1) (fun n=>P (s.p n) (s.q n)) (fun n=>by linarith [s.q_pos n]) hP
    T.localEnergyU T.energy.points T.energy.weightU T.energy.atomicU hsa
    (hm.trans_le (T.energy.lowerU a hsa)).le s.ρ_pos hsball hssep s.ξ hsξ
  have hu : ∀K:ℝ,TendstoUniformlyOn s.U T.U atTop (closedBall 0 K) := by
    rw [show s.U=fun n=>peakNormalizedU Z ξ (T.j n) from T.normalizedU_eq]
    exact fun K=>(T.firstJets K).1
  have hv : ∀K:ℝ,TendstoUniformlyOn s.V T.V atTop (closedBall 0 K) := by
    rw [show s.V=fun n=>peakNormalizedV Z ξ (T.j n) from T.normalizedV_eq]
    exact fun K=>(T.firstJets K).2.1
  have he := T.necessary.energy_limits T.smoothU.continuous T.smoothV.continuous hu hv
    (s.extended_tightness_of_ordinary T.tightness) T.relativeHeight
  have hk := T.ratio_pos
  have h1 : 1+T.κ≠0 := ne_of_gt (by positivity)
  have hfac : Tendsto (fun n=>P (s.p n) (s.q n)/s.p n) atTop (𝓝 (2*T.κ/(1+T.κ))) := by
    have hh := (T.necessary.ratio.const_mul 2).div (tendsto_const_nhds.add T.necessary.ratio) h1
    apply hh.congr
    intro n
    change (2*(s.q n/s.p n))/(1+s.q n/s.p n)=P (s.p n) (s.q n)/s.p n
    unfold P
    field_simp [(s.p_pos n).ne',(s.q_pos n).ne',(add_pos (s.p_pos n) (s.q_pos n)).ne']
  have heq : (2*T.κ/(1+T.κ))*(2*Real.pi*Real.exp 1*(2*(1+T.κ⁻¹)))=8*Real.pi*Real.exp 1 := by
    field_simp [hk.ne',h1]
    ring
  have heV := hfac.mul he.1
  have heU := hfac.mul he.2
  rw [heq] at heV heU
  have heV' : Tendsto (fun n=>P (s.p n) (s.q n)*(∫x in ball (s.ξ n) s.ρ,
      ((s.solution n).v x)^(s.p n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1)) :=
    heV.congr (fun n=>by dsimp only [s]; field_simp [(T.localSequence.p_pos n).ne'])
  have heU' : Tendsto (fun n=>P (s.p n) (s.q n)*(∫x in ball (s.ξ n) s.ρ,
      ((s.solution n).u x)^(s.q n+1))) atTop (𝓝 (8*Real.pi*Real.exp 1)) :=
    heU.congr (fun n=>by dsimp only [s]; field_simp [(T.localSequence.p_pos n).ne'])
  exact ⟨(T.weights_eq a ha).1.symm.trans (tendsto_nhds_unique hV heV'),
    (T.weights_eq a ha).2.symm.trans (tendsto_nhds_unique hU heU')⟩

/-- The weights of the given atom are forced to be 8πe. No normalized
profile, source tightness or quantized mass is an additional hypothesis. -/
theorem actual_energy_atom_quantization (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a) :
    A.weightV a=8*Real.pi*Real.exp 1 ∧ A.weightU a=8*Real.pi*Real.exp 1 := by
  have hball₀ : closedBall (a:Plane) R⊆D.region :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  obtain ⟨ξ,hξ⟩ := actual_v_peak_points_exist Z hR hball₀
  obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball hsep
    ξ (fun n=>(hξ n).1) (fun n=>(hξ n).2)
  exact T.atom_quantization ha
    (actual_v_peak_locations D hg hconn p q hp hq hpt hqt Z hk₀ hratio A ha hR hball₀ hsep
      ξ (fun n=>(hξ n).1) (fun n=>(hξ n).2)).1 hball₀ hsep

end PlanarArxiv.Multicore
