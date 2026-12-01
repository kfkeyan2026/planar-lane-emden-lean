import DiskEndpointInnerActualPathDefinitions

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner.ActualPath
local notation "E" => PlanarPDE.Plane

private theorem eventually_add_atTop_iff_nat (N:ℕ) {P:ℕ → Prop} :
    (∀ᶠn in atTop,P (n+N)) ↔ ∀ᶠn in atTop,P n := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨K+N,fun n hn => ?_⟩
    have hnN : N≤n := by omega
    simpa only [Nat.sub_add_cancel hnN] using hK (n-N) (by omega)
  · intro h
    exact (show StrictMono (fun n:ℕ => n+N) from
      fun _ _ hh => Nat.add_lt_add_right hh N).tendsto_atTop.eventually h

/-- All quantities use the supplied original real exponent and solution path.
No admissibility condition is imposed on a finite initial segment. -/
structure Conclusions (p q:ℕ → ℝ)
    (S:∀n,PlanarPDE.Solution PlanarPDE.unitDisk (p n) (q n)) : Prop where
  normalization : ∀ᶠn in atTop,0<scale (S n) ∧
    (scale (S n))^2=(S n).u 0/(q n*((S n).v 0)^(p n))
  shrinking_scale : Tendsto (fun n=>scale (S n)) atTop (𝓝 0)
  height_law : ∃C:ℝ,0<C ∧ ∀ᶠn in atTop,
    |2*(S n).v 0/(p n*massB (S n))-Real.log (q n)/p n-Real.log ((S n).v 0)|≤C/p n
  finite_logarithmic_height : ∀L:ℝ,Tendsto (fun n=>Real.log (q n)/p n) atTop (𝓝 L)  → 
    0≤L ∧ ∃H:ℝ,Real.exp 1≤H ∧ heightCoordinate H=L ∧
      Tendsto (fun n=>(S n).v 0) atTop (𝓝 H) ∧
      (∀H':ℝ,Real.exp 1≤H' → heightCoordinate H'=L → H'=H) ∧
      (L=0 → H=Real.exp 1) ∧ (0<L → Real.exp 1<H)
  infinite_logarithmic_height : Tendsto (fun n=>Real.log (q n)/p n) atTop atTop  → 
    Tendsto (fun n=>(S n).v 0) atTop atTop ∧
      Tendsto (fun n=>(S n).v 0/(Real.log (q n)/p n)) atTop (𝓝 (Real.exp 1))
  endpoint_parameters : ∀H:ℝ,∀hH:Real.exp 1≤H,
    0<heightParameter H hH ∧
    EndpointRadial.massB (heightProfile H hH)=ENNReal.ofReal (2*Real.exp 1/H) ∧
    heightParameter H hH*(∫r in Ioi 0,r*Real.exp ((heightProfile H hH).z r))=2*Real.exp 1/H ∧
    (∀σ:ℝ,∀hσ:0≤σ,
      EndpointRadial.massB (EndpointRadial.globalSolution σ hσ)=ENNReal.ofReal (2*Real.exp 1/H)  → 
      σ=heightParameter H hH) ∧
    extendedRadialMass (heightProfile H hH).w=⊤ ∧
    (H=Real.exp 1 → EndpointRadial.massB (heightProfile H hH)=2) ∧
    (Real.exp 1<H → 0<EndpointRadial.massB (heightProfile H hH) ∧ EndpointRadial.massB (heightProfile H hH)<2)
  finite_height_profiles : ∀H:ℝ,Tendsto (fun n=>(S n).v 0) atTop (𝓝 H)  → 
    ∃hH:Real.exp 1≤H,
      Tendsto (fun n=>tau (S n)) atTop (𝓝 (heightParameter H hH)) ∧
      ∀R≥0,∀ε>0,∀ᶠn in atTop,∀x:E,‖x‖≤R → c2Distance (S n) (heightProfile H hH) x<ε
  gaussian_core : Tendsto (fun n=>(S n).v 0) atTop atTop  → 
    Tendsto (fun n=>tau (S n)) atTop (𝓝 0) ∧
    (∀R≥0,∀ε>0,∀ᶠn in atTop,∀x:E,‖x‖≤R → gaussianDistance (S n) x<ε) ∧
    Tendsto (fun n=>(S n).v 0*tau (S n)) atTop (𝓝 (Real.exp 1)) ∧
    Tendsto (fun n=>∫x:E,|density (S n) x-Real.exp (-‖x‖^2/4)/(4*Real.pi)|) atTop (𝓝 0)
  probability_density : ∀ᶠn in atTop,(∫x:E,density (S n) x)=1
  normalized_log_origin_tight : ∀ε>0,∃δ>0,δ≤1 ∧ ∀ᶠn in atTop,
    (∫r in 0..δ,radialSourceWeight r*source (S n) r)/J (S n)<ε
  normalized_log_tail_tight : ∀ε>0,∃R≥1,∀ᶠn in atTop,
    (∫r in Ioi R,radialSourceWeight r*source (S n) r)/J (S n)<ε
  other_source_escape : ∀R>0,
    Tendsto (fun n=>(∫x in Metric.ball (0:E) (scale (S n)*R),((S n).v x)^(p n))/
      (∫x in PlanarPDE.unitDisk.region,((S n).v x)^(p n))) atTop (𝓝 0)

theorem conclusions_of_exponents (z:ℕ → Exponents)
    (S:∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n)))
    (h:OriginalEndpointInnerConclusions z S) :
    Conclusions (fun n=>exponentP (z n)) (fun n=>exponentQ (z n)) S := by
  have hc (n:ℕ) := (centers_eq (z n) (S n)).2
  have hu (n:ℕ) := (centers_eq (z n) (S n)).1
  have hs (n:ℕ) := (coordinates_eq (z n) (S n)).1
  have ht (n:ℕ) := (coordinates_eq (z n) (S n)).2.1
  have hd (n:ℕ) := (coordinates_eq (z n) (S n)).2.2.2.2
  have hm (n:ℕ) := massB_eq (z n) (S n)
  refine {
    normalization := Filter.Eventually.of_forall ?_
    shrinking_scale := by simpa only [hs] using h.shrinking_scale
    height_law := by simpa only [hc,hm] using h.height_law
    finite_logarithmic_height := ?_
    infinite_logarithmic_height := ?_
    endpoint_parameters := h.endpoint_parameters
    finite_height_profiles := ?_
    gaussian_core := ?_
    probability_density := Filter.Eventually.of_forall ?_
    normalized_log_origin_tight := ?_
    normalized_log_tail_tight := ?_
    other_source_escape := ?_
  }
  · intro n
    simpa only [hs,hu,hc] using ⟨(h.actual_normalization n).1,(h.actual_normalization n).2.1⟩
  · intro L hL
    simpa only [hc] using h.finite_logarithmic_height L hL
  · intro hL
    simpa only [hc] using h.infinite_logarithmic_height hL
  · intro H hN
    obtain ⟨hH,hτ,hC⟩ := h.finite_height_profiles H (by simpa only [hc] using hN)
    refine ⟨hH,by simpa only [ht] using hτ,?_⟩
    intro R hR ε hε
    filter_upwards [hC R hR ε hε] with n hn
    intro x hx
    rw [(distances_eq (z n) (S n) (heightProfile H hH) x).1]
    exact hn x hx
  · intro hN
    obtain ⟨hτ,hC,hNτ,hL⟩ := h.gaussian_core (by simpa only [hc] using hN)
    refine ⟨by simpa only [ht] using hτ,?_,by simpa only [hc,ht] using hNτ,
      by simpa only [hd] using hL⟩
    intro R hR ε hε
    filter_upwards [hC R hR ε hε] with n hn
    intro x hx
    rw [(distances_eq (z n) (S n) (heightProfile (Real.exp 1) le_rfl) x).2]
    exact hn x hx
  · intro n
    simpa only [hd] using (h.actual_probability_density n).2
  · intro ε hε
    obtain ⟨δ,hδ,hδ1,he⟩ := h.normalized_log_origin_tight ε hε
    refine ⟨δ,hδ,hδ1,Filter.Eventually.of_forall fun n=>?_⟩
    rw [(weighted_moments_eq (z n) (S n) (R:=0) hδ.le le_rfl).1]
    exact he n
  · intro ε hε
    obtain ⟨R,hR,he⟩ := h.normalized_log_tail_tight ε hε
    refine ⟨R,hR,?_⟩
    filter_upwards [he] with n hn
    rw [(weighted_moments_eq (z n) (S n) (δ:=0) le_rfl (by linarith)).2]
    exact hn
  · intro R hR
    simpa only [hs] using h.other_source_escape R hR

/-- Finite deletion is removed from every field; the output retains the
original solutions and functions, including both tightness assertions. -/
theorem conclusions_of_shift (p q:ℕ → ℝ)
    (S:∀n,PlanarPDE.Solution PlanarPDE.unitDisk (p n) (q n)) (N:ℕ)
    (h:Conclusions (fun n=>p (n+N)) (fun n=>q (n+N)) (fun n=>S (n+N))) :
    Conclusions p q S := by
  have hs : Tendsto (fun n:ℕ=>n+N) atTop atTop :=
    (show StrictMono (fun n:ℕ=>n+N) from fun _ _ hh=>Nat.add_lt_add_right hh N).tendsto_atTop
  refine {
    normalization := (eventually_add_atTop_iff_nat N).mp h.normalization
    shrinking_scale := (tendsto_add_atTop_iff_nat N).mp h.shrinking_scale
    height_law := ?_
    finite_logarithmic_height := ?_
    infinite_logarithmic_height := ?_
    endpoint_parameters := h.endpoint_parameters
    finite_height_profiles := ?_
    gaussian_core := ?_
    probability_density := (eventually_add_atTop_iff_nat N).mp h.probability_density
    normalized_log_origin_tight := ?_
    normalized_log_tail_tight := ?_
    other_source_escape := fun R hR=>(tendsto_add_atTop_iff_nat N).mp (h.other_source_escape R hR)
  }
  · obtain ⟨C,hC,hE⟩ := h.height_law
    exact ⟨C,hC,(eventually_add_atTop_iff_nat N).mp hE⟩
  · intro L hL
    obtain ⟨hL0,H,hH,he,hN,hu,h0,hpos⟩ := h.finite_logarithmic_height L (hL.comp hs)
    exact ⟨hL0,H,hH,he,(tendsto_add_atTop_iff_nat N).mp hN,hu,h0,hpos⟩
  · intro hL
    obtain ⟨hN,hNL⟩ := h.infinite_logarithmic_height (hL.comp hs)
    exact ⟨(tendsto_add_atTop_iff_nat N).mp hN,(tendsto_add_atTop_iff_nat N).mp hNL⟩
  · intro H hN
    obtain ⟨hH,hτ,hC⟩ := h.finite_height_profiles H (hN.comp hs)
    exact ⟨hH,(tendsto_add_atTop_iff_nat N).mp hτ,
      fun R hR ε hε=>(eventually_add_atTop_iff_nat N).mp (hC R hR ε hε)⟩
  · intro hN
    obtain ⟨hτ,hC,hNτ,hL⟩ := h.gaussian_core (hN.comp hs)
    exact ⟨(tendsto_add_atTop_iff_nat N).mp hτ,
      fun R hR ε hε=>(eventually_add_atTop_iff_nat N).mp (hC R hR ε hε),
      (tendsto_add_atTop_iff_nat N).mp hNτ,(tendsto_add_atTop_iff_nat N).mp hL⟩
  · intro ε hε
    obtain ⟨δ,hδ,hδ1,he⟩ := h.normalized_log_origin_tight ε hε
    exact ⟨δ,hδ,hδ1,(eventually_add_atTop_iff_nat N).mp he⟩
  · intro ε hε
    obtain ⟨R,hR,he⟩ := h.normalized_log_tail_tight ε hε
    exact ⟨R,hR,(eventually_add_atTop_iff_nat N).mp he⟩

end DiskEndpointInner.ActualPath
