import GeneralEndpointSourceUniformScaling

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarPDE.GeneralEndpointSource
open OwnMassGreen RadialPower.SignedGreen RadialPower.MatchingGreen
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem scaled_value_jet {S : Set Plane} {u : Plane→ℝ}
    {p m : ℝ} (hm : m≠0) {x : Plane} (hx : UniqueDiffWithinAt ℝ S x) :
    (p*u x,fderivWithin ℝ (fun y=>p*u y) S x)=
      (p*m) • (u x/m,fderivWithin ℝ (fun y=>u y/m) S x) := by
  have he : (fun y=>p*u y)=(p*m) • (fun y=>u y/m) := by
    funext y
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  apply Prod.ext
  · change p*u x=(p*m)*(u x/m)
    field_simp
  · change fderivWithin ℝ (fun y=>p*u y) S x=
      (p*m) • fderivWithin ℝ (fun y=>u y/m) S x
    rw [he,fderivWithin_const_smul_field (p*m) hx]

/-- True scalar mass limits upgrade the already proved actual own-mass
expansion to the physical p-scaled functions and their full closed-domain
derivatives. No target Green convergence is assumed for these fields. -/
theorem own_mass_green_scaled_compact (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (Z : ∀n,Solution D (p n) (q n)) (a : closure D.region)
    (ha : (a:Plane)∈D.region) (hown : OwnMassGreenCompactConvergence D hg p q Z a)
    {CU CV : ℝ} (hCU : CU≠0) (hCV : CV≠0)
    (hα : Tendsto (fun n=>p n*(∫x in D.region,((Z n).v x)^(p n))) atTop (𝓝 CU))
    (hβ : Tendsto (fun n=>p n*(∫x in D.region,((Z n).u x)^(q n))) atTop (𝓝 CV)) :
    ∀K : Set Plane,IsCompact K → K⊆closure D.region → (a:Plane)∉K →
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |p n*(Z n).u x-CU*canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun y=>p n*(Z n).u y) (closure D.region) x-
        CU • canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)‖+
      |p n*(Z n).v x-CV*canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)|+
      ‖fderivWithin ℝ (fun y=>p n*(Z n).v y) (closure D.region) x-
        CV • canonicalSpatialDerivative D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,a)‖<ε := by
  intro K hK hKsub haK
  let hb := D.compact.isBounded.subset subset_closure
  let G := fun x=>canonicalGreen D.isOpen hb hg (x,a)
  let L := fun x=>canonicalSpatialDerivative D.isOpen hb hg (x,a)
  let g := fun x=>(G x,L x)
  let α := fun n=>∫x in D.region,((Z n).v x)^(p n)
  let β := fun n=>∫x in D.region,((Z n).u x)^(q n)
  let fU := fun n x=>((Z n).u x/α n,
    fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x)
  let fV := fun n x=>((Z n).v x/β n,
    fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x)
  have hmaps : MapsTo (fun x : Plane=>(x,(a:Plane))) K
      {z : Plane×Plane | z.1∈closure D.region ∧ z.2∈D.region ∧ z.1≠z.2} := by
    intro x hx
    refine ⟨hKsub hx,ha,?_⟩
    intro he
    have he' : x=(a:Plane) := he
    exact haK (he' ▸ hx)
  have hcG : ContinuousOn G K :=
    (canonicalGreen_continuous_closed_off_diagonal D.isOpen hb hg).comp
      (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hcL : ContinuousOn L K :=
    (canonicalSpatialDerivative_continuous_closed_off_diagonal D.isOpen hb hg).comp
      (continuous_id.prodMk continuous_const).continuousOn hmaps
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hcG.prodMk hcL)
  have hgb : ∀x∈K,‖g x‖ ≤ max B 0 := fun x hx=>(hB x hx).trans (le_max_left _ _)
  have hfu : ∀ε>0,∀ᶠn in atTop,∀x∈K,‖fU n x-g x‖<ε := by
    intro ε hε
    filter_upwards [hown.compact_C1 K hK hKsub haK ε hε] with n hn
    intro x hx
    have hh := hn x hx
    change max |(Z n).u x/α n-G x|
      ‖fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x-L x‖<ε
    apply max_lt
    · dsimp only [α,G,hb] at *
      linarith [norm_nonneg (fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x-L x),
        abs_nonneg ((Z n).v x/β n-G x),norm_nonneg (fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x-L x)]
    · dsimp only [α,G,L,hb] at *
      linarith [abs_nonneg ((Z n).u x/α n-G x),abs_nonneg ((Z n).v x/β n-G x),
        norm_nonneg (fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x-L x)]
  have hfv : ∀ε>0,∀ᶠn in atTop,∀x∈K,‖fV n x-g x‖<ε := by
    intro ε hε
    filter_upwards [hown.compact_C1 K hK hKsub haK ε hε] with n hn
    intro x hx
    have hh := hn x hx
    change max |(Z n).v x/β n-G x|
      ‖fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x-L x‖<ε
    apply max_lt
    · dsimp only [α,β,G,L,hb] at *
      linarith [abs_nonneg ((Z n).u x/α n-G x),norm_nonneg (fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x-L x),
        norm_nonneg (fderivWithin ℝ (fun y=>(Z n).v y/β n) (closure D.region) x-L x)]
    · dsimp only [α,β,G,L,hb] at *
      linarith [abs_nonneg ((Z n).u x/α n-G x),norm_nonneg (fderivWithin ℝ (fun y=>(Z n).u y/α n) (closure D.region) x-L x),
        abs_nonneg ((Z n).v x/β n-G x)]
  have hu := uniform_smul_limit (le_max_right B 0) hgb hfu hα
  have hv := uniform_smul_limit (le_max_right B 0) hgb hfv hβ
  intro ε hε
  filter_upwards [hu (ε/4) (by positivity),hv (ε/4) (by positivity),
    hα.eventually (eventually_ne_nhds hCU),hβ.eventually (eventually_ne_nhds hCV)] with n hun hvn han hbn
  intro x hx
  have hαn : α n≠0 := (mul_ne_zero_iff.mp han).2
  have hβn : β n≠0 := (mul_ne_zero_iff.mp hbn).2
  have hud := finite_C4_uniqueDiffOn_closure D.isOpen hb hg x (hKsub hx)
  have hju := scaled_value_jet (u:=(Z n).u) (p:=p n) hαn hud
  have hjv := scaled_value_jet (u:=(Z n).v) (p:=p n) hβn hud
  have hU := hun x hx
  have hV := hvn x hx
  change ‖(p n*α n) • fU n x-CU • g x‖<ε/4 at hU
  change ‖(p n*β n) • fV n x-CV • g x‖<ε/4 at hV
  rw [← hju] at hU
  rw [← hjv] at hV
  change max |p n*(Z n).u x-CU*G x|
    ‖fderivWithin ℝ (fun y=>p n*(Z n).u y) (closure D.region) x-CU • L x‖<ε/4 at hU
  change max |p n*(Z n).v x-CV*G x|
    ‖fderivWithin ℝ (fun y=>p n*(Z n).v y) (closure D.region) x-CV • L x‖<ε/4 at hV
  have hU1 := (le_max_left _ _).trans_lt hU
  have hU2 := (le_max_right _ _).trans_lt hU
  have hV1 := (le_max_left _ _).trans_lt hV
  have hV2 := (le_max_right _ _).trans_lt hV
  dsimp only [G,L,hb] at *
  linarith

end PlanarPDE.GeneralEndpointSource
