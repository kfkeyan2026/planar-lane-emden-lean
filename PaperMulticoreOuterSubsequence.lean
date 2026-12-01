import PaperMulticoreFixedSourceCoefficients
import PaperMulticoreScalarFieldStability

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

def outerCoefficientU (κ:ℝ) : ℝ := 2*Real.pi*Real.exp (1/(1+κ))*(2*(1+κ⁻¹))
def outerCoefficientV (κ:ℝ) : ℝ := 2*Real.pi*Real.exp (κ/(1+κ))*(2*(1+κ⁻¹))

/-- Any common source/energy extraction with a convergent ratio has
the manuscript's two actual exterior C¹ limits, with the still-varying
ratio in the target coefficient and with pure boundary compacts allowed. -/
theorem source_robin_outer_C1 (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ κ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    (hκ : Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    {K : Set Plane} {L : ℝ} (E : AtomicEnergyData D K L) (hpoints : E.points=A.points)
    (α β : FiniteMeasure (closure D.region)) (H : SourceRobinConclusion D hg E p q hp hq Z α β) :
    let C := closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))
    let G := fun x=>∑a∈A.points,Perron.green D hg x a
    ContDiffOn ℝ 1 G C ∧ ∀S:Set Plane,IsCompact S→S⊆closure D.region→
      (∀a∈A.points,(a:Plane)∉S)→∀ε>0,∀ᶠn in atTop,∀x∈S,
        |p n*(Z n).u x-outerCoefficientU (q n/p n)*G x|<ε ∧
        ‖fderivWithin ℝ (fun y=>p n*(Z n).u y-outerCoefficientU (q n/p n)*G y) C x‖<ε ∧
        |p n*(Z n).v x-outerCoefficientV (q n/p n)*G x|<ε ∧
        ‖fderivWithin ℝ (fun y=>p n*(Z n).v y-outerCoefficientV (q n/p n)*G y) C x‖<ε := by
  classical
  intro C G
  have hk : 0<κ := hk₀.trans_le (ge_of_tendsto hκ (Eventually.of_forall fun n=>(hratio n).1))
  let γ := 8*Real.pi*Real.exp (1/(1+κ))
  let η := 8*Real.pi*Real.exp (κ/(1+κ))
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hcoeff := actual_source_atom_coefficients D hg hconn p q hp hq hpt hqt Z hk₀ hratio A hκ α β H.weakV H.weakU
  have heU (x:Plane) : (∑a∈E.points,(α : Measure (closure D.region)).real {a}*Perron.green D hg x a)=γ*G x := by
    rw [hpoints]
    calc
      _ = ∑a∈A.points,γ*Perron.green D hg x a := Finset.sum_congr rfl fun a ha=>by rw [(hcoeff a ha).1]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have heV (x:Plane) : (∑a∈E.points,(β : Measure (closure D.region)).real {a}*Perron.green D hg x a)=η*G x := by
    rw [hpoints]
    calc
      _ = ∑a∈A.points,η*Perron.green D hg x a := Finset.sum_congr rfl fun a ha=>by rw [(hcoeff a ha).2]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hfield : ContDiffOn ℝ 1 (fun x=>γ*G x) C := by
    have hh := H.fields_C1.1
    simp_rw [heU] at hh
    simpa only [hpoints] using hh
  have hG : ContDiffOn ℝ 1 G C := by
    have hh := (contDiffOn_const : ContDiffOn ℝ 1 (fun _:Plane=>γ⁻¹) C).mul hfield
    simpa only [←mul_assoc,inv_mul_cancel₀ hγ.ne',one_mul] using hh
  refine ⟨hG,?_⟩
  intro S hSc hSD hdis
  have hSC : S⊆C := by
    intro x hx
    refine ⟨hSD hx,?_⟩
    rintro ⟨a,ha,hax⟩
    exact hdis a ha (hax ▸ hx)
  have hclosed : IsClosed (Subtype.val '' (A.points : Set (closure D.region))) :=
    (A.points.finite_toSet.image Subtype.val).isClosed
  have hUD : UniqueDiffOn ℝ C :=
    (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg).inter hclosed.isOpen_compl
  have h1 : 1+κ≠0 := ne_of_gt (by positivity)
  have hs : Tendsto (fun n=>p n/P (p n) (q n)) atTop (𝓝 ((κ+1)/(2*κ))) := by
    have hh := (hκ.add_const 1).div (hκ.const_mul 2) (mul_ne_zero (by norm_num) hk.ne')
    exact hh.congr fun n=>(normalization_ratios (hp n) (hq n)).2.symm
  have hA := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).div (tendsto_const_nhds.add hκ) h1)
  have hB := Real.continuous_exp.continuousAt.tendsto.comp
    (hκ.div (tendsto_const_nhds.add hκ) h1)
  have hb := ((hκ.inv₀ hk.ne').const_add 1).const_mul 2
  have hcU : Tendsto (fun n=>outerCoefficientU (q n/p n)) atTop (𝓝 (outerCoefficientU κ)) :=
    (hA.const_mul (2*Real.pi)).mul hb
  have hcV : Tendsto (fun n=>outerCoefficientV (q n/p n)) atTop (𝓝 (outerCoefficientV κ)) :=
    (hB.const_mul (2*Real.pi)).mul hb
  have hprodU : ((κ+1)/(2*κ))*γ=outerCoefficientU κ := by
    dsimp [γ,outerCoefficientU]
    field_simp [hk.ne']
    ring
  have hprodV : ((κ+1)/(2*κ))*η=outerCoefficientV κ := by
    dsimp [η,outerCoefficientV]
    field_simp [hk.ne']
    ring
  have hDE : ∀a∈E.points,(a:Plane)∉S := by rwa [hpoints]
  have hfu n : ContDiffOn ℝ 1 (fun x=>P (p n) (q n)*(Z n).u x) C :=
    contDiffOn_const.mul ((H.solutions_C1 n).1.mono sdiff_subset)
  have hfv n : ContDiffOn ℝ 1 (fun x=>P (p n) (q n)*(Z n).v x) C :=
    contDiffOn_const.mul ((H.solutions_C1 n).2.mono sdiff_subset)
  have hu := compact_scalar_moving_target_C1 hUD hSc hSC
    (fun n x=>P (p n) (q n)*(Z n).u x) G (fun n=>p n/P (p n) (q n))
    (fun n=>outerCoefficientU (q n/p n)) hfu hG hs hcU hprodU
    (fun ε hε=>(H.values S hSc hSD hDE ε hε).mono fun n hn x hx=>by simpa only [heU] using (hn x hx).1)
    (fun ε hε=>(H.derivatives S hSc hSD hDE ε hε).mono fun n hn x hx=>by
      have hh := (hn x hx).1
      simp_rw [heU] at hh
      simpa only [hpoints] using hh)
  have hv := compact_scalar_moving_target_C1 hUD hSc hSC
    (fun n x=>P (p n) (q n)*(Z n).v x) G (fun n=>p n/P (p n) (q n))
    (fun n=>outerCoefficientV (q n/p n)) hfv hG hs hcV hprodV
    (fun ε hε=>(H.values S hSc hSD hDE ε hε).mono fun n hn x hx=>by simpa only [heV] using (hn x hx).2)
    (fun ε hε=>(H.derivatives S hSc hSD hDE ε hε).mono fun n hn x hx=>by
      have hh := (hn x hx).2
      simp_rw [heV] at hh
      simpa only [hpoints] using hh)
  have hPn n : P (p n) (q n)≠0 := by
    have hp' := hp n
    have hq' := hq n
    unfold P
    positivity
  have hcancel n (w:ℝ) : (p n/P (p n) (q n))*(P (p n) (q n)*w)=p n*w := by
    field_simp [hPn n]
  intro ε hε
  filter_upwards [hu ε hε,hv ε hε] with n hn hm x hx
  have hh := And.intro (hn x hx) (hm x hx)
  simpa only [hcancel,and_assoc] using hh

end PlanarArxiv.Multicore
