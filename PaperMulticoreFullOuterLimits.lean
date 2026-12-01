import PaperMulticoreOuterSubsequence
import PaperMulticoreUniformSubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

def outerC1Error (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℕ→ℝ} (Z : ∀n,Solution D (p n) (q n))
    (F : Finset (closure D.region)) (n : ℕ) (x : Plane) : ℝ :=
  let C := closure D.region \ (Subtype.val '' (F : Set (closure D.region)))
  let G := fun y=>∑a∈F,Perron.green D hg y a
  |p n*(Z n).u x-outerCoefficientU (q n/p n)*G x|+
  ‖fderivWithin ℝ (fun y=>p n*(Z n).u y-outerCoefficientU (q n/p n)*G y) C x‖+
  |p n*(Z n).v x-outerCoefficientV (q n/p n)*G x|+
  ‖fderivWithin ℝ (fun y=>p n*(Z n).v y-outerCoefficientV (q n/p n)*G y) C x‖

/-- Common source extraction and one compact-ratio extraction supply
all exterior fields on the same further subsequence. -/
theorem actual_outer_C1_further (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z) :
    ∃j:ℕ→ℕ,StrictMono j ∧
      ContDiffOn ℝ 1 (fun x=>∑a∈A.points,Perron.green D hg x a)
        (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) ∧
      ∀S:Set Plane,IsCompact S→S⊆closure D.region→(∀a∈A.points,(a:Plane)∉S)→
        ∀ε>0,∀ᶠn in atTop,∀x∈S,outerC1Error D hg Z A.points (j n) x<ε := by
  obtain ⟨K,L,j₀,_hK,_hKD,hj₀,E,hpoints,_hEV,_hEU,_hweights,α,β,H⟩ :=
    A.source_robin_subsequence D hg p q hp hq hpt hqt Z
  obtain ⟨κ,_hκI,k,hk,hκt⟩ := (isCompact_Icc : IsCompact (Icc k₀ k₁)).tendsto_subseq'
    (Eventually.of_forall (fun n=>hratio (j₀ n))).frequently
  let j := j₀∘k
  have hj : StrictMono j := hj₀.comp hk
  let A' := A.subsequence j hj
  have houter := source_robin_outer_C1 D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A' hκt E hpoints α β (H.subsequence k hk)
  refine ⟨j,hj,houter.1,?_⟩
  intro S hSc hSD hdis ε hε
  filter_upwards [houter.2 S hSc hSD hdis (ε/4) (by positivity)] with n hn x hx
  have hh := hn x hx
  change |p (j n)*(Z (j n)).u x-outerCoefficientU (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg x a)|+
    ‖fderivWithin ℝ (fun y=>p (j n)*(Z (j n)).u y-outerCoefficientU (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg y a))
      (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) x‖+
    |p (j n)*(Z (j n)).v x-outerCoefficientV (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg x a)|+
    ‖fderivWithin ℝ (fun y=>p (j n)*(Z (j n)).v y-outerCoefficientV (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg y a))
      (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) x‖<ε
  change |p (j n)*(Z (j n)).u x-outerCoefficientU (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg x a)|<ε/4 ∧
    ‖fderivWithin ℝ (fun y=>p (j n)*(Z (j n)).u y-outerCoefficientU (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg y a))
      (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) x‖<ε/4 ∧
    |p (j n)*(Z (j n)).v x-outerCoefficientV (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg x a)|<ε/4 ∧
    ‖fderivWithin ℝ (fun y=>p (j n)*(Z (j n)).v y-outerCoefficientV (q (j n)/p (j n))*(∑a∈A.points,Perron.green D hg y a))
      (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) x‖<ε/4 at hh
  linarith [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2]

/-- Both physical p-scaled Green fields converge along the original
sequence in C¹ on every compact of the punctured closed domain. -/
theorem actual_full_outer_C1_limits (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z) :
    ContDiffOn ℝ 1 (fun x=>∑a∈A.points,Perron.green D hg x a)
      (closure D.region \ (Subtype.val '' (A.points : Set (closure D.region)))) ∧
    ∀S:Set Plane,IsCompact S→S⊆closure D.region→(∀a∈A.points,(a:Plane)∉S)→
      ∀ε>0,∀ᶠn in atTop,∀x∈S,outerC1Error D hg Z A.points n x<ε := by
  obtain ⟨_,_,hG,_⟩ := actual_outer_C1_further D hg hconn p q hp hq hpt hqt Z hk₀ hratio A
  refine ⟨hG,?_⟩
  intro S hSc hSD hdis
  apply uniform_smallness_of_strictMono_further
  intro j hj
  let A' := A.subsequence j hj
  obtain ⟨k,hk,_hG,ht⟩ := actual_outer_C1_further D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A'
  exact ⟨k,hk,ht S hSc hSD hdis⟩

end PlanarArxiv.Multicore
