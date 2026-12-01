import PaperMulticoreEntryPositive
import PaperMulticoreEntryShift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The original finite atomic energy concentration, expressed on any
positive-exponent tail. No blow-up or source-mass conclusion is stored. -/
structure EnergyAtomsGerm (D : Domain) (p q : ℕ→ℝ)
    (Z : ∀n,Solution D (p n) (q n)) where
  shift : ℕ
  positiveP : ∀n,0<p (n+shift)
  positiveQ : ∀n,0<q (n+shift)
  atoms : EnergyAtoms D (fun n=>p (n+shift)) (fun n=>q (n+shift))
    positiveP positiveQ (fun n=>Z (n+shift))

/-- Lemma 5.15 under its original assumptions. The input is only the
given positive energy atoms and eventual genuine local maximizers.
Every conclusion is on the original sequence, with its finite prefix
unchanged. In particular the common tail constants precede all cores. -/
theorem lemma_5_15_original (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀ᶠn in atTop,q n/p n∈Icc k₀ k₁) (G : EnergyAtomsGerm D p q Z)
    {ρ : ℝ} (hρ : 0<ρ)
    (hball : ∀a∈G.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep : ∀a∈G.atoms.points,∀b∈G.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ : closure D.region→ℕ→Plane)
    (hmax : ∀ᶠn in atTop,∀a∈G.atoms.points,
      ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n)) :
    (∀a∈G.atoms.points,G.atoms.weightV a=8*Real.pi*Real.exp 1 ∧
      G.atoms.weightU a=8*Real.pi*Real.exp 1) ∧
      MulticoreEntry D hg p q Z G.atoms.points ξ ρ k₀ k₁ := by
  let p₀ := fun n=>p (n+G.shift)
  let q₀ := fun n=>q (n+G.shift)
  let Z₀ := fun n=>Z (n+G.shift)
  let ξ₀ := fun a n=>ξ a (n+G.shift)
  have hs : Tendsto (fun n:ℕ=>n+G.shift) atTop atTop :=
    (strictMono_id.add_const G.shift).tendsto_atTop
  have hh : ∀ᶠn in atTop,q₀ n/p₀ n∈Icc k₀ k₁ ∧
      ∀a∈G.atoms.points,ξ₀ a n∈closedBall (a:Plane) (4*ρ) ∧
        IsMaxOn (Z₀ n).v (closedBall (a:Plane) (4*ρ)) (ξ₀ a n) :=
    hs.eventually (hratio.and hmax)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  have hshift : StrictMono (fun n:ℕ=>n+M) := strictMono_id.add_const M
  let A := G.atoms.subsequence (fun n=>n+M) hshift
  have hratio₁ : ∀n,q₀ (n+M)/p₀ (n+M)∈Icc k₀ k₁ :=
    fun n=>(hM (n+M) (by omega)).1
  have hξ₁ : ∀a∈A.points,∀n,ξ₀ a (n+M)∈closedBall (a:Plane) (4*ρ) :=
    fun a ha n=>((hM (n+M) (by omega)).2 a ha).1
  have hmax₁ : ∀a∈A.points,∀n,
      IsMaxOn (Z₀ (n+M)).v (closedBall (a:Plane) (4*ρ)) (ξ₀ a (n+M)) :=
    fun a ha n=>((hM (n+M) (by omega)).2 a ha).2
  obtain ⟨hweights,H⟩ := actual_multicore_entry_positive D hg hconn
    (fun n=>p₀ (n+M)) (fun n=>q₀ (n+M))
    (fun n=>G.positiveP (n+M)) (fun n=>G.positiveQ (n+M))
    ((hpt.comp hs).comp hshift.tendsto_atTop) ((hqt.comp hs).comp hshift.tendsto_atTop)
    (fun n=>Z₀ (n+M)) hk₀ hratio₁ A hρ hball hsep (fun a n=>ξ₀ a (n+M)) hξ₁ hmax₁
  exact ⟨hweights,(H.of_shift M).of_shift G.shift⟩

end PlanarArxiv.Multicore
