import PaperMulticoreEnergySubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
open PlanarPDE PlanarPDE.NormalizedBoundary

/-- All original source, Green and Robin conclusions persist together
under one further subsequence, with unchanged atoms and coefficients. -/
theorem SourceRobinConclusion.subsequence {D : Domain}
    {hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {K : Set PlanarPDE.Plane} {L : ℝ} {A : AtomicEnergyData D K L}
    {p q : ℕ → ℝ} {hp : ∀ n,0<p n} {hq : ∀ n,0<q n}
    {Z : ∀ n,Solution D (p n) (q n)} {α β : FiniteMeasure (closure D.region)}
    (H : SourceRobinConclusion D hg A p q hp hq Z α β)
    (j : ℕ → ℕ) (hj : StrictMono j) :
    SourceRobinConclusion D hg A (p∘j) (q∘j) (fun n=>hp (j n)) (fun n=>hq (j n))
      (fun n=>Z (j n)) α β where
  weights_equal := H.weights_equal
  weakV := H.weakV.comp hj.tendsto_atTop
  weakU := H.weakU.comp hj.tendsto_atTop
  atomicV := H.atomicV
  atomicU := H.atomicU
  positive := H.positive
  product := H.product
  balance := H.balance
  solutions_C1 := fun n => H.solutions_C1 (j n)
  fields_C1 := H.fields_C1
  values := fun S hS hSD hdis ε hε => hj.tendsto_atTop.eventually (H.values S hS hSD hdis ε hε)
  derivatives := fun S hS hSD hdis ε hε => hj.tendsto_atTop.eventually (H.derivatives S hS hSD hdis ε hε)

end PlanarArxiv.Concentration

namespace PlanarArxiv.Multicore
open PlanarPDE.CommonConcentration

theorem normalization_ratios {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    q/P p q=((q/p)+1)/2 ∧ p/P p q=((q/p)+1)/(2*(q/p)) := by
  have hpq : p+q≠0 := (add_pos hp hq).ne'
  unfold P
  constructor <;> field_simp [hp.ne',hq.ne',hpq] <;> ring

/-- Physical weak source masses with the original harmonic scale P
give the exact masses for the actual two inner normalizations. -/
theorem normalized_physical_source_mass_limits
    {p q A B J K : ℕ → ℝ} (hp : ∀ n,0<p n) (hq : ∀ n,0<q n)
    {κ A₀ B₀ γ η : ℝ} (hk : 0<κ) (hA : 0<A₀) (hB : 0<B₀)
    (hκ : Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hAt : Tendsto A atTop (𝓝 A₀)) (hBt : Tendsto B atTop (𝓝 B₀))
    (hAP : ∀ n,0<A n) (hBP : ∀ n,0<B n)
    (hJ : Tendsto (fun n=>P (p n) (q n)*J n) atTop (𝓝 γ))
    (hK : Tendsto (fun n=>P (p n) (q n)*K n) atTop (𝓝 η)) :
    Tendsto (fun n=>(q n/A n)*J n) atTop (𝓝 ((κ+1)*γ/(2*A₀))) ∧
    Tendsto (fun n=>(p n/B n)*K n) atTop (𝓝 ((κ+1)*η/(2*κ*B₀))) := by
  have hqP : Tendsto (fun n=>q n/P (p n) (q n)) atTop (𝓝 ((κ+1)/2)) := by
    have hh := (hκ.add_const 1).div_const 2
    exact hh.congr (fun n=>(normalization_ratios (hp n) (hq n)).1.symm)
  have hpP : Tendsto (fun n=>p n/P (p n) (q n)) atTop (𝓝 ((κ+1)/(2*κ))) := by
    have hh := (hκ.add_const 1).div (hκ.const_mul 2) (by positivity)
    exact hh.congr (fun n=>(normalization_ratios (hp n) (hq n)).2.symm)
  have hP n : P (p n) (q n) ≠ 0 := by
    unfold P
    have hn := hp n
    have hm := hq n
    positivity
  constructor
  · have hh := (hqP.div hAt hA.ne').mul hJ
    have he : ((κ+1)/2/A₀)*γ=(κ+1)*γ/(2*A₀) := by ring
    rw [he] at hh
    exact hh.congr (fun n=>by dsimp only [Pi.div_apply]; field_simp [hP n,(hAP n).ne'])
  · have hh := (hpP.div hBt hB.ne').mul hK
    have he : ((κ+1)/(2*κ)/B₀)*η=(κ+1)*η/(2*κ*B₀) := by ring
    rw [he] at hh
    exact hh.congr (fun n=>by dsimp only [Pi.div_apply]; field_simp [hP n,(hBP n).ne'])

end PlanarArxiv.Multicore
