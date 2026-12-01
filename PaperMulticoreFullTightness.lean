import PaperMulticoreActualTightLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

def peakSourceTail {D : Domain} {p q : ℕ→ℝ} (Z : ∀n,Solution D (p n) (q n))
    (ξ : ℕ→Plane) (r : ℝ) (n : ℕ) (K : ℝ) : ℝ :=
  ∫y in {y:Plane | K<‖y‖ ∧ ‖y‖<r/peakScale Z ξ n},
    (1+peakNormalizedV Z ξ n y/p n)^(p n)+(1+peakNormalizedU Z ξ n y/q n)^(q n)

/-- A diagonal violating sequence tests increasing radii. Tightness on
one further subsequence contradicts it using the true tail monotonicity. -/
theorem tail_tightness_of_strictMono_further (F : ℕ→ℝ→ℝ)
    (h : ∀j:ℕ→ℕ,StrictMono j→∃k:ℕ→ℕ,StrictMono k ∧
      (∀n,Antitone (F (j (k n)))) ∧
      ∀ε>0,∃K≥1,∀ᶠn in atTop,F (j (k n)) K≤ε) :
    ∀ε>0,∃K≥1,∀ᶠn in atTop,F n K≤ε := by
  intro ε hε
  by_contra hn
  have hf : ∀m:ℕ,∃ᶠn in atTop,ε<F n ((m:ℝ)+1) := by
    intro m
    have hnot : ¬∀ᶠn in atTop,F n ((m:ℝ)+1)≤ε := by
      intro hyes
      exact hn ⟨(m:ℝ)+1,by linarith [Nat.cast_nonneg (α:=ℝ) m],hyes⟩
    simpa only [Filter.Frequently,not_lt] using hnot
  obtain ⟨j,hj,hbad⟩ := extraction_forall_of_frequently hf
  obtain ⟨k,hk,hanti,ht⟩ := h j hj
  obtain ⟨K,_hK,hsmall⟩ := ht ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt K
  obtain ⟨n,hn,hlarge⟩ := (hsmall.and (eventually_ge_atTop M)).exists
  have hcast : (M:ℝ)≤(k n:ℝ) := by exact_mod_cast hlarge.trans (hk.id_le n)
  have hKR : K≤(k n:ℝ)+1 := by linarith
  exact (not_lt_of_ge ((hanti n hKR).trans hn)) (hbad (k n))

/-- Genuine source tightness holds on the original sequence in the
fixed physical core whose radius is half the given peak-ball radius. -/
theorem actual_v_peak_full_tightness (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a:Plane) (2*R)⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a:Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a:Plane) R) (ξ n)) :
    ∀ε>0,∃K≥1,∀ᶠn in atTop,peakSourceTail Z ξ (R/2) n K≤ε := by
  apply tail_tightness_of_strictMono_further
  intro j hj
  let A' := A.subsequence j hj
  obtain ⟨T⟩ := actual_v_peak_tight_limit D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) A' (show a∈A'.points from ha) hR hball
    (show ∀b∈A'.points,b≠a→R<dist b a from hsep) (ξ∘j) (fun n=>hξ (j n)) (fun n=>hmax (j n))
  let s := T.localSequence
  have he (n:ℕ) (K:ℝ) :
      (∫y in {y:Plane | K<‖y‖ ∧ ‖y‖<s.radius n},s.f n y+s.g n y)=
        peakSourceTail Z ξ (R/2) (j (T.j n)) K := by
    simp only [PositiveLocalSequence.radius,PositiveLocalSequence.f,PositiveLocalSequence.g,
      s,T.radius_eq,T.scale_eq,T.normalizedU_eq,T.normalizedV_eq,T.p_eq,T.q_eq,
      Function.comp_apply,peakSourceTail]
    rfl
  refine ⟨T.j,T.strictMono,?_,?_⟩
  · intro n K L hKL
    rw [←he n K,←he n L]
    exact s.ordinary_tail_antitone n hKL
  · intro ε hε
    obtain ⟨K,hK,ht⟩ := T.tightness ε hε
    exact ⟨K,hK,ht.mono fun n hn=>by rwa [he n K] at hn⟩

end PlanarArxiv.Multicore
