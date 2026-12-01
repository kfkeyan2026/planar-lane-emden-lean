import PaperRobinGapGroundSingleton
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.RobinGap
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open Concentration Multicore
local notation "Plane" => PlanarPDE.Plane

/-- The ground sequence is chosen at exactly the same exponents as the
original one. Every prescribed subsequence has a common further extraction;
the original finite-core data are restricted, not reselected. -/
theorem simultaneous_ground_extraction {D:Domain}
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n}{hq₀:∀n,0<q n}{Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ}(Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hpt:Tendsto p atTop atTop)(hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀)(hratio:∀n,q n/p n∈Icc k₀ k₁)
    (j:ℕ→ℕ)(hj:StrictMono j):
    ∃(k:ℕ→ℕ)(hk:StrictMono k),
      (∀n,2≤p (j (k n))) ∧ (∀n,2≤q (j (k n))) ∧
      ∃W:∀n,Solution D (p (j (k n))) (q (j (k n))),
      (∀n,IsLeastEnergy (W n)) ∧
      (∀n,minimumEnergy D (p (j (k n))) (q (j (k n)))=solutionEnergy (W n)) ∧
      ∃G:QuantizedFiniteCores D hg (p∘j∘k) (q∘j∘k)
        (fun n=>hp₀ (j (k n))) (fun n=>hq₀ (j (k n))) W k₀ k₁,
      ∃ζ:closure D.region,G.atoms.points={ζ} ∧ (ζ:Plane)∈D.region ∧
        IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg ζ) ∧
      ∃Q':QuantizedFiniteCores D hg (p∘j∘k) (q∘j∘k)
        (fun n=>hp₀ (j (k n))) (fun n=>hq₀ (j (k n))) (fun n=>Z (j (k n))) k₀ k₁,
        Q'=Q.subsequence hconn hpt hqt hk₀ hratio (j∘k) (hj.comp hk) ∧
        Q'.atoms.points=Q.atoms.points:=by
  classical
  have hlarge:∀ᶠn in atTop,2≤p (j n) ∧2≤q (j n):=
    ((hpt.comp hj.tendsto_atTop).eventually_ge_atTop 2).and
      ((hqt.comp hj.tendsto_atTop).eventually_ge_atTop 2)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hlarge
  let t:ℕ→ℕ:=fun n=>n+N
  have ht:StrictMono t:=fun _ _ h=>Nat.add_lt_add_right h N
  let f:=j∘t
  have hf:StrictMono f:=hj.comp ht
  have hp(n:ℕ):2≤p (f n):=(hN (t n) (Nat.le_add_left N n)).1
  have hq(n:ℕ):2≤q (f n):=(hN (t n) (Nat.le_add_left N n)).2
  choose W hleast _hE using fun n=>GreenOperator.least_energy_attained D hg (hp n) (hq n) hconn
  obtain ⟨k,hk,G,ζ,hpoints,hζ,hmin⟩:=ground_singleton_quantized_extraction D hg hconn
    (p∘f) (q∘f) hp hq (hpt.comp hf.tendsto_atTop) (hqt.comp hf.tendsto_atTop)
    W hleast hk₀ (fun n=>hratio (f n))
  let Q':=Q.subsequence hconn hpt hqt hk₀ hratio (j∘t∘k) (hj.comp (ht.comp hk))
  refine ⟨t∘k,ht.comp hk,fun n=>hp (k n),fun n=>hq (k n),
    fun n=>W (k n),fun n=>hleast (k n),?_,G,ζ,hpoints,hζ,hmin,Q',rfl,rfl⟩
  intro n
  exact minimumEnergy_eq_of_isLeastEnergy D hg hconn (hp (k n)) (hq (k n))
    (W (k n)) (hleast (k n))

end PlanarArxiv.RobinGap
