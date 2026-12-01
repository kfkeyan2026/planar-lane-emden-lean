import PaperProposition516
import PaperMulticoreEnergySubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

/-- The same quantized atoms and balance survive every prescribed
subsequence. The full entry for an arbitrary new choice of peak is
supplied by the proved original multicore theorem. -/
def QuantizedFiniteCores.subsequence {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp:∀n,0<p n} {hq:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {k₀ k₁:ℝ} (Q:QuantizedFiniteCores D hg p q hp hq Z k₀ k₁)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (j:ℕ→ℕ) (hj:StrictMono j) :
    QuantizedFiniteCores D hg (p∘j) (q∘j) (fun n=>hp (j n)) (fun n=>hq (j n))
      (fun n=>Z (j n)) k₀ k₁ where
  atoms:=Q.atoms.subsequence j hj
  nonempty:=Q.nonempty
  quantized:=Q.quantized
  energy_limit:=Q.energy_limit.comp hj.tendsto_atTop
  balance:=Q.balance
  critical:=Q.critical
  entry:=by
    intro ρ hρ hball hsep ξ hmax
    let G:EnergyAtomsGerm D (p∘j) (q∘j) (fun n=>Z (j n)):=
      ⟨0,fun n=>hp (j n),fun n=>hq (j n),Q.atoms.subsequence j hj⟩
    exact (lemma_5_15_original D hg hconn (p∘j) (q∘j)
      (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) (fun n=>Z (j n)) hk₀
      (Eventually.of_forall (fun n=>hratio (j n))) G hρ hball hsep ξ hmax).2

end PlanarArxiv.Multicore
