import PaperMulticoreActualC2Compactness
import DiskAllPathEnergyMeasures
import DiskDirichletComplete
import PaperConcentrationMeasures

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open scoped Topology ENNReal
namespace PlanarArxiv.SignedScale
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.DiskAllPath
open PlanarArxiv.Multicore PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

def diskExponent (n:ℕ):ℝ := (n:ℝ)+2

theorem diskExponent_ge_two (n:ℕ):2≤diskExponent n := by unfold diskExponent;linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem diskExponent_pos (n:ℕ):0<diskExponent n := lt_of_lt_of_le (by norm_num) (diskExponent_ge_two n)

theorem diskExponent_tendsto:Tendsto diskExponent atTop atTop:=
  tendsto_atTop_mono (fun n=>by unfold diskExponent;linarith : ∀n:ℕ,(n:ℝ)≤diskExponent n) tendsto_natCast_atTop_atTop

def equalExponents (n:ℕ):DiskRadialFamily.Exponents :=
  ⟨(diskExponent n,diskExponent n),by linarith [diskExponent_ge_two n],by linarith [diskExponent_ge_two n]⟩

def diskPair (n:ℕ):Solution unitDisk (diskExponent n) (diskExponent n):=
  DiskRadialFamily.selectedSolution (equalExponents n)

theorem diskPair_even (n:ℕ) (y:E):(diskPair n).u (-y)=(diskPair n).u y ∧ (diskPair n).v (-y)=(diskPair n).v y:=
  (DiskRadialFamily.selected_disk_properties (equalExponents n)).1 _ _ (norm_neg _)

theorem diskPair_max (n:ℕ):IsMaxOn (diskPair n).v (closedBall (0:E) (1/2)) 0:=by
  intro y _hy
  by_cases he:y=0
  · simp [he]
  · exact ((DiskRadialFamily.selected_disk_properties (equalExponents n)).2.2.2 0 y
      (by simpa using (norm_pos_iff.mpr he))).2.le

def diskPairAtoms:EnergyAtoms unitDisk diskExponent diskExponent diskExponent_pos diskExponent_pos diskPair:=by
  let μ:=Real.toNNReal atomMass • (diracProba diskOrigin).toFiniteMeasure
  have ht:=actual_disk_scaled_energy_tests_above_two diskPair diskExponent_ge_two diskExponent_ge_two
    diskExponent_tendsto diskExponent_tendsto (fun _=>1) continuousOn_const
  have hμ:=actual_disk_energy_probabilities diskPair diskExponent_ge_two diskExponent_ge_two
    diskExponent_tendsto diskExponent_tendsto
  have hP (n:ℕ):0≤P (diskExponent n) (diskExponent n):=by unfold P;positivity [diskExponent_pos n]
  have hlimU:=scaled_domain_powers_tendsto unitDisk (fun n=>(diskPair n).u) (fun n=>(diskPair n).continuous_u)
    (fun n=>(diskPair n).positive_u) (fun n=>diskExponent n+1) (fun n=>by linarith [diskExponent_pos n])
    _ hP (L:=atomMass) (by simpa only [P,atomMass,one_mul,mul_one] using ht.1) hμ.1
  have hlimV:=scaled_domain_powers_tendsto unitDisk (fun n=>(diskPair n).v) (fun n=>(diskPair n).continuous_v)
    (fun n=>(diskPair n).positive_v) (fun n=>diskExponent n+1) (fun n=>by linarith [diskExponent_pos n])
    _ hP (L:=atomMass) (by simpa only [P,atomMass,one_mul,mul_one] using ht.2) hμ.2
  exact {
    points:={diskOrigin}
    inside:=fun a ha=>by rw [Finset.mem_singleton.mp ha];change dist (0:E) 0<1;simp
    weightU:=fun _=>atomMass,weightV:=fun _=>atomMass
    positiveU:=fun _ _=>atomMass_pos,positiveV:=fun _ _=>atomMass_pos
    measureU:=μ,measureV:=μ
    atomicV:=by simp only [Finset.sum_singleton];rfl
    atomicU:=by simp only [Finset.sum_singleton];rfl
    limitU:=hlimU,limitV:=hlimV }

theorem diskPairAtoms_points : diskPairAtoms.points={diskOrigin}:=rfl

end PlanarArxiv.SignedScale
