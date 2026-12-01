import PaperEndpointExtraction
import PaperEndpointScalarLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual PlanarPDE.EnergyGrowth
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- At the lowest energy, endpoint coefficients are independent of the
extracted point. Thus both literal p-scaled total source masses converge
along the full original sequence, including unrestricted finite heads. -/
theorem original_endpoint_lowest_mass_limits (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (hratio : Tendsto (fun n => q n/p n) atTop atTop) :
    Tendsto (fun n => p n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => p n*(∫ x in D.region, ((Z n).v x)^(p n))) atTop (𝓝 (4*Real.pi)) ∧
    Tendsto (fun n => p n*(∫ x in D.region, ((Z n).u x)^(q n))) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    ((Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n => ((peak D (Z n).v : ℝ) : EReal)) atTop := by
  obtain ⟨K,_hKc,_hKD,hbase⟩ := original_endpoint_source_extraction D hg
  obtain ⟨B,hbound⟩ := hEt.isBoundedUnder_le.bddAbove_range
  have hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B :=
    fun n => hbound (mem_range_self n)
  have hsub (j : ℕ → ℕ) (hj : StrictMono j) :
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => p (j (k n))*(∫ x in D.region, ((Z (j (k n))).v x)^(p (j (k n)))))
          atTop (𝓝 (4*Real.pi)) ∧
        Tendsto (fun n => p (j (k n))*(∫ x in D.region, ((Z (j (k n))).u x)^(q (j (k n)))))
          atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
    obtain ⟨k,hk,L,_hL,hEt',hp,hq,A,_hμ,_hν,α,β,hC,hcoeff⟩ :=
      hbase p q hpt hqt Z hratio ⟨B,hB⟩ j hj
    have heL : L=atomMass := tendsto_nhds_unique hEt' (hEt.comp (hj.comp hk).tendsto_atTop)
    subst L
    have hsmall : atomMass < 16*Real.pi*Real.exp 1 := by
      unfold atomMass
      nlinarith [Real.pi_pos,Real.exp_pos (1 : ℝ)]
    obtain ⟨a,hF,_haK,hU,_hV,_⟩ := atomic_energy_singleton_below_threshold D A hsmall
    have ha : a ∈ A.points := by rw [hF]; simp
    have hαone : (α : Measure (closure D.region))=
        ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a := by
      simpa only [hF,Finset.sum_singleton] using hC.atomicV
    have hβone : (β : Measure (closure D.region))=
        ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a := by
      simpa only [hF,Finset.sum_singleton] using hC.atomicU
    have hP (n : ℕ) : 0 ≤ P (p (j (k n))) (q (j (k n))) := by
      unfold P
      have hp0 : 0 < p (j (k n)) := by linarith [hp n]
      have hq0 : 0 < q (j (k n)) := by linarith [hq n]
      exact (div_pos (mul_pos (mul_pos (by norm_num) hp0) hq0) (add_pos hp0 hq0)).le
    have hmα := scaled_source_singleton_mass_tendsto D (fun n => (Z (j (k n))).v)
      (fun n => (Z (j (k n))).continuous_v) (fun n => (Z (j (k n))).positive_v)
      (fun n => p (j (k n))) (fun n => P (p (j (k n))) (q (j (k n))))
      (fun n => by linarith [hp n]) hP hC.weakV a hαone
    have hmβ := scaled_source_singleton_mass_tendsto D (fun n => (Z (j (k n))).u)
      (fun n => (Z (j (k n))).continuous_u) (fun n => (Z (j (k n))).positive_u)
      (fun n => q (j (k n))) (fun n => P (p (j (k n))) (q (j (k n))))
      (fun n => by linarith [hq n]) hP hC.weakU a hβone
    rw [(hcoeff a ha).1] at hmα
    rw [(hcoeff a ha).2,hU] at hmβ
    have hsα := PlanarPDE.GeneralEndpointSource.endpoint_energy_scale
      (p := fun n => p (j (k n))) (q := fun n => q (j (k n)))
      (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
      (hratio.comp (hj.comp hk).tendsto_atTop) hmα
    have hsβ := PlanarPDE.GeneralEndpointSource.endpoint_energy_scale
      (p := fun n => p (j (k n))) (q := fun n => q (j (k n)))
      (fun n => by linarith [hp n]) (fun n => by linarith [hq n])
      (hratio.comp (hj.comp hk).tendsto_atTop) hmβ
    refine ⟨k,hk,?_,?_⟩
    · have he : 8*Real.pi/2=4*Real.pi := by ring
      simpa only [he] using hsα
    · have he : atomMass/2=4*Real.pi*Real.exp 1 := by unfold atomMass; ring
      simpa only [he] using hsβ
  have hα : Tendsto (fun n => p n*(∫ x in D.region, ((Z n).v x)^(p n)))
      atTop (𝓝 (4*Real.pi)) := by
    apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,hα,_⟩ := hsub j hj
    exact ⟨k,hk,hα⟩
  have hβ : Tendsto (fun n => p n*(∫ x in D.region, ((Z n).u x)^(q n)))
      atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
    apply tendsto_of_strictMono_further
    intro j hj
    obtain ⟨k,hk,_,hβ⟩ := hsub j hj
    exact ⟨k,hk,hβ⟩
  have hE : Tendsto (fun n => p n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) := by
    have hh := endpoint_scale_tendsto p q (fun n => solutionEnergy (Z n)) hpt hqt hratio hEt
    convert hh using 1
    unfold atomMass
    ring
  exact ⟨hE,hα,hβ,endpoint_large_peak_liminf D p q hpt hqt Z hE hα⟩

/-- Component exchange on the same actual original sequence supplies the
opposite endpoint, including its full-sequence mass limits and peak liminf. -/
theorem original_opposite_endpoint_lowest_mass_limits (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    (hEt : Tendsto (fun n => P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 atomMass))
    (hratio : Tendsto (fun n => p n/q n) atTop atTop) :
    Tendsto (fun n => q n*solutionEnergy (Z n)) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => q n*(∫ x in D.region, ((Z n).v x)^(p n))) atTop (𝓝 (4*Real.pi*Real.exp 1)) ∧
    Tendsto (fun n => q n*(∫ x in D.region, ((Z n).u x)^(q n))) atTop (𝓝 (4*Real.pi)) ∧
    ((Real.exp 1 : ℝ) : EReal) ≤ liminf (fun n => ((peak D (Z n).u : ℝ) : EReal)) atTop := by
  have hEt' : Tendsto (fun n => P (q n) (p n)*solutionEnergy (Z n).exchange) atTop (𝓝 atomMass) := by
    convert hEt using 1
    funext n
    rw [LeastEnergy.solutionEnergy_exchange]
    unfold P
    ring
  have hh := original_endpoint_lowest_mass_limits D hg q p hqt hpt (fun n => (Z n).exchange) hEt' hratio
  exact ⟨by simpa only [LeastEnergy.solutionEnergy_exchange] using hh.1,
    hh.2.2.1,hh.2.1,hh.2.2.2⟩

end PlanarArxiv.Concentration
