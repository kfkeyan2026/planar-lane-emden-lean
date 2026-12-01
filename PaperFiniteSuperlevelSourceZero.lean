import PaperFiniteSuperlevelSourceCompactness
import PaperFiniteSuperlevelNoSourceAtom
import PaperKSUniformSources
import PaperCorollary29

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Lemma 5.19's one-sided finite-superlevel hypothesis forces the unscaled
first source measure to vanish. No normalized-energy upper bound is used. -/
theorem finite_superlevel_source_weak_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (p q : ℕ → ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀n,∀x∈D.region,(Z n).u x ≤ M)
    (hv : ∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hfinite : FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    Tendsto (fun n=>domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n))
      atTop (𝓝 0) := by
  classical
  obtain ⟨B,_hB,hbound⟩ := KS.uniform_source_integrals D hg hconn
  apply tendsto_of_strictMono_further
  intro j hj
  have hsource : ∀ᶠn in atTop,
      (1:ℝ)*(∫x in D.region,((Z (j n)).v x)^(p (j n))) ≤ B ∧
      (1:ℝ)*(∫x in D.region,((Z (j n)).u x)^(q (j n))) ≤ B := by
    filter_upwards [(hpt.comp hj.tendsto_atTop).eventually_ge_atTop 2,
      (hqt.comp hj.tendsto_atTop).eventually_ge_atTop 2] with n hpn hqn
    simpa only [one_mul,Function.comp_def] using hbound _ _ hpn hqn (Z (j n))
  obtain ⟨k,hk,α,β,hα,_hβ⟩ := solution_scaled_sources_subsequence D
    (p∘j) (q∘j) (fun _=>1) (fun n=>hp (j n)) (fun n=>hq (j n))
    (fun _=>zero_le_one) (fun n=>Z (j n)) hsource
  simp only [Real.toNNReal_one,one_smul,Function.comp_def] at hα
  have hsupport : (α:Measure (closure D.region)).support⊆(F:Set (closure D.region)) := by
    apply scaled_source_limit_support_finite D (fun n=>(Z (j (k n))).v)
      (fun n=>(Z (j (k n))).continuous_v) (fun n=>(Z (j (k n))).positive_v)
      (fun n=>p (j (k n))) (fun _=>1) (fun n=>hp (j (k n))) (fun _=>zero_le_one)
      (by simpa only [Real.toNNReal_one,one_smul] using hα) F
    intro K hK hKD hKF ε hε
    have hKS : K⊆closure D.region\(F.image Subtype.val:Set Plane) := by
      intro x hx
      refine ⟨hKD hx,?_⟩
      intro hxf
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hxf
      exact hKF a ha (he.symm ▸ hx)
    have hdec := finite_superlevel_source_decay hfinite hv
      (fun n x hx=>(Z n).positive_v x hx |>.le) p hpt hK hKS ε hε
    filter_upwards [(hj.comp hk).tendsto_atTop.eventually hdec] with n hn x hx
    simpa only [Function.comp_def,one_mul,abs_of_nonneg (Real.rpow_nonneg ((Z (j (k n))).positive_v x hx.2).le _)]
      using (hn x hx).le
  have hzero := bounded_solution_finite_source_limit_zero D hg
    (fun n=>p (j (k n))) (fun n=>q (j (k n))) (fun n=>hp (j (k n))) (fun n=>hq (j (k n)))
    (fun n=>Z (j (k n))) hM (fun n=>hu (j (k n))) hα F hF hsupport
  exact ⟨k,hk,by simpa only [hzero] using hα⟩

theorem finite_superlevel_source_integral_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (p q : ℕ → ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀n,∀x∈D.region,(Z n).u x ≤ M)
    (hv : ∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hfinite : FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    Tendsto (fun n=>∫x in D.region,((Z n).v x)^(p n)) atTop (𝓝 0) := by
  have hw := finite_superlevel_source_weak_zero D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite
  have ht := scaled_source_total_mass_tendsto D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) p (fun _=>1) hp (fun _=>zero_le_one)
    (by simpa only [Real.toNNReal_one,one_smul] using hw)
  simpa using ht

end PlanarArxiv.Concentration
