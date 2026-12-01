import PaperEnergyCutoff
import PaperFiniteSuperlevelSourceZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The previously verified actual Green representation and cutoff estimates
work at any source normalization; no energy normalization is built into this result. -/
theorem scaled_solution_atomic_green_values (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q t : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n) (ht : ∀n,0 ≤ t n)
    (Z : ∀n,Solution D (p n) (q n))
    (μ : FiniteMeasure (closure D.region))
    (hweak : Tendsto (fun n=>Real.toNNReal (t n) • domainPowerClosureFinite D (Z n).v
      (Z n).continuous_v (p n) (hp n)) atTop (𝓝 μ))
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (c : closure D.region→ℝ) (hc : ∀a∈F,0 ≤ c a)
    (hμ : (μ:Measure (closure D.region))=∑a∈F,ENNReal.ofReal (c a) • Measure.dirac a)
    (hsmall : ∀K:Set Plane,IsCompact K→K⊆closure D.region→
      (∀a∈F,(a:Plane)∉K)→∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
        t n*((Z n).v x)^(p n) ≤ ε)
    {S:Set Plane} (hS:IsCompact S) (hSD:S⊆closure D.region)
    (hSF:∀a∈F,(a:Plane)∉S) :
    ∀ε>0,∀ᶠn in atTop,∀x∈S,
      |t n*(Z n).u x-∑a∈F,c a*Perron.green D hg x a|<ε := by
  obtain ⟨U,hU,hUF,χ,hχone,hχs,hsep,hχb⟩ := finite_atom_cutoff D F hF hS hSF
  apply actual_full_green_values D hg hS hSD χ χ.continuous hχs hsep
    (fun y _=>hχb y) p q t hp hq ht Z μ hweak F c hc hμ (fun a ha=>hχone (hUF a ha))
  let K := closure D.region\U
  have hK : IsCompact K := D.compact.diff hU
  have hKF : ∀a∈F,(a:Plane)∉K := fun a ha hx=>hx.2 (hUF a ha)
  intro ε hε
  filter_upwards [hsmall K hK sdiff_subset hKF ε hε] with n hn y hy hχy
  apply hn y
  refine ⟨⟨subset_closure hy,?_⟩,hy⟩
  intro hyU
  exact hχy (hχone hyU)

theorem finite_superlevel_opposite_values_zero (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu : ∀n,∀x∈D.region,(Z n).u x ≤ M) (hv : ∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hfinite : FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v))
    {K:Set Plane} (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :
    ∀ε>0,∀ᶠn in atTop,∀x∈K,|(Z n).u x|<ε := by
  classical
  have hweak := finite_superlevel_source_weak_zero D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite
  have hh := scaled_solution_atomic_green_values D hg p q (fun _=>1) hp hq (fun _=>zero_le_one)
    Z 0 (by simpa only [Real.toNNReal_one,one_smul] using hweak) F hF (fun _=>0)
    (fun _ _=>le_rfl) (by simp) (by
      intro L hL hLD hLF ε hε
      have hLS : L⊆closure D.region\(F.image Subtype.val:Set Plane) := by
        intro x hx
        refine ⟨hLD hx,?_⟩
        intro hxf
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hxf
        exact hLF a ha (he.symm ▸ hx)
      filter_upwards [finite_superlevel_source_decay hfinite hv
        (fun n x hx=>(Z n).positive_v x hx |>.le) p hpt hL hLS ε hε] with n hn x hx
      exact (by simpa only [one_mul,abs_of_nonneg (Real.rpow_nonneg ((Z n).positive_v x hx.2).le _)]
        using (hn x hx).le)) hK hKD hKF
  simpa only [one_mul,zero_mul,Finset.sum_const_zero,sub_zero] using hh

theorem finite_superlevel_opposite_condition (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu : ∀n,∀x∈D.region,(Z n).u x ≤ M) (hv : ∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F : Finset (closure D.region)) (hF : ∀a∈F,(a:Plane)∈D.region)
    (hfinite : FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).u) := by
  classical
  intro K hK hKS hne
  have hb (n:ℕ) : BddAbove ((Z n).u '' (K∩D.region)) := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hu n x hx.2
  have hlow (n:ℕ) : 0 ≤ sSup ((Z n).u '' (K∩D.region)) := by
    obtain ⟨x,hx⟩ := hne
    exact ((Z n).positive_u x hx.2).le.trans (le_csSup (hb n) ⟨x,hx,rfl⟩)
  have hzero := finite_superlevel_opposite_values_zero D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite
    hK (fun x hx=>(hKS hx).1) (fun a ha hx=>(hKS hx).2 (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
  have hhalf : ∀ᶠn in atTop,sSup ((Z n).u '' (K∩D.region)) ≤ (1/2:ℝ) := by
    filter_upwards [hzero (1/2) (by norm_num)] with n hn
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact (le_abs_self _).trans (hn x hx.1).le
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlow) hhalf).trans_lt (by norm_num)

end PlanarArxiv.Concentration
