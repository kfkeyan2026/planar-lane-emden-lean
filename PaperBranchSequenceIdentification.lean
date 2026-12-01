import PaperBranchAtomicPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Multicore PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

def sameFields {D:Domain} {p q:ℝ} (Z W:Solution D p q):Prop:=
  EqOn Z.u W.u (closure D.region) ∧ EqOn Z.v W.v (closure D.region)

theorem PeakPattern.comp {D:Domain} {S:Finset Plane} {u:ℕ→Plane→ℝ} {A:ℝ}
    (h:PeakPattern D S u A) {j:ℕ→ℕ} (hj:Tendsto j atTop atTop) :
    PeakPattern D S (u∘j) A := by
  refine ⟨fun K hc hs ε he=>hj.eventually (h.exterior K hc hs ε he),?_,h.maximum.comp hj⟩
  intro a ha
  obtain ⟨x,hx,ht,hA⟩:=h.attained a ha
  exact ⟨x∘j,hj.eventually hx,ht.comp hj,hA.comp hj⟩

/-- Consequence of the nondegenerate identification clause at the fixed,
unordered configuration. The quantifier allows arbitrary prescribed
extractions of the original exponent path. -/
def IdentifiesAt {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q:ℕ→ℝ} (Z W:∀n,Solution D (p n) (q n)) (S:Finset Plane) (k₀ k₁:ℝ) : Prop :=
  ∀(j:ℕ→ℕ),StrictMono j → ∀(hp:∀n,0<p (j n)) (hq:∀n,0<q (j n))
    (Q:QuantizedFiniteCores D hg (p∘j) (q∘j) hp hq (fun n=>Z (j n)) k₀ k₁),
    Q.atoms.points.image Subtype.val=S → ∀ᶠn in atTop,sameFields (Z (j n)) (W (j n))

/-- Along an arbitrary converging-ratio path, actual finite-core extraction
and nondegenerate identification give both separation limits at once. -/
theorem bounded_path_distances {D:Domain} (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ} (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z W:∀n,Solution D (p n) (q n)) {k₀ k₁ k:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    (hk:0<k) (ht:Tendsto (fun n=>q n/p n) atTop (𝓝 k))
    (hE:∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B)
    {S:Finset Plane} (hU:PeakPattern D S (fun n=>(W n).u) (Real.exp (1/(1+k))))
    (hV:PeakPattern D S (fun n=>(W n).v) (Real.exp (k/(1+k))))
    (hid:IdentifiesAt hg Z W S k₀ k₁) (hne:∀n,¬sameFields (Z n) (W n)) :
    Tendsto (fun n=>(componentDistance D (Z n).u (W n).u,componentDistance D (Z n).v (W n).v)) atTop
      (𝓝 (Real.exp (1/(1+k)),Real.exp (k/(1+k)))) := by
  apply tendsto_of_strictMono_further
  intro j hj
  obtain ⟨l,hl,hp,hq,⟨Q⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt Z hk₀ hr hE j hj
  let J:=j∘l
  have hJ:StrictMono J:=hj.comp hl
  have hdiff:Q.atoms.points.image Subtype.val≠S:=by
    intro he
    obtain ⟨n,hn⟩:=(hid J hJ hp hq Q he).exists
    exact hne _ hn
  obtain ⟨u,v⟩:=atomic_both_peak_patterns D hg hconn (hpt.comp hJ.tendsto_atTop) (hqt.comp hJ.tendsto_atTop)
    hk₀ (fun n=>hr (J n)) hk (ht.comp hJ.tendsto_atTop) Q.atoms Q.nonempty
  have hu:=distance_of_distinct_patterns (Real.exp_pos _).le u (hU.comp hJ.tendsto_atTop) hdiff
    (fun n=>(Z (J n)).continuous_u) (fun n=>(W (J n)).continuous_u)
    (fun n _ hx=>nonneg_on_closure D (Z (J n)).positive_u (Z (J n)).boundary_u hx)
    (fun n _ hx=>nonneg_on_closure D (W (J n)).positive_u (W (J n)).boundary_u hx)
  have hv:=distance_of_distinct_patterns (Real.exp_pos _).le v (hV.comp hJ.tendsto_atTop) hdiff
    (fun n=>(Z (J n)).continuous_v) (fun n=>(W (J n)).continuous_v)
    (fun n _ hx=>nonneg_on_closure D (Z (J n)).positive_v (Z (J n)).boundary_v hx)
    (fun n _ hx=>nonneg_on_closure D (W (J n)).positive_v (W (J n)).boundary_v hx)
  exact ⟨l,hl,hu.prodMk_nhds hv⟩

theorem IdentifiesAt.comp {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z W:∀n,Solution D (p n) (q n)} {S:Finset Plane} {k₀ k₁:ℝ}
    (h:IdentifiesAt hg Z W S k₀ k₁) {j:ℕ→ℕ} (hj:StrictMono j) :
    IdentifiesAt hg (fun n=>Z (j n)) (fun n=>W (j n)) S k₀ k₁ :=
  fun l hl hp hq Q he=>h (j∘l) (hj.comp hl) hp hq Q he

end PlanarArxiv.BranchSeparation
