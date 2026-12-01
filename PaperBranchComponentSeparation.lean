import PaperLemma519
import PaperMulticorePeakBounds

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open PlanarArxiv.Concentration PlanarArxiv.Multicore
local notation "Plane" => PlanarPDE.Plane

def componentDistance (D:Domain) (u v:Plane→ℝ) : ℝ := peak D (fun x=>|u x-v x|)

def VanishesOff (D:Domain) (S:Finset Plane) (u:ℕ→Plane→ℝ) : Prop :=
  ∀K:Set Plane,IsCompact K→K⊆closure D.region\(S:Set Plane)→
    ∀ε>0,∀ᶠn in atTop,∀x∈K,|u n x|<ε

theorem VanishesOff.along {D:Domain} {S:Finset Plane} {u:ℕ→Plane→ℝ}
    (h:VanishesOff D S u) {x:ℕ→Plane} {a:Plane} (ha:a∉S)
    (hx:∀ᶠn in atTop,x n∈closure D.region) (ht:Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n=>u n (x n)) atTop (𝓝 0) := by
  obtain ⟨r,hr,hrS⟩:=Metric.nhds_basis_closedBall.mem_iff.mp
    (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (show a∈(S:Set Plane)ᶜ from ha))
  let K:=closure D.region∩closedBall a r
  have hK:IsCompact K:=D.compact.inter_right isClosed_closedBall
  have hsub:K⊆closure D.region\(S:Set Plane):=fun y hy=>⟨hy.1,hrS hy.2⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx,ht.eventually (closedBall_mem_nhds a hr),h K hK hsub ε hε] with n hn hnr hnK
  simpa only [Real.dist_eq,sub_zero] using hnK (x n) ⟨hn,hnr⟩

theorem componentDistance_point {D:Domain} {u v:Plane→ℝ}
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    {x:Plane} (hx:x∈closure D.region) : |u x-v x|≤componentDistance D u v :=
  le_peak D (hu.sub hv).abs hx

theorem componentDistance_upper {D:Domain} {u v:Plane→ℝ}
    (hu:ContinuousOn u (closure D.region)) (hv:ContinuousOn v (closure D.region))
    (hup:∀x∈closure D.region,0≤u x) (hvp:∀x∈closure D.region,0≤v x) :
    componentDistance D u v ≤ max (peak D u) (peak D v) := by
  obtain ⟨x,hx,he,_⟩:=peak_attained D (hu.sub hv).abs
  change |u x-v x|=peak D (fun y=>|u y-v y|) at he
  change peak D (fun x=>|u x-v x|) ≤ _
  rw [←he]
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_self _ (hvp x hx)).trans ((le_peak D hu hx).trans (le_max_left _ _))
  · exact (sub_le_self _ (hup x hx)).trans ((le_peak D hv hx).trans (le_max_right _ _))

theorem componentDistance_tendsto_of_unshared_peak {D:Domain}
    {u v:ℕ→Plane→ℝ} {A:ℝ} (hA:0≤A)
    (hu:∀n,ContinuousOn (u n) (closure D.region)) (hv:∀n,ContinuousOn (v n) (closure D.region))
    (hup:∀n x,x∈closure D.region→0≤u n x) (hvp:∀n x,x∈closure D.region→0≤v n x)
    (hU:Tendsto (fun n=>peak D (u n)) atTop (𝓝 A)) (hV:Tendsto (fun n=>peak D (v n)) atTop (𝓝 A))
    {x:ℕ→Plane} (hx:∀ᶠn in atTop,x n∈closure D.region)
    (hp:Tendsto (fun n=>u n (x n)) atTop (𝓝 A)) (hz:Tendsto (fun n=>v n (x n)) atTop (𝓝 0)) :
    Tendsto (fun n=>componentDistance D (u n) (v n)) atTop (𝓝 A) := by
  have hl:= (hp.sub hz).abs
  rw [sub_zero,abs_of_nonneg hA] at hl
  have hh:=hU.max hV
  rw [max_self] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · exact hx.mono (fun n hn=>componentDistance_point (hu n) (hv n) hn)
  · exact Eventually.of_forall (fun n=>componentDistance_upper (hu n) (hv n) (hup n) (hvp n))

theorem finiteSuperlevel_of_componentDistance {D:Domain} {S:Finset Plane}
    {u v:ℕ→Plane→ℝ} (hu:∀n,ContinuousOn (u n) (closure D.region))
    (hv:∀n,ContinuousOn (v n) (closure D.region)) (hup:∀n x,x∈D.region→0≤u n x)
    (hout:VanishesOff D S v) {d:ℝ} (hd:d<1)
    (hdist:∀ᶠn in atTop,componentDistance D (u n) (v n)≤d) :
    FiniteSuperlevelBelowOne D.region S u := by
  intro K hK hKS hne
  let ε:ℝ:=(1-d)/2
  have hε:0<ε:=by dsimp [ε]; linarith
  have hlow (n:ℕ):0 ≤ sSup (u n '' (K∩D.region)):=by
    obtain ⟨x,hx⟩:=hne
    have hb:BddAbove (u n '' (K∩D.region)):=by
      refine ⟨peak D (u n),?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact le_peak D (hu n) (subset_closure hy.2)
    exact (hup n x hx.2).trans (le_csSup hb ⟨x,hx,rfl⟩)
  have hh:∀ᶠn in atTop,sSup (u n '' (K∩D.region))≤d+ε:=by
    filter_upwards [hdist,hout K hK hKS ε hε] with n hn hno
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx,rfl⟩
    have h1: u n x-v n x≤d:=(le_abs_self _).trans
      ((componentDistance_point (hu n) (hv n) (subset_closure hx.2)).trans hn)
    have h2: v n x<ε:=(le_abs_self _).trans_lt (hno x hx.1)
    linarith
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hlow) hh).trans_lt (by dsimp [ε]; linarith)

theorem energy_bound_of_one_close_component (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    {p q:ℕ→ℝ} (hp:∀n,0<p n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀) (hr:∀n,q n/p n∈Icc k₀ k₁)
    {d:ℝ} (hd:d<1) {S:Finset Plane} (hS:∀a∈S,a∈D.region)
    (b₁ b₂:ℕ→Plane→ℝ) (hb₁:∀n,ContinuousOn (b₁ n) (closure D.region))
    (hb₂:∀n,ContinuousOn (b₂ n) (closure D.region)) (ho₁:VanishesOff D S b₁) (ho₂:VanishesOff D S b₂)
    (hclose:(∀ᶠn in atTop,componentDistance D (Z n).u (b₁ n)≤d) ∨
      (∀ᶠn in atTop,componentDistance D (Z n).v (b₂ n)≤d)) :
    ∃B>0,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B := by
  obtain ⟨C,_hC,hC⟩:=comparable_sequence_peaks_bounded D hg hconn p q hp hpt hqt Z hk₀ hr
  have hbounded:atTop.IsBoundedUnder (·≤·) (fun n=>peak D (Z n).u+peak D (Z n).v):=
    ⟨C+C,hC.mono (fun _ h=>add_le_add h.1 h.2)⟩
  obtain ⟨M,hM⟩:=hbounded.bddAbove_range
  apply lemma_5_19 D hg hconn p q hpt hqt Z ⟨M,fun n=>hM (mem_range_self n)⟩ S hS
  rcases hclose with h|h
  · exact Or.inl (finiteSuperlevel_of_componentDistance (fun n=>(Z n).continuous_u) hb₁
      (fun n x hx=>((Z n).positive_u x hx).le) ho₁ hd h)
  · exact Or.inr (finiteSuperlevel_of_componentDistance (fun n=>(Z n).continuous_v) hb₂
      (fun n x hx=>((Z n).positive_v x hx).le) ho₂ hd h)

end PlanarArxiv.BranchSeparation
