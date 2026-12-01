import PaperBranchComponentSeparation

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.BranchSeparation

structure PeakPattern (D:Domain) (S:Finset Plane) (u:ℕ→Plane→ℝ) (A:ℝ) : Prop where
  exterior : VanishesOff D S u
  attained : ∀a∈S,∃x:ℕ→Plane,(∀ᶠn in atTop,x n∈closure D.region) ∧
    Tendsto x atTop (𝓝 a) ∧ Tendsto (fun n=>u n (x n)) atTop (𝓝 A)
  maximum : Tendsto (fun n=>peak D (u n)) atTop (𝓝 A)

theorem peakPattern_of_ball_maxima (D:Domain) {ι:Type*} [Fintype ι] [Nonempty ι]
    (a:ι→Plane) (S:Finset Plane) (hS:(S:Set Plane)=range a) (u:ℕ→Plane→ℝ)
    (hu:∀n,ContinuousOn (u n) (closure D.region)) {r A:ℝ} (hr:0<r) (hA:0<A)
    (hout:VanishesOff D S u) (x:ι→ℕ→Plane)
    (hx:∀i,∀ᶠn in atTop,x i n∈closure D.region)
    (hxt:∀i,Tendsto (x i) atTop (𝓝 (a i))) (hut:∀i,Tendsto (fun n=>u n (x i n)) atTop (𝓝 A))
    (hmax:∀i,∀ᶠn in atTop,IsMaxOn (u n) (closedBall (a i) r) (x i n)) :
    PeakPattern D S u A := by
  classical
  refine ⟨hout,?_,?_⟩
  · intro y hy
    obtain ⟨i,rfl⟩:=hS ▸ (show y∈(S:Set Plane) from hy)
    exact ⟨x i,hx i,hxt i,hut i⟩
  let K:=closure D.region∩(⋃i,ball (a i) r)ᶜ
  have hK:IsCompact K:=D.compact.inter_right (isOpen_iUnion (fun _=>isOpen_ball)).isClosed_compl
  have hsub:K⊆closure D.region\(S:Set Plane):=by
    rintro y ⟨hy,hn⟩
    refine ⟨hy,?_⟩
    rw [hS]
    rintro ⟨i,rfl⟩
    exact hn (mem_iUnion.mpr ⟨i,mem_ball_self hr⟩)
  let i₀:ι:=Classical.arbitrary ι
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hupp (i:ι):∀ᶠn in atTop,u n (x i n)<A+ε:=(hut i).eventually_lt_const (lt_add_of_pos_right A hε)
  have hlow:∀ᶠn in atTop,A-ε<u n (x i₀ n):=(hut i₀).eventually_const_lt (sub_lt_self A hε)
  filter_upwards [hx i₀,hlow,Filter.eventually_all.mpr hupp,Filter.eventually_all.mpr hmax,hout K hK hsub A hA] with n hn hlo hhi hm ho
  obtain ⟨y,hy,he,_⟩:=peak_attained D (hu n)
  have hup:peak D (u n)<A+ε:=by
    rw [←he]
    by_cases hmem:y∈⋃i,ball (a i) r
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hmem
      exact (hm i (ball_subset_closedBall hi)).trans_lt (hhi i)
    · exact ((le_abs_self _).trans_lt (ho y ⟨hy,hmem⟩)).trans (lt_add_of_pos_right A hε)
  have hl:=hlo.trans_le (le_peak D (hu n) hn)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem componentDistance_comm (D:Domain) (u v:Plane→ℝ) :
    componentDistance D u v=componentDistance D v u := by
  unfold componentDistance
  congr 1
  funext x
  exact abs_sub_comm _ _

theorem distance_of_distinct_patterns {D:Domain} {S T:Finset Plane} {u v:ℕ→Plane→ℝ}
    {A:ℝ} (hA:0≤A) (hS:PeakPattern D S u A) (hT:PeakPattern D T v A) (hne:S≠T)
    (hu:∀n,ContinuousOn (u n) (closure D.region)) (hv:∀n,ContinuousOn (v n) (closure D.region))
    (hup:∀n x,x∈closure D.region→0≤u n x) (hvp:∀n x,x∈closure D.region→0≤v n x) :
    Tendsto (fun n=>componentDistance D (u n) (v n)) atTop (𝓝 A) := by
  classical
  by_cases hst:S⊆T
  · have hts:¬T⊆S:=fun h=>hne (Finset.Subset.antisymm hst h)
    obtain ⟨a,ha,haS⟩:=Finset.not_subset.mp hts
    obtain ⟨x,hx,ht,hvA⟩:=hT.attained a ha
    have h:=componentDistance_tendsto_of_unshared_peak hA hv hu hvp hup hT.maximum hS.maximum hx hvA
      (hS.exterior.along haS hx ht)
    simpa only [componentDistance_comm D (v _) (u _)] using h
  · obtain ⟨a,ha,haT⟩:=Finset.not_subset.mp hst
    obtain ⟨x,hx,ht,huA⟩:=hS.attained a ha
    exact componentDistance_tendsto_of_unshared_peak hA hu hv hup hvp hS.maximum hT.maximum hx huA
      (hT.exterior.along haT hx ht)

end PlanarArxiv.BranchSeparation
