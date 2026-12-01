import PaperIdentificationGreenCorePartition
import PaperIdentificationScalarBounds
import PaperClassicalGreenIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator
local notation "Plane" => PlanarPDE.Plane

theorem normalized_potential_finite_row {ι:Type*} [DecidableEq ι] (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {f:Plane→ℝ} (hf:ContinuousOn f (closure D.region)) {x:Plane} (hx:x∈D.region)
    (F:Finset ι) (ξ:ι→Plane) (R:ℝ)
    (hinside:∀j∈F,ball (ξ j) R⊆D.region)
    (hsep:∀j∈F,∀k∈F,j≠k→Disjoint (ball (ξ j) R) (ball (ξ k) R))
    (i:ι) (hi:i∈F) (A:ι→ℝ) (hA:∀j∈F,A j≠0) (t:ℝ) :
    (t/A i)*potential D hg f x=
      (t/A i)*(∫z in ball (ξ i) R,Perron.green D hg x z*f z)+
      (∑j∈F.erase i,(A j/A i)*((t/A j)*(∫z in ball (ξ j) R,Perron.green D hg x z*f z)))+
      (t/A i)*(∫z in D.region\⋃j∈F,ball (ξ j) R,Perron.green D hg x z*f z) := by
  have he:=(actual_green_finite_core_partition D hg hf hx F ξ R hinside hsep).2.2
  rw [he,←Finset.add_sum_erase F _ hi,mul_add,mul_add,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjF: j∈F := (Finset.mem_erase.mp hj).2
  field_simp [hA i hi,hA j hjF]

/-- The original two PDEs give both exact center rows for the same moving
cores. The second central correction is exactly zero because B=v(xi). -/
theorem MulticoreEntry.actual_center_green_rows {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,0<p n) (hq:∀n,0<q n) (hρ:0<ρ)
    (hball:∀a∈F,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈F,∀b∈F,b≠a→Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    {r:ℝ} (hr:0<r) (hrρ:2*r≤ρ) :
    ∀ᶠn in atTop,∀a∈F,
      q n+peakNormalizedU Z (ξ a) n 0=
        (q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))+
        (∑b∈F.erase a,(peakA Z (ξ b) n/peakA Z (ξ a) n)*
          ((q n/peakA Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).v z)^(p n))))+
        (q n/peakA Z (ξ a) n)*(∫z in D.region\⋃b∈F,ball (ξ b n) (2*r),
          Perron.green D hg (ξ a n) z*((Z n).v z)^(p n)) ∧
      p n=
        (p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))+
        (∑b∈F.erase a,(peakB Z (ξ b) n/peakB Z (ξ a) n)*
          ((p n/peakB Z (ξ b) n)*(∫z in ball (ξ b n) (2*r),Perron.green D hg (ξ a n) z*((Z n).u z)^(q n))))+
        (p n/peakB Z (ξ a) n)*(∫z in D.region\⋃b∈F,ball (ξ b n) (2*r),
          Perron.green D hg (ξ a n) z*((Z n).u z)^(q n)) := by
  classical
  have hc:∀a:{a // a∈F},∀ᶠn in atTop,ξ a n∈ball (a:Plane) ρ:=
    fun a=>(H.centers a a.property).eventually (ball_mem_nhds _ hρ)
  have hn:∀a:{a // a∈F},∀ᶠn in atTop,0<peakA Z (ξ a) n ∧ 0<peakB Z (ξ a) n:=by
    intro a
    filter_upwards [H.normalization a a.property] with n hn
    exact ⟨hn.1,hn.2.1⟩
  filter_upwards [Filter.eventually_all.mpr hc,Filter.eventually_all.mpr hn] with n hc hn a ha
  have hsub (b:closure D.region) (hb:b∈F):closedBall (ξ b n) (2*r)⊆closedBall (b:Plane) (8*ρ):=by
    intro z hz
    have h1:=mem_closedBall.mp hz
    have h2:=mem_ball.mp (hc ⟨b,hb⟩)
    have ht:=dist_triangle z (ξ b n) (b:Plane)
    exact mem_closedBall.mpr (by linarith)
  have hin (b:closure D.region) (hb:b∈F):ball (ξ b n) (2*r)⊆D.region:=
    (ball_subset_closedBall.trans (hsub b hb)).trans (hball b hb)
  have hs (b:closure D.region) (hb:b∈F) (c:closure D.region) (hc':c∈F) (hne:b≠c):
      Disjoint (ball (ξ b n) (2*r)) (ball (ξ c n) (2*r)):=
    (hsep b hb c hc' (Ne.symm hne)).mono (ball_subset_closedBall.trans (hsub b hb))
      (ball_subset_closedBall.trans (hsub c hc'))
  have hx:=hin a ha (mem_ball_self (by positivity : 0<2*r))
  have hU:=normalized_potential_finite_row D hg
    ((Z n).continuous_v.rpow_const (fun _ _=>Or.inr (hp n).le)) hx F (fun b=>ξ b n) (2*r)
    hin hs a ha (fun b=>peakA Z (ξ b) n) (fun b hb=>(hn ⟨b,hb⟩).1.ne') (q n)
  have hV:=normalized_potential_finite_row D hg
    ((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (hq n).le)) hx F (fun b=>ξ b n) (2*r)
    hin hs a ha (fun b=>peakB Z (ξ b) n) (fun b hb=>(hn ⟨b,hb⟩).2.ne') (p n)
  have hsol:=solution_green_identity D hg (hp n) (hq n) (Z n)
  rw [←hsol.1 (subset_closure hx)] at hU
  rw [←hsol.2 (subset_closure hx)] at hV
  constructor
  · convert hU using 1
    simp only [peakNormalizedU,smul_zero,add_zero]
    ring
  · convert hV using 1
    change p n=(p n/peakB Z (ξ a) n)*peakB Z (ξ a) n
    rw [div_mul_cancel₀ _ (hn ⟨a,ha⟩).2.ne']

end PlanarArxiv.Multicore
