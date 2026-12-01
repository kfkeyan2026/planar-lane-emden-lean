import PaperAnnulusPolygon
import PaperRobinCompactMinima

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary
open RadialPower.Matching
local notation "E" => PlanarPDE.Plane

theorem polygonPotential_differentiable {k:ℕ} [NeZero k] {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {s:ℝ} (hs:s∈Ioo r b):
    DifferentiableAt ℝ (polygonPotential (k:=k) (annulusDomain r b hr hrb) hg) s:=by
  let D:=annulusDomain r b hr hrb
  let x:=fun (i:Fin k) (t:ℝ)=>polygon t i
  have hx (i:Fin k):DifferentiableAt ℝ (x i) s:=by dsimp [x,polygon];fun_prop
  have hR:=(Perron.robin_C1 D hg (polygon_mem hr hs (0:Fin k))).differentiableAt (by norm_num)
  apply (hR.comp s (hx 0)).sub
  apply DifferentiableAt.fun_sum
  intro i hi
  have hn:polygon s (0:Fin k)≠polygon s i:=
    (polygon_injective (hr.trans hs.1)).ne (Finset.mem_erase.mp hi).1.symm
  have hG:=(Perron.green_C1 D hg (polygon_mem hr hs (0:Fin k)) (polygon_mem hr hs i) hn).differentiableAt (by norm_num)
  exact hG.comp s ((hx 0).prodMk (hx i))

theorem polygon_interaction_lower {k:ℕ} [NeZero k] {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x):
    let D:=annulusDomain r b hr hrb
    ∃C:ℝ,∀s∈Ioo r b,Perron.robinValue D hg (polygon s (0:Fin k))-C≤polygonPotential (k:=k) D hg s:=by
  intro D
  let A (j:Fin k):=Real.log (GreenOperator.radius D/(r*‖polygonDirection (0:Fin k)-polygonDirection j‖))/(2*Real.pi)
  refine ⟨∑j∈Finset.univ.erase 0,A j,?_⟩
  intro s hs
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro j hj
  have hne:=(Finset.mem_erase.mp hj).1.symm
  have hn:0<‖polygonDirection (0:Fin k)-polygonDirection j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (directions_injective.ne hne))
  have hpos:=hr.trans hs.1
  have h₁:=polygon_mem hr hs (0:Fin k)
  have h₂:=polygon_mem hr hs j
  have hoff:(polygon s (0:Fin k),polygon s j)∈GreenOperator.offDiagonal D:=⟨h₁,h₂,(polygon_injective hpos).ne hne⟩
  have hh:=(GreenOperator.kernel_bounds D hg h₁ h₂).2
  rw [GreenOperator.K,indicator_of_mem hoff,polygon_dist hpos.le] at hh
  exact hh.trans (div_le_div_of_nonneg_right (Real.log_le_log
    (div_pos (GreenOperator.radius_pos D) (mul_pos hpos hn))
    (div_le_div_of_nonneg_left (GreenOperator.radius_pos D).le (mul_pos hr hn)
      (mul_le_mul_of_nonneg_right hs.1.le hn.le))) (by positivity))

/-- Every polygonal sublevel is trapped strictly between the two boundary
radii. The separation of the vertices and the actual global Green bound
give a single constant even while approaching either boundary. -/
theorem polygon_sublevel_trapped {k:ℕ} [NeZero k] {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (M:ℝ):
    let D:=annulusDomain r b hr hrb
    ∀s∈Ioo r b,polygonPotential (k:=k) D hg s≤M →
    ∃d∈Ioo r s,∃e∈Ioo s b,M<polygonPotential (k:=k) D hg d ∧ M<polygonPotential (k:=k) D hg e:=by
  intro D s hs hval
  obtain ⟨C,hC⟩:=polygon_interaction_lower (k:=k) hr hrb hg
  let K:Set E:={x∈D.region | Perron.robinValue D hg x≤M+C}
  have hK:IsCompact K:=Perron.robinValue_compact_sublevel D hg _
  have ha {t:ℝ} (ht:t∈Ioo r b) (h:polygonPotential (k:=k) D hg t≤M):polygon t (0:Fin k)∈K:=
    ⟨polygon_mem hr ht _,by linarith [hC t ht]⟩
  have hn:K.Nonempty:=⟨_,ha hs hval⟩
  obtain ⟨a,hak,hmin⟩:=hK.exists_isMinOn hn continuous_norm.continuousOn
  obtain ⟨z,hzk,hmax⟩:=hK.exists_isMaxOn hn continuous_norm.continuousOn
  have ham:r<‖a‖:=hak.1.1
  have hzb:‖z‖<b:=hzk.1.2
  have has:‖a‖ ≤ s:=by simpa [polygon_norm (hr.trans hs.1).le] using hmin (ha hs hval)
  have hsz:s≤‖z‖:=by simpa [polygon_norm (hr.trans hs.1).le] using hmax (ha hs hval)
  obtain ⟨d,hd,hda⟩:=exists_between ham
  obtain ⟨e,hze,heb⟩:=exists_between hzb
  have hds:=hda.trans_le has
  have hse:=hsz.trans_lt hze
  refine ⟨d,⟨hd,hds⟩,e,⟨hse,heb⟩,?_,?_⟩
  · by_contra! h
    have h':‖a‖≤‖polygon d (0:Fin k)‖:=hmin (ha ⟨hd,hds.trans hs.2⟩ h)
    rw [polygon_norm (hr.trans hd).le] at h'
    exact hda.not_ge h'
  · by_contra! h
    have h':‖polygon e (0:Fin k)‖≤‖z‖:=hmax (ha ⟨hs.1.trans hse,heb⟩ h)
    rw [polygon_norm (hr.trans (hs.1.trans hse)).le] at h'
    exact hze.not_ge h'

end PlanarArxiv.AnnularGreen
