import PaperAnnulusMatchingSymmetry
import PaperAnnulusCriticalRadius
import PaperGreenStrictPositive
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane
private abbrev J:=Complex.orthonormalBasisOneI.repr

def polygonDirection {k:ℕ} [NeZero k] (i:Fin k):E:=
  J (ZMod.stdAddChar (ZMod.finEquiv k i))

def polygon {k:ℕ} [NeZero k] (s:ℝ) (i:Fin k):E:=s • polygonDirection i

theorem direction_norm {k:ℕ} [NeZero k] (i:Fin k):‖polygonDirection i‖=1:=by
  simp [polygonDirection,ZMod.stdAddChar_apply]

theorem directions_injective {k:ℕ} [NeZero k]:Function.Injective (@polygonDirection k _):=
  J.injective.comp (ZMod.injective_stdAddChar.comp (ZMod.finEquiv k).injective)

theorem polygon_norm {k:ℕ} [NeZero k] {s:ℝ} (hs:0 ≤ s) (i:Fin k):‖polygon s i‖=s:=by
  simp [polygon,norm_smul,abs_of_nonneg hs,direction_norm]

theorem polygon_dist {k:ℕ} [NeZero k] {s:ℝ} (hs:0 ≤ s) (i j:Fin k):
    ‖polygon s i-polygon s j‖=s*‖polygonDirection i-polygonDirection j‖:=by
  rw [polygon,polygon,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]

theorem polygon_injective {k:ℕ} [NeZero k] {s:ℝ} (hs:0 < s):Function.Injective (@polygon k _ s):=by
  intro i j h
  apply directions_injective
  have hh:=polygon_dist hs.le i j
  rw [h,sub_self,norm_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hs.ne'))

theorem polygon_mem {k:ℕ} [NeZero k] {r b s:ℝ} (hr:0<r) (hs:s∈Ioo r b) (i:Fin k):
    polygon s i∈annulus r b:=by
  change r<‖polygon s i‖ ∧ ‖polygon s i‖<b
  rwa [polygon_norm (hr.trans hs.1).le]

def polygonRotation {k:ℕ} [NeZero k] (a:Fin k):E≃ₗᵢ[ℝ]E:=
  (J.symm.trans (rotation (ZMod.toCircle (ZMod.finEquiv k a)))).trans J

theorem polygon_translate {k:ℕ} [NeZero k] (s:ℝ) (a i:Fin k):
    polygonRotation a (polygon s i)=polygon s (a+i):=by
  simp [polygon,polygonDirection,polygonRotation,rotation_apply,ZMod.stdAddChar_apply,AddChar.map_add_eq_mul]

def polygonPotential {k:ℕ} [NeZero k] (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (s:ℝ):ℝ:=
  configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (@polygon k _ s) 0

theorem polygon_energy_eq {k:ℕ} [NeZero k] {r b s:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (hs:s∈Ioo r b):
    let D:=annulusDomain r b hr hrb
    interactionEnergy (Perron.robinValue D hg) (Perron.green D hg) (@polygon k _ s)=
      k*polygonPotential (k:=k) D hg s:=by
  intro D
  have heq (i:Fin k):configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (polygon s) i=
      polygonPotential (k:=k) D hg s:=by
    let e:=polygonRotation i
    let σ:=Equiv.addLeft i
    have he (x:E):x∈D.region ↔ e x∈D.region:=by
      change (r<‖x‖ ∧ ‖x‖<b) ↔ r<‖e x‖ ∧ ‖e x‖<b
      rw [e.norm_map]
    have hrot (j:Fin k):e (polygon s j)=polygon s (σ j):=polygon_translate s i j
    have h0:e (polygon s (0:Fin k))=polygon s i:=by simpa [σ] using hrot 0
    have hR:=robin_isometry D hg e he (polygon_mem hr hs (0:Fin k))
    rw [h0] at hR
    have hG (j:Fin k):Perron.green D hg (polygon s i) (polygon s (σ j))=
        Perron.green D hg (polygon s (0:Fin k)) (polygon s j):=by
      rw [←h0,←hrot]
      exact green_isometry D hg e he (polygon_mem hr hs j) (subset_closure (polygon_mem hr hs 0))
    unfold polygonPotential configurationPhi
    rw [hR]
    congr 1
    have h:=erase_sum_perm σ 0 (fun j=>Perron.green D hg (polygon s i) (polygon s j))
    simp only [hG] at h
    simpa [σ] using h.symm
  unfold interactionEnergy
  simp [heq]

theorem polygon_strict_improvement {k:ℕ} [NeZero k] (hk:2≤k) {r b s:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (hs:s∈Ioo r b):
    polygonPotential (k:=k) (annulusDomain r b hr hrb) hg s<radialRobin hr hrb hg s:=by
  let D:=annulusDomain r b hr hrb
  have hpos {j:Fin k} (hj:j≠0):0<Perron.green D hg (polygon s (0:Fin k)) (polygon s j):=
    Perron.green_strict_positive D hg (annulus_preconnected hr) (polygon_mem hr hs j) (polygon_mem hr hs 0)
      (fun h=>hj ((polygon_injective (hr.trans hs.1)) h).symm)
  let j:Fin k:=⟨1,by omega⟩
  have hj:j≠0:=by intro he;have h:=congrArg Fin.val he; simp [j] at h
  have hsum:=Finset.sum_pos' (s:=Finset.univ.erase (0:Fin k))
    (fun j hj=>(hpos (Finset.mem_erase.mp hj).1).le)
    ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,hpos hj⟩
  have hR:=robin_eq_logRadius hr hrb hg (polygon_mem hr hs (0:Fin k))
  rw [polygon_norm (hr.trans hs.1).le] at hR
  change Perron.robinValue D hg _-_ < _
  change Perron.robinValue D hg _=radialRobin hr hrb hg s at hR
  linarith

end PlanarArxiv.AnnularGreen
