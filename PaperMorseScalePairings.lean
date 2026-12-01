import PaperMorseCoordinateInertia
import PaperMorseTranslationGram
import LinearCompactDiagonal

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.MorseDirections

variable {ι:Type*} [Fintype ι]

/-- Relative cell radii have positive simultaneous limits on a single
subsequence, including when the matching offsets themselves move. -/
theorem common_relative_cell_scales (L:ℕ→ℝ) (ell:ℕ→ι→ℝ) {H:ℝ} (hH:∀n i,|ell n i|≤H):
    ∃φ:ℕ→ℕ,StrictMono φ ∧ ∃d:ι→ℝ,(∀i,0<d i) ∧ ∀i,
      Tendsto (fun n=>Real.exp (-(L (φ n)+ell (φ n) i))/Real.exp (-L (φ n))) atTop (𝓝 (d i)):=by
  have hcomp:IsCompact {x:ι→ℝ | ∀i,x i∈Icc (-H) H}:=isCompact_pi_infinite fun _=>isCompact_Icc
  obtain ⟨z,_,φ,hφ,hlim⟩:=hcomp.tendsto_subseq (x:=ell) (fun n i=>abs_le.mp (hH n i))
  refine ⟨φ,hφ,fun i=>Real.exp (-z i),fun _=>Real.exp_pos _,?_⟩
  intro i
  have h:=(Real.continuous_exp.tendsto _).comp (((continuous_apply i).tendsto z).comp hlim).neg
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply,neg_add,Real.exp_add]
  field_simp

/-- Divide the exact finite-exponent identity by the common scale squared.
The sign of the spectral shift is transferred to the original Hessian
through the actual individual-to-common scale ratios. -/
theorem rescale_physical_pairings [DecidableEq ι]
    (H:(ι→ℝ)→ₗ[ℝ](ι→ℝ)) (hH:Function.Surjective H) (α d:ι→ℝ) (hα:α≠0) (hd:∀i,0<d i)
    (p eps lam:ℕ→ℝ) (δ:ℕ→ι→ℝ) (heps:∀n,0<eps n) (hδ:∀n i,0<δ n i)
    (hdt:∀i,Tendsto (fun n=>δ n i/eps n) atTop (𝓝 (d i)))
    (hneg:∀ᶠn in atTop,lam n≤1) (I Q:ℕ→ι→ℝ) (dc:ℕ→ι→ι→ℝ)
    {Ca Cm Cq:ℝ} (hCa:Ca≠0) (hpos:0<2/Ca*(Cm*Cq))
    (hI:∀i,Tendsto (fun n=>p n*δ n i*I n i) atTop (𝓝 (Ca*α i)))
    (hQ:∀j,Tendsto (fun n=>Q n j) atTop (𝓝 (Cq*α j)))
    (hc:∀i j,Tendsto (fun n=>p n/δ n j*dc n i j) atTop (𝓝 (Cm*H (Pi.single i 1) j)))
    (he:∀n i,(lam n-1)*I n i=2*∑j,dc n i j*Q n j):
    ∃s<0,Tendsto (fun n=>(lam n-1)/(eps n)^2) atTop (𝓝 s) ∧ ∀v:ι→ℝ,
      s*corePair (fun i=>α i/d i) v=(2/Ca*(Cm*Cq))*corePair (H v) (coreScale d α):=by
  let a:=fun i n=>(p n*δ n i*I n i)/Ca/(δ n i/eps n)
  let b:=fun i n=>2/Ca*(∑j,(δ n j/eps n)*(p n/δ n j*dc n i j)*Q n j)
  refine spectral_limit_of_coordinate_tests H hH d α hd hα (fun n=>(lam n-1)/(eps n)^2)
    ?_ a b hpos ?_ ?_ ?_
  · filter_upwards [hneg] with n hn using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sq_nonneg _)
  · intro i
    filter_upwards with n
    have hprod:∀j,(δ n j/eps n)*(p n/δ n j*dc n i j)*Q n j=
        (p n/eps n)*(dc n i j*Q n j):=by
      intro j;field_simp [(hδ n j).ne']
    simp only [a,b,hprod,←Finset.mul_sum]
    have hn:=he n i
    field_simp [(heps n).ne',(hδ n i).ne',hCa]
    linear_combination p n*hn
  · intro i
    have h:=((hI i).div_const Ca).div (hdt i) (hd i).ne'
    change Tendsto (a i) atTop (𝓝 ((Ca*α i)/Ca/d i)) at h
    simpa only [mul_div_cancel_left₀ _ hCa] using h
  · intro i
    have hsum:Tendsto (fun n=>∑j,(δ n j/eps n)*(p n/δ n j*dc n i j)*Q n j) atTop
        (𝓝 (∑j,d j*(Cm*H (Pi.single i 1) j)*(Cq*α j))):=by
      apply tendsto_finsetSum
      intro j _;exact ((hdt j).mul (hc i j)).mul (hQ j)
    have heq:(∑j,d j*(Cm*H (Pi.single i 1) j)*(Cq*α j))=
        (Cm*Cq)*corePair (H (Pi.single i 1)) (coreScale d α):=by
      simp only [corePair,coreScale,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _=>by ring
    rw [heq] at hsum
    simpa only [b,mul_assoc] using hsum.const_mul (2/Ca)

end PlanarArxiv.MorseDirections
