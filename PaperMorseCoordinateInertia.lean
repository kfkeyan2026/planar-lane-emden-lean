import PaperMorseNegativeGramLimit
import PaperMorseTranslationInertia

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace PlanarArxiv.MorseDirections

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def corePair (x y:ι→ℝ):ℝ:=∑i,x i*y i
def coreScale (d x:ι→ℝ):ι→ℝ:=fun i=>d i*x i

omit [DecidableEq ι] in
theorem corePair_self_pos {x:ι→ℝ} (hx:x≠0):0<corePair x x:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _=>mul_self_nonneg (x j)) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem corePair_matrix_columns (H:(ι→ℝ)→ₗ[ℝ](ι→ℝ)) (v w:ι→ℝ):
    ∑i,v i*corePair (H (Pi.single i 1)) w=corePair (H v) w:=by
  classical
  have he:v=∑i,v i • Pi.single i (1:ℝ):=by ext j;simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he]
  simp only [corePair,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The physical tests are available one coordinate at a time. Their
limits determine a common strictly negative spectral parameter and
the full interaction-Hessian equation on the native coordinate space. -/
theorem spectral_limit_of_coordinate_tests (H:(ι→ℝ)→ₗ[ℝ](ι→ℝ)) (hsur:Function.Surjective H)
    (d α:ι→ℝ) (hd:∀i,0<d i) (hα:α≠0) (r:ℕ→ℝ) (hr:∀ᶠn in atTop,r n≤0)
    (a b:ι→ℕ→ℝ) {c:ℝ} (hc:0<c) (he:∀i,∀ᶠn in atTop,r n*a i n=b i n)
    (ha:∀i,Tendsto (a i) atTop (𝓝 (α i/d i)))
    (hb:∀i,Tendsto (b i) atTop (𝓝 (c*corePair (H (Pi.single i 1)) (coreScale d α)))):
    ∃s<0,Tendsto r atTop (𝓝 s) ∧ ∀v:ι→ℝ,
      s*corePair (fun i=>α i/d i) v=c*corePair (H v) (coreScale d α):=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hα
  have hi₀:α i/d i≠0:=div_ne_zero hi (hd i).ne'
  let s:=c*corePair (H (Pi.single i 1)) (coreScale d α)/(α i/d i)
  have ht:Tendsto r atTop (𝓝 s):=by
    apply ((hb i).div (ha i) hi₀).congr'
    filter_upwards [he i,(ha i).eventually_ne hi₀] with n hn hn'
    exact (div_eq_iff hn').mpr hn.symm
  have hrow (j:ι):s*(α j/d j)=c*corePair (H (Pi.single j 1)) (coreScale d α):=
    tendsto_nhds_unique ((ht.mul (ha j)).congr' (he j)) (hb j)
  have hfull (v:ι→ℝ):s*corePair (fun i=>α i/d i) v=c*corePair (H v) (coreScale d α):=by
    rw [←corePair_matrix_columns H v]
    unfold corePair
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change s*(α j/d j*v j)=c*(v j*corePair (H (Pi.single j 1)) (coreScale d α))
    rw [←mul_assoc,hrow]
    ring
  have hle:s≤0:=le_of_tendsto_of_tendsto ht tendsto_const_nhds hr
  refine ⟨s,lt_of_le_of_ne hle ?_,ht,hfull⟩
  intro hz
  obtain ⟨v,hv⟩:=hsur (coreScale d α)
  have hx:coreScale d α≠0:=by
    intro heq
    exact (mul_ne_zero (hd i).ne' hi) (congrFun heq i)
  have Hpos:=mul_pos hc (corePair_self_pos hx)
  have hh:=hfull v
  rw [hv,hz,zero_mul] at hh
  exact Hpos.ne' hh.symm

end PlanarArxiv.MorseDirections
