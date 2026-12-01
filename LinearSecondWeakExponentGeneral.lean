import LinearSecondWeakExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RadialPower.ProjectedLinear
open DifferentialGeometry.Analysis.Sobolev.Euclidean
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine higher-exponent first and second weak derivatives descend on
a finite-measure domain while keeping the actual weak derivative functions. -/
theorem second_weak_derivatives_mono_exponent {Ω:Set E} (hΩ:IsOpen Ω)
    [IsFiniteMeasure (volume.restrict Ω)] {u:E→ℝ} {s q:ℝ≥0∞}
    (w:DeGiorgi.MemW1pWitness s u Ω)
    (hsecond:∀i:Fin 2,DeGiorgi.MemW1p s (fun x=>w.weakGrad x i) Ω)
    (hq:1 ≤ q) (hqs:q ≤ s) : MemWkp 2 q u Ω := by
  let wq:DeGiorgi.MemW1pWitness q u Ω:={
    memLp:=w.memLp.mono_exponent hqs
    weakGrad:=w.weakGrad
    weakGrad_component_memLp:=fun i=>(w.weakGrad_component_memLp i).mono_exponent hqs
    isWeakGrad:=w.isWeakGrad}
  apply MemWkp.of_weakGrad_memWkp (k:=1) hq hΩ wq
  intro i
  apply MemWkp.one_iff_memW1p.mpr
  change DeGiorgi.MemW1p q (fun x=>w.weakGrad x i) Ω
  rcases hsecond i with ⟨hi,hder⟩
  refine ⟨hi.mono_exponent hqs,?_⟩
  intro j
  rcases hder j with ⟨g,hg,hweak⟩
  exact ⟨g,hg.mono_exponent hqs,hweak⟩

/-- Actual weak Hessian estimates at all positive even exponents suffice
for all finite r>1 on the original bounded domain. This interface requires
the genuine even-exponent Hessians; it does not create them from L2. -/
theorem second_weak_derivatives_all_finite_of_even {Ω:Set E} (hΩ:IsOpen Ω)
    (hb:Bornology.IsBounded Ω) {u:E→ℝ}
    (heven:∀n:ℕ,1 ≤ n → ∃w:DeGiorgi.MemW1pWitness (ENNReal.ofReal (2*(n:ℝ))) u Ω,
      ∀i:Fin 2,DeGiorgi.MemW1p (ENNReal.ofReal (2*(n:ℝ))) (fun x=>w.weakGrad x i) Ω)
    {r:ℝ} (hr:1 < r) : MemWkp 2 (ENNReal.ofReal r) u Ω := by
  let : IsFiniteMeasure (volume.restrict Ω):=isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨n,hn⟩:=exists_nat_gt r
  have hn1:1 ≤ n:=by exact_mod_cast (hr.trans hn).le
  obtain ⟨w,hw⟩:=heven n hn1
  apply second_weak_derivatives_mono_exponent hΩ w hw
  · simpa using ENNReal.ofReal_le_ofReal hr.le
  · apply ENNReal.ofReal_le_ofReal
    have hn0:0 ≤ (n:ℝ):=Nat.cast_nonneg n
    linarith

end RadialPower.ProjectedLinear
