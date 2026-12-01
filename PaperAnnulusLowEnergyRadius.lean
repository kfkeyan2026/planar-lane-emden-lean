import PaperAnnulusCriticalRadius
import PaperLowEnergySingleCore
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarPDE.LeastEnergy.Actual
open RadialPower.ReducedEquations Multicore Concentration
local notation "E" => PlanarPDE.Plane

theorem radial_derivative_zero_of_robin_critical {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) {a:E} (ha:a∈annulus r b)
    (hzero:DeGiorgi.smoothGradField (Perron.robinValue (annulusDomain r b hr hrb) hg) a=0) :
    deriv (radialRobin hr hrb hg) ‖a‖=0 := by
  let D:=annulusDomain r b hr hrb
  let R:=Perron.robinValue D hg
  let g:=fun t:ℝ=>(t/‖a‖) • a
  have hpos:0<‖a‖:=hr.trans ha.1
  have he:g ‖a‖=a:=by dsimp [g];rw [div_self hpos.ne',one_smul]
  have hg' : DifferentiableAt ℝ g ‖a‖:=by dsimp [g];fun_prop
  have hnorm (t:ℝ) (ht:t∈Ioo r b):‖g t‖=t:=by
    simp only [g,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hr.trans ht.1).le hpos.le),
      div_mul_cancel₀ _ hpos.ne']
  have hh:(R∘g)=ᶠ[𝓝 ‖a‖]radialRobin hr hrb hg:=by
    filter_upwards [isOpen_Ioo.mem_nhds (show ‖a‖∈Ioo r b from ha)] with t ht
    have hin:g t∈D.region:=by change r<‖g t‖ ∧ ‖g t‖<b; rwa [hnorm t ht]
    change Perron.robinValue D hg (g t)=logRobin hr hrb hg (Real.log (t/b))
    rw [robin_eq_logRadius hr hrb hg hin,hnorm t ht]
  have hf:fderiv ℝ R a=0:=by
    apply norm_eq_zero.mp
    rw [←smoothGradField_norm_eq_fderiv,hzero,norm_zero]
  have hR:DifferentiableAt ℝ R (g ‖a‖):=by
    rw [he];exact (((Perron.robinValue_C2 D hg) a ha).contDiffAt (D.isOpen.mem_nhds ha)).differentiableAt (by norm_num)
  have hz':HasFDerivAt R (0:E→L[ℝ]ℝ) (g ‖a‖):=by
    have hh':=hR.hasFDerivAt
    rw [he,hf] at hh'
    rwa [he]
  have hcomp:=hz'.comp ‖a‖ hg'.hasFDerivAt
  rw [←hh.deriv_eq,←fderiv_apply_one_eq_deriv,hcomp.fderiv]
  rfl

/-- Below twice the minimum energy with a fixed gap, every core
extraction on the annulus has one point on the same fixed Robin circle. -/
theorem low_energy_annular_concentration {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x):
    let D:=annulusDomain r b hr hrb
    ∃s∈Ioo r b,deriv (radialRobin hr hrb hg) s=0 ∧ 0<deriv (deriv (radialRobin hr hrb hg)) s ∧
    ∀ (p q:ℕ→ℝ) (hp:∀n,0<p n) (hq:∀n,0<q n),Tendsto p atTop atTop→Tendsto q atTop atTop→
    ∀ (Z:∀n,Solution D (p n) (q n)) (k₀ k₁ η:ℝ),0<k₀→(∀n,q n/p n∈Icc k₀ k₁)→0<η→
    (∀n,solutionEnergy (Z n)≤(2-η)*minimumEnergy D (p n) (q n)) →
    ∀j:ℕ→ℕ,StrictMono j→∃l:ℕ→ℕ,StrictMono l ∧ ∃Q:QuantizedFiniteCores D hg (p∘j∘l) (q∘j∘l)
      (fun n=>hp (j (l n))) (fun n=>hq (j (l n))) (fun n=>Z (j (l n))) k₀ k₁,
      ∃a:closure D.region,Q.atoms.points={a} ∧ ‖(a:E)‖=s := by
  intro D
  obtain ⟨s,hs,hz,hpos,hu,_⟩:=annulus_unique_critical_radius hr hrb hg
  refine ⟨s,hs,hz,hpos,?_⟩
  intro p q hp hq hpt hqt Z k₀ k₁ η hk₀ hratio hη hE j hj
  obtain ⟨l,hl,Q,a,ha,hain,hcrit⟩:=subdouble_finite_core_extraction D hg (annulus_preconnected hr)
    p q hp hq hpt hqt Z hk₀ hratio hη hE j hj
  exact ⟨l,hl,Q,a,ha,(hu _ hain).mp (radial_derivative_zero_of_robin_critical hr hrb hg hain hcrit)⟩

end PlanarArxiv.AnnularGreen
