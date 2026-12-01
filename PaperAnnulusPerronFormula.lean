import PaperAnnulusImageBoundary
import PaperPerronDiagonal
import AnnulusNonuniquenessDomain
import CommonConcentrationOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Complex InnerProductSpace
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PDELib.Elliptic.DomainPerron PDELibNextR25.PlanarGreenRobin PDELibNextR7.MovingProjection

def annularRegular (r b:ℝ) (a z:ℂ):ℝ :=
  (imageRegular (r/b) (a/(b:ℂ)) (z/(b:ℂ))-Real.log b)/(2*Real.pi)

theorem annularRegular_harmonic {r b:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (hab:‖a‖<b)
    (hz:r≤‖z‖) (hzb:‖z‖≤b) : HarmonicAt (annularRegular r b a) z := by
  have hb:0<b:=(hr.trans ha).trans hab
  have hnorm (w:ℂ):‖w/(b:ℂ)‖=‖w‖/b:=by simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have hna:r/b<‖a/(b:ℂ)‖:=by rw [hnorm];exact div_lt_div_of_pos_right ha hb
  have hnb:‖a/(b:ℂ)‖<1:=by rw [hnorm];exact (div_lt_one hb).mpr hab
  have hnz:r/b≤‖z/(b:ℂ)‖:=by rw [hnorm];exact div_le_div_of_nonneg_right hz hb.le
  have hn1:‖z/(b:ℂ)‖≤1:=by rw [hnorm];exact (div_le_one hb).mpr hzb
  have hf:AnalyticAt ℂ (fun w:ℂ=>w/(b:ℂ)) z:= by fun_prop
  have hnormz:z/(b:ℂ)≠0:=norm_ne_zero_iff.mp ((div_pos hr hb).trans_le hnz).ne'
  have hj:=(imageSum_analytic (div_pos hr hb) hna hnb hnz hn1).comp (f:=fun w:ℂ=>w/(b:ℂ)) hf
  have hh:HarmonicAt (fun w:ℂ=>imageRegular (r/b) (a/(b:ℂ)) (w/(b:ℂ))) z:=
    ((hf.harmonicAt_log_norm hnormz).const_smul).add hj.harmonicAt_re
  have h:=(hh.sub (harmonicAt_const (c:=Real.log b))).const_smul (c:=(2*Real.pi)⁻¹)
  convert h using 1
  funext w
  change _=(2*Real.pi)⁻¹*(imageRegular (r/b) (a/(b:ℂ)) (w/(b:ℂ))-Real.log b)
  unfold annularRegular
  ring

theorem annularRegular_trace {r b:ℝ} {a z:ℂ} (hr:0<r) (ha:r<‖a‖) (hab:‖a‖<b)
    (hz:‖z‖=r ∨ ‖z‖=b) : annularRegular r b a z=fundamental a z := by
  have hb:0<b:=(hr.trans ha).trans hab
  have hnorm (w:ℂ):‖w/(b:ℂ)‖=‖w‖/b:=by simp [abs_of_pos hb]
  have ha₁:r/b<‖a/(b:ℂ)‖:=by rw [hnorm];exact div_lt_div_of_pos_right ha hb
  have ha₂:‖a/(b:ℂ)‖<1:=by rw [hnorm];exact (div_lt_one hb).mpr hab
  have hza:z-a≠0:=sub_ne_zero.mpr (fun h=>by subst z;rcases hz with h|h <;> linarith)
  have he:imageRegular (r/b) (a/(b:ℂ)) (z/(b:ℂ))= -Real.log ‖z/(b:ℂ)-a/(b:ℂ)‖:=by
    rcases hz with h|h
    · exact imageRegular_inner (div_pos hr hb) ha₁ ha₂ (by rw [hnorm,h])
    · exact imageRegular_outer (div_pos hr hb) ha₁ ha₂ (by rw [hnorm,h,div_self hb.ne'])
  unfold annularRegular fundamental
  rw [he,←sub_div,hnorm,Real.log_div (norm_ne_zero_iff.mpr hza) hb.ne']
  ring

theorem annularRegular_eq_perron (D:Domain) {r b:ℝ} (hr:0<r)
    (hD:D.region={z:ℂ|r<‖z‖ ∧ ‖z‖<b}) {a:ℂ} (ha:a∈D.region) :
    EqOn (annularRegular r b a) (regularPart D a) (closure D.region) := by
  have haa:=ha
  rw [hD] at haa
  have hcl:closure D.region⊆{z:ℂ|r≤‖z‖ ∧ ‖z‖≤b}:=by
    apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    intro z hz
    rw [hD] at hz
    exact ⟨hz.1.le,hz.2.le⟩
  have hh:HarmonicContOnCl (annularRegular r b a) D.region:=HarmonicOnNhd.harmonicContOnCl
    (fun z hz=>annularRegular_harmonic hr haa.1 haa.2 (hcl hz).1 (hcl hz).2)
  have hbd:EqOn (annularRegular r b a) (fundamental a) (frontier D.region):=by
    intro z hz
    have h:=hcl (frontier_subset_closure hz)
    apply annularRegular_trace hr haa.1 haa.2
    by_contra! hn
    have hin:z∈D.region:=by rw [hD]; exact ⟨lt_of_le_of_ne h.1 hn.1.symm,lt_of_le_of_ne h.2 hn.2⟩
    exact hz.2 (by rwa [D.isOpen.interior_eq])
  exact (envelope_eq D.isOpen D.compact hh hbd).symm.trans
    (envelope_eq D.isOpen D.compact (regularPart_harmonic ha) (fun _ hz=>regularPart_boundary ha hz))

open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear

/-- The physical Perron--Robin diagonal at an arbitrary point in the
original annulus, including the additive constant for the outer radius. -/
theorem annulus_robin_formula {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {x:PlanarPDE.Plane} (hx:x∈annulus r b):
    Perron.robinValue (annulusDomain r b hr hrb) hg x =
    annularRegular r b (complexPlaneIsometry.symm x) (complexPlaneIsometry.symm x) := by
  let D:=Perron.domain (annulusDomain r b hr hrb) hg
  have hD:D.region={z:ℂ|r<‖z‖ ∧ ‖z‖<b}:=by
    ext z
    change (r<‖complexPlaneIsometry z‖ ∧ ‖complexPlaneIsometry z‖<b) ↔ _
    rw [complexPlaneIsometry.norm_map]
    rfl
  have hin:complexPlaneIsometry.symm x∈D.region:=by
    change complexPlaneIsometry (complexPlaneIsometry.symm x)∈annulus r b
    simpa using hx
  exact (annularRegular_eq_perron D hr hD hin (subset_closure hin)).symm

end PlanarArxiv.AnnularGreen
