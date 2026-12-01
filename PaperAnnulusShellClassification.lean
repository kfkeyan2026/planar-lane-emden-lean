import PaperAnnulusPhysicalOrbit
import PaperAnnulusLowEnergyRadius
import PaperLeastBranchSelection

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary PlanarArxiv.Construction
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarArxiv.Concentration PlanarArxiv.Multicore
open PlanarArxiv.BranchSeparation
local notation "E" => PlanarPDE.Plane
local notation "X" => Fin 1→E
variable {r b k₀ k₁:ℝ} {hr:0<r} {hrb:r<b}
    {hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x}

def ShellBranch.Member (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p) (κ:Icc k₀ k₁)
    (Z:Solution (annulusDomain r b hr hrb) p ((κ:ℝ)*p)):Prop:=
  ∃ξ∈singleShell S.u S.v,(S.family.A p (S.large.trans hp)).ambientForce κ ξ=0 ∧ S.Realizes hp κ ξ Z

theorem ShellBranch.orbit_iff (S:ShellBranch hr hrb hg k₀ k₁) {p:ℝ} (hp:S.threshold ≤ p) (κ:Icc k₀ k₁):
    let D:=annulusDomain r b hr hrb
    ∃Z₀:Solution D p ((κ:ℝ)*p),S.Member hp κ Z₀ ∧
      ∀Z:Solution D p ((κ:ℝ)*p),S.Member hp κ Z ↔
        ∃θ:ℝ,sameFields Z (AnnulusNonuniqueness.rotated (annulus_rotation r b) Z₀ θ):=by
  intro D
  let s:=(S.radius p hp κ).val
  have hs:s∈Icc S.u S.v:=⟨(S.radius p hp κ).property.1.le,(S.radius p hp κ).property.2.le⟩
  let a:=@polygon 1 _ s
  have ha:a∈singleShell S.u S.v:=shell_axis (hr.trans S.radii.1) hs
  have hnorm:‖a 0‖=s:=polygon_norm ((hr.trans S.radii.1).le.trans hs.1) _
  obtain ⟨Z₀,hZ₀⟩:=S.realizes_exists hp κ ha hnorm
  refine ⟨Z₀,⟨a,ha,(S.zeros hp κ ha).mpr hnorm,hZ₀⟩,?_⟩
  intro Z
  constructor
  · rintro ⟨ξ,hξ,hz,hZ⟩
    have hh:‖ξ 0‖=s:=(S.zeros hp κ hξ).mp hz
    obtain ⟨θ,hθ⟩:=rotation_of_axis ξ
    rw [hh] at hθ
    have hw:=ShellBranch.Realizes.rotated S ha hZ₀ θ
    change S.Realizes hp κ (rotatedCenter θ (polygon s)) _ at hw
    rw [hθ] at hw
    exact ⟨-θ,hZ.1.trans hw.1.symm,hZ.2.trans hw.2.symm⟩
  · rintro ⟨θ,hθ⟩
    have hw:=ShellBranch.Realizes.rotated S ha hZ₀ (-θ)
    rw [neg_neg] at hw
    have hy:=rotated_mem_shell ha (-θ)
    have hh:‖rotatedCenter (-θ) a 0‖=s:=((planeRotation (-θ)).norm_map (a 0)).trans hnorm
    exact ⟨_,hy,(S.zeros hp κ hy).mpr hh,hθ.1.trans hw.1,hθ.2.trans hw.2⟩

/-- The remaining input supplied by identification is only for sequences
with a single energy atom in the interior of the fixed shell. -/
def ShellBranch.Identifies (S:ShellBranch hr hrb hg k₀ k₁):Prop:=
  let D:=annulusDomain r b hr hrb
  ∀(p:ℕ→ℝ) (hp:∀n,S.threshold ≤ p n),Tendsto p atTop atTop→∀κ:ℕ→Icc k₀ k₁,
    ∀(hpos:∀n,0<p n) (hq:∀n,0<(κ n:ℝ)*p n) (Z:∀n,Solution D (p n) ((κ n:ℝ)*p n))
    (a:closure D.region) (A:EnergyAtoms D p (fun n=>(κ n:ℝ)*p n) hpos hq Z),
    A.points={a} → ‖(a:E)‖=S.critical →
      ∃n,S.Member (hp n) (κ n) (Z n)

theorem ShellBranch.uniform_low_energy_members (S:ShellBranch hr hrb hg k₀ k₁)
    (hk₀:0<k₀) {η:ℝ} (hη:0<η) (hid:S.Identifies):
    let D:=annulusDomain r b hr hrb
    ∃Q:ℝ,S.threshold ≤ Q ∧ ∀p (hp:S.threshold ≤ p),Q ≤ p→∀ (κ:Icc k₀ k₁) (Z:Solution D p ((κ:ℝ)*p)),
      solutionEnergy Z ≤ (2-η)*minimumEnergy D p ((κ:ℝ)*p) → S.Member hp κ Z:=by
  intro D
  classical
  by_contra! hbad
  have fail (n:ℕ):=hbad (max S.threshold ((n:ℝ)+1)) (le_max_left _ _)
  choose p hp hpn κ Z hE hne using fail
  have hpos n:0<p n:=(show 0<(n:ℝ)+1 by positivity).trans_le ((le_max_right _ _).trans (hpn n))
  have hpt:Tendsto p atTop atTop:=tendsto_atTop_mono
    (fun n=>(show (n:ℝ) ≤ (n:ℝ)+1 by linarith).trans ((le_max_right _ _).trans (hpn n))) tendsto_natCast_atTop_atTop
  let q n:ℝ:=(κ n:ℝ)*p n
  have hq n:0<q n:=mul_pos (hk₀.trans_le (κ n).property.1) (hpos n)
  have hqt:Tendsto q atTop atTop:=tendsto_atTop_mono
    (fun n=>mul_le_mul_of_nonneg_right (κ n).property.1 (hpos n).le) (hpt.const_mul_atTop hk₀)
  have hratio n:q n/p n∈Icc k₀ k₁:=by rw [show q n/p n=(κ n:ℝ) from mul_div_cancel_right₀ _ (hpos n).ne'];exact (κ n).property
  obtain ⟨l,hl,Q,a,ha,hin,hgrad⟩:=subdouble_finite_core_extraction D hg (annulus_preconnected hr)
    p q hpos hq hpt hqt Z hk₀ hratio hη hE id strictMono_id
  have hz:=radial_derivative_zero_of_robin_critical hr hrb hg hin hgrad
  have hcrit:‖(a:E)‖=S.critical:=(S.critical_unique _ hin).mp hz
  obtain ⟨n,hn⟩:=hid (p∘l) (fun n=>hp (l n)) (hpt.comp hl.tendsto_atTop) (κ∘l)
    (fun n=>hpos (l n)) (fun n=>hq (l n)) (fun n=>Z (l n)) a Q.atoms ha hcrit
  exact hne (l n) hn

end PlanarArxiv.AnnularGreen
