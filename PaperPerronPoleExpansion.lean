import PaperPerronDiagonal
import PaperInteriorGreenHarmonic

/-! The finite actual Green field near one of its poles. Coefficients may be
signed; only the selected pole must be separated from the other centres.
No circle integral or Pohozaev limit is included in this module. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric InnerProductSpace PlanarPDE
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
open scoped Topology ContDiff

namespace PlanarArxiv.Perron
local notation "E" => PlanarPDE.Plane
variable {ι : Type*} [DecidableEq ι]

theorem regularValue_harmonic_field (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {x a : E} (hx : x ∈ D.region) (ha : a ∈ D.region) :
    ContDiffAt ℝ 2 (fun z => regularValue D hg z a) x ∧
      Laplacian.laplacian (fun z => regularValue D hg z a) x=0 := by
  let J := complexPlaneIsometry
  have hm {y : E} (hy : y ∈ D.region) : J.symm y ∈ (domain D hg).region := by
    change J (J.symm y) ∈ D.region
    simpa only [J.apply_symm_apply] using hy
  have h := (PDELibNextR25.PlanarGreenRobin.regularPart_harmonic (hm ha)).1 _ (hm hx)
  refine ⟨h.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  exact (J.symm.laplacian_comp _ x).trans h.2.self_of_nhds

/-- The actual harmonic remainder after removing the selected logarithmic
pole, with observation-point differentiation in the first variable. -/
def poleRegular (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) (i : ι) (x : E) : ℝ :=
  (-c i)*regularValue D hg x (a i)+∑ j ∈ F.erase i, c j*green D hg x (a j)

/-- Exact algebraic decomposition; the local theorem below uses it on the
punctured ball, independently of Lean's total logarithm at zero. -/
theorem finite_green_pole_decomposition (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F) (x : E) :
    (∑ j ∈ F, c j*green D hg x (a j)) =
      (-c i/(2*Real.pi))*Real.log ‖x-a i‖+poleRegular D hg F a c i x := by
  rw [← Finset.add_sum_erase F (fun j => c j*green D hg x (a j)) hi,
    green_eq_fundamental_sub_regularValue]
  unfold poleRegular
  ring

theorem poleRegular_harmonic_field (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region) {x : E} (hx : x ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, x ≠ a j) :
    ContDiffAt ℝ 2 (poleRegular D hg F a c i) x ∧
      Laplacian.laplacian (poleRegular D hg F a c i) x=0 := by
  obtain ⟨hH,hΔH⟩ := regularValue_harmonic_field D hg hx (hFD i hi)
  obtain ⟨hG,hΔG⟩ := finite_green_harmonic_field D hg (F.erase i) a c hx
    (fun j hj => ⟨hFD j (Finset.mem_of_mem_erase hj),hsep j hj⟩)
  have hm : ContDiffAt ℝ 2 (fun z => (-c i)*regularValue D hg z (a i)) x :=
    contDiffAt_const.mul hH
  refine ⟨hm.add hG,?_⟩
  change Laplacian.laplacian
    ((fun z => (-c i)*regularValue D hg z (a i))+
      (fun z => ∑ j ∈ F.erase i, c j*green D hg z (a j))) x=0
  rw [hm.laplacian_add hG,hΔG,add_zero]
  change Laplacian.laplacian ((-c i) • fun z => regularValue D hg z (a i)) x=0
  rw [laplacian_smul (-c i) hH,hΔH,smul_zero]

/-- A genuine neighbourhood of the pole has a C2 harmonic remainder,
including the pole itself, while the logarithmic formula is used punctured. -/
theorem finite_green_local_pole_expansion (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) :
    ∃ r > 0, closedBall (a i) r ⊆ D.region ∧
      (∀ j ∈ F.erase i, a j ∉ closedBall (a i) r) ∧
      ContDiffOn ℝ 2 (poleRegular D hg F a c i) (closedBall (a i) r) ∧
      (∀ x ∈ closedBall (a i) r, Laplacian.laplacian (poleRegular D hg F a c i) x=0) ∧
      ∀ x ∈ ball (a i) r, x ≠ a i →
        (∑ j ∈ F, c j*green D hg x (a j)) =
          (-c i/(2*Real.pi))*Real.log ‖x-a i‖+poleRegular D hg F a c i x := by
  let O := D.region \ (a '' (F.erase i : Set ι))
  have hO : IsOpen O := D.isOpen.sdiff ((F.erase i).finite_toSet.image a).isClosed
  have hai : a i ∈ O := by
    refine ⟨hFD i hi,?_⟩
    rintro ⟨j,hj,he⟩
    exact hsep j hj he.symm
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO (a i) hai
  have hsub : closedBall (a i) (r/2) ⊆ O := by
    intro x hx
    exact hball ((mem_closedBall.mp hx).trans_lt (half_lt_self hr))
  have hlocal (x : E) (hx : x ∈ closedBall (a i) (r/2)) :=
    poleRegular_harmonic_field D hg F a c hi hFD (hsub hx).1
      (fun j hj he => (hsub hx).2 ⟨j,hj,he.symm⟩)
  refine ⟨r/2,half_pos hr,fun _ hx => (hsub hx).1,?_,?_,?_,?_⟩
  · intro j hj hx
    exact (hsub hx).2 ⟨j,hj,rfl⟩
  · exact fun x hx => (hlocal x hx).1.contDiffWithinAt
  · exact fun x hx => (hlocal x hx).2
  · intro x _hx _hne
    exact finite_green_pole_decomposition D hg F a c hi x

/-- The finite remainder derivative is calculated from the actual regular
part and the actual off-diagonal Green fields. -/
theorem poleRegular_fderiv_at_pole (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) :
    fderiv ℝ (poleRegular D hg F a c i) (a i) =
      (-c i) • fderiv ℝ (fun x => regularValue D hg x (a i)) (a i)+
      ∑ j ∈ F.erase i, c j • fderiv ℝ (fun x => green D hg x (a j)) (a i) := by
  have hh := ((regularValue_harmonic_field D hg (hFD i hi) (hFD i hi)).1.differentiableAt
    (by norm_num)).hasFDerivAt.const_mul (-c i)
  have hs : HasFDerivAt (fun x => ∑ j ∈ F.erase i, c j*green D hg x (a j))
      (∑ j ∈ F.erase i, c j • fderiv ℝ (fun x => green D hg x (a j)) (a i)) (a i) := by
    exact HasFDerivAt.fun_sum (fun j hj =>
      ((green_harmonic_field D hg (hFD i hi) (hFD j (Finset.mem_of_mem_erase hj))
        (hsep j hj)).1.differentiableAt (by norm_num)).hasFDerivAt.const_mul (c j))
  exact (hh.add hs).fderiv

/-- Actual Robin replacement, with the half factor and sign determined by
G=Gamma-H and differentiation of the symmetric moving diagonal. -/
theorem poleRegular_fderiv_at_pole_robin (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) :
    fderiv ℝ (poleRegular D hg F a c i) (a i) =
      (-(c i/2)) • fderiv ℝ (robinValue D hg) (a i)+
      ∑ j ∈ F.erase i, c j • fderiv ℝ (fun x => green D hg x (a j)) (a i) := by
  rw [poleRegular_fderiv_at_pole D hg F a c hi hFD hsep,
    robinValue_fderiv_eq_twice_regularValue D hg (hFD i hi)]
  congr 1
  rw [smul_smul]
  congr 1
  ring

end PlanarArxiv.Perron
