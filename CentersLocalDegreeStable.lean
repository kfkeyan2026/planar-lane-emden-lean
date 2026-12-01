import DifferentialGeometry.Topology.LocalDegree.Euclidean
import DifferentialGeometry.Topology.Homotopy.NonzeroPerturbation

set_option autoImplicit false

noncomputable section

namespace RadialPower.CenterSelection

open DifferentialGeometry.LocalDegree
open Set Metric
open scoped unitInterval Topology

private def normalizedMap
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(X, E)) (hf : ∀ x, f x ≠ 0) :
    C(X, sphere (0 : E) 1) where
  toFun x := (homeomorphUnitSphereProd E ⟨f x, hf x⟩).1
  continuous_toFun :=
    (homeomorphUnitSphereProd E).continuous.fst.comp
      (f.continuous.subtype_mk hf)

private theorem normalizedMap_coe
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(X, E)) (hf : ∀ x, f x ≠ 0) (x : X) :
    (normalizedMap f hf x : E) = ‖f x‖⁻¹ • f x :=
  homeomorphUnitSphereProd_apply_fst_coe E _

private def normalizedHomotopy
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C(X, E)} (hf : ∀ x, f x ≠ 0) (hg : ∀ x, g x ≠ 0)
    (H : f.Homotopy g) (hH : ∀ p, H p ≠ 0) :
    (normalizedMap f hf).Homotopy (normalizedMap g hg) where
  toFun p := (homeomorphUnitSphereProd E ⟨H p, hH p⟩).1
  continuous_toFun :=
    (homeomorphUnitSphereProd E).continuous.fst.comp
      (H.continuous.subtype_mk hH)
  map_zero_left x := by
    exact congrArg
      (fun z : {z : E // z ≠ 0} => (homeomorphUnitSphereProd E z).1)
      (Subtype.ext (H.map_zero_left x))
  map_one_left x := by
    exact congrArg
      (fun z : {z : E // z ≠ 0} => (homeomorphUnitSphereProd E z).1)
      (Subtype.ext (H.map_one_left x))

theorem local_degree_stable_has_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1))}
    {a : EuclideanSpace ℝ (Fin (d + 1))} (hf : isolatedZero f a)
    {R : ℝ} (hR : IsolatingRadius f a R)
    (hd : euclideanLocalDegree f a hf ≠ 0)
    (g : EuclideanSpace ℝ (Fin (d + 1)) →
      EuclideanSpace ℝ (Fin (d + 1)))
    (hg : ContinuousOn g (closedBall a R))
    (hclose : ∀ y ∈ sphere a R, ‖g y - f y‖ < ‖f y‖) :
    ∃ y ∈ ball a R, g y = 0 := by
  classical
  by_contra h
  have hinterior : ∀ y ∈ ball a R, g y ≠ 0 := by
    intro y hy hgy
    exact h ⟨y, hy, hgy⟩
  have hboundary : ∀ y ∈ sphere a R, g y ≠ 0 := by
    intro y hy
    have hn : (1 - (1 : ℝ)) • f y + (1 : ℝ) • g y ≠ 0 :=
      DifferentialGeometry.Topology.affineInterpolation_ne_zero_of_norm_sub_lt
        (hclose y hy) (1 : I)
    simpa only [sub_self, zero_smul, one_smul, zero_add] using hn
  have hnonzero : ∀ y ∈ closedBall a R, g y ≠ 0 := by
    intro y hy
    have hle : dist y a ≤ R := mem_closedBall.mp hy
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hinterior y (mem_ball.mpr hlt)
    · exact hboundary y (mem_sphere.mpr heq)
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let b : S → E := fun v : S => a + R • (v : E)
  have hb : Continuous b :=
    (show Continuous (fun _ : S => a) from continuous_const).add
      ((show Continuous (fun _ : S => R) from continuous_const).smul
        (show Continuous (fun v : S => (v : E)) from continuous_subtype_val))
  have hbs : ∀ v : S, b v ∈ sphere a R := by
    intro v
    dsimp [b]
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.pos.le, norm_eq_of_mem_sphere v, mul_one]
  have hbc : ∀ v : S, b v ∈ closedBall a R :=
    fun v : S => sphere_subset_closedBall (hbs v)
  let F : C(S, E) :=
    ⟨fun v : S => f (b v), hR.continuousOn.comp_continuous hb hbc⟩
  let G : C(S, E) :=
    ⟨fun v : S => g (b v), hg.comp_continuous hb hbc⟩
  have hF : ∀ v : S, F v ≠ 0 := by
    intro v
    exact hR.nonzero (b v) (hbc v)
      (ne_of_mem_sphere (hbs v) hR.pos.ne')
  have hG : ∀ v : S, G v ≠ 0 :=
    fun v : S => hnonzero (b v) (hbc v)
  have hFG : ∀ v : S, ‖G v - F v‖ < ‖F v‖ :=
    fun v : S => hclose (b v) (hbs v)
  let HFG : (normalizedMap F hF).Homotopy (normalizedMap G hG) :=
    normalizedHomotopy hF hG (ContinuousMap.Homotopy.affine F G)
      (DifferentialGeometry.Topology.affineHomotopy_ne_zero_of_norm_sub_lt
        F G hFG)
  let q : I × S → E :=
    fun p : I × S => a + ((1 - (p.1 : ℝ)) * R) • (p.2 : E)
  have hq : Continuous q := by
    have ht : Continuous (fun p : I × S => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hv : Continuous (fun p : I × S => (p.2 : E)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.add
      (((continuous_const.sub ht).mul continuous_const).smul hv)
  have hqc : ∀ p : I × S, q p ∈ closedBall a R := by
    intro p
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.property.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.property.2
    have hs : 0 ≤ (1 - (p.1 : ℝ)) * R :=
      mul_nonneg (sub_nonneg.mpr ht1) hR.pos.le
    have hsR : (1 - (p.1 : ℝ)) * R ≤ R := by
      nlinarith [hR.pos]
    dsimp [q]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs, norm_eq_of_mem_sphere p.2, mul_one]
    exact hsR
  let K : C(S, E) := ContinuousMap.const S (g a)
  have hK : ∀ v : S, K v ≠ 0 := by
    intro v
    exact hnonzero a (mem_closedBall_self hR.pos.le)
  let HGK : G.Homotopy K :=
    { toFun := fun p : I × S => g (q p)
      continuous_toFun := hg.comp_continuous hq hqc
      map_zero_left := by
        intro v
        change g (a + ((1 - (0 : ℝ)) * R) • (v : E)) =
          g (a + R • (v : E))
        simp only [sub_zero, one_mul]
      map_one_left := by
        intro v
        change g (a + ((1 - (1 : ℝ)) * R) • (v : E)) = g a
        simp only [sub_self, zero_mul, zero_smul, add_zero] }
  let Hnull : (normalizedMap G hG).Homotopy (normalizedMap K hK) :=
    normalizedHomotopy hG hK HGK
      (fun p : I × S => hnonzero (q p) (hqc p))
  let r : Ioc (0 : ℝ) R := ⟨R, hR.pos, le_rfl⟩
  have hFn :
      normalizedMap F hF =
        sphereMap f a R hR.continuousOn hR.nonzero r := by
    apply ContinuousMap.ext
    intro v
    apply Subtype.ext
    rw [normalizedMap_coe, sphereMap_apply]
    rfl
  let c : S :=
    (homeomorphUnitSphereProd E
      ⟨g a, hnonzero a (mem_closedBall_self hR.pos.le)⟩).1
  have hKn : normalizedMap K hK = ContinuousMap.const S c := by
    apply ContinuousMap.ext
    intro v
    rfl
  apply hd
  calc
    euclideanLocalDegree f a hf =
        euclideanSphereDegree
          (sphereMap f a R hR.continuousOn hR.nonzero r) :=
      euclideanLocalDegree_eq_sphereDegree hf hR r
    _ = euclideanSphereDegree (normalizedMap F hF) := by rw [hFn]
    _ = euclideanSphereDegree (normalizedMap G hG) :=
      euclideanSphereDegree_eq_of_homotopy HFG
    _ = euclideanSphereDegree (normalizedMap K hK) :=
      euclideanSphereDegree_eq_of_homotopy Hnull
    _ = euclideanSphereDegree (ContinuousMap.const S c) := by rw [hKn]
    _ = 0 := euclideanSphereDegree_const c

end RadialPower.CenterSelection
