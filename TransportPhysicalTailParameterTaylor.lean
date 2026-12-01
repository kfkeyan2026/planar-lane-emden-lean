import TransportPhysicalHarmonicParameter

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual moving physical change of variables preserves the genuine
compact two-jet Taylor estimate of its initial tail. -/
theorem physical_cutoff_parameter_two_jet_taylor
    (f : ℝ→ℝ→ℝ) (g : ℝ→ℝ) (A L σ : ℝ→ℝ) (ξ : ℝ→Plane)
    (A' L' σ' : ℝ) (ξ' : Plane) (d η : ℝ) (hd : 0<d)
    (hA0 : A 0≠0) (hs0 : σ 0=0) (hA : HasDerivAt A A' 0)
    (hL : HasDerivAt L L' 0) (hs : HasDerivAt σ σ' 0) (hξ : HasDerivAt ξ ξ' 0)
    (hTaylor : CutoffInitialTaylorProperty f g (A 0) (ξ 0) d (Real.exp (-L 0)) η hd)
    (hG4 : ∀h, ContDiff ℝ 4 (cutoffInitialFamily
      (fun h x => A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η h)) :
    let G := cutoffInitialFamily (fun h x => A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η
    let D := fun x => exteriorCutoff (ξ 0) d hd x*(A 0*g (‖x-ξ 0‖/Real.exp (-L 0)))
    let q := tailAffineGeometry L ξ
    let F := fun t x => (A t/A 0)*G (σ t) ((q t).1 • x+(q t).2)
    let V := fun x => (A'/A 0)*G 0 x+
      fderiv ℝ (G 0) x (L' • (x-ξ 0)-ξ')+σ'*D x
    (∀t,ContDiff ℝ 4 (F t)) ∧ ContDiff ℝ 2 V ∧
    ∀K : Set Plane, IsCompact K → ∀ε : ℝ,0<ε →
      ∀ᶠ t in 𝓝 (0:ℝ), ∀x∈K, ∀n : ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n (fun y => F t y-F 0 y-t*V y) x‖≤ε*|t| := by
  let G := cutoffInitialFamily (fun h x => A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η
  let D := fun x => exteriorCutoff (ξ 0) d hd x*(A 0*g (‖x-ξ 0‖/Real.exp (-L 0)))
  let a := fun t : ℝ => A t/A 0
  let q := tailAffineGeometry L ξ
  let F := fun t x => a t*G (σ t) ((q t).1 • x+(q t).2)
  let V := fun x => (A'/A 0)*G 0 x+fderiv ℝ (G 0) x (L' • (x-ξ 0)-ξ')+σ'*D x
  obtain ⟨_hG2,_hG03,hD,hT⟩ := hTaylor
  have ha0 : a 0=1 := div_self hA0
  have ha : HasDerivAt a (A'/A 0) 0 := hA.div_const (A 0)
  have hq : HasDerivAt q (L',-L' • ξ 0-ξ') 0 := tailAffineGeometry_hasDerivAt L ξ L' ξ' hL hξ
  have hv (x : Plane) : L' • x+(-L' • ξ 0-ξ')=L' • (x-ξ 0)-ξ' := by
    simp only [smul_sub,neg_smul]
    abel
  have hF4 (t : ℝ) : ContDiff ℝ 4 (F t) :=
    contDiff_const.mul ((hG4 (σ t)).comp ((contDiff_id.const_smul (q t).1).add contDiff_const))
  have hG03 : ContDiff ℝ 3 (G 0) := (hG4 0).of_le (by norm_num)
  have hV : ContDiff ℝ 2 V := by
    have hh := parameter_direction_contDiff_two (affineAmplitudeFamily (G 0))
      (affineAmplitudeFamily_contDiff _ hG03) (1,(1,0)) (A'/A 0,(L',-L' • ξ 0-ξ'))
    simp_rw [affineAmplitudeFamily_direction (G 0) hG03,hv] at hh
    exact hh.add (contDiff_const.mul hD)
  refine ⟨hF4,hV,?_⟩
  intro K hK ε hε
  have hh := moving_affine_two_jet_taylor G D (fun h => (hG4 h).of_le (by norm_num))
    hG03 hD hT a σ q (A'/A 0) σ' (L',-L' • ξ 0-ξ') ha0 hs0
    (tailAffineGeometry_zero L ξ) ha hs hq K hK ε hε
  simpa only [F,V,a,ha0,hs0,q,tailAffineGeometry_zero,one_smul,add_zero,one_mul,hv,div_self hA0] using hh

end RadialPower.Transport
