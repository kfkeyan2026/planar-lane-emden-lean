import TransportCoordinateIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter
open scoped Topology

namespace RadialPower.Matching

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem coordinate_transport_hasDerivAt {n : ℕ}
    (F : (Fin n → Plane) → Plane → ℝ) (ζ : ℝ → ℝ)
    (ξ : Fin n → Plane) (i : Fin n) (l : Fin 2) (x : Plane)
    (hF : DifferentiableAt ℝ
      (fun y : (Fin n → Plane) × Plane => F y.1 y.2) (ξ, x)) :
    HasDerivAt
      (fun t : ℝ =>
        F (ξ + t • configurationCoordinateDirection i l)
          (x + t • configurationTransportVelocity ζ ξ
            (configurationCoordinateDirection i l) x))
      (deriv
          (fun t : ℝ => F (ξ + t • configurationCoordinateDirection i l) x) 0 +
        ζ ‖x - ξ i‖ *
          deriv
            (fun t : ℝ =>
              F ξ (x + t • EuclideanSpace.basisFun (Fin 2) ℝ l)) 0)
      0 := by
  let L := fderiv ℝ
    (fun y : (Fin n → Plane) × Plane => F y.1 y.2) (ξ, x)
  let d : Fin n → Plane := configurationCoordinateDirection i l
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ l
  let c : ℝ := ζ ‖x - ξ i‖

  have hξ (a : Fin n → Plane) :
      HasDerivAt (fun t : ℝ => ξ + t • a) a 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add ξ using 1
    simp only [one_smul]

  have hx (b : Plane) :
      HasDerivAt (fun t : ℝ => x + t • b) b 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x using 1
    simp only [one_smul]

  have hpath (a : Fin n → Plane) (b : Plane) :
      HasDerivAt
        (fun t : ℝ => F (ξ + t • a) (x + t • b))
        (L (a, b)) 0 := by
    have houter :
        HasFDerivAt
          (fun y : (Fin n → Plane) × Plane => F y.1 y.2)
          L (ξ + (0 : ℝ) • a, x + (0 : ℝ) • b) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    exact houter.comp_hasDerivAt 0 ((hξ a).prodMk (hx b))

  have hd :
      deriv (fun t : ℝ => F (ξ + t • d) x) 0 = L (d, 0) := by
    simpa only [smul_zero, add_zero] using (hpath d 0).deriv

  have he :
      deriv (fun t : ℝ => F ξ (x + t • e)) 0 = L (0, e) := by
    simpa only [smul_zero, add_zero] using (hpath 0 e).deriv

  have hsplit :
      (d, c • e) =
        (d, (0 : Plane)) + c • ((0 : Fin n → Plane), e) := by
    apply Prod.ext <;> simp

  have hlinear :
      L (d, c • e) = L (d, 0) + c * L (0, e) := by
    rw [hsplit, map_add, map_smul]
    rfl

  rw [configurationTransportVelocity_coordinate]
  change HasDerivAt
    (fun t : ℝ => F (ξ + t • d) (x + t • (c • e)))
    (deriv (fun t : ℝ => F (ξ + t • d) x) 0 +
      c * deriv (fun t : ℝ => F ξ (x + t • e)) 0) 0
  rw [hd, he]
  simpa only [hlinear] using hpath d (c • e)

end RadialPower.Matching
