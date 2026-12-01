import PaperGroundStateTwoFactors

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Metric ContinuousLinearMap
namespace PlanarArxiv.GroundStateIndex
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Compactness of A* A implies compactness of A. The proof uses finite
nets and the exact Hilbert square identity, with no spectral decomposition. -/
theorem compact_of_adjoint_comp (A:H→L[ℝ]K)
    (hA:IsCompactOperator (A.adjoint.comp A)):IsCompactOperator A:=by
  classical
  let B:=A.adjoint.comp A
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    A.toLinearMap (by norm_num :(0:ℝ)<1)).mpr
  apply TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have ht:TotallyBounded (B '' closedBall 0 1):=
    (hA.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨t,hts,htf,htc⟩:=Metric.finite_approx_of_totallyBounded ht (ε^2/4) (by positivity)
  let : Fintype t:=htf.fintype
  have hex:∀y:t,∃x:H,x∈closedBall 0 1 ∧B x=y:=by
    intro y
    obtain ⟨x,hx,he⟩:=hts y.property
    exact ⟨x,hx,he⟩
  choose c hc using hex
  refine ⟨range (fun y:t=>A (c y)),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hyt,hy⟩:=mem_iUnion₂.mp (htc ⟨x,hx,rfl⟩)
  let z:t:=⟨y,hyt⟩
  apply mem_iUnion₂.mpr
  refine ⟨A (c z),⟨z,rfl⟩,?_⟩
  have hxc:‖x-c z‖≤2:=by
    have hx':‖x‖≤1:=by simpa only[mem_closedBall,dist_zero_right] using hx
    have hc':‖c z‖≤1:=by simpa only[mem_closedBall,dist_zero_right] using (hc z).1
    exact (norm_sub_le _ _).trans (by linarith)
  have hB:‖B (x-c z)‖<ε^2/4:=by
    rw[map_sub,(hc z).2]
    simpa only[mem_ball,dist_eq_norm] using hy
  have hs:‖A (x-c z)‖^2=inner ℝ (B (x-c z)) (x-c z):=by
    change _=inner ℝ (A.adjoint (A (x-c z))) (x-c z)
    rw[adjoint_inner_left,real_inner_self_eq_norm_sq]
  have hb:‖A (x-c z)‖^2≤2*‖B (x-c z)‖:=by
    rw[hs]
    exact (real_inner_le_norm _ _).trans (by nlinarith[norm_nonneg (B (x-c z))])
  have hn:‖A (x-c z)‖<ε:=by nlinarith[norm_nonneg (A (x-c z))]
  rw[mem_ball,dist_eq_norm]
  convert! hn using 1
  rw[map_sub]
  rfl

/-- Hilbert adjoints preserve compactness, obtained by applying the square
criterion twice. -/
theorem compact_adjoint (A:H→L[ℝ]K) (hA:IsCompactOperator A):
    IsCompactOperator A.adjoint:=by
  apply compact_of_adjoint_comp
  rw[adjoint_adjoint]
  convert! hA.comp_clm A.adjoint using 1

end PlanarArxiv.GroundStateIndex
