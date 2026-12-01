import PaperMorseFiniteModePartition
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "E" => PlanarPDE.Plane

/-- Spectral counting on one physical scalar solution. Both caps refer to
the same actual compact weighted energy operator. -/
theorem scalar_index_upper_of_mode_caps (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (hker:ClassicalNondegenerate D Z)
    {N L:ℕ} (R:ℝ)
    (hhi:¬∃(s:Fin (N+1)→Energy D.isOpen)(mu:Fin (N+1)→ℝ),
      (∀i,R < mu i) ∧(∀i,weightU D Z hp (s i)=mu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0))
    (hlo:¬∃(s:Fin (L+1)→Energy D.isOpen)(mu:Fin (L+1)→ℝ),
      (∀i,1 < mu i ∧mu i≤R) ∧(∀i,weightU D Z hp (s i)=mu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0)) :
    ∃d:ℕ,d≤N+L ∧IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D Z hp hp)) d:=by
  obtain ⟨d,mu,g,hi,hg',he,_hpos⟩:=scalar_negative_eigenbasis D hg hp Z hker
  refine ⟨d,?_,hi⟩
  exact finite_spectral_partition_card_bound (weightU D Z hp) g mu R
    (fun i=>(he i).1) (fun i=>(he i).2)
    (fun i hz=>by have hh:=hg'.norm_eq_one i; rw [hz,norm_zero] at hh; norm_num at hh)
    (fun i j hij=>hg'.2 hij) hhi hlo

/-- The exact physical index follows once the true lower test space and
the two true spectral caps have been supplied. This lemma does not assert
or assume a Hessian sign relation. -/
theorem scalar_index_exact_of_lower_and_mode_caps (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p:ℝ} (hp:2≤p) (Z:Solution D p p) (hker:ClassicalNondegenerate D Z)
    {N L:ℕ} (R:ℝ)
    (hhi:¬∃(s:Fin (N+1)→Energy D.isOpen)(mu:Fin (N+1)→ℝ),
      (∀i,R < mu i) ∧(∀i,weightU D Z hp (s i)=mu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0))
    (hlo:¬∃(s:Fin (L+1)→Energy D.isOpen)(mu:Fin (L+1)→ℝ),
      (∀i,1 < mu i ∧mu i≤R) ∧(∀i,weightU D Z hp (s i)=mu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0))
    (hlower:N+L∈PaperRelativeIndex.negativeDimensions (physicalQ D Z hp hp)) :
    IsGreatest (PaperRelativeIndex.negativeDimensions (physicalQ D Z hp hp)) (N+L):=by
  obtain ⟨d,hd,hi⟩:=scalar_index_upper_of_mode_caps D hg hp Z hker R hhi hlo
  have he:d=N+L:=le_antisymm hd (hi.2 hlower)
  rwa [he] at hi

end PlanarArxiv.GroundStateEnergy
