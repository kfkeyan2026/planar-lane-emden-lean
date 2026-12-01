import PaperMorseScalarSpectrum
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy

/-- Counting the two parts of one actual finite orthogonal family. No
independently chosen spectral spaces or assumed spectral ordering is used. -/
theorem finite_spectral_partition_card_bound
    {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d N L:ℕ} (W:H→H) (g:Fin d→H) (mu:Fin d→ℝ) (R:ℝ)
    (hmu:∀i,1 < mu i) (he:∀i,W (g i)=mu i • g i)
    (hg:∀i,g i≠0) (hort:∀i j,i≠j→inner ℝ (g i) (g j)=0)
    (hhi:¬∃(s:Fin (N+1)→H)(nu:Fin (N+1)→ℝ),
      (∀i,R < nu i) ∧(∀i,W (s i)=nu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0))
    (hlo:¬∃(s:Fin (L+1)→H)(nu:Fin (L+1)→ℝ),
      (∀i,1 < nu i ∧nu i≤R) ∧(∀i,W (s i)=nu i • s i) ∧
      (∀i,s i≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0)) : d≤N+L := by
  classical
  let I:Type:={i:Fin d // R < mu i}
  let J:Type:={i:Fin d // ¬R < mu i}
  have hI:Fintype.card I≤N:=by
    by_contra hn
    have hc:N+1≤Fintype.card I:=by omega
    obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (N+1))≤Fintype.card I by simpa using hc)
    apply hhi
    refine ⟨fun i=>g (e i).val,fun i=>mu (e i).val,
      fun i=>(e i).property,fun i=>he _,fun i=>hg _,?_⟩
    intro i j hij
    exact hort _ _ (fun hh=>hij (e.injective (Subtype.ext hh)))
  have hJ:Fintype.card J≤L:=by
    by_contra hn
    have hc:L+1≤Fintype.card J:=by omega
    obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (L+1))≤Fintype.card J by simpa using hc)
    apply hlo
    refine ⟨fun i=>g (e i).val,fun i=>mu (e i).val,
      fun i=>⟨hmu _,le_of_not_gt (e i).property⟩,fun i=>he _,fun i=>hg _,?_⟩
    intro i j hij
    exact hort _ _ (fun hh=>hij (e.injective (Subtype.ext hh)))
  have hsum:Fintype.card J=d-Fintype.card I:=by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_compl (fun i:Fin d=>R < mu i)
  have hle:Fintype.card I≤d:=by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i:Fin d=>R < mu i)
  omega

end PlanarArxiv.GroundStateEnergy
