import Mathlib.Tactic

/-!
A faithful abstract mass version of the paper's
`lem:Pohozaev-no-additional-mass` (source lines 7146--7170).

The symbols `ball n R` denote source integrals over a radius-R inner ball,
with the finite-domain sources extended by zero. `total n` is the integral
over the entire rescaled physical core. No PDE or integration theorem is
postulated here. Fixed-ball integral convergence and exhaustion of the
limiting entire mass are explicit inputs. Their derivation from the paper's
C²_loc convergence and finite exponential mass is an analytic bridge, not
proved by this file. The conclusions of this file are genuine theorems,
including the epsilon / radius / index tightness statement.
-/

namespace PlanarMass

/-- Ordinary convergence of a real sequence, spelled out with epsilon/N. -/
def SeqConverges (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n - a| < ε

/-- Exhaustion of an entire limiting mass by balls of real radius. -/
def RadiusConverges (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → |f R - a| < ε

/-- Passing an inequality to two sequential limits. -/
theorem seq_limit_le {f g : ℕ → ℝ} {a b : ℝ}
    (hf : SeqConverges f a) (hg : SeqConverges g b)
    (hfg : ∀ n, f n ≤ g n) : a ≤ b := by
  by_contra h
  have hab : b < a := lt_of_not_ge h
  have he : 0 < (a - b) / 3 := by linarith
  obtain ⟨Nf, hNf⟩ := hf ((a - b) / 3) he
  obtain ⟨Ng, hNg⟩ := hg ((a - b) / 3) he
  have hfl := (abs_lt.mp (hNf (max Nf Ng) (le_max_left _ _))).1
  have hgu := (abs_lt.mp (hNg (max Nf Ng) (le_max_right _ _))).2
  have hle := hfg (max Nf Ng)
  linarith

/-- Ball-mass convergence plus positivity yields the missing total-mass
inequality. It is derived here, not assumed in the final theorem. -/
theorem entire_mass_le_total_limit
    {total : ℕ → ℝ} {ball : ℕ → ℝ → ℝ} {inner : ℝ → ℝ}
    {a A : ℝ}
    (htotal : SeqConverges total A)
    (hlocal : ∀ R, 0 ≤ R → SeqConverges (fun n => ball n R) (inner R))
    (hexhaust : RadiusConverges inner a)
    (hball : ∀ n R, 0 ≤ R → ball n R ≤ total n) : a ≤ A := by
  have hinner : ∀ R, 0 ≤ R → inner R ≤ A := by
    intro R hR
    exact seq_limit_le (hlocal R hR) htotal (fun n => hball n R hR)
  by_contra h
  have hAa : A < a := lt_of_not_ge h
  obtain ⟨R₀, hR₀, hR⟩ := hexhaust ((a - A) / 2) (by linarith)
  have hlo := (abs_lt.mp (hR R₀ (le_refl R₀))).1
  have hle := hinner R₀ hR₀
  linarith

/-- The strict Pohozaev algebra eliminates both additional masses. -/
theorem pohozaev_no_additional_mass_algebra {a b A B : ℝ}
    (ha : 2 < a) (hb : 2 < b)
    (hab : a * b = 2 * (a + b))
    (haA : a ≤ A) (hbB : b ≤ B)
    (hAB : A * B ≤ 2 * (A + B)) : A = a ∧ B = b := by
  have hx : 0 ≤ A - a := sub_nonneg.mpr haA
  have hy : 0 ≤ B - b := sub_nonneg.mpr hbB
  have hxy : 0 ≤ (A - a) * (B - b) := mul_nonneg hx hy
  have htx : 0 ≤ (b - 2) * (A - a) :=
    mul_nonneg (by linarith) hx
  have hty : 0 ≤ (a - 2) * (B - b) :=
    mul_nonneg (by linarith) hy
  have hxzero : A = a := by
    by_contra hne
    have hxpos : 0 < A - a := sub_pos.mpr (lt_of_le_of_ne haA (Ne.symm hne))
    have htxpos : 0 < (b - 2) * (A - a) :=
      mul_pos (by linarith) hxpos
    nlinarith
  have hyzero : B = b := by
    by_contra hne
    have hypos : 0 < B - b := sub_pos.mpr (lt_of_le_of_ne hbB (Ne.symm hne))
    have htypos : 0 < (a - 2) * (B - b) :=
      mul_pos (by linarith) hypos
    nlinarith
  exact ⟨hxzero, hyzero⟩

/-- One source has a small tail, for every sufficiently large radius,
with the sequence threshold allowed to depend on that radius. -/
theorem tightness_from_mass_convergence
    {total : ℕ → ℝ} {ball : ℕ → ℝ → ℝ} {inner : ℝ → ℝ} {a : ℝ}
    (htotal : SeqConverges total a)
    (hlocal : ∀ R, 0 ≤ R → SeqConverges (fun n => ball n R) (inner R))
    (hexhaust : RadiusConverges inner a)
    (hball : ∀ n R, 0 ≤ R → ball n R ≤ total n) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        0 ≤ total n - ball n R ∧ total n - ball n R < ε := by
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨R₀, hR₀, hR⟩ := hexhaust (ε / 3) he
  refine ⟨R₀, hR₀, ?_⟩
  intro R hRlarge
  have hRpos : 0 ≤ R := le_trans hR₀ hRlarge
  obtain ⟨Nt, hNt⟩ := htotal (ε / 3) he
  obtain ⟨Nb, hNb⟩ := hlocal R hRpos (ε / 3) he
  refine ⟨max Nt Nb, ?_⟩
  intro n hn
  have htu := (abs_lt.mp (hNt n (le_trans (le_max_left _ _) hn))).2
  have hbl := (abs_lt.mp (hNb n (le_trans (le_max_right _ _) hn))).1
  have hil := (abs_lt.mp (hR R hRlarge)).1
  refine ⟨sub_nonneg.mpr (hball n R hRpos), ?_⟩
  linarith

/-- Full abstract content of the no-additional-mass lemma: the local-to-total
mass inequalities are derived, Pohozaev forces equality, and both tails are
tight with all epsilon / radius / sequence quantifiers displayed. -/
theorem pohozaev_no_additional_mass_and_tightness
    {totalF totalG : ℕ → ℝ} {ballF ballG : ℕ → ℝ → ℝ}
    {innerF innerG : ℝ → ℝ} {a b A B : ℝ}
    (ha : 2 < a) (hb : 2 < b)
    (hab : a * b = 2 * (a + b))
    (hAB : A * B ≤ 2 * (A + B))
    (htF : SeqConverges totalF A) (htG : SeqConverges totalG B)
    (hlF : ∀ R, 0 ≤ R → SeqConverges (fun n => ballF n R) (innerF R))
    (hlG : ∀ R, 0 ≤ R → SeqConverges (fun n => ballG n R) (innerG R))
    (heF : RadiusConverges innerF a) (heG : RadiusConverges innerG b)
    (hbF : ∀ n R, 0 ≤ R → 0 ≤ ballF n R ∧ ballF n R ≤ totalF n)
    (hbG : ∀ n R, 0 ≤ R → 0 ≤ ballG n R ∧ ballG n R ≤ totalG n) :
    A = a ∧ B = b ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 ≤ R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          0 ≤ totalF n - ballF n R ∧
          0 ≤ totalG n - ballG n R ∧
          (totalF n - ballF n R) + (totalG n - ballG n R) < ε := by
  have haA : a ≤ A := entire_mass_le_total_limit htF hlF heF
    (fun n R hR => (hbF n R hR).2)
  have hbB : b ≤ B := entire_mass_le_total_limit htG hlG heG
    (fun n R hR => (hbG n R hR).2)
  obtain ⟨hAa, hBb⟩ := pohozaev_no_additional_mass_algebra ha hb hab haA hbB hAB
  refine ⟨hAa, hBb, ?_⟩
  have htFa : SeqConverges totalF a := hAa ▸ htF
  have htGb : SeqConverges totalG b := hBb ▸ htG
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  obtain ⟨RF, hRF, hF⟩ := tightness_from_mass_convergence htFa hlF heF
    (fun n R hR => (hbF n R hR).2) (ε / 2) he
  obtain ⟨RG, hRG, hG⟩ := tightness_from_mass_convergence htGb hlG heG
    (fun n R hR => (hbG n R hR).2) (ε / 2) he
  refine ⟨max RF RG, le_trans hRF (le_max_left _ _), ?_⟩
  intro R hR
  obtain ⟨NF, hNF⟩ := hF R (le_trans (le_max_left _ _) hR)
  obtain ⟨NG, hNG⟩ := hG R (le_trans (le_max_right _ _) hR)
  refine ⟨max NF NG, ?_⟩
  intro n hn
  obtain ⟨hFnonneg, hFsmall⟩ := hNF n (le_trans (le_max_left _ _) hn)
  obtain ⟨hGnonneg, hGsmall⟩ := hNG n (le_trans (le_max_right _ _) hn)
  exact ⟨hFnonneg, hGnonneg, by linarith⟩

#print axioms seq_limit_le
#print axioms entire_mass_le_total_limit
#print axioms pohozaev_no_additional_mass_algebra
#print axioms tightness_from_mass_convergence
#print axioms pohozaev_no_additional_mass_and_tightness

end PlanarMass

