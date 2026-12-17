import Mathlib

def wishpool_target_prop : Prop :=
  let progressionFree (k : ℕ) (A : Finset ℤ) : Prop :=
    ¬ (∃ a d : ℤ, 0 < d ∧ ∀ i : ℕ, i < k → a + (i : ℤ) * d ∈ A)
  let R (k N : ℕ) : ℕ :=
    sSup ({m : ℕ | ∃ B : Finset ℤ,
      B ⊆ Finset.Icc (1 : ℤ) (N : ℤ) ∧ progressionFree k B ∧ B.card = m} : Set ℕ)
  let G (k N : ℕ) : ℕ :=
    sSup ({m : ℕ | ∀ A : Finset ℤ, A.card = N →
      ∃ B : Finset ℤ, B ⊆ A ∧ progressionFree k B ∧ m ≤ B.card} : Set ℕ)
  ∀ k : ℕ, 3 ≤ k →
    ∃ C N₀ : ℕ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → R k N < G k N + C
