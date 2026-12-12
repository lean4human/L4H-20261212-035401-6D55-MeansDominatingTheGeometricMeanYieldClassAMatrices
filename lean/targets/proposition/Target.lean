import Mathlib

def wishpool_target_prop : Prop :=
  let numPosEig (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
    if h : M.IsHermitian then
      (Finset.univ.filter fun i => 0 < h.eigenvalues i).card
    else 0
  let inClassA (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
    (∀ i j, 0 < M i j) ∧ numPosEig n M = 1
  ∀ m : ℝ → ℝ → ℝ,
    (∀ a b : ℝ, 0 < a → 0 < b → m a b = m b a) →
    (∀ a b : ℝ, 0 < a → 0 < b → min a b ≤ m a b ∧ m a b ≤ max a b) →
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → m (c * a) (c * b) = c * m a b) →
    (∀ a b c d : ℝ, 0 < a → 0 < b → a ≤ c → b ≤ d → m a b ≤ m c d) →
    ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} →
    (∀ a b : ℝ, 0 < a → 0 < b → Real.sqrt (a * b) ≤ m a b) →
    ∀ (n : ℕ) (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
      inClassA (n + 1) (fun i j => m (a i) (a j))
