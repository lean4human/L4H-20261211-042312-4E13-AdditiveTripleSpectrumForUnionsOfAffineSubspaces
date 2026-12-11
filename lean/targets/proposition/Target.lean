import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ n s t k : ℕ,
      1 ≤ n → 1 ≤ s → s ≤ 3 ^ n → 1 ≤ t → t ≤ 3 ^ n → 1 ≤ k →
      let V := Fin n → ZMod 3
      ∀ value : ℕ,
        (∃ A B : Finset V,
          A.card = s ∧ B.card = t ∧
          (∃ (m : ℕ) (offsets : Fin m → V) (directions : Fin m → Submodule (ZMod 3) V),
            1 ≤ m ∧ m ≤ k ∧
            (∀ i j : Fin m, i ≠ j → ∀ x : V,
              x - offsets i ∈ directions i → x - offsets j ∉ directions j) ∧
            (∀ x : V, x ∈ B ↔ ∃ i : Fin m, x - offsets i ∈ directions i)) ∧
          ((A.product (B.product B)).filter (fun p => p.1 + p.2.1 = p.2.2)).card =
            value) ↔
        (∃ (m : ℕ) (offsets : Fin m → V) (directions : Fin m → Submodule (ZMod 3) V),
          1 ≤ m ∧ m ≤ k ∧
          (∀ i j : Fin m, i ≠ j → offsets j - offsets i ∉ directions i ⊔ directions j) ∧
          Finset.sum Finset.univ
            (fun i : Fin m => 3 ^ Module.finrank (ZMod 3) ↥(directions i)) = t ∧
          let weight : V → ℕ := fun a =>
            Finset.sum Finset.univ (fun p : Fin m × Fin m =>
              if a + offsets p.1 - offsets p.2 ∈ directions p.1 ⊔ directions p.2 then
                3 ^ Module.finrank (ZMod 3) ↥(directions p.1 ⊓ directions p.2)
              else 0)
          ∃ counts : Fin (t + 1) → ℕ,
            (∀ j : Fin (t + 1),
              counts j ≤ ((Finset.univ : Finset V).filter (fun a => weight a = j.val)).card) ∧
            Finset.sum Finset.univ counts = s ∧
            Finset.sum Finset.univ (fun j : Fin (t + 1) => j.val * counts j) = value)
