import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic

abbrev Pt75 := ℝ × ℝ
abbrev Edge75 (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

def turn75 (a b c : Pt75) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def general75 {n : ℕ} (p : Fin n → Pt75) : Prop :=
  Function.Injective p ∧ ∀ i j k, i ≠ j → i ≠ k → j ≠ k → turn75 (p i) (p j) (p k) ≠ 0

def inside75 {n : ℕ} (p : Fin n → Pt75) (e : Edge75 n) : Set Pt75 :=
  openSegment ℝ (p e.val.1) (p e.val.2)

def crosses75 {n : ℕ} (p : Fin n → Pt75) (e f : Edge75 n) : Prop :=
  e ≠ f ∧ (inside75 p e ∩ inside75 p f).Nonempty

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∃ p : Fin n → Pt75, general75 p ∧
    ∃ S : Finset (Edge75 n), S.card = n / 2 ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → crosses75 p e f