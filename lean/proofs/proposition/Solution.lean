import Target
import Mathlib.Tactic

private def parabola (x : ℝ) : Pt75 := (x, x ^ 2)

private theorem parabola_general (n : ℕ) :
    general75 (fun i : Fin n => parabola i.val) := by
  constructor
  · intro i j h
    apply Fin.ext
    have he : (i.val : ℝ) = j.val := congrArg Prod.fst h
    exact_mod_cast he
  · intro i j k hij hik hjk
    have distinct (i j : Fin n) (h : i ≠ j) : (i.val : ℝ) ≠ j.val := by
      intro he
      apply h
      apply Fin.ext
      exact_mod_cast he
    have hfactor : turn75 (parabola i.val) (parabola j.val) (parabola k.val) =
        ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
      unfold turn75 parabola
      dsimp
      ring
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (distinct j i hij.symm))
      (sub_ne_zero.mpr (distinct k i hik.symm))) (sub_ne_zero.mpr (distinct k j hjk.symm))

private theorem chord_point {a c x : ℝ} (hax : a < x) (hxc : x < c) :
    (x, (a + c) * x - a * c) ∈ openSegment ℝ (parabola a) (parabola c) := by
  have hac : a < c := hax.trans hxc
  let t := (x - a) / (c - a)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.mpr hax) (sub_pos.mpr hac),
    (div_lt_one (sub_pos.mpr hac)).mpr (by linarith)⟩
  have h := lineMap_mem_openSegment ℝ (parabola a) (parabola c) ht
  convert h using 1
  rw [AffineMap.lineMap_apply_module]
  apply Prod.ext
  · change x = (1 - t) * a + t * c
    dsimp [t]
    field_simp
    ring
  · change (a + c) * x - a * c = (1 - t) * a ^ 2 + t * c ^ 2
    dsimp [t]
    field_simp
    ring

private theorem interleaving_chords {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (openSegment ℝ (parabola a) (parabola c) ∩
      openSegment ℝ (parabola b) (parabola d)).Nonempty := by
  let den := b + d - a - c
  have hden : 0 < den := by dsimp [den]; linarith
  let x := (b * d - a * c) / den
  have hbx : b < x := by
    apply (lt_div_iff₀ hden).mpr
    dsimp [den]
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  have hxc : x < c := by
    apply (div_lt_iff₀ hden).mpr
    dsimp [den]
    nlinarith [mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hcd)]
  have he : (a + c) * x - a * c = (b + d) * x - b * d := by
    have hx : x * den = b * d - a * c := div_mul_cancel₀ _ hden.ne'
    dsimp [den] at hx
    linarith
  refine ⟨(x, (a + c) * x - a * c), chord_point (hab.trans hbx) hxc, ?_⟩
  rw [he]
  exact chord_point hbx (hxc.trans hcd)

private def pairedEdge (n : ℕ) (i : Fin (n / 2)) : Edge75 n :=
  ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨i.val + n / 2, by have := i.isLt; omega⟩),
    by have := i.isLt; change i.val < i.val + n / 2; omega⟩

private def pairedEmbedding (n : ℕ) : Fin (n / 2) ↪ Edge75 n :=
  ⟨pairedEdge n, fun _ _ h => Fin.ext (congrArg (fun e : Edge75 n => e.val.1.val) h)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  refine ⟨fun i => parabola i.val, parabola_general n,
    Finset.univ.map (pairedEmbedding n), by simp, ?_⟩
  have crossOrdered (i j : Fin (n / 2)) (hij : i < j) :
      (inside75 (fun k => parabola k.val) (pairedEdge n i) ∩
        inside75 (fun k => parabola k.val) (pairedEdge n j)).Nonempty := by
    apply interleaving_chords
    · exact_mod_cast hij
    · exact_mod_cast Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left _ _)
    · exact_mod_cast Nat.add_lt_add_right hij (n / 2)
  intro e he f hf hef
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hf
  refine ⟨hef, ?_⟩
  have hij : i ≠ j := fun h => hef (congrArg (pairedEmbedding n) h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact crossOrdered i j h
  · rw [Set.inter_comm]
    exact crossOrdered j i h
