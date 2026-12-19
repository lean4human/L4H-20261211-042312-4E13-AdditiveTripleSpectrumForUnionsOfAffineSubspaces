import Mathlib
import Target

open Classical

theorem l4h4E13_mem_product {α β : Type} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t := by
  rw [Finset.product_eq_sprod, Finset.mem_product]

-- cardinality of a coset
theorem l4h4E13_coset_card {n : ℕ} (o : Fin n → ZMod 3) (D : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    ((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - o ∈ D)).card =
      3 ^ Module.finrank (ZMod 3) D := by
  have hD : Fintype.card D = 3 ^ Module.finrank (ZMod 3) D := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := D), ZMod.card]
  rw [← hD, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun (d : D) _ => o + (d : Fin n → ZMod 3))
  · intro d _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
    exact d.2
  · intro d1 _ d2 _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨x - o, hx⟩, Finset.mem_univ _, by simp⟩

-- affine disjointness
theorem l4h4E13_disj_iff {n : ℕ} (oi oj : Fin n → ZMod 3)
    (Di Dj : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    (∀ x, x - oi ∈ Di → x - oj ∉ Dj) ↔ oj - oi ∉ Di ⊔ Dj := by
  constructor
  · intro h hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    apply h (oi + y)
    · simpa using hy
    · have : oi + y - oj = -z := by
        have h2 : oj = oi + (y + z) := by rw [hyz]; abel
        rw [h2]; abel
      rw [this]
      exact Dj.neg_mem hz
  · intro h x hxi hxj
    apply h
    apply Submodule.mem_sup.mpr
    refine ⟨x - oi, hxi, -(x - oj), Dj.neg_mem hxj, ?_⟩
    abel

-- the number of pairs (b1, b2) in coset i × coset j with a + b1 = b2
theorem l4h4E13_pair_count {n : ℕ} (a oi oj : Fin n → ZMod 3)
    (Di Dj : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    ((((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - oi ∈ Di)).product
      ((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - oj ∈ Dj))).filter
      (fun q => a + q.1 = q.2)).card =
    if a + oi - oj ∈ Di ⊔ Dj then 3 ^ Module.finrank (ZMod 3) ↥(Di ⊓ Dj) else 0 := by
  by_cases hc : a + oi - oj ∈ Di ⊔ Dj
  · rw [ite_eq_left hc]
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hc
    have hbase : z - (-y) = a + oi - oj := by rw [sub_neg_eq_add, add_comm]; exact hyz
    have hkey : ∀ q : (Fin n → ZMod 3) × (Fin n → ZMod 3), a + q.1 = q.2 →
        q.2 - oj - z = q.1 - oi - (-y) := by
      intro q heq
      have h1 : q.2 - q.1 = a := by rw [← heq]; abel
      have e : q.2 - oj - z - (q.1 - oi - (-y)) = (q.2 - q.1) - (z - (-y)) + (oi - oj) := by abel
      rw [h1, hbase] at e
      have e2 : (a : Fin n → ZMod 3) - (a + oi - oj) + (oi - oj) = 0 := by abel
      rw [e2] at e
      exact sub_eq_zero.mp e
    have hinf : Fintype.card ↥(Di ⊓ Dj) = 3 ^ Module.finrank (ZMod 3) ↥(Di ⊓ Dj) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := ↥(Di ⊓ Dj)), ZMod.card]
    rw [← hinf, ← Finset.card_univ]
    symm
    apply Finset.card_bij (fun (u : ↥(Di ⊓ Dj)) _ =>
      (oi + (-y) + (u : Fin n → ZMod 3), oj + z + (u : Fin n → ZMod 3)))
    · intro u _
      have hu := Submodule.mem_inf.mp u.2
      rw [Finset.mem_filter, l4h4E13_mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · show oi + -y + (u : Fin n → ZMod 3) - oi ∈ Di
        have : oi + -y + (u : Fin n → ZMod 3) - oi = -y + u := by abel
        rw [this]
        exact Di.add_mem (Di.neg_mem hy) hu.1
      · show oj + z + (u : Fin n → ZMod 3) - oj ∈ Dj
        have : oj + z + (u : Fin n → ZMod 3) - oj = z + u := by abel
        rw [this]
        exact Dj.add_mem hz hu.2
      · show a + (oi + -y + (u : Fin n → ZMod 3)) = oj + z + (u : Fin n → ZMod 3)
        have hyz' : y + z = a + oi - oj := hyz
        have e0 : a + (oi + -y + (u : Fin n → ZMod 3)) - (oj + z + (u : Fin n → ZMod 3)) =
            (a + oi - oj) - (y + z) := by abel
        rw [← hyz', sub_self] at e0
        exact sub_eq_zero.mp e0
    · intro u1 _ u2 _ h
      have := congrArg Prod.fst h
      simp only at this
      exact Subtype.ext (add_left_cancel this)
    · intro q hq
      rw [Finset.mem_filter, l4h4E13_mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      obtain ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, heq⟩ := hq
      refine ⟨⟨q.1 - oi - (-y), ?_⟩, Finset.mem_univ _, ?_⟩
      · apply Submodule.mem_inf.mpr
        refine ⟨Di.sub_mem h1 (Di.neg_mem hy), ?_⟩
        rw [← hkey q heq]
        exact Dj.sub_mem h2 hz
      · apply Prod.ext
        · show oi + -y + (q.1 - oi - -y) = q.1
          abel
        · show oj + z + (q.1 - oi - -y) = q.2
          rw [← hkey q heq]
          abel
  · rw [ite_eq_right hc]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [l4h4E13_mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    obtain ⟨⟨_, hq1⟩, ⟨_, hq2⟩⟩ := hq
    intro heq
    apply hc
    apply Submodule.mem_sup.mpr
    refine ⟨-(q.1 - oi), Di.neg_mem hq1, q.2 - oj, hq2, ?_⟩
    rw [← heq]; abel

-- core counting facts for a pairwise-disjoint union of cosets
theorem l4h4E13_core {n m : ℕ} (hm : 1 ≤ m) (o : Fin m → (Fin n → ZMod 3))
    (D : Fin m → Submodule (ZMod 3) (Fin n → ZMod 3))
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ x : Fin n → ZMod 3, x - o i ∈ D i → x - o j ∉ D j)
    (B : Finset (Fin n → ZMod 3))
    (hB : ∀ x : Fin n → ZMod 3, x ∈ B ↔ ∃ i : Fin m, x - o i ∈ D i) :
    B.card = (∑ i : Fin m, 3 ^ Module.finrank (ZMod 3) (D i)) ∧
    ∀ a : Fin n → ZMod 3,
      ((B.product B).filter (fun q => a + q.1 = q.2)).card =
        ∑ p : Fin m × Fin m,
          (if a + o p.1 - o p.2 ∈ D p.1 ⊔ D p.2 then
            3 ^ Module.finrank (ZMod 3) ↥(D p.1 ⊓ D p.2) else 0) ∧
      ((B.product B).filter (fun q => a + q.1 = q.2)).card ≤ B.card := by
  have hBcard : B.card = ∑ i : Fin m, 3 ^ Module.finrank (ZMod 3) (D i) := by
    have hBeq : B = Finset.univ.biUnion
        (fun i : Fin m => (Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - o i ∈ D i)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact hB x
    rw [hBeq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => l4h4E13_coset_card (o i) (D i))
    · intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
      exact hdisj i j hij x hxi hxj
  refine ⟨hBcard, fun a => ⟨?_, ?_⟩⟩
  · have hidx : ∀ x ∈ B, ∃ i : Fin m, x - o i ∈ D i := fun x hx => (hB x).mp hx
    let idx : (Fin n → ZMod 3) → Fin m := fun x =>
      if hx : x ∈ B then Classical.choose (hidx x hx) else ⟨0, by omega⟩
    have hidx_spec : ∀ x (hx : x ∈ B), x - o (idx x) ∈ D (idx x) := by
      intro x hx
      simp only [idx, dite_eq_left hx]
      exact Classical.choose_spec (hidx x hx)
    have hidx_uniq : ∀ x (i : Fin m), x - o i ∈ D i → idx x = i := by
      intro x i hi
      have hxB : x ∈ B := (hB x).mpr ⟨i, hi⟩
      by_contra hne
      exact hdisj (idx x) i hne x (hidx_spec x hxB) hi
    have hmaps : Set.MapsTo (fun q : (Fin n → ZMod 3) × (Fin n → ZMod 3) => (idx q.1, idx q.2))
        ↑((B.product B).filter (fun q => a + q.1 = q.2)) ↑(Finset.univ : Finset (Fin m × Fin m)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro p _
    have hfiber : (((B.product B).filter (fun q => a + q.1 = q.2)).filter
        (fun q => (idx q.1, idx q.2) = p)) =
        (((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - o p.1 ∈ D p.1)).product
          ((Finset.univ : Finset (Fin n → ZMod 3)).filter (fun x => x - o p.2 ∈ D p.2))).filter
          (fun q => a + q.1 = q.2) := by
      ext q
      simp only [Finset.mem_filter, l4h4E13_mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hq1, hq2⟩, heq⟩, hp⟩
        have e1 : idx q.1 = p.1 := congrArg Prod.fst hp
        have e2 : idx q.2 = p.2 := congrArg Prod.snd hp
        have h1 := hidx_spec q.1 hq1
        have h2 := hidx_spec q.2 hq2
        rw [e1] at h1
        rw [e2] at h2
        exact ⟨⟨h1, h2⟩, heq⟩
      · rintro ⟨⟨h1, h2⟩, heq⟩
        have hq1 : q.1 ∈ B := (hB _).mpr ⟨p.1, h1⟩
        have hq2 : q.2 ∈ B := (hB _).mpr ⟨p.2, h2⟩
        exact ⟨⟨⟨hq1, hq2⟩, heq⟩, Prod.ext (hidx_uniq _ _ h1) (hidx_uniq _ _ h2)⟩
    rw [hfiber]
    exact l4h4E13_pair_count a (o p.1) (o p.2) (D p.1) (D p.2)
  · apply Finset.card_le_card_of_injOn (fun q => q.1)
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, l4h4E13_mem_product] at hq
      exact hq.1.1
    · intro q1 h1 q2 h2 he
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have e1 : a + q1.1 = q1.2 := h1.2
      have e2 : a + q2.1 = q2.2 := h2.2
      have he' : q1.1 = q2.1 := he
      apply Prod.ext he'
      rw [← e1, ← e2, he']

theorem l4h4E13_sum {n : ℕ} (A B : Finset (Fin n → ZMod 3)) :
    ((A.product (B.product B)).filter (fun p => p.1 + p.2.1 = p.2.2)).card =
      ∑ a ∈ A, ((B.product B).filter (fun q => a + q.1 = q.2)).card := by
  have hmaps : Set.MapsTo (fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) × (Fin n → ZMod 3) => p.1)
      ↑((A.product (B.product B)).filter (fun p => p.1 + p.2.1 = p.2.2)) ↑A := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, l4h4E13_mem_product] at hp
    exact hp.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro a ha
  symm
  apply Finset.card_bij (fun q _ => (a, q))
  · intro q hq
    rw [Finset.mem_filter, l4h4E13_mem_product] at hq
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨?_, rfl⟩
    rw [l4h4E13_mem_product, l4h4E13_mem_product]
    exact ⟨⟨ha, hq.1⟩, hq.2⟩
  · intro q1 _ q2 _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [l4h4E13_mem_product, l4h4E13_mem_product] at hp1
    refine ⟨p.2, ?_, ?_⟩
    · rw [Finset.mem_filter, l4h4E13_mem_product]
      refine ⟨hp1.1.2, ?_⟩
      rw [← hp2]; exact hp1.2
    · exact Prod.ext hp2.symm rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n s t k hn hs hsn ht htt hk V value
  constructor
  · -- forward
    rintro ⟨A, B, hAB⟩
    obtain ⟨hAs, hBt, hrep, hval⟩ := hAB
    obtain ⟨m, o, D, hm1, hmk, hdisj, hB⟩ := hrep
    obtain ⟨hBcard, hcore⟩ := l4h4E13_core hm1 o D hdisj B hB
    have hdisj' : ∀ i j : Fin m, i ≠ j → o j - o i ∉ D i ⊔ D j :=
      fun i j hij => (l4h4E13_disj_iff (o i) (o j) (D i) (D j)).mp (hdisj i j hij)
    refine ⟨m, o, D, hm1, hmk, hdisj', hBcard.symm.trans hBt, ?_⟩
    dsimp only
    set w : (Fin n → ZMod 3) → ℕ := fun a => ∑ p : Fin m × Fin m,
            if a + o p.1 - o p.2 ∈ D p.1 ⊔ D p.2 then
              3 ^ Module.finrank (ZMod 3) ↥(D p.1 ⊓ D p.2) else 0 with hw
    have hww : ∀ a, w a = ((B.product B).filter (fun q => a + q.1 = q.2)).card :=
      fun a => ((hcore a).1).symm
    have hwle : ∀ a, w a < t + 1 := fun a =>
      Nat.lt_succ_of_le (by rw [hww a, ← hBt]; exact (hcore a).2)
    refine ⟨fun j => (A.filter (fun a => w a = j.val)).card, ?_, ?_, ?_⟩
    · intro j
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.2
    · rw [← hAs]
      have hmaps : Set.MapsTo (fun a => (⟨w a, hwle a⟩ : Fin (t + 1)))
          ↑A ↑(Finset.univ : Finset (Fin (t + 1))) := fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
    · rw [← hval, l4h4E13_sum]
      rw [Finset.sum_congr rfl (fun a _ => (hww a).symm)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => (⟨w a, hwle a⟩ : Fin (t + 1)))
        (t := (Finset.univ : Finset (Fin (t + 1)))) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro j _
      have hfeq : (A.filter (fun a => (⟨w a, hwle a⟩ : Fin (t + 1)) = j)) =
          A.filter (fun a => w a = j.val) := by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hj⟩
          exact ⟨ha, congrArg Fin.val hj⟩
        · rintro ⟨ha, hj⟩
          exact ⟨ha, Fin.ext hj⟩
      rw [hfeq]
      symm
      rw [Finset.sum_congr rfl (fun a ha => ?_), Finset.sum_const, smul_eq_mul, mul_comm]
      simp only [Finset.mem_filter] at ha
      exact ha.2
  · -- backward
    rintro ⟨m, o, D, hm1, hmk, hdisj', hsumD, hrest⟩
    dsimp only at hrest
    obtain ⟨counts, hcounts, hcs, hcv⟩ := hrest
    have hdisj : ∀ i j : Fin m, i ≠ j → ∀ x : Fin n → ZMod 3, x - o i ∈ D i → x - o j ∉ D j :=
      fun i j hij => (l4h4E13_disj_iff (o i) (o j) (D i) (D j)).mpr (hdisj' i j hij)
    set B : Finset (Fin n → ZMod 3) := Finset.univ.filter (fun x => ∃ i : Fin m, x - o i ∈ D i) with hBdef
    have hB : ∀ x : Fin n → ZMod 3, x ∈ B ↔ ∃ i : Fin m, x - o i ∈ D i := by
      intro x; rw [hBdef]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hBcard, hcore⟩ := l4h4E13_core hm1 o D hdisj B hB
    have hBt : B.card = t := hBcard.trans hsumD
    set w : (Fin n → ZMod 3) → ℕ := fun a => ∑ p : Fin m × Fin m,
            if a + o p.1 - o p.2 ∈ D p.1 ⊔ D p.2 then
              3 ^ Module.finrank (ZMod 3) ↥(D p.1 ⊓ D p.2) else 0 with hw
    have hww : ∀ a, w a = ((B.product B).filter (fun q => a + q.1 = q.2)).card :=
      fun a => ((hcore a).1).symm
    have hwle : ∀ a, w a < t + 1 := fun a =>
      Nat.lt_succ_of_le (by rw [hww a, ← hBt]; exact (hcore a).2)
    have hex : ∀ j : Fin (t + 1), ∃ Aj : Finset (Fin n → ZMod 3),
        Aj ⊆ (Finset.univ : Finset (Fin n → ZMod 3)).filter (fun a => w a = j.val) ∧ Aj.card = counts j :=
      fun j => Finset.exists_subset_card_eq (hcounts j)
    choose Aj hAjsub hAjcard using hex
    have hAjmem : ∀ j a, a ∈ Aj j → w a = j.val := by
      intro j a ha
      have := hAjsub j ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    set A : Finset (Fin n → ZMod 3) := Finset.univ.biUnion Aj with hAdef
    have hAmem : ∀ a, a ∈ A → ∃ j, a ∈ Aj j := by
      intro a ha
      rw [hAdef, Finset.mem_biUnion] at ha
      obtain ⟨j, _, hj⟩ := ha
      exact ⟨j, hj⟩
    have hpd : (↑(Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))).PairwiseDisjoint Aj := by
      intro j _ j' _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact hne (Fin.ext (by rw [← hAjmem j a ha, ← hAjmem j' a ha']))
    have hAcard : A.card = s := by
      rw [hAdef, Finset.card_biUnion hpd, ← hcs]
      exact Finset.sum_congr rfl (fun j _ => hAjcard j)
    refine ⟨A, B, hAcard, hBt, ⟨m, o, D, hm1, hmk, hdisj, hB⟩, ?_⟩
    rw [l4h4E13_sum, ← hcv]
    simp_rw [← hww]
    rw [hAdef, Finset.sum_biUnion hpd]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_congr rfl (fun a ha => hAjmem j a ha), Finset.sum_const, smul_eq_mul, hAjcard,
      mul_comm]
