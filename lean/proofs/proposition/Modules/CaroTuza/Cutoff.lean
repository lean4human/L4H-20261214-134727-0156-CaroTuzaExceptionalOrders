import Mathlib
import Target
import CaroTuza.Encoding

open Finset SimpleGraph
open scoped BigOperators
open private ctBaseSize ctPathBound ctSquareBudget from Target

/-- The deletion budget ensures at least two untouched vertices in each part. -/
theorem carotuza_clean_capacity (budget q missing affected : Nat) (offset : Int)
    (budget_bound : offset * offset + 2 * (missing : Int) < budget)
    (affected_le : affected ≤ missing)
    (q_bound : budget / 2 + 2 ≤ q) :
    (affected : Int) + 2 ≤ (q : Int) + offset := by
  have square : 0 ≤ (offset + 1) * (offset + 1) := by
    by_cases h : 0 ≤ offset + 1
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul] at square
  omega

namespace CaroTuza

variable {r : ℕ}

def pathBlock (a b i : Fin r) : List (Fin r × Fin 2) :=
  if i = a then [(a,0), (b,0), (a,1)] else [(i,0)]

theorem pathBlock_length (a b : Fin r) (indices : List (Fin r)) :
    (indices.flatMap (pathBlock a b)).length = indices.length + 2 * indices.count a := by
  induction indices with
  | nil => simp
  | cons i l ih =>
    by_cases h : i = a <;> simp [pathBlock, h, ih] <;> omega

theorem tied_parts_path (weight : Fin r → ℕ) (a b : Fin r) (distinct : a ≠ b)
    (tied : weight a = weight b) (r_two : 2 ≤ r) :
    ∃ xs : List (Fin r × Fin 2), xs.length = r+1 ∧ xs.Nodup ∧
      xs.IsChain (fun x y => x.1 ≠ y.1 ∧ weight x.1 ≤ weight y.1) := by
  let indices := ((univ : Finset (Fin r)).erase b).toList.mergeSort (fun i j => decide (weight i ≤ weight j))
  have contains (i : Fin r) : i ∈ indices ↔ i ≠ b := by simp [indices]
  have unique : indices.Nodup := by
    exact (Finset.nodup_toList _).perm (List.mergeSort_perm _ _).symm
  have sorted : indices.Pairwise (fun i j => weight i ≤ weight j) := by
    unfold indices
    have h := List.pairwise_mergeSort (le := fun i j : Fin r => decide (weight i ≤ weight j))
      (by intro i j k; simp only [decide_eq_true_eq]; exact le_trans) (by intro i j; simp; exact le_total _ _)
      ((univ : Finset (Fin r)).erase b).toList
    simpa only [decide_eq_true_eq] using h
  have len : indices.length = r - 1 := by simp [indices, Finset.card_erase_of_mem]
  have hit : a ∈ indices := (contains _).mpr distinct
  have once : indices.count a = 1 := List.count_eq_one_of_mem unique hit
  have block_mem (i : Fin r) (p : Fin r × Fin 2) (hp : p ∈ pathBlock a b i) :
      (p.1 = i ∨ (i = a ∧ p.1 = b)) ∧ weight p.1 = weight i := by
    by_cases eq : i = a
    · subst i
      have hp' : p = (a,0) ∨ p = (b,0) ∨ p = (a,1) := by
        simpa [pathBlock] using hp
      rcases hp' with h | h | h <;> rw [h] <;> simp [tied]
    · simp [pathBlock, eq] at hp
      subst p
      simp
  let R := fun x y : Fin r × Fin 2 => x.1 ≠ y.1 ∧ weight x.1 ≤ weight y.1
  have inside (i : Fin r) : (pathBlock a b i).IsChain R := by
    by_cases eq : i = a
    · subst i
      simp [pathBlock, R, distinct, Ne.symm distinct, tied]
    · simp [pathBlock, eq]
  have separated (i j : Fin r) (ij : i ≠ j) (ib : i ≠ b) (jb : j ≠ b)
      (x y : Fin r × Fin 2) (hx : x ∈ pathBlock a b i) (hy : y ∈ pathBlock a b j) : x.1 ≠ y.1 := by
    have hx := (block_mem i x hx).1
    have hy := (block_mem j y hy).1
    rcases hx with h | ⟨h, hx⟩ <;> rcases hy with k | ⟨k, hy⟩
    · rw [h,k]; exact ij
    · rw [h,hy]; exact ib
    · rw [hx,k]; exact jb.symm
    · exact (ij (h.trans k.symm)).elim
  refine ⟨indices.flatMap (pathBlock a b), ?_, ?_, ?_⟩
  · rw [pathBlock_length, len, once]
    omega
  · rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases eq : i = a
      · subst i
        simp [pathBlock, distinct]
      · simp [pathBlock, eq]
    · apply unique.imp_of_mem
      intro i j hi hj ij
      exact List.disjoint_left.mpr fun v hi' hj' =>
        separated i j ij ((contains i).mp hi) ((contains j).mp hj) v v hi' hj' rfl
  · rw [List.flatMap_def]
    apply (List.isChain_flatten ?_).mpr
    · constructor
      · intro l hl
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
        exact inside i
      · rw [List.isChain_map]
        apply ((unique.and sorted).imp_of_mem (l := indices) ?_).isChain
        intro i j hi hj h x hx y hy
        have hx' := List.mem_of_mem_getLast? hx
        have hy' := List.mem_of_mem_head? hy
        refine ⟨separated i j h.1 ((contains i).mp hi) ((contains j).mp hj) x y hx' hy', ?_⟩
        rw [(block_mem i x hx').2, (block_mem j y hy').2]
        exact h.2
    · intro h
      obtain ⟨i, hi, empty⟩ := List.mem_map.mp h
      by_cases eq : i = a <;> simp [pathBlock, eq] at empty

end CaroTuza

namespace CaroTuza

theorem clean_path_for_tied_parts {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (hcross : G ≤ crossGraph part)
    (capacity : ∀ i, 2 ≤ (cleanVertices part (affectedVertices (missingEdges part G)) i).card)
    (a b : Fin r) (distinct : a ≠ b) (tied : partCount part a = partCount part b) (large : 2 ≤ r) :
    ∃ xs : List V, xs.length = r+1 ∧ xs.Nodup ∧ xs.IsChain G.Adj ∧
      xs.IsChain (fun u v => G.degree u ≤ G.degree v) := by
  classical
  let M := affectedVertices (missingEdges part G)
  let slots := cleanVertices part M
  let chosen (i : Fin r) : Fin 2 → ↥(slots i) :=
    fun h => (Finset.equivFinOfCardEq (s := slots i) rfl).symm (Fin.castLE (capacity i) h)
  let point : Fin r × Fin 2 → V := fun v => (chosen v.1 v.2).1
  have chosen_part (v : Fin r × Fin 2) : part (point v) = v.1 :=
    ((mem_filter.mp (chosen v.1 v.2).2).2).2
  have chosen_clean (v : Fin r × Fin 2) : point v ∉ M :=
    ((mem_filter.mp (chosen v.1 v.2).2).2).1
  have injective : Function.Injective point := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have same : i = k := (chosen_part (i,j)).symm.trans ((congrArg part h).trans (chosen_part (k,l)))
    subst k
    congr 1
    apply Fin.castLE_injective (capacity i)
    apply (Finset.equivFinOfCardEq (s := slots i) rfl).symm.injective
    exact Subtype.ext h
  let weight (i : Fin r) := Fintype.card V - partCount part i
  have degree_eq (v : Fin r × Fin 2) : G.degree (point v) = weight v.1 := by
    change (G.neighborFinset (point v)).card = _
    rw [untouched_neighbors part G hcross _ (chosen_clean v)]
    change (crossGraph part).degree (point v) = _
    have h := cross_degree_add part (point v)
    rw [chosen_part] at h
    unfold weight
    omega
  obtain ⟨xs, hlen, hnd, hs⟩ := tied_parts_path weight a b distinct (by simp [weight, tied]) large
  refine ⟨xs.map point, by simpa using hlen, hnd.map injective, ?_, ?_⟩
  · rw [List.isChain_map]
    apply hs.imp
    intro u v h
    rw [adj_iff_cross_and_present part G hcross, chosen_part, chosen_part]
    refine ⟨h.1, ?_⟩
    intro hm
    exact chosen_clean u ((mem_affectedVertices _ _).mpr ⟨_,hm,by simp⟩)
  · rw [List.isChain_map]
    apply hs.imp
    intro u v h
    simpa [degree_eq] using h.2

end CaroTuza

namespace CaroTuza

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def markedInPart (part : V → I) (M : Finset V) (i : I) : Finset V :=
  univ.filter fun v => v ∈ M ∧ part v = i

theorem partition_counts (part : V → I) (M : Finset V) (i : I) :
    (markedInPart part M i).card + (cleanVertices part M i).card = partCount part i := by
  unfold markedInPart cleanVertices partCount
  have first : (univ.filter fun v => v ∈ M ∧ part v = i) =
      ((univ : Finset V).filter fun v => part v = i).filter (fun v => v ∈ M) := by
    ext v
    simp [and_comm]
  have second : (univ.filter fun v => v ∉ M ∧ part v = i) =
      ((univ : Finset V).filter fun v => part v = i).filter (fun v => v ∉ M) := by
    ext v
    simp [and_comm]
  rw [first, second]
  exact card_filter_add_card_filter_not (s := univ.filter fun v => part v = i) (p := fun v => v ∈ M)

theorem part_incidence_bound (part : V → I) (F : Finset (Sym2 V))
    (crossing : ∀ e ∈ F, e ∈ (crossGraph part).edgeFinset) (i : I) :
    (markedInPart part (affectedVertices F) i).card ≤ F.card := by
  classical
  let names := markedInPart part (affectedVertices F) i
  have has_edge (a : names) : ∃ e ∈ F, a.1 ∈ e := (mem_affectedVertices _ _).mp ((mem_filter.mp a.2).2).1
  let chooseEdge : names → F := fun a => ⟨Classical.choose (has_edge a), (Classical.choose_spec (has_edge a)).1⟩
  have injective : Function.Injective chooseEdge := by
    intro a b same
    have edges : Classical.choose (has_edge a) = Classical.choose (has_edge b) := congrArg Subtype.val same
    let e := Classical.choose (has_edge a)
    have ha : a.1 ∈ e := (Classical.choose_spec (has_edge a)).2
    have hb : b.1 ∈ e := by
      rw [show e = Classical.choose (has_edge b) from edges]
      exact (Classical.choose_spec (has_edge b)).2
    have hmem : e ∈ (crossGraph part).edgeFinset := crossing _ (Classical.choose_spec (has_edge a)).1
    have same_part : part a.1 = part b.1 := ((mem_filter.mp a.2).2).2.trans (((mem_filter.mp b.2).2).2.symm)
    apply Subtype.ext
    revert ha hb hmem
    induction e using Sym2.ind with
    | h u v =>
      intro ha hb he
      have different : part u ≠ part v := mem_edgeFinset.mp he
      simp only [Sym2.mem_iff] at ha hb
      rcases ha with h | h <;> rcases hb with k | k
      · exact h.trans k.symm
      · rw [h,k] at same_part
        exact (different same_part).elim
      · rw [h,k] at same_part
        exact (different same_part.symm).elim
      · exact h.trans k.symm
  have bound := Fintype.card_le_of_injective chooseEdge injective
  simpa only [Fintype.card_coe] using bound

end CaroTuza

namespace CaroTuza

theorem sizes_repeated_of_strict_gain {n r : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (part : Fin n → Fin r) (surj : Function.Surjective part)
    (hcross : G ≤ crossGraph part)
    (gain : ∀ a : List ℕ, (a.length=r ∧ a.sum=n ∧ a.Pairwise (· < ·) ∧ (∀ x ∈ a, 1 ≤ x)) →
      n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card) :
    ∃ i j : Fin r, i ≠ j ∧ partCount part i = partCount part j := by
  classical
  by_contra! no_repeat
  have injective : Function.Injective (partCount part) := fun i j eq => by
    by_contra! ne
    exact no_repeat i j ne eq
  let unsorted := List.ofFn (partCount part)
  let sizes := unsorted.mergeSort
  have perm : sizes.Perm unsorted := List.mergeSort_perm _ _
  have len : sizes.length = r := by rw [perm.length_eq]; simp [unsorted]
  have hsum : sizes.sum = n := by
    rw [perm.sum_eq]
    simpa [unsorted, List.sum_ofFn] using sum_partCount part
  have hsq : (sizes.map fun a => a^2).sum = ∑ i : Fin r, (partCount part i)^2 := by
    rw [(perm.map _).sum_eq]
    simp [unsorted, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have positive : ∀ x ∈ sizes, 1 ≤ x := by
    intro x hx
    rw [perm.mem_iff] at hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨v,hv⟩ := surj i
    exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩
  have weak_order : sizes.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have nodup : sizes.Nodup := (List.nodup_ofFn.mpr injective).perm perm.symm
  have order : sizes.Pairwise (· < ·) := (weak_order.and nodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have graph_count := graph_edge_count part G hcross
  have list_count := choose_benchmark_from_squares sizes hsum
  rw [hsq] at list_count
  have strict := gain sizes ⟨len,hsum,order,positive⟩
  rw [Fintype.card_fin] at graph_count
  omega

theorem no_large_q {n r s q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Fin r) (surj : Function.Surjective part) (hcross : G ≤ crossGraph part)
    (r_two : 2 ≤ r) (path_bound : ctPathBound G r)
    (gain : ∀ a : List ℕ, (a.length=r ∧ a.sum=n ∧ a.Pairwise (· < ·) ∧ (∀ x ∈ a, 1 ≤ x)) →
      n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card)
    (budget : ∀ i, let d := (partCount part i : ℤ) - q
      d*d + 2*((missingEdges part G).card : ℤ) < ctSquareBudget r s) :
    q < ctSquareBudget r s / 2 + 2 := by
  by_contra! qlarge
  let F := missingEdges part G
  let M := affectedVertices F
  have clean (i : Fin r) : 2 ≤ (cleanVertices part M i).card := by
    have cap := part_incidence_bound part F (fun e he => (mem_sdiff.mp he).1) i
    have sum := partition_counts part M i
    have h := carotuza_clean_capacity (ctSquareBudget r s) q F.card
      (markedInPart part M i).card ((partCount part i : ℤ) - q) (budget i) cap qlarge
    omega
  obtain ⟨i,j,distinct,tied⟩ := sizes_repeated_of_strict_gain G part surj hcross gain
  have witness := clean_path_for_tied_parts G part hcross clean i j distinct tied r_two
  exact (path_bound_iff_no_ordered_list G (fun v => G.degree v) r).mp path_bound witness

end CaroTuza
