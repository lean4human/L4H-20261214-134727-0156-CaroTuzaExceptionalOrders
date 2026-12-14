import Mathlib
import Target

open Finset SimpleGraph
open scoped BigOperators
open private ctExceptional ctLargest ctOrders ctPathBound from Target

namespace CaroTuza


theorem path_bound_iff_no_ordered_list {V : Type*} (G : SimpleGraph V)
    (weight : V → ℕ) (r : ℕ) :
    (∀ (u v : V) (p : G.Walk u v), p.IsPath →
      (p.support.IsChain (fun a b => weight a ≤ weight b) ∨
        p.support.IsChain (fun a b => weight b ≤ weight a)) →
      p.support.length ≤ r) ↔
    ¬ ∃ xs : List V, xs.length = r + 1 ∧ xs.Nodup ∧ xs.IsChain G.Adj ∧
      xs.IsChain (fun a b => weight a ≤ weight b) := by
  constructor
  · intro bound h
    obtain ⟨xs, length_eq, distinct, adjacent, ordered⟩ := h
    have nonempty : xs ≠ [] := by
      intro empty
      simp [empty] at length_eq
    let p := Walk.ofSupport xs nonempty adjacent
    have support_eq : p.support = xs := Walk.support_ofSupport nonempty adjacent
    have simple : p.IsPath := p.isPath_def.mpr (by simpa [support_eq] using distinct)
    have sorted : p.support.IsChain (fun a b => weight a ≤ weight b) := by
      simpa [support_eq] using ordered
    have := bound _ _ p simple (Or.inl sorted)
    rw [support_eq, length_eq] at this
    omega
  · intro no_list u v p simple ordered
    by_contra! too_long
    have length_ge : r + 1 ≤ p.support.length := by omega
    apply no_list
    rcases ordered with forward | backward
    · refine ⟨p.support.take (r+1), ?_, ?_, ?_, ?_⟩
      · rw [List.length_take, Nat.min_eq_left length_ge]
      · exact (List.take_sublist _ _).nodup (p.isPath_def.mp simple)
      · exact p.isChain_adj_support.take _
      · exact forward.take _
    · have length_ge' : r+1 ≤ p.reverse.support.length := by
        simpa [Walk.support_reverse] using length_ge
      refine ⟨p.reverse.support.take (r+1), ?_, ?_, p.reverse.isChain_adj_support.take _, ?_⟩
      · rw [List.length_take, Nat.min_eq_left length_ge']
      · exact (List.take_sublist _ _).nodup (p.reverse.isPath_def.mp simple.reverse)
      · rw [Walk.support_reverse]
        exact (List.isChain_reverse.mpr backward).take _

theorem ordered_list_iff_indexed {V : Type*} (G : SimpleGraph V)
    (weight : V → ℕ) (r : ℕ) :
    (∃ xs : List V, xs.length = r + 1 ∧ xs.Nodup ∧ xs.IsChain G.Adj ∧
      xs.IsChain (fun a b => weight a ≤ weight b)) ↔
    (∃ vertex : Fin (r + 1) → V, Function.Injective vertex ∧
      ∀ i : Fin r, G.Adj (vertex i.castSucc) (vertex i.succ) ∧
        weight (vertex i.castSucc) ≤ weight (vertex i.succ)) := by
  constructor
  · rintro ⟨xs, hlen, hnd, hadj, hmono⟩
    refine ⟨fun i => xs.get (i.cast hlen.symm), ?_, ?_⟩
    · intro a b hab
      have same := List.nodup_iff_injective_get.mp hnd hab
      exact Fin.ext (congrArg (fun i : Fin xs.length => i.val) same)
    · intro i
      rw [List.isChain_iff_getElem] at hadj hmono
      exact ⟨hadj i.val (by omega), hmono i.val (by omega)⟩
  · rintro ⟨vertex, hinj, hstep⟩
    refine ⟨List.ofFn vertex, by simp, List.nodup_ofFn.mpr hinj, ?_, ?_⟩
    · rw [List.isChain_ofFn]
      intro i hi
      exact (hstep ⟨i, by omega⟩).1
    · rw [List.isChain_ofFn]
      intro i hi
      exact (hstep ⟨i, by omega⟩).2

end CaroTuza

namespace CaroTuza

theorem frozen_path_criterion {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) :
    ctPathBound G r ↔
    ¬ ∃ vertex : Fin (r + 1) → Fin n, Function.Injective vertex ∧
      ∀ i : Fin r, G.Adj (vertex i.castSucc) (vertex i.succ) ∧
        G.degree (vertex i.castSucc) ≤ G.degree (vertex i.succ) := by
  unfold ctPathBound
  rw [path_bound_iff_no_ordered_list G (fun v => G.degree v) r, ordered_list_iff_indexed]

theorem frozen_largest_from_membership {r : ℕ}
    (h : ∀ n : ℕ, n ∈ ctOrders r ↔ ctExceptional r n) :
    (match ctLargest r with
     | none => ∀ n : ℕ, ¬ ctExceptional r n
     | some m => IsGreatest {n : ℕ | ctExceptional r n} m) := by
  unfold ctLargest
  split_ifs with nonempty
  · refine ⟨?_, ?_⟩
    · apply (h _).mp
      simpa using Finset.sup_mem_of_nonempty (f := id) nonempty
    · intro m hm
      exact Finset.le_sup (f := id) ((h m).mpr hm)
  · intro m hm
    exact nonempty ⟨m, (h m).mpr hm⟩

end CaroTuza

namespace CaroTuza

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

def crossGraph (part : V → I) : SimpleGraph V where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (part : V → I) : DecidableRel (crossGraph part).Adj :=
  fun u v => inferInstanceAs (Decidable (part u ≠ part v))

def partCount (part : V → I) (i : I) : ℕ := (univ.filter fun v => part v = i).card

theorem sum_partCount (part : V → I) : ∑ i, partCount part i = Fintype.card V := by
  unfold partCount
  simpa using sum_card_fiberwise_eq_card_filter (univ : Finset V) (univ : Finset I) part

omit [Fintype I] in
theorem cross_degree_add (part : V → I) (v : V) :
    (crossGraph part).degree v + partCount part (part v) = Fintype.card V := by
  unfold SimpleGraph.degree partCount
  rw [neighborFinset_eq_filter]
  have same : (univ.filter ((crossGraph part).Adj v)) =
      (univ : Finset V).filter (fun w => ¬ part w = part v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    change (part v ≠ part w) ↔ (part w ≠ part v)
    exact not_congr eq_comm
  rw [same, add_comm]
  simpa using card_filter_add_card_filter_not (s := (univ : Finset V)) (p := fun w => part w = part v)

theorem sum_per_part (part : V → I) (f : I → ℕ) :
    ∑ v, f (part v) = ∑ i, partCount part i * f i := by
  rw [← sum_fiberwise_of_maps_to' (g := part) (t := (univ : Finset I))
    (s := (univ : Finset V)) (fun _ _ => mem_univ _) f]
  apply sum_congr rfl
  intro i hi
  exact sum_const_nat (fun _ _ => rfl)

theorem cross_edge_count (part : V → I) :
    2 * (crossGraph part).edgeFinset.card + ∑ i, partCount part i ^ 2 =
      (Fintype.card V) ^ 2 := by
  rw [← sum_degrees_eq_twice_card_edges]
  have squares : ∑ i, partCount part i ^ 2 = ∑ v, partCount part (part v) := by
    rw [sum_per_part]
    simp only [pow_two]
  rw [squares, ← sum_add_distrib]
  simp [cross_degree_add, pow_two]

theorem graph_edge_count [DecidableEq V] (part : V → I) (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G ≤ crossGraph part) :
    2 * G.edgeFinset.card + ∑ i, partCount part i ^ 2 +
      2 * ((crossGraph part).edgeFinset \ G.edgeFinset).card = (Fintype.card V) ^ 2 := by
  have subset := SimpleGraph.edgeFinset_mono h
  rw [Finset.card_sdiff_of_subset subset]
  have le := Finset.card_le_card subset
  have eq := cross_edge_count part
  omega

end CaroTuza

namespace CaroTuza

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def missingEdges (part : V → I) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) :=
  (crossGraph part).edgeFinset \ G.edgeFinset

def affectedVertices (F : Finset (Sym2 V)) : Finset V := F.biUnion Sym2.toFinset

omit [Fintype V] in
theorem card_affectedVertices (F : Finset (Sym2 V)) : (affectedVertices F).card ≤ 2*F.card := by
  unfold affectedVertices
  calc
    _ ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
      apply sum_le_sum
      intro e he
      rw [Sym2.card_toFinset]
      split <;> decide
    _ = _ := by simp [mul_comm]

omit [Fintype V] in
theorem mem_affectedVertices (F : Finset (Sym2 V)) (v : V) :
    v ∈ affectedVertices F ↔ ∃ e ∈ F, v ∈ e := by
  simp [affectedVertices, Sym2.mem_toFinset]

theorem adj_iff_cross_and_present (part : V → I) (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G ≤ crossGraph part) (u v : V) :
    G.Adj u v ↔ part u ≠ part v ∧ s(u,v) ∉ missingEdges part G := by
  unfold missingEdges
  simp only [mem_sdiff, mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change G.Adj u v ↔ part u ≠ part v ∧ ¬ (part u ≠ part v ∧ ¬ G.Adj u v)
  have implication : G.Adj u v → part u ≠ part v := fun hv => h hv
  tauto

theorem untouched_neighbors (part : V → I) (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G ≤ crossGraph part) (v : V)
    (untouched : v ∉ affectedVertices (missingEdges part G)) :
    G.neighborFinset v = (crossGraph part).neighborFinset v := by
  ext w
  rw [mem_neighborFinset, mem_neighborFinset]
  rw [adj_iff_cross_and_present part G h]
  change (part v ≠ part w ∧ s(v,w) ∉ missingEdges part G) ↔ part v ≠ part w
  refine ⟨And.left, fun edge => ⟨edge, ?_⟩⟩
  intro missing
  exact untouched ((mem_affectedVertices _ _).mpr ⟨s(v,w), missing, by simp⟩)

end CaroTuza
