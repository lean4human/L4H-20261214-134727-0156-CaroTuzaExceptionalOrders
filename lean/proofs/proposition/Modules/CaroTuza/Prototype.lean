import Mathlib
import Target
import CaroTuza.Graphs

open Finset SimpleGraph
open scoped BigOperators
open private ctWordFits from Target

namespace CaroTuza


variable {I : Type*} [DecidableEq I]

def readLabel {k : ℕ} {capacity : I → ℕ} :
    Sum (Σ i : I, Fin (capacity i)) (Fin k) → Sum I (Fin k) :=
  Sum.map Sigma.fst id

theorem label_capacity_lift {length k : ℕ} (capacity : I → ℕ)
    (word : Fin length → Sum I (Fin k))
    (unique : ∀ a b j, word a = Sum.inr j → word b = Sum.inr j → a = b)
    (fits : ∀ i, (univ.filter fun a => word a = Sum.inl i).card ≤ capacity i) :
    ∃ vertices : Fin length → Sum (Σ i : I, Fin (capacity i)) (Fin k),
      Function.Injective vertices ∧ ∀ a, readLabel (vertices a) = word a := by
  classical
  let slots := fun i : I => univ.filter (fun a => word a = Sum.inl i)
  let slotVertex (i : I) : ↥(slots i) → Fin (capacity i) :=
    fun a => Fin.castLE (fits i) ((Fintype.equivFinOfCardEq (Fintype.card_coe (slots i))) a)
  have slot_injective (i : I) : Function.Injective (slotVertex i) := by
    intro a b h
    apply (Fintype.equivFinOfCardEq (Fintype.card_coe (slots i))).injective
    exact Fin.ext (congrArg (fun x : Fin (capacity i) => x.val) h)
  let vertices : Fin length → Sum (Σ i : I, Fin (capacity i)) (Fin k) := fun a =>
    match h : word a with
    | Sum.inl i => .inl ⟨i, slotVertex i ⟨a, by simp [slots, h]⟩⟩
    | Sum.inr j => .inr j
  have reads (a : Fin length) : readLabel (vertices a) = word a := by
    unfold vertices
    split <;> simp [readLabel, *]
  have lift_inl (a : Fin length) (i : I) (e : word a = Sum.inl i) :
      vertices a = Sum.inl ⟨i, slotVertex i ⟨a, by simp [slots, e]⟩⟩ := by
    unfold vertices
    split
    · rename_i j h
      have eq : j = i := Sum.inl.inj (h.symm.trans e)
      subst j
      rfl
    · rename_i j h
      exact (Sum.inr_ne_inl (h.symm.trans e)).elim
  refine ⟨vertices, ?_, reads⟩
  intro a b same
  have same_word := (reads a).symm.trans ((congrArg readLabel same).trans (reads b))
  cases ha : word a with
  | inr j => exact unique a b j ha (same_word.symm.trans ha)
  | inl i =>
    have hb := same_word.symm.trans ha
    rw [lift_inl a i ha, lift_inl b i hb] at same
    simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq] at same
    exact congrArg Subtype.val (slot_injective i same.2)

omit [DecidableEq I] in
theorem label_read_inr {k : ℕ} {capacity : I → ℕ}
    (v : Sum (Σ i : I, Fin (capacity i)) (Fin k)) (j : Fin k)
    (h : readLabel v = Sum.inr j) : v = Sum.inr j := by
  cases v <;> simp_all [readLabel]

theorem capacities_of_injective_lift {length k : ℕ} (capacity : I → ℕ)
    (word : Fin length → Sum I (Fin k))
    (vertices : Fin length → Sum (Σ i : I, Fin (capacity i)) (Fin k))
    (injective : Function.Injective vertices) (reads : ∀ a, readLabel (vertices a) = word a) :
    (∀ a b j, word a = Sum.inr j → word b = Sum.inr j → a = b) ∧
    (∀ i, (univ.filter fun a => word a = Sum.inl i).card ≤ capacity i) := by
  constructor
  · intro a b j ha hb
    apply injective
    rw [label_read_inr (vertices a) j ((reads a).trans ha),
      label_read_inr (vertices b) j ((reads b).trans hb)]
  · intro i
    let slots := univ.filter (fun a => word a = Sum.inl i)
    have can_read (a : slots) : readLabel (vertices a) = Sum.inl i := by
      exact (reads a).trans (mem_filter.mp a.property).2
    have existsSlot (a : slots) : ∃ position : Fin (capacity i), vertices a = Sum.inl ⟨i, position⟩ := by
      have h := can_read a
      cases e : vertices a with
      | inr j => simp [e, readLabel] at h
      | inl v =>
        cases v with
        | mk j x =>
          have eq : j = i := by simpa [e, readLabel] using h
          subst j
          exact ⟨x, rfl⟩
    classical
    let slot (a : slots) := Classical.choose (existsSlot a)
    have slotInjective : Function.Injective slot := by
      intro a b ab
      apply Subtype.ext
      apply injective
      rw [Classical.choose_spec (existsSlot a), Classical.choose_spec (existsSlot b)]
      exact congrArg (fun position : Fin (capacity i) =>
        (Sum.inl (⟨i, position⟩ : Σ j : I, Fin (capacity j)) :
          Sum (Σ j : I, Fin (capacity j)) (Fin k))) ab
    have h := Fintype.card_le_of_injective slot slotInjective
    simpa [Fintype.card_coe] using h

end CaroTuza

namespace CaroTuza

variable {I : Type*} [DecidableEq I] {k : ℕ}

abbrev Prototype (free : I → ℕ) (k : ℕ) := Sum (Σ i : I, Fin (free i)) (Fin k)

def prototypePart {free : I → ℕ} (part : Fin k → I) : Prototype free k → I :=
  Sum.elim Sigma.fst part

def omitted {free : I → ℕ} (missing : Finset (Fin k × Fin k)) :
    Prototype free k → Prototype free k → Prop
  | .inr a, .inr b => (a,b) ∈ missing ∨ (b,a) ∈ missing
  | _, _ => False

instance {free : I → ℕ} (missing : Finset (Fin k × Fin k)) :
    DecidableRel (omitted (free := free) missing) := fun a b => by
  cases a <;> cases b <;> unfold omitted <;> infer_instance

def prototypeGraph {free : I → ℕ} (part : Fin k → I)
    (missing : Finset (Fin k × Fin k)) : SimpleGraph (Prototype free k) where
  Adj a b := prototypePart part a ≠ prototypePart part b ∧ ¬ omitted missing a b
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, ?_⟩
    intro bad
    apply h.2
    cases a <;> cases b <;> simp_all [omitted, or_comm]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {free : I → ℕ} (part : Fin k → I) (missing : Finset (Fin k × Fin k)) :
    DecidableRel (prototypeGraph (free := free) part missing).Adj := fun a b =>
  inferInstanceAs (Decidable (prototypePart part a ≠ prototypePart part b ∧ ¬ omitted missing a b))

omit [DecidableEq I] in
theorem prototype_adjacency_by_labels {free : I → ℕ} (part : Fin k → I)
    (missing : Finset (Fin k × Fin k)) (a b : Prototype free k) :
    (prototypeGraph part missing).Adj a b ↔
      Sum.elim id part (readLabel a) ≠ Sum.elim id part (readLabel b) ∧
      (match readLabel a, readLabel b with
       | .inr u, .inr v => (u,v) ∉ missing ∧ (v,u) ∉ missing
       | _, _ => True) := by
  cases a <;> cases b <;> simp [prototypeGraph, prototypePart, omitted, readLabel, not_or]

end CaroTuza

namespace CaroTuza

variable {k : ℕ}

def incidentCount (F : Finset (Fin k × Fin k)) (u : Fin k) : ℕ :=
  (F.filter fun e => e.1 = u ∨ e.2 = u).card

theorem omitted_names_card (F : Finset (Fin k × Fin k))
    (oriented : ∀ e ∈ F, e.1 < e.2) (u : Fin k) :
    (univ.filter fun v => (u,v) ∈ F ∨ (v,u) ∈ F).card = incidentCount F u := by
  unfold incidentCount
  symm
  refine Finset.card_bij' (fun e _ => if e.1 = u then e.2 else e.1)
    (fun v _ => if u < v then (u,v) else (v,u)) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨member, endpoint⟩ := mem_filter.mp he
    rcases e with ⟨a,b⟩
    rcases endpoint with h | h
    · change a = u at h
      subst a
      simp [member]
    · change b = u at h
      subst b
      have neq : a ≠ u := ne_of_lt (oriented (a,u) member)
      simp [member, neq]
  · intro v hv
    rcases (mem_filter.mp hv).2 with h | h
    · have hlt := oriented (u,v) h
      simp [hlt, h]
    · have hlt := oriented (v,u) h
      simp [not_lt_of_ge (le_of_lt hlt), h]
  · intro e he
    obtain ⟨member, endpoint⟩ := mem_filter.mp he
    rcases e with ⟨a,b⟩
    have increase : a < b := oriented (a,b) member
    rcases endpoint with h | h
    · change a = u at h
      subst a
      simp [increase]
    · change b = u at h
      subst b
      simp [ne_of_lt increase, not_lt_of_ge (le_of_lt increase)]
  · intro v hv
    rcases (mem_filter.mp hv).2 with h | h
    · have hlt := oriented (u,v) h
      simp [hlt]
    · have hlt := oriented (v,u) h
      simp [not_lt_of_ge (le_of_lt hlt), ne_of_lt hlt]

end CaroTuza

namespace CaroTuza

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {free : I → ℕ}

def omissionDegree (F : Finset (Fin k × Fin k)) (v : Prototype free k) : ℕ :=
  Sum.elim (fun _ => 0) (incidentCount F) v

omit [DecidableEq I] in
theorem degree_omitted (F : Finset (Fin k × Fin k))
    (oriented : ∀ e ∈ F, e.1 < e.2) (v : Prototype free k) :
    (univ.filter (omitted F v)).card = omissionDegree F v := by
  cases v with
  | inl v =>
    have empty : (univ.filter (omitted (free := free) F (Sum.inl v))) = ∅ := by
      ext w
      cases w <;> simp [omitted]
    simp [empty, omissionDegree]
  | inr u =>
    let selected := (univ : Finset (Fin k)).filter (fun w => (u,w) ∈ F ∨ (w,u) ∈ F)
    have image_eq : selected.map ⟨Sum.inr, Sum.inr_injective⟩ =
        (univ : Finset (Prototype free k)).filter (omitted F (Sum.inr u)) := by
      ext w
      cases w <;> simp [selected, omitted, and_or_left]
    rw [← image_eq, card_map, omitted_names_card F oriented]
    rfl

theorem prototype_degree_count (part : Fin k → I) (F : Finset (Fin k × Fin k))
    (valid : ∀ e ∈ F, e.1 < e.2 ∧ part e.1 ≠ part e.2) (v : Prototype free k) :
    (prototypeGraph part F).degree v + partCount (prototypePart (free := free) part) (prototypePart part v) +
      omissionDegree F v = Fintype.card (Prototype free k) := by
  let bad := (univ : Finset (Prototype free k)).filter (omitted F v)
  let cross := crossGraph (prototypePart (free := free) part)
  have bad_subset : bad ⊆ cross.neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset]
    change prototypePart part v ≠ prototypePart part w
    have is_bad : omitted F v w := (mem_filter.mp hw).2
    cases v <;> cases w <;> simp [omitted, prototypePart] at is_bad ⊢
    rcases is_bad with h | h
    · exact (valid _ h).2
    · exact (valid _ h).2.symm
  have neighbor_eq : (prototypeGraph part F).neighborFinset v = cross.neighborFinset v \ bad := by
    ext w
    simp only [mem_neighborFinset, mem_sdiff, mem_filter, mem_univ, true_and, bad]
    rfl
  have count := card_sdiff_add_card_eq_card bad_subset
  rw [← neighbor_eq] at count
  change (prototypeGraph part F).degree v + bad.card = cross.degree v at count
  rw [degree_omitted F (fun e h => (valid e h).1) v] at count
  have full := cross_degree_add (prototypePart (free := free) part) v
  change cross.degree v + _ = _ at full
  omega

end CaroTuza

namespace CaroTuza

variable {r k : ℕ}

def namedCount (part : Fin k → Fin r) (i : Fin r) : ℕ :=
  (univ.filter fun j => part j = i).card

def labelWeight (offset : Fin r → ℤ) (part : Fin k → Fin r)
    (missing : Finset (Fin k × Fin k)) (letter : Sum (Fin r) (Fin k)) : ℤ :=
  offset (Sum.elim id part letter) + Sum.elim (fun _ => (0 : ℤ))
    (fun v => ((missing.filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) letter

theorem prototype_words_iff {free : Fin r → ℕ} (q : ℕ) (offset : Fin r → ℤ)
    (part : Fin k → Fin r) (missing : Finset (Fin k × Fin k))
    (free_eq : ∀ i, (namedCount part i : ℤ) + (free i : ℤ) = (q : ℤ) + offset i)
    (total : ℤ)
    (degree_eq : ∀ v : Prototype free k,
      ((prototypeGraph part missing).degree v : ℤ) + labelWeight offset part missing (readLabel v) = total) :
    (∃ word, ctWordFits q offset part missing word) ↔
    (∃ vertices : Fin (r + 1) → Prototype free k, Function.Injective vertices ∧
      ∀ j : Fin r,
        (prototypeGraph part missing).Adj (vertices j.castSucc) (vertices j.succ) ∧
        (prototypeGraph part missing).degree (vertices j.castSucc) ≤
        (prototypeGraph part missing).degree (vertices j.succ)) := by
  have capacity (word : Fin (r + 1) → Sum (Fin r) (Fin k)) (i : Fin r) :
      ((namedCount part i + (univ.filter fun j => word j = Sum.inl i).card : ℕ) : ℤ) ≤
        (q : ℤ) + offset i ↔ (univ.filter fun j => word j = Sum.inl i).card ≤ free i := by
    rw [← free_eq i]
    push_cast
    omega
  constructor
  · rintro ⟨word, h⟩
    rcases h with ⟨distinct, step, count⟩
    obtain ⟨vertices, injective, reads⟩ := label_capacity_lift free word distinct (fun i => (capacity word i).mp (count i))
    refine ⟨vertices, injective, fun j => ?_⟩
    obtain ⟨different, available, ordered⟩ := step j
    constructor
    · apply (prototype_adjacency_by_labels part missing _ _).mpr
      rw [reads, reads]
      refine ⟨different, ?_⟩
      cases ha : word j.castSucc <;> cases hb : word j.succ <;>
        first | exact True.intro | simpa only [ha, hb] using available
    · have prev := degree_eq (vertices j.castSucc)
      have next := degree_eq (vertices j.succ)
      rw [reads] at prev next
      change labelWeight offset part missing (word j.succ) ≤
        labelWeight offset part missing (word j.castSucc) at ordered
      omega
  · rintro ⟨vertices, injective, steps⟩
    let word : Fin (r+1) → Sum (Fin r) (Fin k) := fun j => readLabel (vertices j)
    obtain ⟨distinct, counts⟩ := capacities_of_injective_lift free word vertices injective (fun _ => rfl)
    refine ⟨word, distinct, ?_, fun i => (capacity word i).mpr (counts i)⟩
    intro j
    obtain ⟨edge, degrees⟩ := steps j
    obtain ⟨different, available⟩ := (prototype_adjacency_by_labels part missing _ _).mp edge
    refine ⟨different, ?_, ?_⟩
    · dsimp only [word]
      cases ha : readLabel (vertices j.castSucc) <;>
        cases hb : readLabel (vertices j.succ) <;>
        first | exact True.intro | simpa only [ha, hb] using available
    change labelWeight offset part missing (word j.succ) ≤ labelWeight offset part missing (word j.castSucc)
    have prev := degree_eq (vertices j.castSucc)
    have next := degree_eq (vertices j.succ)
    change ((prototypeGraph part missing).degree (vertices j.castSucc) : ℤ) +
      labelWeight offset part missing (word j.castSucc) = total at prev
    change ((prototypeGraph part missing).degree (vertices j.succ) : ℤ) +
      labelWeight offset part missing (word j.succ) = total at next
    omega

end CaroTuza

namespace CaroTuza

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {free : I → ℕ}

def prototypeFiberEquiv (part : Fin k → I) (i : I) :
    {v : Prototype free k // prototypePart part v = i} ≃
      Sum (Fin (free i)) {u : Fin k // part u = i} where
  toFun
    | ⟨.inl ⟨j, a⟩, h⟩ => .inl (Fin.cast (congrArg free h) a)
    | ⟨.inr a, h⟩ => .inr ⟨a,h⟩
  invFun
    | .inl a => ⟨.inl ⟨i,a⟩,rfl⟩
    | .inr a => ⟨.inr a.1,a.2⟩
  left_inv v := by
    rcases v with ⟨v, h⟩
    rcases v with ⟨j,a⟩ | u
    · change j = i at h
      subst j
      rfl
    · rfl
  right_inv v := by cases v <;> rfl

theorem prototype_part_count (part : Fin k → I) (i : I) :
    partCount (prototypePart (free := free) part) i = free i +
      (univ.filter fun u => part u = i).card := by
  unfold partCount
  simp only [← Fintype.card_subtype]
  rw [Fintype.card_congr (prototypeFiberEquiv part i), Fintype.card_sum, Fintype.card_fin]

theorem prototype_degree_label_eq {r : ℕ} {free : Fin r → ℕ} (part : Fin k → Fin r)
    (F : Finset (Fin k × Fin k)) (q : ℕ) (offset : Fin r → ℤ)
    (valid : ∀ e ∈ F, e.1 < e.2 ∧ part e.1 ≠ part e.2)
    (count : ∀ i, (namedCount part i : ℤ) + (free i : ℤ) = (q : ℤ) + offset i)
    (v : Prototype free k) :
    ((prototypeGraph part F).degree v : ℤ) + labelWeight offset part F (readLabel v) =
      (Fintype.card (Prototype free k) : ℤ) - q := by
  have h := prototype_degree_count part F valid v
  rw [prototype_part_count] at h
  have count_val := count (prototypePart part v)
  rcases v with ⟨i,v⟩ | u
  · simp only [prototypePart, Sum.elim_inl, omissionDegree, add_zero] at h count_val
    simp only [labelWeight, readLabel, Sum.map_inl, Sum.elim_inl, add_zero, id_eq]
    change _ + (free i + namedCount part i) = _ at h
    omega
  · simp only [prototypePart, Sum.elim_inr, omissionDegree] at h count_val
    simp only [labelWeight, readLabel, Sum.map_inr, Sum.elim_inr, id_eq]
    change _ + (free (part u) + namedCount part (part u)) + incidentCount F u = _ at h
    change (_ : ℤ) + (offset (part u) + (incidentCount F u : ℤ)) = _
    omega

end CaroTuza

namespace CaroTuza

variable {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ} {free : I → ℕ}

def omittedEdge (free : I → ℕ) (e : Fin k × Fin k) : Sym2 (Prototype free k) :=
  s(Sum.inr e.1, Sum.inr e.2)

omit [Fintype I] [DecidableEq I] in
theorem prototype_cross_supergraph (part : Fin k → I) (F : Finset (Fin k × Fin k)) :
    prototypeGraph (free := free) part F ≤ crossGraph (prototypePart part) := by
  intro a b h
  exact h.1

theorem prototype_deletion_count (part : Fin k → I) (F : Finset (Fin k × Fin k))
    (valid : ∀ e ∈ F, e.1 < e.2 ∧ part e.1 ≠ part e.2) :
    (missingEdges (prototypePart (free := free) part) (prototypeGraph part F)).card = F.card := by
  classical
  have image_eq : missingEdges (prototypePart (free := free) part) (prototypeGraph part F) =
      F.image (omittedEdge free) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [missingEdges, mem_sdiff, mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_image]
      change (prototypePart part a ≠ prototypePart part b ∧
          ¬ (prototypePart part a ≠ prototypePart part b ∧ ¬ omitted F a b)) ↔ _
      constructor
      · rintro ⟨cross, absent⟩
        have excludes : omitted F a b := by by_contra h; exact absent ⟨cross,h⟩
        rcases a with a | u <;> rcases b with b | v <;> simp [omitted] at excludes
        rcases excludes with h | h
        · exact ⟨(u,v),h,rfl⟩
        · exact ⟨(v,u),h,Sym2.eq_swap⟩
      · rintro ⟨⟨u,v⟩, h, e⟩
        have pair_eq := (Sym2.mk_eq_mk_iff
          (p := ((Sum.inr u, Sum.inr v) : Prototype free k × Prototype free k))
          (q := (a,b))).mp e
        rcases pair_eq with eq | eq
        · cases eq
          exact ⟨(valid _ h).2, fun yes => yes.2 (Or.inl h)⟩
        · cases eq
          exact ⟨(valid _ h).2.symm, fun yes => yes.2 (Or.inr h)⟩
  rw [image_eq]
  apply Finset.card_image_of_injOn
  intro a ha b hb h
  have pairs := (Sym2.mk_eq_mk_iff
    (p := ((Sum.inr a.1, Sum.inr a.2) : Prototype free k × Prototype free k))
    (q := (Sum.inr b.1, Sum.inr b.2))).mp h
  rcases pairs with same | swapped
  · exact Prod.ext (Sum.inr.inj (congrArg Prod.fst same)) (Sum.inr.inj (congrArg Prod.snd same))
  · have eq₁ : a.1 = b.2 := Sum.inr.inj (congrArg Prod.fst swapped)
    have eq₂ : a.2 = b.1 := Sum.inr.inj (congrArg Prod.snd swapped)
    have l := (valid a ha).1
    have r := (valid b hb).1
    rw [eq₁, eq₂] at l
    exact (lt_asymm l r).elim

end CaroTuza
