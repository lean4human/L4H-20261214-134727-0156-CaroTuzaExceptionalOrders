import Mathlib

open scoped BigOperators

private def ctPathBound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ (u v : Fin n) (p : G.Walk u v), p.IsPath →
    ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
      (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
    p.support.length ≤ r

private def ctExceptional (r n : ℕ) : Prop :=
  (r + 1).choose 2 ≤ n ∧
    ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) (part : Fin n → Fin r),
      letI := d
      Function.Surjective part ∧
      (∀ ⦃u v⦄, G.Adj u v → part u ≠ part v) ∧
      (∃ u v, part u ≠ part v ∧ ¬ G.Adj u v) ∧
      ctPathBound G r ∧
      ∀ a : List ℕ,
        (a.length = r ∧ a.sum = n ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x) →
        n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card

private def ctBaseSize {r : ℕ} (s : ℕ) (i : Fin r) : ℕ :=
  i.val + 1 + if r - s ≤ i.val then 1 else 0

private def ctSquareBudget (r s : ℕ) : ℕ :=
  ∑ i : Fin r, ctBaseSize s i ^ 2

private def ctPrototypeFits {r k : ℕ} (q : ℕ) (offset : Fin r → ℤ)
    (part : Fin k → Fin r) : Prop :=
  ∀ i : Fin r, ((max 1 ((Finset.univ.filter fun v => part v = i).card)) : ℤ)
    ≤ (q : ℤ) + offset i

private def ctWordFits {r k : ℕ} (q : ℕ) (offset : Fin r → ℤ)
    (part : Fin k → Fin r) (missing : Finset (Fin k × Fin k))
    (word : Fin (r + 1) → Sum (Fin r) (Fin k)) : Prop :=
  let color := Sum.elim (id : Fin r → Fin r) part
  let penalty := fun letter : Sum (Fin r) (Fin k) =>
    offset (color letter) + Sum.elim (fun _ => (0 : ℤ)) (fun v =>
      ((missing.filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) letter
  let available := fun a b : Sum (Fin r) (Fin k) =>
    match a, b with
    | Sum.inr u, Sum.inr v => (u, v) ∉ missing ∧ (v, u) ∉ missing
    | _, _ => True
  (∀ (j l : Fin (r + 1)) (v : Fin k),
    word j = Sum.inr v → word l = Sum.inr v → j = l) ∧
  (∀ j : Fin r,
    let a := word j.castSucc
    let b := word j.succ
    color a ≠ color b ∧ available a b ∧ penalty b ≤ penalty a) ∧
  ∀ i : Fin r,
    (((Finset.univ.filter fun v => part v = i).card +
      (Finset.univ.filter fun j => word j = Sum.inl i).card : ℕ) : ℤ)
      ≤ (q : ℤ) + offset i

private def ctAccepts (r s q : ℕ) : Prop :=
  let B := ctSquareBudget r s
  ∃ (k : Fin (B + 1)) (digits : Fin r → Fin (2 * B + 1))
    (part : Fin k.val → Fin r) (missing : Finset (Fin k.val × Fin k.val)),
    let offset := fun i => ((digits i).val : ℤ) - (B : ℤ)
    (∑ i : Fin r, offset i) = (((r + 1).choose 2 + s : ℕ) : ℤ) ∧
    missing.Nonempty ∧
    (∀ e ∈ missing, e.1 < e.2 ∧ part e.1 ≠ part e.2) ∧
    (∑ i : Fin r, (offset i).natAbs ^ 2) + 2 * missing.card < B ∧
    ctPrototypeFits q offset part ∧
    ∀ word : Fin (r + 1) → Sum (Fin r) (Fin k.val),
      ¬ ctWordFits q offset part missing word

private noncomputable def ctOrders (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).biUnion fun s =>
    (((Finset.range (2 * ctSquareBudget r s + r + 1)).filter
      (fun q => ctAccepts r s q)).image fun q => (r + 1).choose 2 + r * q + s)

private noncomputable def ctLargest (r : ℕ) : Option ℕ := by
  classical
  exact if (ctOrders r).Nonempty then some ((ctOrders r).sup id) else none

/-- The finite arithmetic classification returns every exceptional order and its optional maximum. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ n : ℕ, n ∈ ctOrders r ↔ ctExceptional r n) ∧
    (match ctLargest r with
     | none => ∀ n : ℕ, ¬ ctExceptional r n
     | some m => IsGreatest {n : ℕ | ctExceptional r n} m)
