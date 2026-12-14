import Mathlib
import Target

open Finset SimpleGraph
open scoped BigOperators
open private ctAccepts ctBaseSize ctOrders ctSquareBudget from Target

namespace CaroTuza

theorem weighted_nonneg_of_ordered_signs {r : ℕ} (difference weight : Fin r → ℤ)
    (balanced : ∑ i, difference i = 0) (weight_mono : Monotone weight)
    (sign_order : ∀ i j, i ≤ j → 0 < difference i → 0 ≤ difference j) :
    0 ≤ ∑ i, difference i * weight i := by
  classical
  let positive := (univ : Finset (Fin r)).filter (fun i => 0 < difference i)
  by_cases has_positive : positive.Nonempty
  · let first := positive.min' has_positive
    have first_pos : 0 < difference first :=
      (mem_filter.mp (Finset.min'_mem positive has_positive)).2
    have product_nonneg (i : Fin r) : 0 ≤ difference i * (weight i - weight first) := by
      by_cases after : first ≤ i
      · exact mul_nonneg (sign_order _ _ after first_pos) (sub_nonneg.mpr (weight_mono after))
      · have before : i ≤ first := le_of_lt (lt_of_not_ge after)
        have nonpos : difference i ≤ 0 := by
          by_contra! hp
          exact after (Finset.min'_le positive i (mem_filter.mpr ⟨mem_univ _, hp⟩))
        exact mul_nonneg_of_nonpos_of_nonpos nonpos (sub_nonpos.mpr (weight_mono before))
    have sum_products : 0 ≤ ∑ i, difference i * (weight i - weight first) :=
      sum_nonneg (fun i _ => product_nonneg i)
    simpa [mul_sub, sum_sub_distrib, ← sum_mul, balanced] using sum_products
  · have h_nonpos (i : Fin r) : difference i ≤ 0 := by
      by_contra! hd
      exact has_positive ⟨i, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    have hzero : ∑ i, -difference i = 0 := by simp [balanced]
    have h_each := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => neg_nonneg.mpr (h_nonpos i))).mp hzero
    have d_zero (i : Fin r) : difference i = 0 := neg_eq_zero.mp (h_each i (mem_univ i))
    simp [d_zero]

def basePart {r : ℕ} (q : ℤ) (cut : ℕ) (i : Fin r) : ℤ :=
  q + (i.val : ℤ) + 1 + if cut ≤ i.val then 1 else 0

theorem basePart_mono {r : ℕ} (q : ℤ) (cut : ℕ) : Monotone (basePart q cut : Fin r → ℤ) := by
  intro i j hi
  change i.val ≤ j.val at hi
  unfold basePart
  split <;> split <;> omega

theorem square_benchmark {r : ℕ} (a : Fin r → ℤ) (q : ℤ) (cut : ℕ)
    (strict : StrictMono a) (total : ∑ i, a i = ∑ i : Fin r, basePart q cut i) :
    (∑ i : Fin r, (basePart q cut i)^2) ≤ ∑ i, (a i)^2 := by
  let difference := fun i => a i - basePart q cut i
  let weight := fun i => a i + basePart q cut i
  have balance : ∑ i, difference i = 0 := by simp [difference, sum_sub_distrib, total]
  have weights : Monotone weight := strict.monotone.add (basePart_mono q cut)
  have offsets_mono : Monotone (fun i => a i - (i.val : ℤ)) := by
    cases r with
    | zero => intro i; exact Fin.elim0 i
    | succ r =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have h := strict hlt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
  have ordered_signs (i j : Fin r) (hij : i ≤ j) (hi : 0 < difference i) :
      0 ≤ difference j := by
    have hmono := offsets_mono hij
    change a i - (i.val : ℤ) ≤ a j - (j.val : ℤ) at hmono
    simp only [difference, basePart] at hi ⊢
    split at hi <;> split <;> omega
  have weighted := weighted_nonneg_of_ordered_signs difference weight balance weights ordered_signs
  have identity : ∑ i, difference i * weight i = ∑ i, ((a i)^2 - (basePart q cut i)^2) := by
    apply sum_congr rfl
    intro i hi
    unfold difference weight
    ring
  rw [identity, sum_sub_distrib] at weighted
  omega

end CaroTuza

namespace CaroTuza

theorem sum_i_succ (r : ℕ) : (∑ i : Fin r, (i.val + 1)) = (r+1).choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have step := Nat.choose_succ_succ (r + 1) 1
    rw [Nat.choose_one_right] at step
    exact (Nat.add_comm _ _).trans step.symm

theorem sum_tail_indicator {r s : ℕ} (hs : s ≤ r) :
    (∑ i : Fin r, if r-s ≤ i.val then (1 : ℕ) else 0) = s := by
  by_cases h0 : s = 0
  · subst s
    simp [show ∀ i : Fin r, ¬ r ≤ i.val from fun i => not_le.mpr i.isLt]
  · have hcut : r-s < r := by omega
    let a : Fin r := ⟨r-s, hcut⟩
    have eq : (Finset.univ.filter fun i : Fin r => r-s ≤ i.val) = Finset.Ici a := by
      ext i
      simp [a, Fin.le_def]
    rw [← Finset.sum_filter, eq]
    simp [Fin.card_Ici, a, Nat.sub_sub_self hs]

theorem sum_base_sizes {r s : ℕ} (hs : s ≤ r) :
    (∑ i : Fin r, ctBaseSize s i) = (r+1).choose 2 + s := by
  unfold ctBaseSize
  rw [Finset.sum_add_distrib, sum_i_succ, sum_tail_indicator hs]

theorem base_sizes_strict {r s q : ℕ} : StrictMono (fun i : Fin r => q + ctBaseSize s i) := by
  intro i j hij
  change i.val < j.val at hij
  change q + ctBaseSize s i < q + ctBaseSize s j
  unfold ctBaseSize
  split <;> split <;> omega

theorem decomposition {r n : ℕ} (rpos : 0 < r) (large : (r+1).choose 2 ≤ n) :
    let D := (r+1).choose 2
    let q := (n-D) / r
    let s := (n-D) % r
    s < r ∧ n = D + r*q + s := by
  dsimp only
  refine ⟨Nat.mod_lt _ rpos, ?_⟩
  have h := Nat.mod_add_div (n - (r+1).choose 2) r
  omega

end CaroTuza

namespace CaroTuza

theorem sum_shifted_base {r s q : ℕ} (h : s ≤ r) :
    (∑ i : Fin r, (q + ctBaseSize s i)) = (r+1).choose 2 + r*q + s := by
  rw [Finset.sum_add_distrib, sum_base_sizes h]
  simp [Nat.add_comm, Nat.add_left_comm]

theorem frozen_benchmark_squares {r s q : ℕ} (hs : s ≤ r) (sizes : List ℕ)
    (hlen : sizes.length = r) (hsum : sizes.sum = (r+1).choose 2 + r*q + s)
    (hstrict : sizes.Pairwise (· < ·)) :
    (∑ i : Fin r, (q + ctBaseSize s i)^2) ≤ (sizes.map fun k => k^2).sum := by
  let a : Fin r → ℕ := fun i => sizes.get (i.cast hlen.symm)
  have a_list : List.ofFn a = sizes := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [a]
  have amono : StrictMono a := by
    rw [← a_list, List.pairwise_ofFn] at hstrict
    exact hstrict
  have a_sum : (∑ i, a i) = sizes.sum := by
    rw [← a_list, List.sum_ofFn]
  have a_square_sum : (∑ i, (a i)^2) = (sizes.map fun k => k^2).sum := by
    rw [← a_list, List.map_ofFn, List.sum_ofFn]
    rfl
  have base_cast (i : Fin r) : basePart (q : ℤ) (r-s) i = ((q + ctBaseSize s i : ℕ) : ℤ) := by
    unfold basePart ctBaseSize
    split <;> push_cast <;> omega
  have balance : (∑ i : Fin r, (a i : ℤ)) = ∑ i : Fin r, basePart (q : ℤ) (r-s) i := by
    simp_rw [base_cast]
    norm_cast
    rw [a_sum, hsum, sum_shifted_base hs]
  have ordered : StrictMono (fun i => (a i : ℤ)) := by
    intro i j hij
    change (a i : ℤ) < (a j : ℤ)
    exact_mod_cast amono hij
  have lower := square_benchmark (fun i => (a i : ℤ)) (q : ℤ) (r-s) ordered balance
  simp_rw [base_cast] at lower
  norm_cast at lower
  simpa [a_square_sum] using lower

end CaroTuza

namespace CaroTuza

theorem twice_choose_add (n : ℕ) : 2 * n.choose 2 + n = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := Nat.choose_succ_succ n 1
    rw [Nat.choose_one_right] at step
    rw [step]
    nlinarith only [ih]

theorem sum_twice_choose_add (ks : List ℕ) :
    2 * (ks.map fun k => k.choose 2).sum + ks.sum = (ks.map fun k => k^2).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := twice_choose_add k
    omega

theorem sum_square_le_square_sum (ks : List ℕ) :
    (ks.map fun k => k^2).sum ≤ ks.sum^2 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons]
    have nonneg := Nat.zero_le (k * ks.sum)
    nlinarith only [ih, nonneg]

theorem choose_benchmark_from_squares (ks : List ℕ) {n : ℕ} (total : ks.sum = n) :
    2 * (n.choose 2 - (ks.map fun k => k.choose 2).sum) + (ks.map fun k => k^2).sum = n^2 := by
  have sum_id := sum_twice_choose_add ks
  have choose := twice_choose_add n
  have square_le := sum_square_le_square_sum ks
  rw [total] at sum_id square_le
  omega

theorem beats_all_benchmarks_iff {r s q n E graphBudget : ℕ}
    (hs : s ≤ r) (hn : n = (r+1).choose 2+r*q+s)
    (hgraph : 2*E + graphBudget = n^2) :
    (∀ a : List ℕ, (a.length=r ∧ a.sum=n ∧ a.Pairwise (· < ·) ∧ (∀ x ∈ a, 1 ≤ x)) →
      n.choose 2 - (a.map fun x => x.choose 2).sum < E) ↔
      graphBudget < ∑ i : Fin r, (q + ctBaseSize s i)^2 := by
  let ys : List ℕ := List.ofFn (fun i : Fin r => q + ctBaseSize s i)
  have y_sum : ys.sum=n := by
    simp only [ys, List.sum_ofFn]
    rw [sum_shifted_base hs, hn]
  have y_squares : (ys.map fun k => k^2).sum = ∑ i : Fin r, (q + ctBaseSize s i)^2 := by
    simp only [ys, List.map_ofFn, List.sum_ofFn]
    rfl
  constructor
  · intro hb
    have y_pairwise : ys.Pairwise (· < ·) := by
      simp only [ys, List.pairwise_ofFn]
      exact base_sizes_strict
    have y_positive : ∀ x ∈ ys, 1 ≤ x := by
      simp only [ys, List.mem_ofFn]
      rintro x ⟨i,rfl⟩
      unfold ctBaseSize
      omega
    have positive := hb ys ⟨by simp [ys], y_sum, y_pairwise, y_positive⟩
    have exact_eq := choose_benchmark_from_squares ys y_sum
    rw [y_squares] at exact_eq
    omega
  · intro budget a ha
    have a_sum := ha.2.1
    have hbound := frozen_benchmark_squares (q := q) hs a ha.1 (a_sum.trans hn) ha.2.2.1
    have total := choose_benchmark_from_squares a a_sum
    omega

end CaroTuza

namespace CaroTuza

variable {I : Type*} [Fintype I]

theorem square_sum_shift (q : ℤ) (x : I → ℤ) :
    ∑ i, (q + x i)^2 = (Fintype.card I : ℤ) * q^2 + (2*q)*(∑ i, x i) + ∑ i, x i^2 := by
  calc
    _ = ∑ i, (q^2 + (2*q)*x i + x i^2) := by
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by simp [sum_add_distrib, mul_sum]

theorem square_budget_shift (q m : ℤ) (d b : I → ℤ)
    (same_sum : ∑ i, d i = ∑ i, b i) :
    (∑ i, (q + d i)^2) + 2*m < (∑ i, (q + b i)^2) ↔
    (∑ i, d i^2) + 2*m < (∑ i, b i^2) := by
  rw [square_sum_shift, square_sum_shift, same_sum]
  omega

end CaroTuza
