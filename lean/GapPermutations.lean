import Mathlib

/-!
# The average discrepancy over all orders of the gaps

Source: R. Tomás García, *A General Lower Bound for Average Local Discrepancy and an Application
to the Farey Sequence*, Mathematics 14 (2026) 2543, Section 3, Conjecture 1, p. 10.

Notation: `x : Fin N → ℝ` has sum `0` (the gaps minus their mean `1/N`), and `f x` is the mean,
over all `N!` orders, of the sum of the absolute values of the partial sums.
The definitions come first, the theorems are at the end of the file.
-/

open Finset Equiv

namespace GapPermutations

/-! ### Definitions -/

/-- The average local discrepancy of the order `σ` of the centred gaps `x`:
the sum of the absolute values of the partial sums `x (σ 0) + ... + x (σ i)`. -/
noncomputable def disc {N : ℕ} (x : Fin N → ℝ) (σ : Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, |∑ k ∈ Finset.Iic i, x (σ k)|

/-- The mean of `disc x σ` over all `N!` orders `σ`. -/
noncomputable def f {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∑ σ : Perm (Fin N), disc x σ) / (N.factorial : ℝ)

/-- The Euclidean norm. -/
noncomputable def norm2 {N : ℕ} (x : Fin N → ℝ) : ℝ := √(∑ i, x i ^ 2)

/-! ### Definitions of the source -/

/-- `S = {a 0 < a 1 < ... < a (N-1)} ⊂ (0,1]` with last element `1`. (The source numbers the
elements from `1` to `N`.) -/
def IsSeq {N : ℕ} (a : Fin N → ℝ) : Prop :=
  StrictMono a ∧ (∀ i, 0 < a i) ∧ ∀ i : Fin N, i.val + 1 = N → a i = 1

/-- The gaps of a sequence; the first gap is the first element. -/
noncomputable def gap {N : ℕ} (a : Fin N → ℝ) (i : Fin N) : ℝ :=
  a i - if h : i.val = 0 then 0 else a ⟨i.val - 1, by omega⟩

/-- The sequence of partial sums of `g`. -/
noncomputable def ofGaps {N : ℕ} (g : Fin N → ℝ) (i : Fin N) : ℝ := ∑ k ∈ Finset.Iic i, g k

/-- The average local discrepancy `∑ |a_i - i/N|` of the source. -/
noncomputable def localDisc {N : ℕ} (a : Fin N → ℝ) : ℝ := ∑ i : Fin N, |a i - ((i : ℝ) + 1) / N|

open Classical in
/-- The finite set of all sequences that arise from `a` by a permutation of its gaps. -/
noncomputable def family {N : ℕ} (a : Fin N → ℝ) : Finset (Fin N → ℝ) :=
  univ.image fun σ : Perm (Fin N) => ofGaps fun k => gap a (σ k)

/-- The mean of the average local discrepancy over the family. -/
noncomputable def rbar {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  (∑ T ∈ family a, localDisc T) / ((family a).card : ℝ)

/-- The standard deviation of the gaps (division by `N`). -/
noncomputable def sdGaps {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  √((∑ i, (gap a i - (∑ k, gap a k) / N) ^ 2) / N)

/-- The inequalities of Conjecture 1 with given constants. -/
def Conjecture1With (c₁ c₂ : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ a : Fin N → ℝ, IsSeq a →
    c₁ * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) ≤ rbar a ∧
    rbar a ≤ c₂ * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ)

/-- Conjecture 1 of the source. -/
def Conjecture1 : Prop := ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ Conjecture1With c₁ c₂

/-! ### Statements

The theorems with these statements are at the end of the file: `sharpBounds`, `equalityUpper`,
`equalityLower`, `conjecture1`, `conjecture1_constants`, `rangeOfRatio`, `constantsBest`,
`upperConstantAttained`, `lowerConstantNotAttained`. The bound `lower_weak` proves the lower half
of Conjecture 1 with the constant `√15/18` from fourth moments only. -/

/-- The sharp bounds for `f`, for all `N ≥ 1` and all real vectors with sum `0`:
`(N+1)/(3√2) |x| ≤ f x ≤ (N+1)/3 √((N-1)/N) |x|`. -/
def SharpBounds : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ x : Fin N → ℝ, ∑ i, x i = 0 →
    ((N : ℝ) + 1) / (3 * √2) * norm2 x ≤ f x ∧
    f x ≤ ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x

/-- Equality in the upper bound (`x ≠ 0`): exactly if all terms but one are equal. -/
def EqualityUpper : Prop :=
  ∀ N : ℕ, ∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ≠ 0 →
    (f x = ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x ↔
      ∃ a c, ∀ b, b ≠ a → x b = c)

/-- Equality in the lower bound (`x ≠ 0`): exactly if two terms are not `0`. -/
def EqualityLower : Prop :=
  ∀ N : ℕ, ∀ x : Fin N → ℝ, ∑ i, x i = 0 → x ≠ 0 →
    (f x = ((N : ℝ) + 1) / (3 * √2) * norm2 x ↔ (univ.filter fun i => x i ≠ 0).card = 2)

/-- The sharp bounds for every `N`, for sequences, in the source's notation. -/
def RangeOfRatio : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ a : Fin N → ℝ, IsSeq a →
    (1 + 1 / (N : ℝ)) * (1 / (3 * √2)) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) ≤ rbar a ∧
    rbar a ≤ ((N : ℝ) + 1) * √((N : ℝ) - 1) / 3 * sdGaps a

/-- The constants proposed in the source cannot be improved. -/
def ConstantsBest : Prop :=
  ∀ c₁ c₂ : ℝ, Conjecture1With c₁ c₂ → c₁ ≤ 1 / (3 * √2) ∧ 4 / 9 * √(2 / 3) ≤ c₂

/-- For sequences with `σ > 0` the upper constant is attained exactly if `N = 3` and all gaps but
one are equal. -/
def UpperConstantAttained : Prop :=
  (∀ N : ℕ, 1 ≤ N → ∀ a : Fin N → ℝ, IsSeq a → 0 < sdGaps a →
    (rbar a = 4 / 9 * √(2 / 3) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) ↔
      N = 3 ∧ ∃ i c, ∀ k, k ≠ i → gap a k = c)) ∧
  ∃ a : Fin 3 → ℝ, IsSeq a ∧ 0 < sdGaps a ∧ ∃ i c, ∀ k, k ≠ i → gap a k = c

/-- For sequences with `σ > 0` the lower constant is never attained. -/
def LowerConstantNotAttained : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ a : Fin N → ℝ, IsSeq a → 0 < sdGaps a →
    1 / (3 * √2) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) < rbar a

/-! ### Means over all orders -/

/-- The mean of a function over all orders. -/
noncomputable def E {N : ℕ} (F : Perm (Fin N) → ℝ) : ℝ := (∑ σ, F σ) / (N.factorial : ℝ)

/-- The first `j` positions. -/
def T (N j : ℕ) : Finset (Fin N) := univ.filter fun i => i.val < j

/-- The partial sum of the first `j` terms in the order `σ`. -/
noncomputable def S {N : ℕ} (x : Fin N → ℝ) (j : ℕ) (σ : Perm (Fin N)) : ℝ :=
  ∑ i ∈ T N j, x (σ i)

/-- `1` if the element `a` is among the first `j` in the order `σ`, else `0`. -/
def ind {N : ℕ} (σ : Perm (Fin N)) (j : ℕ) (a : Fin N) : ℝ := if (σ.symm a).val < j then 1 else 0

lemma fact_pos (N : ℕ) : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast N.factorial_pos

lemma E_add {N : ℕ} (F G : Perm (Fin N) → ℝ) : E (fun σ => F σ + G σ) = E F + E G := by
  simp only [E, sum_add_distrib, add_div]

lemma E_mul_left {N : ℕ} (c : ℝ) (F : Perm (Fin N) → ℝ) : E (fun σ => c * F σ) = c * E F := by
  simp only [E, ← mul_sum, mul_div_assoc]

lemma E_sum {N : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Perm (Fin N) → ℝ) :
    E (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, E (F i) := by
  simp only [E, ← sum_div]
  rw [sum_comm]

lemma E_mono {N : ℕ} {F G : Perm (Fin N) → ℝ} (h : ∀ σ, F σ ≤ G σ) : E F ≤ E G := by
  unfold E
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (fact_pos N).le

lemma E_const {N : ℕ} (c : ℝ) : E (fun _ : Perm (Fin N) => c) = c := by
  have := (fact_pos N).ne'
  simp [E, Fintype.card_perm]
  field_simp

/-- Jensen: the square of a mean is at most the mean of the squares. -/
lemma E_sq_le {N : ℕ} (F : Perm (Fin N) → ℝ) : E F ^ 2 ≤ E fun σ => F σ ^ 2 := by
  have h : 0 ≤ E fun σ => (F σ - E F) ^ 2 := by
    unfold E
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (fact_pos N).le
  have h2 : (E fun σ => (F σ - E F) ^ 2) = (E fun σ => F σ ^ 2) - E F ^ 2 := by
    have : (fun σ => (F σ - E F) ^ 2) = fun σ => F σ ^ 2 + ((-2 * E F) * F σ + E F ^ 2) := by
      funext σ; ring
    rw [this, E_add, E_add (fun σ => (-2 * E F) * F σ), E_mul_left, E_const]; ring
  linarith

lemma E_comp_right {N : ℕ} (F : Perm (Fin N) → ℝ) (τ : Perm (Fin N)) :
    E (fun σ => F (σ * τ)) = E F := by
  unfold E
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight τ) F

lemma E_comp_left {N : ℕ} (F : Perm (Fin N) → ℝ) (τ : Perm (Fin N)) :
    E (fun σ => F (τ * σ)) = E F := by
  unfold E
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) F

/-- Two finite sets with equally many elements are exchanged by some permutation. -/
lemma exists_perm_map {N : ℕ} {A B : Finset (Fin N)} (h : A.card = B.card) :
    ∃ τ : Perm (Fin N), A.map τ.toEmbedding = B := by
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact e.extendSubtype_mem x hx
  · rw [card_map, h]

lemma card_T {N j : ℕ} (h : j ≤ N) : (T N j).card = j := by
  unfold T
  rw [Fin.card_filter_val_lt]
  exact min_eq_right h

lemma S_eq {N : ℕ} (x : Fin N → ℝ) (j : ℕ) (σ : Perm (Fin N)) :
    S x j σ = ∑ a, x a * ind σ j a := by
  rw [← Equiv.sum_comp σ]
  simp [S, T, ind, sum_filter]

lemma ind_mul_self {N : ℕ} (σ : Perm (Fin N)) (j : ℕ) (a : Fin N) :
    ind σ j a * ind σ j a = ind σ j a := by
  unfold ind; split_ifs <;> simp

/-- The set of the first `j` elements in the order `σ`. -/
def U {N : ℕ} (σ : Perm (Fin N)) (j : ℕ) : Finset (Fin N) := (T N j).map σ.toEmbedding

lemma prod_ind {N : ℕ} (σ : Perm (Fin N)) (j : ℕ) (K : Finset (Fin N)) :
    ∏ a ∈ K, ind σ j a = if K ⊆ U σ j then 1 else 0 := by
  have hm : ∀ a, a ∈ U σ j ↔ (σ.symm a).val < j := by
    intro a
    simp only [U, T, mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, hb, rfl⟩; simpa using hb
    · intro h; exact ⟨σ.symm a, h, by simp⟩
  split_ifs with h
  · exact prod_eq_one fun a ha => by simp [ind, (hm a).1 (h ha)]
  · obtain ⟨a, ha, hb⟩ := Finset.not_subset.1 h
    exact prod_eq_zero ha (by simp only [ind, if_neg (fun hc => hb ((hm a).2 hc))])

/-- The probability that a given set `K` is among the first `j` elements. -/
lemma choose_mul_E_prod {N j : ℕ} (hj : j ≤ N) (K : Finset (Fin N)) :
    (N.choose K.card : ℝ) * E (fun σ => ∏ a ∈ K, ind σ j a) = (j.choose K.card : ℝ) := by
  have h1 : ∀ L ∈ powersetCard K.card (univ : Finset (Fin N)),
      E (fun σ => ∏ a ∈ L, ind σ j a) = E (fun σ => ∏ a ∈ K, ind σ j a) := by
    intro L hL
    obtain ⟨τ, hτ⟩ := exists_perm_map (mem_powersetCard.1 hL).2.symm
    rw [← hτ, ← E_comp_left (fun σ => ∏ a ∈ K.map τ.toEmbedding, ind σ j a) τ]
    congr 1; funext σ
    rw [prod_map]
    refine prod_congr rfl fun a _ => ?_
    simp [ind, Perm.mul_def]
  have h2 := sum_congr rfl h1
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, ← E_sum] at h2
  rw [← h2]
  have h3 : (fun σ : Perm (Fin N) => ∑ L ∈ powersetCard K.card univ, ∏ a ∈ L, ind σ j a)
      = fun _ => (j.choose K.card : ℝ) := by
    funext σ
    simp only [prod_ind]
    have hU : (U σ j).card = j := by rw [U, card_map, card_T hj]
    have hS : (powersetCard K.card univ).filter (fun L => L ⊆ U σ j)
        = powersetCard K.card (U σ j) := by
      ext L
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [sum_boole, hS, card_powersetCard, hU]
  rw [h3, E_const]

/-- The same, summed over `j`. -/
lemma sum_E_prod {N : ℕ} (K : Finset (Fin N)) :
    ∑ j ∈ range (N + 1), E (fun σ => ∏ a ∈ K, ind σ j a) = ((N : ℝ) + 1) / (K.card + 1) := by
  have hK : K.card ≤ N := by simpa using card_le_univ K
  have hc : (0 : ℝ) < N.choose K.card := by exact_mod_cast Nat.choose_pos hK
  have h1 : (N.choose K.card : ℝ) * ∑ j ∈ range (N + 1), E (fun σ => ∏ a ∈ K, ind σ j a)
      = ((N + 1).choose (K.card + 1) : ℝ) := by
    rw [mul_sum, sum_congr rfl fun j hj =>
      choose_mul_E_prod (Nat.lt_succ_iff.1 (mem_range.1 hj)) K, ← Nat.sum_Icc_choose]
    push_cast
    symm
    apply sum_subset
    · intro m hm; simp only [mem_Icc, mem_range] at *; omega
    · intro m hm hm'
      simp only [mem_Icc, mem_range] at *
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
  have h2 : ((N : ℝ) + 1) * N.choose K.card = (N + 1).choose (K.card + 1) * (K.card + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N K.card
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hc.ne'
  rw [← mul_assoc, h1, ← h2]; ring

lemma sum_E_ind {N : ℕ} (a : Fin N) :
    ∑ j ∈ range (N + 1), E (fun σ => ind σ j a) = ((N : ℝ) + 1) / 2 := by
  have := sum_E_prod {a}
  simp only [prod_singleton, card_singleton] at this
  rw [this]; norm_num

lemma sum_E_ind2 {N : ℕ} (a b : Fin N) :
    ∑ j ∈ range (N + 1), E (fun σ => ind σ j a * ind σ j b)
      = ((N : ℝ) + 1) * (1 / 3 + if a = b then 1 / 6 else 0) := by
  split_ifs with h
  · subst h; simp only [ind_mul_self, sum_E_ind]; ring
  · have := sum_E_prod {a, b}
    simp only [prod_pair h, card_pair h] at this
    rw [this]; push_cast; ring

/-! ### The sum over `j` in place of the source's sum -/

lemma S_zero {N : ℕ} (x : Fin N → ℝ) (σ : Perm (Fin N)) : S x 0 σ = 0 := by simp [S, T]

lemma S_full {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (σ : Perm (Fin N)) : S x N σ = 0 := by
  simp [S, T, Equiv.sum_comp σ x, hx]

lemma disc_eq {N : ℕ} (x : Fin N → ℝ) (σ : Perm (Fin N)) :
    disc x σ = ∑ j ∈ range (N + 1), |S x j σ| := by
  rw [sum_range_succ', S_zero, abs_zero, add_zero, ← Fin.sum_univ_eq_sum_range
    (fun j => |S x (j + 1) σ|)]
  unfold disc S
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  rw [Finset.mem_Iic, T, mem_filter, Fin.le_def]
  simp only [mem_univ, true_and]; omega

lemma f_eq {N : ℕ} (x : Fin N → ℝ) : f x = ∑ j ∈ range (N + 1), E (fun σ => |S x j σ|) := by
  rw [← E_sum]
  unfold f E
  simp only [disc_eq]

/-- Second moments of the partial sums, summed over `j`. -/
lemma sum_E_S_sq {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => S x j σ ^ 2) = ((N : ℝ) + 1) / 6 * ∑ i, x i ^ 2 := by
  have h1 : ∀ j ∈ range (N + 1), E (fun σ => S x j σ ^ 2)
      = ∑ a, ∑ b, x a * x b * E (fun σ => ind σ j a * ind σ j b) := by
    intro j _
    simp only [← E_mul_left, ← E_sum]
    congr 1; funext σ
    rw [S_eq, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [sum_comm (s := range (N + 1)), ← mul_sum, sum_E_ind2]
  have h2 : ∀ a b : Fin N, x a * x b * (((N : ℝ) + 1) * (1 / 3 + if a = b then 1 / 6 else 0))
      = ((N : ℝ) + 1) / 3 * x a * x b + if a = b then ((N : ℝ) + 1) / 6 * x a * x b else 0 := by
    intro a b; split_ifs <;> ring
  simp_rw [h2, sum_add_distrib, ← mul_sum, hx, sum_ite_eq, mem_univ, if_true]
  simp only [mul_zero, sum_const_zero, zero_add]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-! ### Cyclic shifts -/

lemma E_card {N : ℕ} (x : Fin N → ℝ) (φ : ℝ → ℝ) {A B : Finset (Fin N)} (h : A.card = B.card) :
    E (fun σ => φ (∑ i ∈ A, x (σ i))) = E (fun σ => φ (∑ i ∈ B, x (σ i))) := by
  obtain ⟨τ, rfl⟩ := exists_perm_map h
  rw [← E_comp_right (fun σ => φ (∑ i ∈ A, x (σ i))) τ]
  congr 1; funext σ
  simp [Perm.mul_apply]

lemma T_mono {N i l : ℕ} (h : i ≤ l) : T N i ⊆ T N l := by
  intro k; simp only [T, mem_filter, mem_univ, true_and]; omega

lemma E_diff_le {N : ℕ} (x : Fin N → ℝ) (φ : ℝ → ℝ) {i l : ℕ} (h : i ≤ l) (hl : l ≤ N) :
    E (fun σ => φ (S x l σ - S x i σ)) = E (fun σ => φ (S x (l - i) σ)) := by
  have h1 : ∀ σ, S x l σ - S x i σ = ∑ k ∈ T N l \ T N i, x (σ k) := by
    intro σ
    rw [S, S, ← sum_sdiff (T_mono h)]; ring
  simp only [h1]
  apply E_card
  rw [card_sdiff_of_subset (T_mono h), card_T hl, card_T (h.trans hl), card_T (by omega)]

lemma E_compl {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) {φ : ℝ → ℝ} (hφ : ∀ y, φ (-y) = φ y)
    {j : ℕ} (hj : j ≤ N) : E (fun σ => φ (S x j σ)) = E (fun σ => φ (S x (N - j) σ)) := by
  rw [← E_diff_le x φ hj le_rfl]
  simp [S_full hx, hφ]

/-- For each starting point `i`, the differences `S_l - S_i` have the same laws as the `S_j`. -/
lemma sum_E_diff {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) {φ : ℝ → ℝ}
    (hφ : ∀ y, φ (-y) = φ y) (h0 : φ 0 = 0) {i : ℕ} (hi : i < N) :
    ∑ l ∈ range N, E (fun σ => φ (S x l σ - S x i σ))
      = ∑ j ∈ range (N + 1), E (fun σ => φ (S x j σ)) := by
  rw [sum_range_succ]
  have hN : E (fun σ => φ (S x N σ)) = 0 := by simp [S_full hx, h0, E_const]
  rw [hN, add_zero]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hi.le
  have e1 : ∑ l ∈ range N, E (fun σ => φ (S x l σ - S x i σ))
      = ∑ l ∈ range (i + m), E (fun σ => φ (S x l σ - S x i σ)) := by rw [← hm]
  have e2 : ∑ l ∈ range N, E (fun σ => φ (S x l σ))
      = ∑ l ∈ range (m + i), E (fun σ => φ (S x l σ)) := by rw [Nat.add_comm m i, ← hm]
  rw [e1, e2, sum_range_add, sum_range_add, add_comm]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    rw [E_diff_le x φ (Nat.le_add_right i l) (by omega)]
    simp
  · refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    have : (fun σ => φ (S x l σ - S x i σ)) = fun σ => φ (S x i σ - S x l σ) := by
      funext σ; rw [← hφ]; congr 1; ring
    rw [this, E_diff_le x φ hl.le hi.le, E_compl hx hφ (by omega),
      show N - (i - l) = m + l by omega]

/-! ### The Gini mean difference -/

lemma sum_sign {N : ℕ} (i : Fin N) :
    ∑ l : Fin N, ((if l < i then (1 : ℝ) else 0) - if i < l then 1 else 0)
      = 2 * (i : ℝ) - (N - 1) := by
  rw [sum_sub_distrib, sum_boole, sum_boole]
  have h1 : (univ.filter fun l : Fin N => l < i).card = i := by
    rw [← Fin.card_Iio i]; congr 1; ext; simp
  have h2 : (univ.filter fun l : Fin N => i < l).card = N - 1 - i := by
    rw [← Fin.card_Ioi i]; congr 1; ext; simp
  rw [h1, h2]
  have := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma gini_monotone {N : ℕ} {y : Fin N → ℝ} (hy : Monotone y) :
    (N : ℝ) * ∑ i, ∑ l, |y i - y l| = 2 * ∑ i : Fin N, ∑ l : Fin N, ((i : ℝ) - l) * (y i - y l) := by
  have h1 : ∀ i l : Fin N, |y i - y l|
      = ((if l < i then (1 : ℝ) else 0) - if i < l then 1 else 0) * y i
        + ((if i < l then (1 : ℝ) else 0) - if l < i then 1 else 0) * y l := by
    intro i l
    rcases lt_trichotomy i l with h | h | h
    · rw [abs_of_nonpos (by linarith [hy h.le])]; simp [h, h.not_gt]; ring
    · subst h; simp
    · rw [abs_of_nonneg (by linarith [hy h.le])]; simp [h, h.not_gt]; ring
  have h2 : ∑ i, ∑ l, |y i - y l| = 2 * ∑ i : Fin N, (2 * (i : ℝ) - (N - 1)) * y i := by
    simp_rw [h1, sum_add_distrib]
    rw [sum_comm (f := fun i l : Fin N =>
      ((if i < l then (1 : ℝ) else 0) - if l < i then 1 else 0) * y l)]
    simp_rw [← sum_mul, sum_sign]; ring
  have h3 : ∑ i : Fin N, (i : ℝ) = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    clear h1 h2 hy y
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h4 : ∀ i l : Fin N, ((i : ℝ) - l) * (y i - y l)
      = (i : ℝ) * y i + (l : ℝ) * y l - (i : ℝ) * y l - y i * (l : ℝ) := by intros; ring
  simp_rw [h2, h4, sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, ← sum_mul, h3,
    card_univ, Fintype.card_fin, nsmul_eq_mul, sub_mul, sum_sub_distrib, ← mul_sum, mul_assoc,
    ← mul_sum]
  ring

lemma sum_sq_diff (N : ℕ) :
    ∑ i : Fin N, ∑ l : Fin N, ((i : ℝ) - l) ^ 2 = (N : ℝ) ^ 2 * (N ^ 2 - 1) / 6 := by
  have h3 : ∑ i : Fin N, (i : ℝ) = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h4 : ∑ i : Fin N, (i : ℝ) ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) ^ 2)]
    clear h3
    induction N with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h5 : ∀ i l : Fin N, ((i : ℝ) - l) ^ 2
      = (i : ℝ) ^ 2 + (l : ℝ) ^ 2 - 2 * ((i : ℝ) * (l : ℝ)) := by intros; ring
  simp_rw [h5, sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, ← sum_mul, h3, h4,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, h4]
  ring

/-- Cauchy-Schwarz for double sums. -/
lemma cs2 {N : ℕ} (u v : Fin N → Fin N → ℝ) :
    (∑ i, ∑ l, u i l * v i l) ^ 2 ≤ (∑ i, ∑ l, u i l ^ 2) * ∑ i, ∑ l, v i l ^ 2 := by
  simp only [← Fintype.sum_prod_type']
  exact sum_mul_sq_le_sq_mul_sq univ (fun p : Fin N × Fin N => u p.1 p.2) fun p => v p.1 p.2

/-- The mean difference is at most `2/√3` times the standard deviation, in a sharp finite form. -/
lemma gini {N : ℕ} (y : Fin N → ℝ) :
    (∑ i, ∑ l, |y i - y l|) ^ 2 ≤ 2 * ((N : ℝ) ^ 2 - 1) / 3 * ∑ i, ∑ l, (y i - y l) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set s := Tuple.sort y
  have hm : Monotone (y ∘ s) := Tuple.monotone_sort y
  have e1 : ∀ g : ℝ → ℝ, ∑ i, ∑ l, g (y i - y l) = ∑ i, ∑ l, g ((y ∘ s) i - (y ∘ s) l) := by
    intro g
    rw [← Equiv.sum_comp s]
    exact sum_congr rfl fun i _ => (Equiv.sum_comp s fun l => g (y (s i) - y l)).symm
  rw [e1 (fun t => |t|), e1 (fun t => t ^ 2)]
  have h1 := gini_monotone hm
  have h2 := cs2 (fun i l : Fin N => (i : ℝ) - l) fun i l => (y ∘ s) i - (y ∘ s) l
  rw [sum_sq_diff] at h2
  set A := ∑ i, ∑ l, |(y ∘ s) i - (y ∘ s) l|
  set B := ∑ i, ∑ l, ((y ∘ s) i - (y ∘ s) l) ^ 2
  set C := ∑ i : Fin N, ∑ l : Fin N, ((i : ℝ) - l) * ((y ∘ s) i - (y ∘ s) l)
  have h3 : (N : ℝ) ^ 2 * A ^ 2 ≤ (N : ℝ) ^ 2 * (2 * ((N : ℝ) ^ 2 - 1) / 3 * B) := by
    calc (N : ℝ) ^ 2 * A ^ 2 = 4 * C ^ 2 := by rw [← mul_pow, h1]; ring
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-! ### The upper bound -/

lemma key_sums {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    E (fun σ => ∑ i : Fin N, ∑ l : Fin N, |S x i σ - S x l σ|) = N * f x ∧
    E (fun σ => ∑ i : Fin N, ∑ l : Fin N, (S x i σ - S x l σ) ^ 2)
      = N * (((N : ℝ) + 1) / 6 * ∑ i, x i ^ 2) := by
  have key : ∀ φ : ℝ → ℝ, (∀ y, φ (-y) = φ y) → φ 0 = 0 →
      E (fun σ => ∑ i : Fin N, ∑ l : Fin N, φ (S x i σ - S x l σ))
        = N * ∑ j ∈ range (N + 1), E (fun σ => φ (S x j σ)) := by
    intro φ hφ h0
    rw [E_sum]
    simp_rw [E_sum]
    rw [sum_comm]
    have : ∀ l ∈ (univ : Finset (Fin N)), ∑ i : Fin N, E (fun σ => φ (S x i σ - S x l σ))
        = ∑ j ∈ range (N + 1), E (fun σ => φ (S x j σ)) := by
      intro l _
      rw [← sum_E_diff hx hφ h0 l.isLt]
      exact Fin.sum_univ_eq_sum_range (fun i => E (fun σ => φ (S x i σ - S x l σ))) N
    rw [sum_congr rfl this]; simp
  have h1 := key (fun t => |t|) abs_neg abs_zero
  have h2 := key (fun t => t ^ 2) (fun y => by ring) (by norm_num)
  rw [← f_eq] at h1
  rw [sum_E_S_sq hx] at h2
  exact ⟨h1, h2⟩

lemma upper_sq {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    f x ^ 2 ≤ ((N : ℝ) + 1) ^ 2 / 9 * ((N - 1) / N) * ∑ i, x i ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := key_sums hx
  have h3 := E_sq_le fun σ : Perm (Fin N) => ∑ i : Fin N, ∑ l : Fin N, |S x i σ - S x l σ|
  have h4 := E_mono fun σ : Perm (Fin N) => gini fun i : Fin N => S x i σ
  rw [E_mul_left] at h4
  rw [h1] at h3
  rw [h2] at h4
  have h5 := h3.trans h4
  have h6 : (N : ℝ) ^ 2 * (((N : ℝ) + 1) ^ 2 / 9 * ((N - 1) / N) * ∑ i, x i ^ 2)
      = 2 * ((N : ℝ) ^ 2 - 1) / 3 * (N * (((N : ℝ) + 1) / 6 * ∑ i, x i ^ 2)) := by
    field_simp; ring
  rw [mul_pow, ← h6] at h5
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- **Upper bound** (Theorem B of the informal proof). -/
theorem upper_bound {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    f x ≤ ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) (by linarith)
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by unfold norm2; positivity)
  rw [mul_pow, mul_pow, norm2, Real.sq_sqrt h0, Real.sq_sqrt hs]
  exact (upper_sq hN hx).trans_eq (by ring)

/-! ### One large term, and equality in the upper bound -/

lemma sum_E_lin {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (a : Fin N) :
    ∑ j ∈ range (N + 1), E (fun σ => (2 * ind σ j a - 1) * S x j σ)
      = ((N : ℝ) + 1) / 3 * x a := by
  have h2 : ∀ j ∈ range (N + 1), E (fun σ => (2 * ind σ j a - 1) * S x j σ)
      = ∑ b, x b * (2 * E (fun σ => ind σ j a * ind σ j b) - E (fun σ => ind σ j b)) := by
    intro j _
    have : ∀ b, 2 * E (fun σ => ind σ j a * ind σ j b) - E (fun σ => ind σ j b)
        = E (fun σ => 2 * (ind σ j a * ind σ j b) + (-1) * ind σ j b) := by
      intro b; rw [E_add, E_mul_left, E_mul_left]; ring
    simp_rw [this, ← E_mul_left, ← E_sum]
    congr 1; funext σ
    rw [S_eq, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl h2, sum_comm]
  simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_E_ind2, sum_E_ind]
  have h3 : ∀ b, x b * (2 * (((N : ℝ) + 1) * (1 / 3 + if a = b then 1 / 6 else 0))
      - ((N : ℝ) + 1) / 2)
      = ((N : ℝ) + 1) / 6 * x b + if a = b then ((N : ℝ) + 1) / 3 * x b else 0 := by
    intro b; split_ifs <;> ring
  simp_rw [h3, sum_add_distrib, ← mul_sum, hx, sum_ite_eq, mem_univ, if_true]
  ring

lemma lin_le {N : ℕ} (x : Fin N → ℝ) (a : Fin N) {s : ℝ} (hs : |s| ≤ 1) (j : ℕ)
    (σ : Perm (Fin N)) : s * ((2 * ind σ j a - 1) * S x j σ) ≤ |S x j σ| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have : |2 * ind σ j a - 1| = 1 := by unfold ind; split_ifs <;> norm_num
  rw [this, one_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hs

/-- `f x` is at least `(N+1)/3` times the largest absolute value of a term. -/
theorem lower_max {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (a : Fin N) :
    ((N : ℝ) + 1) / 3 * |x a| ≤ f x := by
  have key : ∀ s : ℝ, |s| ≤ 1 → s * (((N : ℝ) + 1) / 3 * x a) ≤ f x := by
    intro s hs
    rw [f_eq, ← sum_E_lin hx a, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← E_mul_left]
    exact E_mono fun σ => lin_le x a hs j σ
  rcases abs_cases (x a) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; simpa using key 1 (by simp)
  · rw [h]; have := key (-1) (by simp); linarith

/-- **Equality in the upper bound** when all terms but one are equal. -/
theorem upper_eq {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (a : Fin N) (c : ℝ)
    (h : ∀ b, b ≠ a → x b = c) :
    f x = ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x := by
  have hN : 1 ≤ N := by have := a.isLt; omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine le_antisymm (upper_bound hN hx) ?_
  have hcard : ((univ.erase a).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, Nat.cast_sub hN]; simp
  have h1 : x a = -((N : ℝ) - 1) * c := by
    have := add_sum_erase univ x (mem_univ a)
    rw [hx, sum_congr rfl fun b hb => h b (ne_of_mem_erase hb), sum_const, nsmul_eq_mul,
      hcard] at this
    linarith
  have h2 : ∑ i, x i ^ 2 = N * (N - 1) * c ^ 2 := by
    rw [← add_sum_erase univ (fun i => x i ^ 2) (mem_univ a),
      sum_congr rfl fun b hb => by rw [h b (ne_of_mem_erase hb)], sum_const, nsmul_eq_mul,
      hcard, h1]
    ring
  have h3 : √(((N : ℝ) - 1) / N) * norm2 x = |x a| := by
    rw [norm2, ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), ← Real.sqrt_sq_eq_abs,
      h2, h1]
    congr 1; field_simp
  rw [mul_assoc, h3]
  exact lower_max hx a

/-- The constant: `(N+1) √(N-1) / 3 ≤ (4/9) √(2/3) N^(3/2)`. -/
lemma const_le {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) ≤ 4 / 9 * √(2 / 3) * N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (by norm_num)]
  have h1 : (4 / 9 : ℝ) ^ 2 * (2 / 3) * N ^ 2 - (((N : ℝ) + 1) / 3) ^ 2 * (((N : ℝ) - 1) / N)
      = ((N : ℝ) - 3) ^ 2 * (5 * N + 3) / (243 * N) := by field_simp; ring
  have h2 : 0 ≤ ((N : ℝ) - 3) ^ 2 * (5 * N + 3) / (243 * N) := by positivity
  linarith

/-- **Upper bound with the absolute constant** `(4/9) √(2/3)`; here `norm2 x = σ √N`. -/
theorem upper_bound_const {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    f x ≤ 4 / 9 * √(2 / 3) * N * norm2 x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [f, disc]
  · exact (upper_bound hN hx).trans
      (mul_le_mul_of_nonneg_right (const_le hN) (Real.sqrt_nonneg _))

/-- For `N = 3` and all terms but one equal, the constant `(4/9) √(2/3)` is attained. -/
theorem upper_const_attained {x : Fin 3 → ℝ} (hx : ∑ i, x i = 0) (a : Fin 3) (c : ℝ)
    (h : ∀ b, b ≠ a → x b = c) : f x = 4 / 9 * √(2 / 3) * (3 : ℕ) * norm2 x := by
  rw [upper_eq hx a c h, show (((3 : ℕ) : ℝ) - 1) / (3 : ℕ) = 2 / 3 by norm_num]
  push_cast; ring

/-! ### Fourth moments -/

lemma prod_insert_ind {N : ℕ} (σ : Perm (Fin N)) (j : ℕ) (a : Fin N) (K : Finset (Fin N)) :
    ∏ i ∈ insert a K, ind σ j i = ind σ j a * ∏ i ∈ K, ind σ j i := by
  by_cases h : a ∈ K
  · rw [insert_eq_of_mem h, ← mul_prod_erase K _ h, ← mul_assoc, ind_mul_self]
  · rw [prod_insert h]

/-- Kronecker delta. -/
def δ {N : ℕ} (a b : Fin N) : ℝ := if a = b then 1 else 0

lemma sum_E_ind3 {N : ℕ} (a b c : Fin N) :
    ∑ j ∈ range (N + 1), E (fun σ => ind σ j a * (ind σ j b * ind σ j c))
      = ((N : ℝ) + 1) * (1 / 4 + 1 / 12 * (δ a b + δ a c + δ b c)) := by
  have h := sum_E_prod {a, b, c}
  simp only [prod_insert_ind, prod_singleton] at h
  rw [h, div_eq_mul_inv]
  congr 1
  unfold δ
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : b = c <;>
    simp_all <;> norm_num

lemma sum_E_ind4 {N : ℕ} (a b c d : Fin N) :
    ∑ j ∈ range (N + 1), E (fun σ => ind σ j a * (ind σ j b * (ind σ j c * ind σ j d)))
      = ((N : ℝ) + 1) * (1 / 5 + 1 / 20 * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)
        + 1 / 30 * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c)
        - 1 / 60 * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d)
        - 1 / 30 * (δ a b * δ b c * δ c d)) := by
  have h := sum_E_prod {a, b, c, d}
  simp only [prod_insert_ind, prod_singleton] at h
  rw [h, div_eq_mul_inv]
  congr 1
  unfold δ
  by_cases h1 : a = b <;> by_cases h2 : a = c <;> by_cases h3 : a = d <;>
    by_cases h4 : b = c <;> by_cases h5 : b = d <;> by_cases h6 : c = d <;>
    simp_all <;> norm_num

lemma sum_δ {N : ℕ} (a : Fin N) (g : Fin N → ℝ) : ∑ b, g b * δ a b = g a := by
  simp [δ]

lemma sum_δ3 {N : ℕ} (g : Fin N → ℝ) (a b c : Fin N) (A B C D : ℝ) :
    ∑ d, g d * (A + B * δ a d + C * δ b d + D * δ c d)
      = A * ∑ d, g d + B * g a + C * g b + D * g c := by
  have h : ∀ d, g d * (A + B * δ a d + C * δ b d + D * δ c d)
      = A * g d + B * (g d * δ a d) + C * (g d * δ b d) + D * (g d * δ c d) := by
    intro d; ring
  simp_rw [h, sum_add_distrib, ← mul_sum, sum_δ]

/-- `∑_j E S_j^4` for a vector with sum `0`. -/
lemma sum_E_4 {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => S x j σ ^ 4)
      = ((N : ℝ) + 1) * ((∑ i, x i ^ 2) ^ 2 / 10 - (∑ i, x i ^ 4) / 30) := by
  have h1 : ∀ j ∈ range (N + 1), E (fun σ => S x j σ ^ 4)
      = ∑ a, ∑ b, ∑ c, ∑ d, x a * (x b * (x c * x d))
        * E (fun σ => ind σ j a * (ind σ j b * (ind σ j c * ind σ j d))) := by
    intro j _
    simp only [← E_mul_left, ← E_sum]
    congr 1; funext σ
    have : ∀ a b c d, x a * (x b * (x c * x d))
        * (ind σ j a * (ind σ j b * (ind σ j c * ind σ j d)))
        = (x a * ind σ j a) * ((x b * ind σ j b) * ((x c * ind σ j c) * (x d * ind σ j d))) := by
      intros; ring
    simp_rw [this, ← mul_sum, ← sum_mul, ← S_eq]
    ring
  have h2 : ∑ j ∈ range (N + 1), E (fun σ => S x j σ ^ 4)
      = ∑ a, ∑ b, ∑ c, ∑ d, x a * (x b * (x c * x d)) * ∑ j ∈ range (N + 1),
        E (fun σ => ind σ j a * (ind σ j b * (ind σ j c * ind σ j d))) := by
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => by rw [mul_sum]
  rw [h2]
  simp_rw [sum_E_ind4]
  set s2 := ∑ i, x i ^ 2 with hs2
  have k1 : ∀ a b c, ∑ d, x a * (x b * (x c * x d)) * (((N : ℝ) + 1) *
      (1 / 5 + 1 / 20 * (δ a b + δ a c + δ a d + δ b c + δ b d + δ c d)
        + 1 / 30 * (δ a b * δ c d + δ a c * δ b d + δ a d * δ b c)
        - 1 / 60 * (δ a b * δ b c + δ a b * δ b d + δ a c * δ c d + δ b c * δ c d)
        - 1 / 30 * (δ a b * δ b c * δ c d)))
      = ((N : ℝ) + 1) * (x a * (x b * (x c * (x a * (1 / 20 + 1 / 30 * δ b c)
        + x b * (1 / 20 + 1 / 30 * δ a c - 1 / 60 * δ a b)
        + x c * (1 / 20 + 1 / 30 * δ a b - 1 / 60 * δ a c - 1 / 60 * δ b c
          - 1 / 30 * (δ a b * δ b c)))))) := by
    intro a b c
    have := sum_δ3 x a b c (1 / 5 + 1 / 20 * (δ a b + δ a c + δ b c) - 1 / 60 * (δ a b * δ b c))
      (1 / 20 + 1 / 30 * δ b c) (1 / 20 + 1 / 30 * δ a c - 1 / 60 * δ a b)
      (1 / 20 + 1 / 30 * δ a b - 1 / 60 * δ a c - 1 / 60 * δ b c - 1 / 30 * (δ a b * δ b c))
    rw [hx] at this
    calc _ = ((N : ℝ) + 1) * (x a * (x b * (x c * ∑ d, x d * ((1 / 5 + 1 / 20 * (δ a b + δ a c
          + δ b c) - 1 / 60 * (δ a b * δ b c)) + (1 / 20 + 1 / 30 * δ b c) * δ a d
          + (1 / 20 + 1 / 30 * δ a c - 1 / 60 * δ a b) * δ b d
          + (1 / 20 + 1 / 30 * δ a b - 1 / 60 * δ a c - 1 / 60 * δ b c
            - 1 / 30 * (δ a b * δ b c)) * δ c d)))) := by
          simp only [mul_sum]
          exact sum_congr rfl fun d _ => by ring
      _ = _ := by rw [this]; ring
  simp_rw [k1]
  have k2 : ∀ a b, ∑ c, ((N : ℝ) + 1) * (x a * (x b * (x c * (x a * (1 / 20 + 1 / 30 * δ b c)
        + x b * (1 / 20 + 1 / 30 * δ a c - 1 / 60 * δ a b)
        + x c * (1 / 20 + 1 / 30 * δ a b - 1 / 60 * δ a c - 1 / 60 * δ b c
          - 1 / 30 * (δ a b * δ b c))))))
      = ((N : ℝ) + 1) * (x a * (x b * (x a * x b / 15 + s2 * (1 / 20 + 1 / 30 * δ a b)
        - x a ^ 2 / 60 - x b ^ 2 / 60 - x b ^ 2 / 30 * δ a b))) := by
    intro a b
    have t1 := sum_δ3 x a b b (x a / 20 + x b * (1 / 20 - 1 / 60 * δ a b)) (x b / 30) (x a / 30) 0
    have t2 := sum_δ3 (fun c => x c ^ 2) a b b (1 / 20 + 1 / 30 * δ a b) (-1 / 60)
      (-1 / 60 - 1 / 30 * δ a b) 0
    rw [hx] at t1
    calc _ = ((N : ℝ) + 1) * (x a * (x b * (
          ∑ c, x c * ((x a / 20 + x b * (1 / 20 - 1 / 60 * δ a b)) + (x b / 30) * δ a c
            + (x a / 30) * δ b c + 0 * δ b c)
          + ∑ c, x c ^ 2 * ((1 / 20 + 1 / 30 * δ a b) + (-1 / 60) * δ a c
            + (-1 / 60 - 1 / 30 * δ a b) * δ b c + 0 * δ b c)))) := by
          rw [← sum_add_distrib]
          simp only [mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ = _ := by rw [t1, t2]; ring
  simp_rw [k2]
  have k3 : ∀ a, ∑ b, ((N : ℝ) + 1) * (x a * (x b * (x a * x b / 15
        + s2 * (1 / 20 + 1 / 30 * δ a b) - x a ^ 2 / 60 - x b ^ 2 / 60 - x b ^ 2 / 30 * δ a b)))
      = ((N : ℝ) + 1) * (s2 / 10 * x a ^ 2 - (∑ b, x b ^ 3) / 60 * x a - x a ^ 4 / 30) := by
    intro a
    have t1 := sum_δ3 x a a a (s2 / 20 - x a ^ 2 / 60) (s2 / 30) 0 0
    have t2 := sum_δ a fun b => x b ^ 3
    rw [hx] at t1
    calc _ = ((N : ℝ) + 1) * (x a * (x a / 15 * ∑ b, x b ^ 2
          + ∑ b, x b * ((s2 / 20 - x a ^ 2 / 60) + s2 / 30 * δ a b + 0 * δ a b + 0 * δ a b)
          - 1 / 60 * ∑ b, x b ^ 3 - 1 / 30 * ∑ b, x b ^ 3 * δ a b)) := by
          simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun b _ => by ring
      _ = _ := by rw [t1, t2, ← hs2]; ring
  simp_rw [k3, ← mul_sum, sum_sub_distrib, ← mul_sum, hx, ← sum_div]
  rw [← hs2]; ring

/-! ### A lower bound from fourth moments only -/

/-- A polynomial minorant of the absolute value. -/
lemma abs_ge_poly (y : ℝ) {c : ℝ} (hc : 0 < c) :
    3 / (2 * c) * y ^ 2 - 1 / (2 * c ^ 3) * y ^ 4 ≤ |y| := by
  have h1 : 0 ≤ |y| * (|y| - c) ^ 2 * (|y| + 2 * c) := by positivity
  have h2 : 2 * c ^ 3 * (|y| - (3 / (2 * c) * |y| ^ 2 - 1 / (2 * c ^ 3) * |y| ^ 4))
      = |y| * (|y| - c) ^ 2 * (|y| + 2 * c) := by field_simp; ring
  have h3 : 0 ≤ |y| - (3 / (2 * c) * |y| ^ 2 - 1 / (2 * c ^ 3) * |y| ^ 4) := by
    rw [← h2] at h1; exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have h4 : |y| ^ 4 = y ^ 4 := by
    rw [show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [sq_abs, h4] at h3
  linarith

/-- **Lower bound with a smaller constant**, `√15/18 = 0.2151...`, from second and fourth
moments only. It proves the conjecture as stated. -/
theorem lower_weak {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    √15 / 18 * ((N : ℝ) + 1) * norm2 x ≤ f x := by
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hf : 0 ≤ f x := by
    unfold f disc
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (fact_pos N).le
  rcases hs.eq_or_lt with h0 | h0
  · rw [norm2, ← h0]; simpa using hf
  have hn : 0 < norm2 x := Real.sqrt_pos.2 h0
  have hn2 : norm2 x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hs
  have h15 : (0 : ℝ) < √15 := by positivity
  have h15' : √15 ^ 2 = (15 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : 0 < √15 / 5 * norm2 x := by positivity
  have h1 : ∑ j ∈ range (N + 1), E (fun σ => 3 / (2 * (√15 / 5 * norm2 x)) * S x j σ ^ 2
      + (-(1 / (2 * (√15 / 5 * norm2 x) ^ 3))) * S x j σ ^ 4) ≤ f x := by
    rw [f_eq]
    refine sum_le_sum fun j _ => E_mono fun σ => ?_
    have := abs_ge_poly (S x j σ) hc
    linarith
  simp only [E_add, E_mul_left, sum_add_distrib, ← mul_sum] at h1
  rw [sum_E_S_sq hx, sum_E_4 hx, ← hn2] at h1
  have h4 : 0 ≤ ∑ i, x i ^ 4 := sum_nonneg fun _ _ => by positivity
  refine le_trans ?_ h1
  have h5 : 3 / (2 * (√15 / 5 * norm2 x)) * (((N : ℝ) + 1) / 6 * norm2 x ^ 2)
      + (-(1 / (2 * (√15 / 5 * norm2 x) ^ 3))) *
        (((N : ℝ) + 1) * ((norm2 x ^ 2) ^ 2 / 10 - (∑ i, x i ^ 4) / 30))
      = √15 / 18 * ((N : ℝ) + 1) * norm2 x
        + 1 / (2 * (√15 / 5 * norm2 x) ^ 3) * (((N : ℝ) + 1) * ((∑ i, x i ^ 4) / 30)) := by
    have h153 : √15 ^ 3 = 15 * √15 := by rw [pow_succ, h15']
    have e : ∀ r : ℝ, 0 < r → r ^ 2 = 15 → ∀ n : ℝ, 0 < n → ∀ q M : ℝ,
        3 / (2 * (r / 5 * n)) * (M / 6 * n ^ 2)
          + (-(1 / (2 * (r / 5 * n) ^ 3))) * (M * ((n ^ 2) ^ 2 / 10 - q / 30))
        = r / 18 * M * n + 1 / (2 * (r / 5 * n) ^ 3) * (M * (q / 30)) := by
      intro r hr hr2 n hn q M
      have a1 : 3 / (2 * (r / 5 * n)) * (M / 6 * n ^ 2) = 5 / 4 * M * n / r := by
        field_simp; ring
      have a2 : 1 / (2 * (r / 5 * n) ^ 3) * (M * (n ^ 2) ^ 2 / 10) = 5 / 12 * M * n / r := by
        have : r ^ 3 = 15 * r := by rw [pow_succ, hr2]
        rw [mul_pow, div_pow, this]; field_simp; ring
      have a3 : r / 18 * M * n = 5 / 6 * M * n / r := by
        rw [eq_div_iff hr.ne']; linear_combination (M * n / 18) * hr2
      have a4 : -(1 / (2 * (r / 5 * n) ^ 3)) * (M * ((n ^ 2) ^ 2 / 10 - q / 30))
          = - (1 / (2 * (r / 5 * n) ^ 3) * (M * (n ^ 2) ^ 2 / 10))
            + 1 / (2 * (r / 5 * n) ^ 3) * (M * (q / 30)) := by ring
      rw [a4, a1, a2, a3]; ring
    exact e _ h15 h15' _ hn _ _
  rw [h5]
  have : 0 ≤ 1 / (2 * (√15 / 5 * norm2 x) ^ 3) * (((N : ℝ) + 1) * ((∑ i, x i ^ 4) / 30)) := by
    positivity
  linarith

/-! ### A Poincaré inequality on the subsets of a finite set, and Khintchine's inequality
with the constant `1/√2` (Szarek; the proof is that of Latała and Oleszkiewicz) -/

section Cube

variable {ι : Type*} [DecidableEq ι]

/-- The Dirichlet form of `F` on the subsets of `A`. -/
def dir (A : Finset ι) (F : Finset ι → ℝ) : ℝ :=
  ∑ D ∈ A.powerset, ∑ i ∈ A, F D * (F D - F (symmDiff D {i}))

lemma symm_same_not_mem {D : Finset ι} {a : ι} (h : a ∉ D) : symmDiff D {a} = insert a D := by
  ext i; simp only [mem_symmDiff, mem_singleton, mem_insert]
  by_cases hi : i = a
  · subst hi; simp [h]
  · simp [hi]

lemma symm_same_insert {D : Finset ι} {a : ι} (h : a ∉ D) :
    symmDiff (insert a D) {a} = D := by
  ext i; simp only [mem_symmDiff, mem_singleton, mem_insert]
  by_cases hi : i = a
  · subst hi; simp [h]
  · simp [hi]

lemma symm_insert {D : Finset ι} {a i : ι} (h : i ≠ a) :
    symmDiff (insert a D) {i} = insert a (symmDiff D {i}) := by
  ext k; simp only [mem_symmDiff, mem_singleton, mem_insert]
  by_cases hk : k = a
  · subst hk; simp [h.symm]
  · simp [hk]

lemma sum_compl_powerset (A : Finset ι) (g : Finset ι → ℝ) :
    ∑ D ∈ A.powerset, g (A \ D) = ∑ D ∈ A.powerset, g D := by
  refine sum_nbij' (fun D => A \ D) (fun D => A \ D) ?_ ?_ ?_ ?_ ?_
  · intro D _; simp
  · intro D _; simp
  · intro D hD; simpa using mem_powerset.1 hD
  · intro D hD; simpa using mem_powerset.1 hD
  · intro D _; rfl

lemma dir_insert {A : Finset ι} {a : ι} (ha : a ∉ A) (F : Finset ι → ℝ) :
    dir (insert a A) F = 2 * dir A (fun D => (F D + F (insert a D)) / 2)
      + 2 * dir A (fun D => (F D - F (insert a D)) / 2)
      + ∑ D ∈ A.powerset, (F D - F (insert a D)) ^ 2 := by
  unfold dir
  rw [sum_powerset_insert ha, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun D hD => ?_
  have haD : a ∉ D := fun h => ha (mem_powerset.1 hD h)
  rw [sum_insert ha, sum_insert ha, symm_same_not_mem haD, symm_same_insert haD, mul_sum, mul_sum]
  have h1 : ∑ i ∈ A, F (insert a D) * (F (insert a D) - F (symmDiff (insert a D) {i}))
      = ∑ i ∈ A, F (insert a D) * (F (insert a D) - F (insert a (symmDiff D {i}))) := by
    refine sum_congr rfl fun i hi => ?_
    rw [symm_insert (show i ≠ a by rintro rfl; exact ha hi)]
  rw [h1]
  have h2 : ∑ i ∈ A, F D * (F D - F (symmDiff D {i}))
      + ∑ i ∈ A, F (insert a D) * (F (insert a D) - F (insert a (symmDiff D {i})))
      = ∑ i ∈ A, 2 * ((F D + F (insert a D)) / 2 * ((F D + F (insert a D)) / 2
          - (F (symmDiff D {i}) + F (insert a (symmDiff D {i}))) / 2))
        + ∑ i ∈ A, 2 * ((F D - F (insert a D)) / 2 * ((F D - F (insert a D)) / 2
          - (F (symmDiff D {i}) - F (insert a (symmDiff D {i}))) / 2)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

/-- Poincaré inequality with the constant for even functions on the cube with one more
dimension (the extra sign exchanges `D` and `A \ D`). -/
lemma poincare (A : Finset ι) : ∀ F : Finset ι → ℝ,
    ∑ D ∈ A.powerset, ((F D + F (A \ D)) ^ 2 + (F D - F (A \ D)) ^ 2 / 2)
      - 4 * (∑ D ∈ A.powerset, F D) ^ 2 / 2 ^ A.card ≤ dir A F := by
  induction A using Finset.induction_on with
  | empty => intro F; simp [dir]; ring_nf; exact le_rfl
  | @insert a A ha ih =>
    intro F
    rw [dir_insert ha, card_insert_of_notMem ha, sum_powerset_insert ha, sum_powerset_insert ha]
    have hu := ih fun D => (F D + F (insert a D)) / 2
    have hv := ih fun D => (F D - F (insert a D)) / 2
    set G : Finset ι → ℝ := F with hG
    set u : Finset ι → ℝ := fun D => (F D + F (insert a D)) / 2 with hudef
    set v : Finset ι → ℝ := fun D => (F D - F (insert a D)) / 2 with hvdef
    have hF : ∀ D, F D = u D + v D := by intro D; simp only [hudef, hvdef]; ring
    have hH : ∀ D, F (insert a D) = u D - v D := by intro D; simp only [hudef, hvdef]; ring
    have e1 : ∑ D ∈ A.powerset, ((F D + F (insert a A \ D)) ^ 2
          + (F D - F (insert a A \ D)) ^ 2 / 2)
        + ∑ D ∈ A.powerset, ((F (insert a D) + F (insert a A \ insert a D)) ^ 2
          + (F (insert a D) - F (insert a A \ insert a D)) ^ 2 / 2)
        = ∑ D ∈ A.powerset, (2 * (u D + u (A \ D)) ^ 2 + 2 * (v D - v (A \ D)) ^ 2
          + (u D - u (A \ D)) ^ 2 + (v D + v (A \ D)) ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun D hD => ?_
      have haD : a ∉ D := fun h => ha (mem_powerset.1 hD h)
      rw [insert_sdiff_of_notMem _ haD, insert_sdiff_insert, sdiff_insert_of_notMem ha,
        hF D, hF (A \ D), hH D, hH (A \ D)]
      ring
    have e2 : ∑ D ∈ A.powerset, F D + ∑ D ∈ A.powerset, F (insert a D)
        = 2 * ∑ D ∈ A.powerset, u D := by
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun D _ => by rw [hF, hH]; ring
    have e3 : ∑ D ∈ A.powerset, (F D - F (insert a D)) ^ 2 = 4 * ∑ D ∈ A.powerset, v D ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun D _ => by rw [hF, hH]; ring
    rw [e1, e2, e3]
    have c1 : (∑ D ∈ A.powerset, (v D + v (A \ D))) ^ 2
        ≤ 2 ^ A.card * ∑ D ∈ A.powerset, (v D + v (A \ D)) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := A.powerset) (f := fun D => v D + v (A \ D))
      rw [card_powerset] at this
      exact_mod_cast this
    rw [sum_add_distrib, sum_compl_powerset A v] at c1
    have hp : (0 : ℝ) < 2 ^ A.card := by positivity
    have c2 : 4 * (∑ D ∈ A.powerset, v D) ^ 2 / 2 ^ A.card
        ≤ ∑ D ∈ A.powerset, (v D + v (A \ D)) ^ 2 := by
      rw [div_le_iff₀ hp]; linarith
    have c3 := sum_compl_powerset A fun D => v D ^ 2
    have c4 : 4 * (2 * ∑ D ∈ A.powerset, u D) ^ 2 / 2 ^ (A.card + 1)
        = 2 * (4 * (∑ D ∈ A.powerset, u D) ^ 2 / 2 ^ A.card) := by
      rw [pow_succ]; field_simp; ring
    rw [c4]
    have c5 : ∑ D ∈ A.powerset, (2 * (u D + u (A \ D)) ^ 2 + 2 * (v D - v (A \ D)) ^ 2
          + (u D - u (A \ D)) ^ 2 + (v D + v (A \ D)) ^ 2)
        + 2 * ∑ D ∈ A.powerset, (v D + v (A \ D)) ^ 2
        = 2 * ∑ D ∈ A.powerset, ((u D + u (A \ D)) ^ 2 + (u D - u (A \ D)) ^ 2 / 2)
        + 2 * ∑ D ∈ A.powerset, ((v D + v (A \ D)) ^ 2 + (v D - v (A \ D)) ^ 2 / 2)
        + 2 * ∑ D ∈ A.powerset, v D ^ 2 + 2 * ∑ D ∈ A.powerset, v (A \ D) ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun D _ => by ring
    linarith

/-- `∑_{D ⊆ A} (∑_D z)^2 = 2^|A| ((∑_A z)^2 + ∑_A z^2) / 4`. -/
lemma sum_powerset_sq (z : ι → ℝ) (A : Finset ι) :
    ∑ D ∈ A.powerset, (∑ i ∈ D, z i) = 2 ^ A.card * (∑ i ∈ A, z i) / 2 ∧
    ∑ D ∈ A.powerset, (∑ i ∈ D, z i) ^ 2
      = 2 ^ A.card * ((∑ i ∈ A, z i) ^ 2 + ∑ i ∈ A, z i ^ 2) / 4 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs : ∀ D ∈ A.powerset, ∑ i ∈ insert a D, z i = z a + ∑ i ∈ D, z i := fun D hD =>
      sum_insert fun h => ha (mem_powerset.1 hD h)
    have hc : ∑ D ∈ A.powerset, (1 : ℝ) = 2 ^ A.card := by simp
    constructor
    · rw [sum_powerset_insert ha, sum_congr rfl hs, sum_add_distrib, h1, sum_insert ha,
        card_insert_of_notMem ha, sum_const, card_powerset]
      push_cast [nsmul_eq_mul]; ring
    · have hs2 : ∀ D ∈ A.powerset, (∑ i ∈ insert a D, z i) ^ 2
          = z a ^ 2 + 2 * z a * ∑ i ∈ D, z i + (∑ i ∈ D, z i) ^ 2 := fun D hD => by
        rw [hs D hD, add_sq]
      rw [sum_powerset_insert ha, sum_congr rfl hs2, sum_add_distrib, sum_add_distrib]
      rw [← mul_sum, h1, h2, sum_insert ha, sum_insert ha,
        card_insert_of_notMem ha, sum_const, card_powerset]
      push_cast [nsmul_eq_mul]; ring

/-- Khintchine's inequality with the constant `1/√2`, for the sums over random subsets. -/
lemma khintchine (z : ι → ℝ) (A : Finset ι) :
    2 ^ A.card * √(((∑ i ∈ A, z i) ^ 2 + ∑ i ∈ A, z i ^ 2) / 8)
      ≤ ∑ D ∈ A.powerset, |∑ i ∈ D, z i| := by
  set m : Finset ι → ℝ := fun D => ∑ i ∈ D, z i with hm
  have hp := poincare A fun D => |m D|
  have h1 : dir A (fun D => |m D|)
      ≤ ∑ D ∈ A.powerset, (|m D| ^ 2 + |m D| * |m (A \ D)|) := by
    unfold dir
    refine sum_le_sum fun D hD => ?_
    have hDA := mem_powerset.1 hD
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, sq, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e1 : ∀ i ∈ A, m (symmDiff D {i}) = m D + ((if i ∈ A \ D then z i else 0)
        - if i ∈ D then z i else 0) := by
      intro i hi
      by_cases hiD : i ∈ D
      · have : symmDiff D {i} = D.erase i := by
          ext k; simp only [mem_symmDiff, mem_singleton, mem_erase]
          by_cases hk : k = i
          · subst hk; simp [hiD]
          · simp [hk]
        rw [this]
        have h := add_sum_erase D z hiD
        simp only [hm, mem_sdiff, hiD, hi, not_true, and_false, if_false, if_true]
        linarith
      · rw [symm_same_not_mem hiD]
        simp only [hm, sum_insert hiD, mem_sdiff, hiD, hi, not_false_iff, and_true, if_true,
          if_false]
        ring
    have e2 : ∑ i ∈ A, m (symmDiff D {i}) = (A.card - 1) * m D + m (A \ D) := by
      rw [sum_congr rfl e1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        sum_ite_mem, sum_ite_mem, inter_eq_right.2 hDA, inter_eq_right.2 sdiff_subset]
      ring
    have e3 : ((A.card : ℝ) - 1) * |m D| - |m (A \ D)| ≤ ∑ i ∈ A, |m (symmDiff D {i})| := by
      refine le_trans ?_ (abs_sum_le_sum_abs _ _)
      rw [e2]
      have a1 : ((A.card : ℝ) - 1) * |m D| ≤ |((A.card : ℝ) - 1) * m D| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      have a2 := abs_sub_abs_le_abs_sub (((A.card : ℝ) - 1) * m D) (-m (A \ D))
      rw [abs_neg, sub_neg_eq_add] at a2
      linarith
    linarith
  have h2 := hp.trans h1
  have h3 := sum_compl_powerset A fun D => |m D| ^ 2
  have h4 : ∑ D ∈ A.powerset, ((|m D| + |m (A \ D)|) ^ 2 + (|m D| - |m (A \ D)|) ^ 2 / 2)
      = ∑ D ∈ A.powerset, (|m D| ^ 2 + |m D| * |m (A \ D)|)
        + (1 / 2) * ∑ D ∈ A.powerset, |m D| ^ 2 + (3 / 2) * ∑ D ∈ A.powerset, |m (A \ D)| ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun D _ => by ring
  have h5 : ∑ D ∈ A.powerset, |m D| ^ 2
      = 2 ^ A.card * ((∑ i ∈ A, z i) ^ 2 + ∑ i ∈ A, z i ^ 2) / 4 := by
    simp only [sq_abs]; exact (sum_powerset_sq z A).2
  have hpos : (0 : ℝ) < 2 ^ A.card := by positivity
  have h6 : 2 * ∑ D ∈ A.powerset, |m D| ^ 2
      ≤ 4 * (∑ D ∈ A.powerset, |m D|) ^ 2 / 2 ^ A.card := by
    rw [h4, h3] at h2; linarith
  rw [h5, le_div_iff₀ hpos] at h6
  have hR : 0 ≤ ((∑ i ∈ A, z i) ^ 2 + ∑ i ∈ A, z i ^ 2) / 8 :=
    div_nonneg (add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [mul_pow, Real.sq_sqrt hR]
  linarith

end Cube

/-! ### Random halving -/

/-- `∑_{j ≤ N} C(j,k) / 2^j`. -/
noncomputable def w (N k : ℕ) : ℝ := ∑ j ∈ range (N + 1), (j.choose k : ℝ) / 2 ^ j

lemma w_zero (N : ℕ) : w N 0 = 2 - 1 / 2 ^ N := by
  unfold w
  induction N with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; simp; field_simp; ring

lemma w_self (N : ℕ) : w N N = 1 / 2 ^ N := by
  unfold w
  rw [sum_range_succ, sum_eq_zero, zero_add, Nat.choose_self, Nat.cast_one]
  intro j hj
  rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj)]; simp

lemma w_step (N k : ℕ) : w N (k + 1) = w N k - ((N + 1).choose (k + 1) : ℝ) / 2 ^ N := by
  unfold w
  induction N with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => (j.choose k : ℝ) / 2 ^ j) (n + 1),
      Nat.choose_succ_succ (n + 1) k, pow_succ]
    push_cast; field_simp; ring

lemma w_add {N k : ℕ} (h : k ≤ N) : w N k + w N (N - k) = 2 := by
  induction k with
  | zero => rw [w_zero, Nat.sub_zero, w_self]; ring
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := w_step N (N - (k + 1))
    rw [show N - (k + 1) + 1 = N - k by omega] at h2
    have h3 : (N + 1).choose (N - k) = (N + 1).choose (k + 1) := by
      rw [← Nat.choose_symm (show k + 1 ≤ N + 1 by omega)]; congr 1; omega
    rw [h3] at h2
    have h4 := w_step N k
    linarith

/-- For symmetric `a`, a uniform random size can be replaced by the size of a random half of a
set of uniform random size. -/
lemma halving {N : ℕ} (a : ℕ → ℝ) (ha : ∀ k ≤ N, a k = a (N - k)) :
    ∑ j ∈ range (N + 1), (∑ k ∈ range (N + 1), (j.choose k : ℝ) * a k) / 2 ^ j
      = ∑ j ∈ range (N + 1), a j := by
  have h1 : ∑ j ∈ range (N + 1), (∑ k ∈ range (N + 1), (j.choose k : ℝ) * a k) / 2 ^ j
      = ∑ k ∈ range (N + 1), w N k * a k := by
    unfold w
    simp_rw [sum_div, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ k ∈ range (N + 1), w N k * a k = ∑ k ∈ range (N + 1), w N (N - k) * a k := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show N + 1 - 1 - k = N - k by omega, ← ha k (by omega)]
  have h3 : ∑ k ∈ range (N + 1), w N k * a k + ∑ k ∈ range (N + 1), w N (N - k) * a k
      = 2 * ∑ k ∈ range (N + 1), a k := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← add_mul, w_add (by rw [mem_range] at hk; omega)]
  linarith

/-- `R = S_j^2 + ∑_{i < j} x_{σ i}^2`. -/
noncomputable def R {N : ℕ} (x : Fin N → ℝ) (j : ℕ) (σ : Perm (Fin N)) : ℝ :=
  S x j σ ^ 2 + S (fun i => x i ^ 2) j σ

lemma R_nonneg {N : ℕ} (x : Fin N → ℝ) (j : ℕ) (σ : Perm (Fin N)) : 0 ≤ R x j σ :=
  add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

lemma sum_sqrt_R_le {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => √(R x j σ / 8)) ≤ f x := by
  rw [f_eq, ← halving (fun j => E (fun σ => |S x j σ|)) fun k hk => E_compl hx abs_neg hk]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ N := by rw [mem_range] at hj; omega
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rw [le_div_iff₀ hpos, mul_comm, ← E_mul_left]
  have h1 : ∑ k ∈ range (N + 1), (j.choose k : ℝ) * E (fun σ => |S x k σ|)
      = E (fun σ => ∑ D ∈ (T N j).powerset, |∑ i ∈ D, x (σ i)|) := by
    rw [E_sum]
    have h2 : ∀ D ∈ (T N j).powerset, E (fun σ => |∑ i ∈ D, x (σ i)|)
        = (fun k => E (fun σ => |S x k σ|)) D.card := by
      intro D _
      refine E_card x (fun t => |t|) ?_
      rw [card_T (by simpa using card_le_univ D)]
    rw [sum_congr rfl h2, sum_powerset_apply_card (fun k => E (fun σ => |S x k σ|)), card_T hj']
    simp only [nsmul_eq_mul]
    symm
    apply sum_subset
    · intro m; simp only [mem_range]; omega
    · intro m _ hm
      rw [mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1]
  refine E_mono fun σ => ?_
  have := khintchine (fun i => x (σ i)) (T N j)
  rwa [card_T hj'] at this


/-! ### The sharp lower bound -/

lemma sum_E_R {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => R x j σ) = ((N : ℝ) + 1) * (2 / 3) * ∑ i, x i ^ 2 := by
  have h1 : ∀ j ∈ range (N + 1), E (fun σ => S (fun i => x i ^ 2) j σ)
      = ∑ a, x a ^ 2 * E (fun σ => ind σ j a) := by
    intro j _
    simp only [S_eq, E_sum, E_mul_left]
  simp only [R, E_add, sum_add_distrib]
  rw [sum_E_S_sq hx, sum_congr rfl h1, sum_comm]
  simp_rw [← mul_sum, sum_E_ind, ← sum_mul]
  ring

lemma sum_E_3 {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => S x j σ ^ 2 * S (fun i => x i ^ 2) j σ)
      = ((N : ℝ) + 1) * ((∑ i, x i ^ 2) ^ 2 / 12) := by
  have h1 : ∀ j ∈ range (N + 1), E (fun σ => S x j σ ^ 2 * S (fun i => x i ^ 2) j σ)
      = ∑ a, ∑ b, ∑ c, x a * (x b * x c ^ 2)
        * E (fun σ => ind σ j a * (ind σ j b * ind σ j c)) := by
    intro j _
    simp only [← E_mul_left, ← E_sum]
    congr 1; funext σ
    have : ∀ a b c, x a * (x b * x c ^ 2) * (ind σ j a * (ind σ j b * ind σ j c))
        = (x a * ind σ j a) * ((x b * ind σ j b) * (x c ^ 2 * ind σ j c)) := by
      intros; ring
    simp_rw [this, ← mul_sum, ← sum_mul, ← S_eq]
    ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ a, ∑ j ∈ range (N + 1), ∑ b, ∑ c, x a * (x b * x c ^ 2)
        * E (fun σ => ind σ j a * (ind σ j b * ind σ j c))
      = ((N : ℝ) + 1) * ((∑ i, x i ^ 2) / 12 * x a ^ 2 + (∑ i, x i ^ 3) / 12 * x a) := by
    intro a
    rw [sum_comm]
    have h3 : ∀ b, ∑ j ∈ range (N + 1), ∑ c, x a * (x b * x c ^ 2)
          * E (fun σ => ind σ j a * (ind σ j b * ind σ j c))
        = ((N : ℝ) + 1) * x a * (x b * ((∑ i, x i ^ 2) * (1 / 4 + 1 / 12 * δ a b)
          + x a ^ 2 / 12 + x b ^ 2 / 12)) := by
      intro b
      rw [sum_comm]
      simp_rw [← mul_sum, sum_E_ind3]
      have t := sum_δ3 (fun c => x c ^ 2) a b b (1 / 4 + 1 / 12 * δ a b) (1 / 12) (1 / 12) 0
      calc _ = ((N : ℝ) + 1) * x a * (x b * ∑ c, x c ^ 2 * ((1 / 4 + 1 / 12 * δ a b)
            + 1 / 12 * δ a c + 1 / 12 * δ b c + 0 * δ b c)) := by
            simp only [mul_sum]
            exact sum_congr rfl fun c _ => by ring
        _ = _ := by rw [t]; ring
    rw [sum_congr rfl fun b _ => h3 b, ← mul_sum]
    have t := sum_δ3 x a a a ((∑ i, x i ^ 2) / 4 + x a ^ 2 / 12) ((∑ i, x i ^ 2) / 12) 0 0
    rw [hx] at t
    have : ∑ b, x b * ((∑ i, x i ^ 2) * (1 / 4 + 1 / 12 * δ a b) + x a ^ 2 / 12 + x b ^ 2 / 12)
        = ∑ b, x b * (((∑ i, x i ^ 2) / 4 + x a ^ 2 / 12) + (∑ i, x i ^ 2) / 12 * δ a b
          + 0 * δ a b + 0 * δ a b) + (∑ b, x b ^ 3) / 12 := by
      rw [sum_div univ (fun b => x b ^ 3), ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [this, t]; ring
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hx]
  ring

lemma sum_E_22 {N : ℕ} (x : Fin N → ℝ) :
    ∑ j ∈ range (N + 1), E (fun σ => S (fun i => x i ^ 2) j σ ^ 2)
      = ((N : ℝ) + 1) * ((∑ i, x i ^ 2) ^ 2 / 3 + (∑ i, x i ^ 4) / 6) := by
  have h1 : ∀ j ∈ range (N + 1), E (fun σ => S (fun i => x i ^ 2) j σ ^ 2)
      = ∑ a, ∑ b, x a ^ 2 * x b ^ 2 * E (fun σ => ind σ j a * ind σ j b) := by
    intro j _
    simp only [← E_mul_left, ← E_sum]
    congr 1; funext σ
    rw [S_eq, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ a, ∑ j ∈ range (N + 1), ∑ b, x a ^ 2 * x b ^ 2 * E (fun σ => ind σ j a * ind σ j b)
      = ((N : ℝ) + 1) * ((∑ i, x i ^ 2) / 3 * x a ^ 2 + x a ^ 4 / 6) := by
    intro a
    rw [sum_comm]
    simp_rw [← mul_sum, sum_E_ind2]
    have h3 : ∀ b, x a ^ 2 * x b ^ 2 * (((N : ℝ) + 1) * (1 / 3 + if a = b then 1 / 6 else 0))
        = ((N : ℝ) + 1) / 3 * x a ^ 2 * x b ^ 2
          + if a = b then ((N : ℝ) + 1) / 6 * x a ^ 2 * x b ^ 2 else 0 := by
      intro b; split_ifs <;> ring
    simp_rw [h3, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]
    ring
  rw [sum_congr rfl fun a _ => h2 a, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div]
  ring

lemma sum_E_R_sq {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ∑ j ∈ range (N + 1), E (fun σ => R x j σ ^ 2)
      = ((N : ℝ) + 1) * (3 / 5 * (∑ i, x i ^ 2) ^ 2 + 2 / 15 * ∑ i, x i ^ 4) := by
  have h : ∀ j (σ : Perm (Fin N)), R x j σ ^ 2 = S x j σ ^ 4
      + (2 * (S x j σ ^ 2 * S (fun i => x i ^ 2) j σ) + S (fun i => x i ^ 2) j σ ^ 2) := by
    intro j σ; unfold R; ring
  simp_rw [h, E_add, E_mul_left, sum_add_distrib, ← mul_sum]
  rw [sum_E_4 hx, sum_E_3 hx, sum_E_22]
  ring

/-- `√r` lies above a quadratic polynomial in `r`. -/
lemma sqrt_ge_poly {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    3 / (2 * s) * r - 1 / (2 * s ^ 3) * r ^ 2 ≤ √r := by
  have h := abs_ge_poly (√r) hs
  rw [Real.sq_sqrt hr, show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr,
    abs_of_nonneg (Real.sqrt_nonneg r)] at h
  exact h

lemma lower_moments {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (hs : 0 < norm2 x) :
    ((N : ℝ) + 1) / (3 * √2) * norm2 x
      + ((N : ℝ) + 1) / (30 * √2) * ((norm2 x ^ 4 / 2 - ∑ i, x i ^ 4) / norm2 x ^ 3) ≤ f x := by
  have hn2 : norm2 x ^ 2 = ∑ i, x i ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (sum_sqrt_R_le hx)
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h1 : ∑ j ∈ range (N + 1), E (fun σ => (1 / √8) * (3 / (2 * norm2 x) * R x j σ
      + (-(1 / (2 * norm2 x ^ 3))) * R x j σ ^ 2))
      ≤ ∑ j ∈ range (N + 1), E (fun σ => √(R x j σ / 8)) := by
    refine sum_le_sum fun j _ => E_mono fun σ => ?_
    rw [Real.sqrt_div (R_nonneg x j σ), div_eq_mul_one_div (√(R x j σ)), mul_comm (√(R x j σ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := sqrt_ge_poly (R_nonneg x j σ) hs
    linarith
  refine le_trans (le_of_eq ?_) h1
  simp only [E_mul_left, E_add, ← mul_sum, sum_add_distrib]
  rw [sum_E_R hx, sum_E_R_sq hx, ← hn2, h8]
  have h2 : (0 : ℝ) < √2 := by positivity
  field_simp
  ring

/-- **The sharp lower bound.** -/
theorem lower_bound {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) :
    ((N : ℝ) + 1) / (3 * √2) * norm2 x ≤ f x := by
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn2 : norm2 x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hs
  have hn : 0 ≤ norm2 x := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h0 | h0
  · have := lower_weak hx
    rw [← h0] at this ⊢; simpa using this
  by_cases hc : ∃ a, norm2 x ^ 2 / 2 ≤ x a ^ 2
  · obtain ⟨a, ha⟩ := hc
    refine le_trans ?_ (lower_max hx a)
    have h1 : norm2 x / √2 ≤ |x a| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [div_pow, Real.sq_sqrt (by norm_num), sq_abs]; exact ha
    calc ((N : ℝ) + 1) / (3 * √2) * norm2 x = ((N : ℝ) + 1) / 3 * (norm2 x / √2) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · push Not at hc
    refine le_trans ?_ (lower_moments hx h0)
    have h4 : ∑ i, x i ^ 4 ≤ norm2 x ^ 4 / 2 := by
      calc ∑ i, x i ^ 4 ≤ ∑ i, norm2 x ^ 2 / 2 * x i ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            rw [show x i ^ 4 = x i ^ 2 * x i ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right (hc i).le (sq_nonneg _)
        _ = norm2 x ^ 4 / 2 := by rw [← mul_sum, ← hn2]; ring
    have : 0 ≤ ((N : ℝ) + 1) / (30 * √2) * ((norm2 x ^ 4 / 2 - ∑ i, x i ^ 4) / norm2 x ^ 3) :=
      mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity))
    linarith

/-! ### Equality in the lower bound -/

/-- Equality for vectors `(y, -y, 0, ..., 0)`, up to order. -/
theorem lower_eq {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) {a b : Fin N} (hab : a ≠ b)
    (h : ∀ c, c ≠ a → c ≠ b → x c = 0) :
    f x = ((N : ℝ) + 1) / (3 * √2) * norm2 x := by
  have hb : x b = -x a := by
    have := sum_eq_add (s := univ) (f := x) a b hab (fun c _ hc => h c hc.1 hc.2)
      (by simp) (by simp)
    linarith
  have hn : norm2 x = √2 * |x a| := by
    unfold norm2
    rw [sum_eq_add a b hab (fun c _ hc => by rw [h c hc.1 hc.2]; norm_num) (by simp) (by simp),
      hb, show x a ^ 2 + (-x a) ^ 2 = 2 * x a ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq_eq_abs]
  have h1 : ∀ j (σ : Perm (Fin N)), |S x j σ|
      = |x a| * (ind σ j a + (ind σ j b + (-2) * (ind σ j a * ind σ j b))) := by
    intro j σ
    rw [S_eq, sum_eq_add a b hab (fun c _ hc => by rw [h c hc.1 hc.2, zero_mul]) (by simp)
      (by simp), hb, show x a * ind σ j a + -x a * ind σ j b = x a * (ind σ j a - ind σ j b) by
        ring, abs_mul]
    congr 1
    unfold ind; split_ifs <;> norm_num
  rw [f_eq]
  simp_rw [h1, E_mul_left, E_add, E_mul_left, ← mul_sum, sum_add_distrib, ← mul_sum, sum_E_ind,
    sum_E_ind2, if_neg hab]
  rw [hn]
  field_simp; ring

lemma E_nonneg {N : ℕ} {F : Perm (Fin N) → ℝ} (h : ∀ σ, 0 ≤ F σ) : 0 ≤ E F := by
  unfold E
  exact div_nonneg (sum_nonneg fun _ _ => h _) (fact_pos N).le

lemma E_eq_zero {N : ℕ} {F : Perm (Fin N) → ℝ} (h : ∀ σ, 0 ≤ F σ) (h0 : E F = 0) (σ) :
    F σ = 0 := by
  unfold E at h0
  rw [div_eq_zero_iff, or_iff_left (fact_pos N).ne'] at h0
  exact (sum_eq_zero_iff_of_nonneg fun σ _ => h σ).1 h0 σ (mem_univ σ)

lemma S_one {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (σ : Perm (Fin N)) :
    S x 1 σ = x (σ ⟨0, hN⟩) := by
  unfold S
  have : T N 1 = {⟨0, hN⟩} := by
    ext k; simp only [T, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
  rw [this, sum_singleton]

/-- Equality in `lower_max` forces all other terms to have the opposite sign. -/
lemma lower_max_eq {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (a : Fin N)
    (he : f x = ((N : ℝ) + 1) / 3 * |x a|) : ∑ b ∈ univ.erase a, |x b| = |x a| := by
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ |x a| = s * x a := by
    rcases abs_cases (x a) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  have h1 : ∑ j ∈ range (N + 1), E (fun σ => |S x j σ|
      + (-1) * (s * ((2 * ind σ j a - 1) * S x j σ))) = 0 := by
    simp only [E_add, E_mul_left, sum_add_distrib, ← mul_sum]
    rw [← f_eq, sum_E_lin hx a, he, hsa]; ring
  have hG : ∀ j σ, 0 ≤ |S x j σ| + (-1) * (s * ((2 * ind σ j a - 1) * S x j σ)) := by
    intro j σ; have := lin_le x a hs j σ; linarith
  have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => E_nonneg (hG j)).1 h1
  have hN : 0 < N := a.pos
  have h3 : ∀ b ∈ univ.erase a, |x b| = -(s * x b) := by
    intro b hb
    have hba := ne_of_mem_erase hb
    have h4 := E_eq_zero (hG 1) (h2 1 (by rw [mem_range]; omega)) (Equiv.swap ⟨0, hN⟩ b)
    have h5 : ind (Equiv.swap ⟨0, hN⟩ b) 1 a = 0 := by
      unfold ind
      rw [if_neg]
      intro hlt
      have : (Equiv.swap ⟨0, hN⟩ b).symm a = ⟨0, hN⟩ := by
        ext; simp only; omega
      rw [Equiv.symm_apply_eq, Equiv.swap_apply_left] at this
      exact hba this.symm
    rw [S_one hN, Equiv.swap_apply_left, h5] at h4
    linarith
  rw [sum_congr rfl h3, sum_neg_distrib, ← mul_sum]
  have := add_sum_erase univ x (mem_univ a)
  rw [hx] at this
  rw [hsa]
  have h6 : ∑ b ∈ univ.erase a, x b = -x a := by linarith
  rw [h6]; ring

/-- **Equality in the lower bound** holds exactly if two terms are not zero. -/
theorem lower_eq_iff {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (h0 : x ≠ 0) :
    f x = ((N : ℝ) + 1) / (3 * √2) * norm2 x ↔ (univ.filter fun i => x i ≠ 0).card = 2 := by
  constructor
  swap
  · intro h
    obtain ⟨a, b, hab, hs⟩ := card_eq_two.1 h
    refine lower_eq hx hab fun c hca hcb => ?_
    by_contra hc
    have : c ∈ univ.filter fun i => x i ≠ 0 := by simp [hc]
    rw [hs] at this
    simp [hca, hcb] at this
  intro he
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hn2 : norm2 x ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hs
  obtain ⟨e, he0⟩ := Function.ne_iff.1 h0
  have hpos : 0 < ∑ i, x i ^ 2 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
      (mem_univ e))
    exact (sq_pos_of_ne_zero he0)
  have hn : 0 < norm2 x := Real.sqrt_pos.2 hpos
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hc : ∃ a, norm2 x ^ 2 / 2 ≤ x a ^ 2
  · obtain ⟨a, ha⟩ := hc
    have h1 : norm2 x / √2 ≤ |x a| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [div_pow, Real.sq_sqrt (by norm_num), sq_abs]; exact ha
    have h2 := lower_max hx a
    have h3 : ((N : ℝ) + 1) / (3 * √2) * norm2 x = ((N : ℝ) + 1) / 3 * (norm2 x / √2) := by
      field_simp
    have h4 : |x a| = norm2 x / √2 := by
      refine le_antisymm ?_ h1
      rw [he, h3] at h2
      exact le_of_mul_le_mul_left h2 (by positivity)
    have h5 := lower_max_eq hx a (by rw [he, h3, h4])
    have hA : 0 < |x a| := by rw [h4]; positivity
    have h6 : ∑ b ∈ univ.erase a, |x b| ^ 2 = |x a| ^ 2 := by
      have := add_sum_erase univ (fun i => x i ^ 2) (mem_univ a)
      simp only [sq_abs]
      have h7 : x a ^ 2 = norm2 x ^ 2 / 2 := by
        rw [← sq_abs, h4, div_pow, Real.sq_sqrt (by norm_num)]
      rw [← hn2] at this
      linarith
    have h7 : ∀ b ∈ univ.erase a, |x b| ≤ |x a| := by
      intro b hb
      rw [← h5]
      exact single_le_sum (f := fun b => |x b|) (fun i _ => abs_nonneg _) hb
    have h8 : ∑ b ∈ univ.erase a, |x b| * (|x a| - |x b|) = 0 := by
      have : ∀ b ∈ univ.erase a, |x b| * (|x a| - |x b|) = |x a| * |x b| - |x b| ^ 2 := by
        intros; ring
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, h5, h6]; ring
    have h9 := (sum_eq_zero_iff_of_nonneg fun b hb =>
      mul_nonneg (abs_nonneg _) (sub_nonneg.2 (h7 b hb))).1 h8
    have h10 : ∑ b ∈ univ.erase a, |x b| = ((univ.erase a).filter fun b => x b ≠ 0).card * |x a| := by
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun b hb => ?_
      by_cases hb0 : x b = 0
      · simp [hb0]
      · rw [if_pos hb0]
        rcases mul_eq_zero.1 (h9 b hb) with h | h
        · exact absurd (abs_eq_zero.1 h) hb0
        · linarith
    rw [h5] at h10
    have h11 : ((univ.erase a).filter fun b => x b ≠ 0).card = 1 := by
      have : (1 : ℝ) = ((univ.erase a).filter fun b => x b ≠ 0).card := by
        apply mul_right_cancel₀ hA.ne'; linarith
      exact_mod_cast this.symm
    have ha0 : x a ≠ 0 := abs_pos.1 hA
    rw [filter_erase, card_erase_of_mem (by simp [ha0])] at h11
    omega
  · exfalso
    push Not at hc
    have h1 := lower_moments hx hn
    have h4 : ∑ i, x i ^ 4 < norm2 x ^ 4 / 2 := by
      calc ∑ i, x i ^ 4 < ∑ i, norm2 x ^ 2 / 2 * x i ^ 2 := by
            refine sum_lt_sum (fun i _ => ?_) ⟨e, mem_univ e, ?_⟩
            · rw [show x i ^ 4 = x i ^ 2 * x i ^ 2 by ring]
              exact mul_le_mul_of_nonneg_right (hc i).le (sq_nonneg _)
            · rw [show x e ^ 4 = x e ^ 2 * x e ^ 2 by ring]
              exact mul_lt_mul_of_pos_right (hc e) ((sq_pos_of_ne_zero he0))
        _ = norm2 x ^ 4 / 2 := by rw [← mul_sum, ← hn2]; ring
    have : 0 < ((N : ℝ) + 1) / (30 * √2) * ((norm2 x ^ 4 / 2 - ∑ i, x i ^ 4) / norm2 x ^ 3) :=
      mul_pos (by positivity) (div_pos (by linarith) (by positivity))
    linarith

/-! ### From the source's definitions to the mean `f` -/

lemma card_Iic_fin {N : ℕ} (i : Fin N) : ((Finset.Iic i).card : ℝ) = (i : ℝ) + 1 := by
  rw [Fin.card_Iic]; push_cast; ring

lemma ofGaps_succ {N : ℕ} (g : Fin N → ℝ) (n : ℕ) (h : n + 1 < N) :
    ofGaps g ⟨n + 1, h⟩ = ofGaps g ⟨n, by omega⟩ + g ⟨n + 1, h⟩ := by
  unfold ofGaps
  have : Finset.Iic (⟨n + 1, h⟩ : Fin N) = insert ⟨n + 1, h⟩ (Finset.Iic ⟨n, by omega⟩) := by
    ext k; simp only [Finset.mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff]; omega
  rw [this, sum_insert (by simp [Fin.le_def]), add_comm]

lemma ofGaps_zero {N : ℕ} (g : Fin N → ℝ) (h : 0 < N) : ofGaps g ⟨0, h⟩ = g ⟨0, h⟩ := by
  unfold ofGaps
  have : Finset.Iic (⟨0, h⟩ : Fin N) = {⟨0, h⟩} := by
    ext k; simp only [Finset.mem_Iic, mem_singleton, Fin.le_def, Fin.ext_iff]; omega
  rw [this, sum_singleton]

lemma ofGaps_gap {N : ℕ} (a : Fin N → ℝ) : ofGaps (gap a) = a := by
  funext i
  obtain ⟨n, hn⟩ := i
  induction n with
  | zero => rw [ofGaps_zero]; simp [gap]
  | succ n ih => rw [ofGaps_succ, ih]; simp [gap]

lemma gap_ofGaps {N : ℕ} (g : Fin N → ℝ) : gap (ofGaps g) = g := by
  funext i
  obtain ⟨n, hn⟩ := i
  cases n with
  | zero => simp [gap, ofGaps_zero]
  | succ n => simp [gap, ofGaps_succ g n hn]

lemma ofGaps_last {N : ℕ} (g : Fin N → ℝ) (i : Fin N) (hi : i.val + 1 = N) :
    ofGaps g i = ∑ k, g k := by
  unfold ofGaps
  congr 1; ext k
  simp only [Finset.mem_Iic, mem_univ, iff_true, Fin.le_def]; omega

lemma sum_gap {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : IsSeq a) : ∑ k, gap a k = 1 := by
  have h := ofGaps_last (gap a) ⟨N - 1, by omega⟩ (by simp; omega)
  rw [← h, ofGaps_gap]
  exact ha.2.2 _ (by simp; omega)

/-- Positive numbers with sum `1` are the gaps of a sequence. -/
lemma isSeq_ofGaps {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 < g i) (h1 : ∑ i, g i = 1) :
    IsSeq (ofGaps g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i k hik
    unfold ofGaps
    refine sum_lt_sum_of_subset (Finset.Iic_subset_Iic.2 hik.le) (i := k) (by simp)
      (by simpa using hik) (hg k) fun j _ _ => (hg j).le
  · intro i
    exact sum_pos (fun k _ => hg k) ⟨i, by simp⟩
  · intro i hi
    rw [ofGaps_last g i hi, h1]

/-- The gaps minus their mean. -/
noncomputable def cen {N : ℕ} (g : Fin N → ℝ) (i : Fin N) : ℝ := g i - 1 / N

lemma sum_cen {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ} (h1 : ∑ i, g i = 1) : ∑ i, cen g i = 0 := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp only [cen, sum_sub_distrib, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

lemma localDisc_ofGaps {N : ℕ} (g : Fin N → ℝ) (σ : Perm (Fin N)) :
    localDisc (ofGaps fun k => g (σ k)) = disc (cen g) σ := by
  unfold localDisc disc
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simp only [cen, sum_sub_distrib, sum_const, nsmul_eq_mul, card_Iic_fin, ofGaps]
  ring

/-- The mean over the distinct sequences is the mean over all `N!` orders. -/
lemma rbar_eq {N : ℕ} (a : Fin N → ℝ) : rbar a = f (cen (gap a)) := by
  classical
  set g := gap a with hg
  let Φ : Perm (Fin N) → Fin N → ℝ := fun σ => ofGaps fun k => g (σ k)
  have hΦ : ∀ σ τ, Φ σ = Φ τ ↔ ∀ k, g (σ k) = g (τ k) := by
    intro σ τ
    constructor
    · intro h k
      have := congrArg gap h
      simp only [Φ, gap_ofGaps] at this
      exact congrFun this k
    · intro h; simp only [Φ, h]
  have hfam : family a = univ.image Φ := by
    ext T; simp [family, Φ, hg]
  set c := (univ.filter fun σ : Perm (Fin N) => ∀ k, g (σ k) = g k).card with hc
  have hfib : ∀ T ∈ univ.image Φ, (univ.filter fun σ => Φ σ = T).card = c := by
    intro T hT
    obtain ⟨τ, _, rfl⟩ := mem_image.1 hT
    refine card_bij (fun σ _ => σ * τ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      have h := (hΦ σ τ).1 (mem_filter.1 hσ).2
      refine mem_filter.2 ⟨mem_univ _, fun k => ?_⟩
      have := h (τ⁻¹ k)
      simpa using this
    · intro σ _ σ' _ h; exact mul_right_cancel h
    · intro ρ hρ
      refine ⟨ρ * τ, mem_filter.2 ⟨mem_univ _, (hΦ _ _).2 fun k => ?_⟩, by simp⟩
      simpa using (mem_filter.1 hρ).2 (τ k)
  have hsum : ∀ F : (Fin N → ℝ) → ℝ, ∑ σ, F (Φ σ) = c * ∑ T ∈ univ.image Φ, F T := by
    intro F
    rw [← sum_fiberwise_of_maps_to (t := univ.image Φ) (g := Φ)
      (fun σ _ => mem_image_of_mem _ (mem_univ σ)), mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const, hfib T hT, nsmul_eq_mul]
  have h1 := hsum fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_perm, Fintype.card_fin]
    at h1
  have h2 := hsum localDisc
  have hfp := fact_pos N
  have hc0 : (c : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at h1; exact hfp.ne' h1
  unfold rbar f
  rw [hfam, h1, mul_comm (c : ℝ), ← mul_div_mul_right _ _ hc0, mul_comm _ (c : ℝ), ← h2]
  congr 1
  exact sum_congr rfl fun σ _ => localDisc_ofGaps g σ

lemma norm2_cen {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : IsSeq a) :
    norm2 (cen (gap a)) = sdGaps a * √N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold norm2 sdGaps
  rw [sum_gap hN ha, ← Real.sqrt_mul (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) h0.le),
    div_mul_cancel₀ _ h0.ne']
  rfl

lemma rpow_three_halves {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (3 / 2 : ℝ) = N * √N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one]

/-! ### The theorems about sequences -/

/-- The two sharp bounds for every `N`, in the source's notation. -/
theorem range_bounds {N : ℕ} (hN : 1 ≤ N) {a : Fin N → ℝ} (ha : IsSeq a) :
    (1 + 1 / (N : ℝ)) * (1 / (3 * √2)) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) ≤ rbar a ∧
    rbar a ≤ ((N : ℝ) + 1) * √((N : ℝ) - 1) / 3 * sdGaps a := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx := sum_cen hN (sum_gap hN ha)
  have h1 := lower_bound hx
  have h2 := upper_bound hN hx
  rw [← rbar_eq, norm2_cen hN ha] at h1 h2
  rw [rpow_three_halves hN]
  constructor
  · refine le_trans (le_of_eq ?_) h1
    field_simp
  · refine h2.trans (le_of_eq ?_)
    have : √(((N : ℝ) - 1) / N) * √N = √((N : ℝ) - 1) := by
      rw [← Real.sqrt_mul' _ h0.le, div_mul_cancel₀ _ h0.ne']
    rw [← this]; ring

theorem conjecture1_holds : Conjecture1With (1 / (3 * √2)) (4 / 9 * √(2 / 3)) := by
  intro N hN a ha
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsd : 0 ≤ sdGaps a := Real.sqrt_nonneg _
  constructor
  · refine le_trans ?_ (range_bounds hN ha).1
    have h3 : 0 ≤ 1 / (3 * √2) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h4 : 0 ≤ 1 / (N : ℝ) := by positivity
    nlinarith
  · have h2 := upper_bound_const (sum_cen hN (sum_gap hN ha))
    rw [← rbar_eq, norm2_cen hN ha] at h2
    rw [rpow_three_halves hN]
    exact h2.trans_eq (by ring)

/-- One distinct gap and `N = 3`: the constant `(4/9) √(2/3)` is attained, with `σ > 0`. -/
theorem upper_constant_attained : ∃ a : Fin 3 → ℝ, IsSeq a ∧ 0 < sdGaps a ∧
    rbar a = 4 / 9 * √(2 / 3) * sdGaps a * ((3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  let g : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  have hg : ∀ i, 0 < g i := by intro i; fin_cases i <;> simp [g]
  have h1 : ∑ i, g i = 1 := by simp [g, Fin.sum_univ_three]; norm_num
  have ha := isSeq_ofGaps hg h1
  refine ⟨ofGaps g, ha, ?_, ?_⟩
  · unfold sdGaps
    rw [gap_ofGaps, h1]
    apply Real.sqrt_pos.2
    simp [g, Fin.sum_univ_three]; norm_num
  · have h2 := upper_const_attained (sum_cen (by norm_num) h1) 0 (-1 / 12) (by
      intro b hb; fin_cases b <;> simp_all [g, cen] <;> norm_num)
    have h3 := rbar_eq (ofGaps g)
    have h4 := norm2_cen (by norm_num) ha
    rw [gap_ofGaps] at h3 h4
    rw [h3, h2, h4, rpow_three_halves (by norm_num)]
    ring

/-- No smaller upper constant is possible. -/
theorem upper_constant_best {c₁ c₂ : ℝ} (h : Conjecture1With c₁ c₂) : 4 / 9 * √(2 / 3) ≤ c₂ := by
  obtain ⟨a, ha, hs, he⟩ := upper_constant_attained
  have h1 := (h 3 (by norm_num) a ha).2
  rw [he] at h1
  have h2 : 0 < sdGaps a * ((3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [mul_assoc _ (sdGaps a), mul_assoc c₂] at h1
  exact le_of_mul_le_mul_right h1 h2

/-- Two gaps `1/N + y`, `1/N - y` and all others `1/N`: equality in the lower bound. -/
theorem lower_attained {N : ℕ} (hN : 2 ≤ N) : ∃ a : Fin N → ℝ, IsSeq a ∧ 0 < sdGaps a ∧
    rbar a = (1 + 1 / (N : ℝ)) * (1 / (3 * √2)) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have h0 : (0 : ℝ) < N := by positivity
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨1, by omega⟩
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  let x : Fin N → ℝ := fun i => if i = p then 1 / (2 * N) else if i = q then -(1 / (2 * N)) else 0
  let g : Fin N → ℝ := fun i => 1 / N + x i
  have hp : x p = 1 / (2 * N) := by simp [x]
  have hq : x q = -(1 / (2 * N)) := by simp [x, hpq.symm]
  have hr : ∀ b, b ≠ p → b ≠ q → x b = 0 := by intro b h1 h2; simp [x, h1, h2]
  have hx : ∑ i, x i = 0 := by
    rw [sum_eq_add p q hpq (fun b _ hb => hr b hb.1 hb.2) (by simp) (by simp), hp, hq]; ring
  have hcen : cen g = x := by funext i; simp [cen, g]
  have hlow : ∀ i, 0 < g i := by
    intro i
    have e : (1 : ℝ) / N = 2 * (1 / (2 * N)) := by field_simp
    have e2 : (0 : ℝ) < 1 / (2 * N) := by positivity
    simp only [g, x]; split_ifs <;> linarith
  have h1 : ∑ i, g i = 1 := by
    simp only [g, sum_add_distrib, hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have ha := isSeq_ofGaps hlow h1
  have h4 := norm2_cen (by omega) ha
  rw [gap_ofGaps, hcen] at h4
  refine ⟨ofGaps g, ha, ?_, ?_⟩
  · have hn : 0 < norm2 x := by
      apply Real.sqrt_pos.2
      refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ p))
      simp only [hp]; positivity
    rw [h4] at hn
    exact pos_of_mul_pos_left hn (Real.sqrt_nonneg _)
  · rw [rbar_eq, gap_ofGaps, hcen, lower_eq hx hpq hr, h4, rpow_three_halves (by omega)]
    field_simp

/-- No larger lower constant is possible. -/
theorem lower_constant_best {c₁ c₂ : ℝ} (h : Conjecture1With c₁ c₂) : c₁ ≤ 1 / (3 * √2) := by
  have h1 : ∀ n : ℕ, c₁ ≤ (1 + 1 / ((n : ℝ) + 1)) * (1 / (3 * √2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨a, ha, hs, he⟩ := lower_attained (N := 2) le_rfl
      have h1 := (h 2 (by norm_num) a ha).1
      rw [he, mul_assoc, mul_assoc _ (sdGaps a)] at h1
      have h2 : 0 < sdGaps a * ((2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
      refine (le_of_mul_le_mul_right h1 h2).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · obtain ⟨a, ha, hs, he⟩ := lower_attained (N := n + 1) (by omega)
      have h1 := (h (n + 1) (by omega) a ha).1
      rw [he, mul_assoc, mul_assoc _ (sdGaps a)] at h1
      have h2 : 0 < sdGaps a * ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by positivity
      have h3 := le_of_mul_le_mul_right h1 h2
      push_cast at h3
      exact h3
  have h2 : Filter.Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * (1 / (3 * √2))) Filter.atTop
      (nhds ((1 + 0) * (1 / (3 * √2)))) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  have h3 := ge_of_tendsto' h2 h1
  simpa using h3

/-! ### Equality in the upper bound: the combinatorial part -/

/-- A permutation that brings the elements of `J` to the first `|J|` places. -/
lemma exists_perm_T {N : ℕ} (J : Finset (Fin N)) :
    ∃ σ : Perm (Fin N), ∀ g : Fin N → ℤ, ∑ i ∈ T N J.card, g (σ i) = ∑ i ∈ J, g i := by
  obtain ⟨σ, hσ⟩ := exists_perm_map (card_T (N := N) (j := J.card) (by simpa using card_le_univ J))
  refine ⟨σ, fun g => ?_⟩
  conv_rhs => rw [← hσ]
  rw [sum_map]; rfl

lemma T_succ {N j : ℕ} (hj : j < N) : T N (j + 1) = insert ⟨j, hj⟩ (T N j) := by
  ext k; simp only [T, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega

lemma not_mem_T {N j : ℕ} (hj : j < N) : (⟨j, hj⟩ : Fin N) ∉ T N j := by simp [T]

/-- The greedy order: all partial sums stay between `1 - m` and `p`. -/
lemma greedy {N : ℕ} {n : Fin N → ℤ} (h0 : ∑ i, n i = 0) (hne : ∀ i, n i ≠ 0) {p m : ℤ}
    (hp : ∀ i, n i ≤ p) (hm : ∀ i, -m ≤ n i) (hp1 : 1 ≤ p) (hm1 : 1 ≤ m) (j : ℕ) (hj : j < N) :
    ∃ σ : Perm (Fin N), ∀ i ≤ j, 1 - m ≤ ∑ k ∈ T N i, n (σ k) ∧ ∑ k ∈ T N i, n (σ k) ≤ p := by
  induction j with
  | zero =>
    refine ⟨1, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp only [T, Nat.not_lt_zero, filter_false, sum_empty]; omega
  | succ j ih =>
    obtain ⟨σ, hσ⟩ := ih (by omega)
    set s := ∑ k ∈ T N j, n (σ k) with hs
    have hrest : ∑ k ∈ univ \ T N j, n (σ k) = -s := by
      have := sum_sdiff (f := fun k => n (σ k)) (subset_univ (T N j))
      rw [Equiv.sum_comp σ n, h0] at this; linarith
    have hjm : (⟨j, by omega⟩ : Fin N) ∈ univ \ T N j := by simp [T]
    obtain ⟨k, hk, hks⟩ : ∃ k ∈ univ \ T N j,
        1 - m ≤ s + n (σ k) ∧ s + n (σ k) ≤ p := by
      obtain ⟨hs1, hs2⟩ := hσ j le_rfl
      by_cases hsp : s ≤ 0
      · obtain ⟨k, hk, hk0⟩ : ∃ k ∈ univ \ T N j, 0 < n (σ k) := by
          by_contra hcon
          push Not at hcon
          have : ∑ k ∈ univ \ T N j, n (σ k) < ∑ k ∈ univ \ T N j, 0 :=
            sum_lt_sum hcon ⟨_, hjm, lt_of_le_of_ne (hcon _ hjm) (hne _)⟩
          rw [hrest, sum_const_zero] at this; omega
        exact ⟨k, hk, by omega, by have := hp (σ k); omega⟩
      · obtain ⟨k, hk, hk0⟩ : ∃ k ∈ univ \ T N j, n (σ k) < 0 := by
          by_contra hcon
          push Not at hcon
          have := sum_nonneg hcon
          rw [hrest] at this; omega
        exact ⟨k, hk, by have := hm (σ k); omega, by omega⟩
    have hkj : j ≤ k.val := by
      have := (mem_sdiff.1 hk).2
      simp only [T, mem_filter, mem_univ, true_and, not_lt] at this; exact this
    refine ⟨σ * Equiv.swap ⟨j, by omega⟩ k, fun i hi => ?_⟩
    have hsame : ∀ i ≤ j, ∑ l ∈ T N i, n ((σ * Equiv.swap ⟨j, by omega⟩ k) l)
        = ∑ l ∈ T N i, n (σ l) := by
      intro i hi
      refine sum_congr rfl fun l hl => ?_
      simp only [T, mem_filter, mem_univ, true_and] at hl
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      · intro h; rw [h] at hl; simp only at hl; omega
      · intro h; rw [h] at hl; omega
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · rw [hsame i (by omega)]; exact hσ i (by omega)
    · obtain rfl : i = j + 1 := by omega
      rw [T_succ (by omega), sum_insert (not_mem_T _), hsame j le_rfl, Perm.mul_apply,
        Equiv.swap_apply_left, ← hs, add_comm]
      exact hks

/-- The combinatorial core. If no proper non-empty subset has sum `0`, all subset sums of proper
subsets are at most `N - 1` in absolute value, and for each order the partial sums spread over at
least `N - 1`, then all numbers but one are equal. -/
lemma comb {N : ℕ} {n : Fin N → ℤ} (hN : 2 ≤ N) (h0 : ∑ i, n i = 0)
    (H1 : ∀ J : Finset (Fin N), J.Nonempty → J.card < N → ∑ i ∈ J, n i ≠ 0)
    (H2 : ∀ J : Finset (Fin N), J.card < N → |∑ i ∈ J, n i| ≤ (N : ℤ) - 1)
    (H3 : ∀ (σ : Perm (Fin N)) (lo hi : ℤ), (∀ j < N, lo ≤ ∑ k ∈ T N j, n (σ k) ∧
      ∑ k ∈ T N j, n (σ k) ≤ hi) → (N : ℤ) - 1 ≤ hi - lo) :
    ∃ a c, ∀ b, b ≠ a → n b = c := by
  have hne : ∀ i, n i ≠ 0 := by
    intro i; simpa using H1 {i} (singleton_nonempty i) (by simp; omega)
  have hU : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨a, _, ha⟩ := exists_max_image univ n hU
  obtain ⟨c, _, hc⟩ := exists_min_image univ n hU
  have hapos : 0 < n a := by
    by_contra h
    have : ∑ i, n i < ∑ i : Fin N, 0 :=
      sum_lt_sum (fun i _ => (ha i (mem_univ i)).trans (not_lt.1 h))
        ⟨a, mem_univ a, lt_of_le_of_ne (not_lt.1 h) (hne a)⟩
    simp [h0] at this
  have hcneg : n c < 0 := by
    by_contra h
    have : ∑ i : Fin N, 0 < ∑ i, n i :=
      sum_lt_sum (fun i _ => (not_lt.1 h).trans (hc i (mem_univ i)))
        ⟨c, mem_univ c, lt_of_le_of_ne (not_lt.1 h) (hne c).symm⟩
    simp [h0] at this
  set A := univ.filter fun i => 0 < n i with hA
  set B := univ.filter fun i => ¬ 0 < n i with hB
  have hAB : A.card + B.card = N := by
    rw [hA, hB, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have haA : a ∈ A := by simp [hA, hapos]
  have hcB : c ∈ B := by simp [hB, hcneg.le]
  have hApos : 0 < A.card := card_pos.2 ⟨a, haA⟩
  have hBpos : 0 < B.card := card_pos.2 ⟨c, hcB⟩
  have hA2 : ∑ i ∈ A, n i ≤ (N : ℤ) - 1 := (le_abs_self _).trans (H2 A (by omega))
  have hB2 : -∑ i ∈ B, n i ≤ (N : ℤ) - 1 := (neg_le_abs _).trans (H2 B (by omega))
  have hA3 := add_sum_erase A n haA
  have hB3 := add_sum_erase B n hcB
  have hA1 : ∀ i ∈ A.erase a, 1 ≤ n i := by
    intro i hi
    have := (mem_filter.1 (mem_of_mem_erase hi)).2; omega
  have hB1 : ∀ i ∈ B.erase c, n i ≤ -1 := by
    intro i hi
    have := (mem_filter.1 (mem_of_mem_erase hi)).2; have := hne i; omega
  have hA4 : ((A.card : ℤ) - 1) ≤ ∑ i ∈ A.erase a, n i := by
    have := card_nsmul_le_sum (A.erase a) n 1 hA1
    rw [card_erase_of_mem haA, nsmul_eq_mul, mul_one, Nat.cast_sub hApos] at this
    simpa using this
  have hB4 : ∑ i ∈ B.erase c, n i ≤ -((B.card : ℤ) - 1) := by
    have := sum_le_card_nsmul (B.erase c) n (-1) hB1
    rw [card_erase_of_mem hcB, nsmul_eq_mul, Nat.cast_sub hBpos] at this
    push_cast at this; linarith
  obtain ⟨σ, hσ⟩ := greedy h0 hne (p := n a) (m := -n c) (fun i => ha i (mem_univ i))
    (fun i => by rw [neg_neg]; exact hc i (mem_univ i)) (by omega) (by omega) (N - 1) (by omega)
  have h3 := H3 σ (1 - -n c) (n a) fun j hj => hσ j (by omega)
  have hABz : (A.card : ℤ) + B.card = N := by exact_mod_cast hAB
  have hpa : n a = B.card := by omega
  have hmc : n c = -(A.card : ℤ) := by omega
  -- all other positive terms are `1`, all other negative terms are `-1`
  have hA5 : ∀ i ∈ A.erase a, n i = 1 := by
    have h5 : ∑ i ∈ A.erase a, (n i - 1) = 0 := by
      apply le_antisymm
      · rw [sum_sub_distrib, sum_const, card_erase_of_mem haA, nsmul_eq_mul, mul_one,
          Nat.cast_sub hApos]
        push_cast; omega
      · exact sum_nonneg fun i hi => by have := hA1 i hi; omega
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg fun i hi => by have := hA1 i hi; omega).1 h5 i hi
    omega
  have hB5 : ∀ i ∈ B.erase c, n i = -1 := by
    have h5 : ∑ i ∈ B.erase c, (-1 - n i) = 0 := by
      apply le_antisymm
      · rw [sum_sub_distrib, sum_const, card_erase_of_mem hcB, nsmul_eq_mul,
          Nat.cast_sub hBpos]
        push_cast; omega
      · exact sum_nonneg fun i hi => by have := hB1 i hi; omega
    intro i hi
    have := (sum_eq_zero_iff_of_nonneg fun i hi => by have := hB1 i hi; omega).1 h5 i hi
    omega
  have hmem : ∀ b, b ∈ A ∨ b ∈ B := by
    intro b; by_cases h : 0 < n b
    · left; simp [hA, h]
    · right; simp only [hB, mem_filter, mem_univ, true_and]; exact h
  by_cases hA6 : A.card = 1
  · refine ⟨a, -1, fun b hb => ?_⟩
    rcases hmem b with h | h
    · obtain ⟨e, he⟩ := card_eq_one.1 hA6
      rw [he, mem_singleton] at h haA
      exact absurd (h.trans haA.symm) hb
    · by_cases hbc : b = c
      · rw [hbc, hmc, hA6]; rfl
      · exact hB5 b (mem_erase.2 ⟨hbc, h⟩)
  by_cases hB6 : B.card = 1
  · refine ⟨c, 1, fun b hb => ?_⟩
    rcases hmem b with h | h
    · by_cases hba : b = a
      · rw [hba, hpa, hB6]; rfl
      · exact hA5 b (mem_erase.2 ⟨hba, h⟩)
    · obtain ⟨e, he⟩ := card_eq_one.1 hB6
      rw [he, mem_singleton] at h hcB
      exact absurd (h.trans hcB.symm) hb
  exfalso
  obtain ⟨u, hu⟩ : (A.erase a).Nonempty := card_pos.1 (by rw [card_erase_of_mem haA]; omega)
  obtain ⟨v, hv⟩ : (B.erase c).Nonempty := card_pos.1 (by rw [card_erase_of_mem hcB]; omega)
  have huv : u ≠ v := by
    rintro rfl; have := hA5 u hu; have := hB5 u hv; omega
  refine H1 {u, v} ⟨u, by simp⟩ (by rw [card_pair huv]; omega) ?_
  rw [sum_pair huv, hA5 u hu, hB5 v hv]; rfl

/-! ### Equality in the upper bound: the analytic part -/

/-- Equality in the Gini bound: the sorted values are an arithmetic progression, whose step is
determined by the mean difference. -/
lemma gini_eq {N : ℕ} (hN : 2 ≤ N) (y : Fin N → ℝ)
    (h : (∑ i, ∑ l, |y i - y l|) ^ 2 = 2 * ((N : ℝ) ^ 2 - 1) / 3 * ∑ i, ∑ l, (y i - y l) ^ 2) :
    ∃ s : Perm (Fin N), ∀ i l : Fin N, y (s i) - y (s l)
      = (3 * (∑ i, ∑ l, |y i - y l|) / (N * ((N : ℝ) ^ 2 - 1))) * ((i : ℝ) - l) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Tuple.sort y
  have hm : Monotone (y ∘ s) := Tuple.monotone_sort y
  refine ⟨s, ?_⟩
  have e1 : ∀ g : ℝ → ℝ, ∑ i, ∑ l, g (y i - y l) = ∑ i, ∑ l, g ((y ∘ s) i - (y ∘ s) l) := by
    intro g
    rw [← Equiv.sum_comp s]
    exact sum_congr rfl fun i _ => (Equiv.sum_comp s fun l => g (y (s i) - y l)).symm
  rw [e1 (fun t => |t|), e1 (fun t => t ^ 2)] at h
  rw [e1 (fun t => |t|)]
  have h1 := gini_monotone hm
  have h2 := sum_sq_diff N
  set W := ∑ i, ∑ l, |(y ∘ s) i - (y ∘ s) l| with hW
  set D := ∑ i, ∑ l, ((y ∘ s) i - (y ∘ s) l) ^ 2 with hD
  set C := ∑ i : Fin N, ∑ l : Fin N, ((i : ℝ) - l) * ((y ∘ s) i - (y ∘ s) l) with hC
  set r := 3 * W / (N * ((N : ℝ) ^ 2 - 1)) with hr
  have hq : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have h3 : ∑ i : Fin N, ∑ l : Fin N, ((y ∘ s) i - (y ∘ s) l - r * ((i : ℝ) - l)) ^ 2 = 0 := by
    have : ∀ i l : Fin N, ((y ∘ s) i - (y ∘ s) l - r * ((i : ℝ) - l)) ^ 2
        = ((y ∘ s) i - (y ∘ s) l) ^ 2
          + (-2 * r) * (((i : ℝ) - l) * ((y ∘ s) i - (y ∘ s) l)) + r ^ 2 * ((i : ℝ) - l) ^ 2 := by
      intros; ring
    simp_rw [this, sum_add_distrib, ← mul_sum]
    rw [h2, ← hD, ← hC]
    have hC2 : C = N * W / 2 := by linarith
    have hD2 : D = 3 * W ^ 2 / (2 * ((N : ℝ) ^ 2 - 1)) := by
      rw [h]; field_simp
    rw [hC2, hD2, hr]
    field_simp; ring
  intro i l
  have h4 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun l _ => sq_nonneg _).1 h3 i
    (mem_univ i)
  have h5 := (sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg _).1 h4 l (mem_univ l)
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  simp only [Function.comp] at this
  linarith

/-- Equality in the upper bound: for each order the partial sums, sorted, form an arithmetic
progression, and the step is the same for all orders. -/
lemma upper_eq_progression {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (h0 : x ≠ 0)
    (he : f x = ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ σ : Perm (Fin N), ∃ s : Perm (Fin N), ∀ i l : Fin N,
      S x (s i) σ - S x (s l) σ = r * ((i : ℝ) - l) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hs : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h00 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) (by linarith)
  have hsq : f x ^ 2 = ((N : ℝ) + 1) ^ 2 / 9 * ((N - 1) / N) * ∑ i, x i ^ 2 := by
    rw [he, mul_pow, mul_pow, norm2, Real.sq_sqrt h00, Real.sq_sqrt hs]; ring
  have hfpos : 0 < f x := by
    obtain ⟨e, he0⟩ := Function.ne_iff.1 h0
    refine lt_of_lt_of_le ?_ (lower_max hx e)
    have : 0 < |x e| := abs_pos.2 he0
    positivity
  obtain ⟨h1, h2⟩ := key_sums hx
  let W : Perm (Fin N) → ℝ := fun σ => ∑ i : Fin N, ∑ l : Fin N, |S x i σ - S x l σ|
  let B : Perm (Fin N) → ℝ := fun σ => ∑ i : Fin N, ∑ l : Fin N, (S x i σ - S x l σ) ^ 2
  have h1 : E W = N * f x := h1
  have h2 : E B = N * (((N : ℝ) + 1) / 6 * ∑ i, x i ^ 2) := h2
  have h3 : (2 * ((N : ℝ) ^ 2 - 1) / 3) * E B = (N * f x) ^ 2 := by
    rw [h2, mul_pow, hsq]; field_simp; ring
  have hg : ∀ σ, W σ ^ 2 ≤ 2 * ((N : ℝ) ^ 2 - 1) / 3 * B σ := fun σ =>
    gini fun i : Fin N => S x i σ
  -- the variance of `W` and the mean defect in the Gini bound add up to `0`
  have h4 : E (fun σ => (W σ - N * f x) ^ 2) + E (fun σ => 2 * ((N : ℝ) ^ 2 - 1) / 3 * B σ
      + (-1) * W σ ^ 2) = 0 := by
    have : (fun σ => (W σ - N * f x) ^ 2)
        = fun σ => W σ ^ 2 + ((-2 * (N * f x)) * W σ + (N * f x) ^ 2) := by funext σ; ring
    rw [this]
    simp only [E_add, E_mul_left, E_const]
    rw [h3, h1]; ring
  have p1 : ∀ σ, 0 ≤ (W σ - N * f x) ^ 2 := fun σ => sq_nonneg _
  have p2 : ∀ σ, 0 ≤ 2 * ((N : ℝ) ^ 2 - 1) / 3 * B σ + (-1) * W σ ^ 2 := fun σ => by
    linarith [hg σ]
  have h5 : E (fun σ => (W σ - N * f x) ^ 2) = 0 := by linarith [E_nonneg p1, E_nonneg p2]
  have h6 : E (fun σ => 2 * ((N : ℝ) ^ 2 - 1) / 3 * B σ + (-1) * W σ ^ 2) = 0 := by
    linarith [E_nonneg p1, E_nonneg p2]
  refine ⟨3 * (N * f x) / (N * ((N : ℝ) ^ 2 - 1)), by positivity, fun σ => ?_⟩
  have h7 : W σ = N * f x := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (E_eq_zero p1 h5 σ); linarith
  have h8 := E_eq_zero p2 h6 σ
  obtain ⟨s, hs⟩ := gini_eq hN (fun i : Fin N => S x i σ) (by
    change W σ ^ 2 = 2 * ((N : ℝ) ^ 2 - 1) / 3 * B σ; linarith)
  refine ⟨s, fun i l => ?_⟩
  rw [← h7]; exact hs i l

/-- **Equality in the upper bound** holds exactly if all terms but one are equal. -/
theorem upper_eq_iff {N : ℕ} {x : Fin N → ℝ} (hx : ∑ i, x i = 0) (h0 : x ≠ 0) :
    f x = ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) * norm2 x ↔
      ∃ a c, ∀ b, b ≠ a → x b = c := by
  constructor
  swap
  · rintro ⟨a, c, h⟩; exact upper_eq hx a c h
  intro he
  have hN : 2 ≤ N := by
    by_contra hlt
    obtain ⟨e, he0⟩ := Function.ne_iff.1 h0
    have hN1 : N = 1 := by have := e.isLt; omega
    subst hN1
    apply he0
    rw [Fin.sum_univ_one] at hx
    rw [Subsingleton.elim e 0]; exact hx
  obtain ⟨r, hr, hprog⟩ := upper_eq_progression hN hx h0 he
  -- the partial sums are integer multiples of `r`
  have hint : ∀ σ j, j < N → ∃ z : ℤ, S x j σ = r * z ∧ |z| ≤ (N : ℤ) - 1 := by
    intro σ j hj
    obtain ⟨s, hs⟩ := hprog σ
    have h1 := hs (s.symm ⟨j, hj⟩) (s.symm ⟨0, by omega⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    simp only [S_zero, sub_zero] at h1
    refine ⟨((s.symm ⟨j, hj⟩).val : ℤ) - ((s.symm ⟨0, by omega⟩).val : ℤ), ?_, ?_⟩
    · rw [h1]; push_cast; ring
    · have := (s.symm ⟨j, hj⟩).isLt
      have := (s.symm ⟨0, by omega⟩).isLt
      rw [abs_le]; omega
  have hz : ∀ b, ∃ z : ℤ, x b = r * z := by
    intro b
    obtain ⟨z, hz, _⟩ := hint (Equiv.swap ⟨0, by omega⟩ b) 1 (by omega)
    rw [S_one (by omega), Equiv.swap_apply_left] at hz
    exact ⟨z, hz⟩
  choose n hn using hz
  have hS : ∀ j σ, S x j σ = r * ((∑ k ∈ T N j, n (σ k) : ℤ) : ℝ) := by
    intro j σ
    unfold S; rw [Int.cast_sum, mul_sum]; exact sum_congr rfl fun k _ => hn _
  have hn0 : ∑ i, n i = 0 := by
    have : r * ((∑ i, n i : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum, mul_sum, ← hx]; exact sum_congr rfl fun k _ => (hn k).symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr.ne'
    · exact_mod_cast h
  suffices h : ∃ a c, ∀ b, b ≠ a → n b = c by
    obtain ⟨a, c, hac⟩ := h
    exact ⟨a, r * c, fun b hb => by rw [hn b, hac b hb]⟩
  refine comb (n := n) hN hn0 ?_ ?_ ?_
  · intro J hJ hJN hJ0
    obtain ⟨σ, hσ⟩ := exists_perm_T J
    have h1 : S x J.card σ = 0 := by rw [hS, hσ, hJ0]; simp
    obtain ⟨s, hs⟩ := hprog σ
    have h2 := hs (s.symm ⟨J.card, hJN⟩) (s.symm ⟨0, by omega⟩)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    simp only [S_zero, h1, sub_zero] at h2
    have h3 := (mul_eq_zero.1 h2.symm).resolve_left hr.ne'
    have h4 : (s.symm ⟨J.card, hJN⟩) = s.symm ⟨0, by omega⟩ := by
      apply Fin.ext
      have : ((s.symm ⟨J.card, hJN⟩).val : ℝ) = ((s.symm ⟨0, by omega⟩).val : ℝ) := by linarith
      exact_mod_cast this
    have h5 := s.symm.injective h4
    have := card_pos.2 hJ
    rw [Fin.mk.injEq] at h5; omega
  · intro J hJN
    obtain ⟨σ, hσ⟩ := exists_perm_T J
    obtain ⟨z, hz, hzN⟩ := hint σ J.card hJN
    rw [hS, hσ] at hz
    have := mul_left_cancel₀ hr.ne' hz
    have : ∑ i ∈ J, n i = z := by exact_mod_cast this
    rw [this]; exact hzN
  · intro σ lo hi hlh
    obtain ⟨s, hs⟩ := hprog σ
    have h1 := hs ⟨N - 1, by omega⟩ ⟨0, by omega⟩
    rw [hS, hS, ← mul_sub] at h1
    have h2 := mul_left_cancel₀ hr.ne' h1
    have h3 := (hlh _ (s ⟨N - 1, by omega⟩).isLt).2
    have h4 := (hlh _ (s ⟨0, by omega⟩).isLt).1
    have h5 : ((∑ k ∈ T N (s ⟨N - 1, by omega⟩).val, n (σ k) : ℤ) : ℝ)
        - ((∑ k ∈ T N (s ⟨0, by omega⟩).val, n (σ k) : ℤ) : ℝ) = (((N : ℤ) - 1 : ℤ) : ℝ) := by
      rw [h2]; push_cast [Nat.cast_sub (show 1 ≤ N by omega)]; ring
    have h6 : (∑ k ∈ T N (s ⟨N - 1, by omega⟩).val, n (σ k))
        - (∑ k ∈ T N (s ⟨0, by omega⟩).val, n (σ k)) = (N : ℤ) - 1 := by exact_mod_cast h5
    omega

/-! ### The theorems -/

theorem sharpBounds : SharpBounds := fun _ hN _ hx => ⟨lower_bound hx, upper_bound hN hx⟩

theorem equalityUpper : EqualityUpper := fun _ _ hx h0 => upper_eq_iff hx h0

theorem equalityLower : EqualityLower := fun _ _ hx h0 => lower_eq_iff hx h0

theorem conjecture1 : Conjecture1 :=
  ⟨_, _, by positivity, by positivity, conjecture1_holds⟩

/-- Conjecture 1 with the two constants that the source proposes. -/
theorem conjecture1_constants : Conjecture1With (1 / (3 * √2)) (4 / 9 * √(2 / 3)) :=
  conjecture1_holds

theorem rangeOfRatio : RangeOfRatio := fun _ hN _ ha => range_bounds hN ha

theorem constantsBest : ConstantsBest := fun _ _ h => ⟨lower_constant_best h, upper_constant_best h⟩

theorem lowerConstantNotAttained : LowerConstantNotAttained := by
  intro N hN a ha hs
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine lt_of_lt_of_le ?_ (range_bounds hN ha).1
  have h3 : 0 < 1 / (3 * √2) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have h4 : 0 < 1 / (N : ℝ) := by positivity
  nlinarith

lemma const_lt {N : ℕ} (hN : 1 ≤ N) (h3 : N ≠ 3) :
    ((N : ℝ) + 1) / 3 * √(((N : ℝ) - 1) / N) < 4 / 9 * √(2 / 3) * N := by
  refine lt_of_le_of_ne (const_le hN) fun h => ?_
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ ((N : ℝ) - 1) / N := div_nonneg (by linarith) (by linarith)
  have h1 := congrArg (fun t => t ^ 2) h
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (by norm_num)] at h1
  have h2 : (4 / 9 : ℝ) ^ 2 * (2 / 3) * N ^ 2 - (((N : ℝ) + 1) / 3) ^ 2 * (((N : ℝ) - 1) / N)
      = ((N : ℝ) - 3) ^ 2 * (5 * N + 3) / (243 * N) := by field_simp; ring
  have h4 : (N : ℝ) - 3 ≠ 0 := fun h => h3 (by exact_mod_cast sub_eq_zero.1 h)
  have h5 : 0 < ((N : ℝ) - 3) ^ 2 * (5 * N + 3) / (243 * N) := by positivity
  linarith

theorem upperConstantAttained : UpperConstantAttained := by
  have main : ∀ N : ℕ, 1 ≤ N → ∀ a : Fin N → ℝ, IsSeq a → 0 < sdGaps a →
      (rbar a = 4 / 9 * √(2 / 3) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ) ↔
        N = 3 ∧ ∃ i c, ∀ k, k ≠ i → gap a k = c) := by
    intro N hN a ha hs
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hx := sum_cen hN (sum_gap hN ha)
    have hn := norm2_cen hN ha
    have hpos : 0 < norm2 (cen (gap a)) := by rw [hn]; positivity
    have hR : 4 / 9 * √(2 / 3) * sdGaps a * (N : ℝ) ^ (3 / 2 : ℝ)
        = 4 / 9 * √(2 / 3) * N * norm2 (cen (gap a)) := by
      rw [hn, rpow_three_halves hN]; ring
    rw [rbar_eq, hR]
    constructor
    · intro he
      have h3 : N = 3 := by
        by_contra h3
        have h1 := upper_bound hN hx
        have h2 := mul_lt_mul_of_pos_right (const_lt hN h3) hpos
        linarith
      subst h3
      refine ⟨rfl, ?_⟩
      have hne : cen (gap a) ≠ 0 := by
        intro h; rw [h] at hpos; simp [norm2] at hpos
      obtain ⟨i, c, hi⟩ := (upper_eq_iff hx hne).1 (by
        rw [he, show (((3 : ℕ) : ℝ) - 1) / (3 : ℕ) = 2 / 3 by norm_num]; push_cast; ring)
      refine ⟨i, c + 1 / (3 : ℕ), fun k hk => ?_⟩
      have := hi k hk
      unfold cen at this; linarith
    · rintro ⟨rfl, i, c, hi⟩
      exact upper_const_attained hx i (c - 1 / (3 : ℕ)) fun b hb => by rw [cen, hi b hb]
  refine ⟨main, ?_⟩
  obtain ⟨a, ha, hs, he⟩ := upper_constant_attained
  exact ⟨a, ha, hs, ((main 3 (by norm_num) a ha hs).1 he).2⟩

#print axioms sharpBounds
#print axioms equalityUpper
#print axioms equalityLower
#print axioms conjecture1
#print axioms conjecture1_constants
#print axioms rangeOfRatio
#print axioms constantsBest
#print axioms upperConstantAttained
#print axioms lowerConstantNotAttained
#print axioms lower_weak

end GapPermutations
