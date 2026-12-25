/- OpenAI, The abc conjecture (11 Dec 2026), section 13.2, pp. 59–60.
Conditional audit of the least multiplier for epsilon = u/v, not a proof of abc.
R c a stands for rad(a*(c-a)*c). Its positivity and value at (1,1,2)
are inputs. The main unresolved input is half, the tail of (1.1) at u/(2v).
For any rational test score z, cutoff proves that the finite search result
is <= z iff every admissible v-th power ratio is <= z. Thus the result
is the least rational upper bound for those powers. Real roots are not modeled.
Run: lean -DwarningAsError=true ABC.lean  (Lean 4.19.0, Init only).
-/
import Init
namespace ABC

-- Section 13.2. u/v is epsilon, k is any upper rounding of 2 + u/v.
theorem powerReflect {a b n : Nat} (h : a^n < b^n) : a < b := by
  apply Nat.lt_of_not_ge
  intro h'
  exact Nat.not_le_of_lt h (Nat.pow_le_pow_left h' n)

theorem tail {u v k c r : Nat} (hu : 0 < u) (hv : 0 < v)
    (hk : 2*v+u ≤ k*v) (hc : 2^k < c)
    (half : c^(2*v) ≤ r^(2*v+u)) :
    c^v * 2^u < r^(v+u) := by
  have big : 4 < r := by
    apply powerReflect (n := 2*v+u)
    calc
      4^(2*v+u) = 2^(2*(2*v+u)) := Nat.pow_mul 2 2 (2*v+u) |>.symm
      _ ≤ 2^(k*(2*v)) := Nat.pow_le_pow_right (by decide) (by
        rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 hk)
      _ = (2^k)^(2*v) := Nat.pow_mul ..
      _ < c^(2*v) := Nat.pow_lt_pow_left hc (by omega)
      _ ≤ _ := half
  apply powerReflect (n := 2)
  calc
    (c^v * 2^u)^2 = c^(2*v) * 4^u := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm v 2, ← Nat.pow_mul, Nat.mul_comm u 2,
        Nat.pow_mul 2 2]
    _ ≤ r^(2*v+u) * 4^u := Nat.mul_le_mul_right _ half
    _ < r^(2*v+u) * r^u := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left big (by omega)) (Nat.pow_pos (by omega))
    _ = (r^(v+u))^2 := by
      rw [← Nat.pow_add, ← Nat.pow_mul, show 2*v+u+u = (v+u)*2 by omega]

-- Compare positive fractions by cross multiplication.
structure Score where
  num : Nat
  den : Nat
  pos : 0 < den

def LE (x y : Score) := x.num * y.den ≤ y.num * x.den

theorem trans {x y z : Score} (h : LE x y) (g : LE y z) : LE x z := by
  unfold LE at *
  apply Nat.le_of_mul_le_mul_right _ y.pos
  calc
    x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
    _ ≤ y.num * x.den * z.den := Nat.mul_le_mul_right _ h
    _ = y.num * z.den * x.den := by ac_rfl
    _ ≤ z.num * y.den * x.den := Nat.mul_le_mul_right _ g
    _ = z.num * x.den * y.den := by ac_rfl

def best (x y : Score) := if x.num * y.den ≤ y.num * x.den then y else x

theorem bestSpec (x y : Score) : LE x (best x y) ∧ LE y (best x y) ∧
    (best x y = x ∨ best x y = y) := by
  unfold best LE
  split
  · exact ⟨by assumption, Nat.le_refl _, Or.inr rfl⟩
  · exact ⟨Nat.le_refl _, by omega, Or.inl rfl⟩

def scan (s : Nat → Score) : Nat → Score
  | 0 => s 0
  | n+1 => best (scan s n) (s (n+1))

theorem scanSpec (s : Nat → Score) (n : Nat) (z : Score) :
    LE (scan s n) z ↔ ∀ i, i ≤ n → LE (s i) z := by
  induction n with
  | zero =>
    constructor
    · intro h i hi
      have : i = 0 := by omega
      subst i
      exact h
    · exact fun h => h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [scan]
    obtain ⟨l,r,e⟩ := bestSpec (scan s n) (s (n+1))
    constructor
    · intro h i hi
      by_cases p : i ≤ n
      · exact ih.mp (trans l h) i p
      · have : i = n+1 := by omega
        subst i
        exact trans r h
    · intro h
      rcases e with e|e
      · rw [e]
        exact ih.mpr fun i hi => h i (by omega)
      · rw [e]
        exact h _ (Nat.le_refl _)

def base (u : Nat) : Score := ⟨1,2^u,Nat.pow_pos (by decide)⟩
def valid (c a : Nat) := 0 < a ∧ a < c ∧ Nat.gcd a c = 1
instance (c a : Nat) : Decidable (valid c a) := by unfold valid; infer_instance

-- R c a represents rad (a * (c-a) * c). Invalid entries score as (1,1,2).
def entry (u v : Nat) (R : Nat → Nat → Nat) (c a : Nat) : Score :=
  if h : valid c a ∧ 0 < R c a then
    ⟨c^v, (R c a)^(v+u), Nat.pow_pos h.2⟩
  else base u

def search (u v : Nat) (R : Nat → Nat → Nat) (B : Nat) :=
  scan (fun c => scan (entry u v R c) c) B

theorem cutoff {u v k B : Nat} (hu : 0 < u) (hv : 0 < v)
    (hk : 2*v+u ≤ k*v) (hb : 2^k ≤ B)
    (R : Nat → Nat → Nat)
    (pos : ∀ c a, valid c a → 0 < R c a)
    (seed : R 2 1 = 2)
    (half : ∀ c a, B < c → valid c a → c^(2*v) ≤ (R c a)^(2*v+u))
    (z : Score) :
    LE (search u v R B) z ↔
      ∀ c a, valid c a → c^v * z.den ≤ z.num * (R c a)^(v+u) := by
  unfold search
  rw [scanSpec]
  constructor
  · intro h c a ha
    by_cases small : c ≤ B
    · have q := (scanSpec _ _ _).mp (h c small) a (Nat.le_of_lt ha.2.1)
      simp only [entry, dif_pos (And.intro ha (pos c a ha)), LE] at q
      exact q
    · have q := (scanSpec _ _ _).mp (h 0 (Nat.zero_le _)) 0 (Nat.le_refl _)
      have b : LE (base u) z := by
        simpa only [entry, dif_neg (show ¬ (valid 0 0 ∧ 0 < R 0 0) from
          fun p => Nat.lt_irrefl 0 p.1.1)] using q
      have t := tail hu hv hk (Nat.lt_of_le_of_lt hb (by omega : B < c))
        (half c a (by omega) ha)
      have l : LE ⟨c^v,(R c a)^(v+u),Nat.pow_pos (pos c a ha)⟩ (base u) := by
        unfold LE base
        simp only [Nat.one_mul]
        exact Nat.le_of_lt t
      exact trans l b
  · intro h c _
    apply (scanSpec _ _ _).mpr
    intro a _
    unfold entry
    split
    · rename_i p
      exact h c a p.1
    · have q := h 2 1 (by decide)
      rw [seed, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm z.num, Nat.mul_assoc] at q
      have l := Nat.le_of_mul_le_mul_left q (Nat.pow_pos (by decide : 0 < 2))
      simpa only [LE,base,Nat.one_mul] using l

end ABC
#print axioms ABC.powerReflect
#print axioms ABC.tail
#print axioms ABC.trans
#print axioms ABC.bestSpec
#print axioms ABC.scanSpec
#print axioms ABC.cutoff
