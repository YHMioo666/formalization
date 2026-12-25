/- Independent audit of A. Poveda, The failure of the Ultimate-L conjecture.
   The statements below are abstract lemmas. See README.md for the exact scope. -/
import Init

set_option autoImplicit false
namespace UltimateL
universe u v w

/-- Hypotheses at the level of the small auxiliary forcing in Definition 2.4.
    A condition p has a carrier and a frozen rank segment low p. -/
structure Frame (P : Type u) (A : Type v) where
  mem : P → A → Prop
  low : P → A → Prop
  grows : ∀ p q, (∀ x, mem p x → mem q x) → ∀ x, low p x → low q x

namespace Frame
variable {P : Type u} {A : Type v} (F : Frame P A)

def Ext (q p : P) : Prop :=
  (∀ x, F.mem p x → F.mem q x) ∧
  (∀ x, F.low p x → F.mem q x → F.mem p x)

def Compatible (p q : P) : Prop := ∃ r, F.Ext r p ∧ F.Ext r q

def Directed (H : P → Prop) : Prop :=
  ∀ p q, H p → H q → ∃ r, H r ∧ F.Ext r p ∧ F.Ext r q

def Union (H : P → Prop) (x : A) : Prop := ∃ p, H p ∧ F.mem p x

def Trace (H : P → Prop) (p : P) : Prop :=
  ∀ x, F.low p x → (F.mem p x ↔ F.Union H x)

def Inside (H : P → Prop) (p : P) : Prop :=
  ∀ x, F.mem p x → F.Union H x

theorem refl (p : P) : F.Ext p p :=
  ⟨fun _ h => h, fun _ _ h => h⟩

theorem trans {p q r : P} (h : F.Ext r q) (k : F.Ext q p) : F.Ext r p :=
  ⟨fun x m => h.1 x (k.1 x m),
   fun x l m => k.2 x l (h.2 x (F.grows p q k.1 x l) m)⟩

theorem inside_of_mem {H : P → Prop} {p : P} (hp : H p) : F.Inside H p :=
  fun _ hx => ⟨p, hp, hx⟩

theorem trace_of_mem {H : P → Prop} (hd : F.Directed H)
    {p : P} (hp : H p) : F.Trace H p := by
  intro x l
  refine ⟨F.inside_of_mem hp x, ?_⟩
  rintro ⟨q, hq, m⟩
  obtain ⟨r, _, rp, rq⟩ := hd p q hp hq
  exact rp.2 x l (rq.1 x m)

/-- Lemma 2.7, order part. Admissibility (size and elementarity) of the
    union must be established separately for the particular forcing. -/
theorem union_lower_bound {H : P → Prop} (hd : F.Directed H)
    (b : P) (hb : ∀ x, F.mem b x ↔ F.Union H x) :
    ∀ p, H p → F.Ext b p := by
  intro p hp
  exact ⟨fun x m => (hb x).mpr (F.inside_of_mem hp x m),
    fun x l m => (F.trace_of_mem hd hp x l).mpr ((hb x).mp m)⟩

def Dense (D : P → Prop) : Prop := ∀ p, ∃ q, F.Ext q p ∧ D q

def Decide (p q : P) : Prop := F.Ext q p ∨ ¬ F.Compatible q p

theorem decide_dense (p : P) : F.Dense (F.Decide p) := by
  intro q
  by_cases h : F.Compatible q p
  · obtain ⟨r, rq, rp⟩ := h
    exact ⟨r, rq, Or.inl rp⟩
  · exact ⟨q, F.refl q, Or.inr h⟩

/-- Only the specific dense sets D_p are required, not all subsets of P. -/
structure FilterData (H : P → Prop) : Prop where
  directed : F.Directed H
  upward : ∀ q p, H q → F.Ext q p → H p
  meets : ∀ p, ∃ q, H q ∧ F.Decide p q

/-- Hull containment under the union, without assuming end-extension. -/
def Hulls (H : P → Prop) : Prop :=
  ∀ p q, F.Inside H p → F.Inside H q →
    ∃ b, F.Inside H b ∧ (∀ x, F.mem p x → F.mem b x) ∧
      (∀ x, F.mem q x → F.mem b x)

theorem freeze {H : P → Prop} {b p : P}
    (hb : F.Inside H b) (hp : F.Trace H p)
    (sub : ∀ x, F.mem p x → F.mem b x) : F.Ext b p :=
  ⟨sub, fun x l m => (hp x l).mpr (hb x m)⟩

/-- Proposed repair to the recovery formula in Claim 2.17.3, p. 13. -/
theorem recover {H : P → Prop} (h : F.FilterData H) (hh : F.Hulls H)
    (p : P) : H p ↔ F.Inside H p ∧ F.Trace H p := by
  constructor
  · intro hp
    exact ⟨F.inside_of_mem hp, F.trace_of_mem h.directed hp⟩
  · rintro ⟨ip, tp⟩
    obtain ⟨q, hq, e | bad⟩ := h.meets p
    · exact h.upward q p hq e
    · obtain ⟨b, ib, bp, bq⟩ := hh p q ip (F.inside_of_mem hq)
      exact False.elim (bad ⟨b, F.freeze ib (F.trace_of_mem h.directed hq) bq,
        F.freeze ib tp bp⟩)

/-- General separation obstruction. A common trace cannot force membership
    when objects in a fixed condition cannot encode all of the indices. -/
theorem trace_obstruction {H : P → Prop} (hd : F.Directed H)
    {I : Type w} (family : I → P) (code : I → A)
    (tr : ∀ i, F.Trace H (family i)) (z : P) (hz : H z)
    (small : ¬ ∀ i, F.mem z (code i))
    (lowCode : ∀ i, F.low z (code i))
    (closed : ∀ i r, F.Ext r z → F.Ext r (family i) → F.mem r (code i)) :
    ¬ (∀ p, H p ↔ F.Trace H p) := by
  intro eqn
  apply small
  intro i
  obtain ⟨r, _, rz, ri⟩ := hd z (family i) hz ((eqn _).mpr (tr i))
  exact rz.2 _ (lowCode i) (closed i r rz ri)


/-- If the frozen codes of an uncountable family are distinct they cannot
    all occur in a countable condition. Countable means injecting into Nat. -/
theorem countable_obstruction {H : P → Prop} (hd : F.Directed H)
    {I : Type w} (family : I → P) (code : I → A)
    (tr : ∀ i, F.Trace H (family i)) (z : P) (hz : H z)
    (uncountable : ¬ ∃ f : I → Nat, ∀ i j, f i = f j → i = j)
    (enumerate : A → Nat)
    (inj : ∀ a b, F.mem z a → F.mem z b → enumerate a = enumerate b → a = b)
    (separate : ∀ i j, code i = code j → i = j)
    (lowCode : ∀ i, F.low z (code i))
    (closed : ∀ i r, F.Ext r z → F.Ext r (family i) → F.mem r (code i)) :
    ¬ (∀ p, H p ↔ F.Trace H p) := by
  apply F.trace_obstruction hd family code tr z hz _ lowCode closed
  intro allMem
  apply uncountable
  exact ⟨fun i => enumerate (code i), fun i j e =>
    separate i j (inj _ _ (allMem i) (allMem j) e)⟩

end Frame

/- Derive the hull requirement from closure under a system of operations.
   Inputs of an operation must be collectable in one member of a directed
   family. We prove this from directedness for any finite arity. -/
namespace Skolem
variable {P : Type u} {A : Type v} (F : Frame P A)

def Closed (op : (n : Nat) → (Fin n → A) → A) (S : A → Prop) : Prop :=
  ∀ n (args : Fin n → A), (∀ j, S (args j)) → S (op n args)

theorem collect {H : P → Prop} (nonempty : ∃ p, H p) (hd : F.Directed H)
    (n : Nat) (args : Fin n → A) (inU : ∀ j, F.Union H (args j)) :
    ∃ p, H p ∧ ∀ j, F.mem p (args j) := by
  induction n with
  | zero =>
    obtain ⟨p, hp⟩ := nonempty
    exact ⟨p, hp, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨p, hp, first⟩ := inU 0
    obtain ⟨q, hq, tail⟩ := ih (fun i => args i.succ) (fun i => inU i.succ)
    obtain ⟨b, hb, bp, bq⟩ := hd p q hp hq
    refine ⟨b, hb, ?_⟩
    intro j
    exact Fin.cases (motive := fun i => F.mem b (args i))
      (bp.1 _ first) (fun i => bq.1 _ (tail i)) j

theorem union_closed {H : P → Prop} (ne : ∃ p, H p) (hd : F.Directed H)
    (op : (n : Nat) → (Fin n → A) → A)
    (each : ∀ p, H p → Closed op (F.mem p)) : Closed op (F.Union H) := by
  intro n args h
  obtain ⟨p, hp, allArgs⟩ := collect F ne hd n args h
  exact ⟨p, hp, each p hp n args allArgs⟩

/-- The hull of p ∪ q must be an admissible condition, minimal among
    closed supersets. This hypothesis does not mention the filter. -/
def HasHulls (op : (n : Nat) → (Fin n → A) → A) : Prop :=
  ∀ p q, ∃ b, (∀ x, F.mem p x → F.mem b x) ∧ (∀ x, F.mem q x → F.mem b x) ∧
    ∀ S, Closed op S → (∀ x, F.mem p x → S x) →
      (∀ x, F.mem q x → S x) → ∀ x, F.mem b x → S x

theorem recover_from_closure {H : P → Prop} (h : F.FilterData H)
    (op : (n : Nat) → (Fin n → A) → A)
    (each : ∀ p, H p → Closed op (F.mem p))
    (hulls : HasHulls F op) (p : P) :
    H p ↔ F.Inside H p ∧ F.Trace H p := by
  obtain ⟨z, hz, _⟩ := h.meets p
  have uc := union_closed F ⟨z, hz⟩ h.directed op each
  apply F.recover h
  intro x y ix iy
  obtain ⟨b, bx, byy, least⟩ := hulls x y
  exact ⟨b, least _ uc ix iy, bx, byy⟩


/-- Abstract covering step of Lemma 2.12. The seed type Y represents small
    subsets. T enumerates Skolem terms with old parameters. The assumptions
    expose the two uses of completeness and the use of elementarity. -/
theorem covering {Y T : Type w} (p : P) (hull : Y → P)
    (covers : Y → Prop) (large : (Y → Prop) → Prop)
    (fine : large covers)
    (meet : ∀ D E, large D → large E → ∃ y, D y ∧ E y)
    (complete : ∀ D : T → Y → Prop, (∀ t, large (D t)) →
      large (fun y => ∀ t, D t y))
    (term : T → Y → A)
    (old : ∀ y a, F.mem p a → F.mem (hull y) a)
    (terms : ∀ y a, F.mem (hull y) a → ∃ t, term t y = a)
    (concentrate : ∀ t,
      large (fun y => ¬ F.low p (term t y)) ∨
        ∃ a, F.low p a ∧ large (fun y => term t y = a))
    (up : ∀ D E : Y → Prop, large D → (∀ y, D y → E y) → large E)
    (definable : ∀ t a, F.low p a → large (fun y => term t y = a) → F.mem p a) :
    ∃ y, covers y ∧ F.Ext (hull y) p := by
  let good := fun t y => F.low p (term t y) → F.mem p (term t y)
  have many : ∀ t, large (good t) := by
    intro t
    rcases concentrate t with outside | ⟨a, low, fiber⟩
    · exact up _ _ outside (fun _ no l => False.elim (no l))
    · have m := definable t a low fiber
      exact up _ _ fiber (fun y e _ => e.symm ▸ m)
  obtain ⟨y, cy, ok⟩ := meet _ _ fine (complete good many)
  refine ⟨y, cy, old y, ?_⟩
  intro a l ha
  obtain ⟨t, e⟩ := terms y a ha
  subst a
  exact ok t l

end Skolem

/- A finite independence example for the abstract recovery criterion.
   Each condition contains a common low atom and one private high atom.
   This is NOT a model of ZFC or a stationary tower. -/
namespace Example
def F : Frame Bool (Option Bool) where
  mem p x := x = none ∨ x = some p
  low _ x := x = none
  grows _ _ _ _ h := h

def H (p : Bool) : Prop := p = true

theorem forced_eq {p q : Bool} (e : F.Ext p q) : p = q := by
  have m : some q = (none : Option Bool) ∨ some q = some p :=
    e.1 (some q) (Or.inr rfl)
  cases m with
  | inl h => cases h
  | inr h => exact (Option.some.inj h).symm

theorem inside {p : Bool} (hp : F.Inside H p) : p = true := by
  obtain ⟨q, hq, m⟩ := hp (some p) (Or.inr rfl)
  change some p = (none : Option Bool) ∨ some p = some q at m
  cases m with
  | inl h => cases h
  | inr h => exact (Option.some.inj h).trans hq

theorem dataH : F.FilterData H where
  directed := by
    intro p q hp hq
    change p = true at hp
    change q = true at hq
    subst p
    subst q
    exact ⟨true, rfl, F.refl true, F.refl true⟩
  upward := by
    intro q p hq e
    exact (forced_eq e).symm.trans hq
  meets := by
    intro p
    obtain ⟨q, e, h⟩ := F.decide_dense p true
    exact ⟨q, forced_eq e, h⟩

theorem hulls : F.Hulls H := by
  intro p q ip iq
  have ep := inside ip
  have eq := inside iq
  subst p
  subst q
  exact ⟨true, ip, fun _ h => h, fun _ h => h⟩

theorem counterexample : F.Trace H false ∧ ¬ H false ∧ ¬ F.Inside H false := by
  constructor
  · intro x l
    change x = none at l
    subst x
    exact ⟨fun _ => ⟨true, rfl, Or.inl rfl⟩, fun _ => Or.inl rfl⟩
  · exact ⟨Bool.false_ne_true, fun h => Bool.false_ne_true (inside h)⟩

theorem repaired (p : Bool) : H p ↔ F.Inside H p ∧ F.Trace H p :=
  F.recover dataH hulls p
end Example

/- The two different ways of recovering an index in Claim 2.17.2. -/
namespace Coding
variable {I : Type u} {B : Type v} {X : Type w}

/-- Left inverses on the seeds turn an enumeration into a factor-map witness. -/
theorem seed_surjective (e : I → X) (onto : ∀ x, ∃ i, e i = x)
    (seed : I → B) (decode : B → I) (readSeed : ∀ i, decode (seed i) = i) :
    ∀ x, ∃ b, e (decode b) = x := by
  intro x
  obtain ⟨i, hi⟩ := onto x
  exact ⟨seed i, by rw [readSeed, hi]⟩

/-- Pairwise disjoint labels suffice once a hitting seed has been built.
    The existence of hits from stationarity is a separate obligation. -/
theorem label_surjective (e : I → X) (onto : ∀ x, ∃ i, e i = x)
    (label : I → B → Prop) (hits : ∀ i, ∃ b, label i b)
    (unique : ∀ i j b, label i b → label j b → i = j)
    (fallback : X) :
    ∃ h : B → X, (∀ i b, label i b → h b = e i) ∧ (∀ x, ∃ b, h b = x) := by
  classical
  let h : B → X := fun b =>
    if hb : ∃ i, label i b then e (Classical.choose hb) else fallback
  have reads : ∀ i b, label i b → h b = e i := by
    intro i b ib
    have hit : ∃ j, label j b := ⟨i, ib⟩
    unfold h
    rw [dif_pos hit]
    exact congrArg e (unique _ i b (Classical.choose_spec hit) ib)
  refine ⟨h, reads, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := onto x
  obtain ⟨b, ib⟩ := hits i
  exact ⟨b, (reads i b ib).trans hi⟩

end Coding

/- Local pieces of the transfer theorem and Section 3. -/
namespace Transfer
variable {A : Type u} {B : Type v}

/-- Upward transfer of an existential-universal counterexample if all
    existential repairs with small parameters reflect to the smaller domain. -/
theorem lift_failure (small : A → Prop) (R : A → B → Prop) (allowed : B → Prop)
    (reflects : ∀ x, small x → (∃ y, R x y) → ∃ y, allowed y ∧ R x y)
    (bad : ∃ x, small x ∧ ∀ y, allowed y → ¬ R x y) :
    ∃ x, ∀ y, ¬ R x y := by
  obtain ⟨x, sx, hx⟩ := bad
  refine ⟨x, ?_⟩
  intro y r
  obtain ⟨z, az, rz⟩ := reflects x sx ⟨y, r⟩
  exact hx z az rz

/-- Lemma 3.3: a well-founded rank blocks even an externally supplied branch.
    R is oriented from a longer node to its predecessor. -/
theorem no_new_branch (R : A → A → Prop) (wf : WellFounded R)
    (branch : Nat → A) (step : ∀ n, R (branch (n+1)) (branch n)) : False := by
  have avoid : ∀ x : A, ∀ n : Nat, branch n ≠ x := by
    intro x
    apply wf.induction x
    intro t ih n eq
    have rel : R (branch (n+1)) t := by rw [← eq]; exact step n
    exact ih _ rel (n+1) rfl
  exact avoid (branch 0) 0 rfl

/-- Abstract two-step preservation in Lemma 3.3. Real codes have a common
    type because no reals were added. S is a later forcing, name S its
    composite with the first forcing; witnesses are pairs of trees. -/
theorem preserve_pairs {RealCode Trees Later Composite : Type}
    (name : Later → Composite)
    (old middle : Trees → RealCode → Prop)
    (works : Composite → Trees → Prop)
    (survives : Later → Trees → Prop)
    (projection : ∀ t x, old t x ↔ middle t x)
    (iterate : ∀ s t, works (name s) t → survives s t)
    (target : RealCode → Prop)
    (ub : ∀ c, ∃ t, (∀ x, old t x ↔ target x) ∧ works c t) :
    ∀ s, ∃ t, (∀ x, middle t x ↔ target x) ∧ survives s t := by
  intro s
  obtain ⟨t, ht, hw⟩ := ub (name s)
  exact ⟨t, fun x => (projection t x).symm.trans (ht x), iterate s t hw⟩

/-- Conditional form of the last contradiction. No large cardinal or
    sealing theorem is introduced as an axiom. -/
theorem incompatible (ub inner : A → Prop)
    (hSeal : ∀ a, inner a → ub a) (selector : ∃ a, inner a ∧ ¬ ub a) : False := by
  obtain ⟨a, ha, hn⟩ := selector
  exact hn (hSeal a ha)

end Transfer
end UltimateL

#print axioms UltimateL.Frame.refl
#print axioms UltimateL.Frame.trans
#print axioms UltimateL.Frame.inside_of_mem
#print axioms UltimateL.Frame.trace_of_mem
#print axioms UltimateL.Frame.union_lower_bound
#print axioms UltimateL.Frame.decide_dense
#print axioms UltimateL.Frame.freeze
#print axioms UltimateL.Frame.recover
#print axioms UltimateL.Frame.trace_obstruction
#print axioms UltimateL.Skolem.collect
#print axioms UltimateL.Skolem.union_closed
#print axioms UltimateL.Skolem.recover_from_closure
#print axioms UltimateL.Example.forced_eq
#print axioms UltimateL.Example.inside
#print axioms UltimateL.Example.dataH
#print axioms UltimateL.Example.hulls
#print axioms UltimateL.Example.counterexample
#print axioms UltimateL.Example.repaired
#print axioms UltimateL.Coding.seed_surjective
#print axioms UltimateL.Coding.label_surjective
#print axioms UltimateL.Transfer.lift_failure
#print axioms UltimateL.Transfer.no_new_branch
#print axioms UltimateL.Transfer.preserve_pairs
#print axioms UltimateL.Transfer.incompatible
#print axioms UltimateL.Frame.countable_obstruction
#print axioms UltimateL.Skolem.covering
