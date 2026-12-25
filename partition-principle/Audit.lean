import Init
namespace Partition
universe u
variable {A X Y I : Type u}

def Onto (f : X → Y) := ∀ y, ∃ x, f x = y
def Inj (f : X → Y) := ∀ ⦃x y⦄, f x = f y → x = y
def Embeds (X Y : Type u) := ∃ f : X → Y, Inj f
def ImageOf (A X : Type u) := ∃ f : A → X, Onto f

-- A least-element operation, with the unique least element supplied as data.
structure OrderData (X : Type u) where
  le : X → X → Prop
  anti : ∀ {x y}, le x y → le y x → x = y
  trans : ∀ {x y z}, le x y → le y z → le x z
  least : ∀ P : X → Prop, (∃ x, P x) → X
  mem : ∀ (P : X → Prop) h, P (least P h)
  bound : ∀ (P : X → Prop) h x, P x → le (least P h) x

def WO (X : Type u) := Nonempty (OrderData X)
def ACwo := ∀ (T : Type u), WO T → ∀ F : T → Type u,
  (∀ t, Nonempty (F t)) → Nonempty ((t : T) → F t)
def Classification (A : Type u) := ∀ B : Type u, ImageOf A B → ¬ WO B →
  Embeds B A ∧ Embeds A B

theorem imageWO (f : X → Y) (hf : Onto f) (w : WO X) : WO Y := by
  obtain ⟨o⟩ := w
  let r := fun y => o.least (fun x => f x = y) (hf y)
  have sec : ∀ y, f (r y) = y := fun y => o.mem _ (hf y)
  have liftP : ∀ P : Y → Prop, (∃ y, P y) → ∃ x, P (f x) := by
    rintro P ⟨y, hy⟩
    exact ⟨r y, (sec y).symm ▸ hy⟩
  refine ⟨⟨fun a b => o.le (r a) (r b), ?_, fun h k => o.trans h k,
    fun P h => f (o.least (fun x => P (f x)) (liftP P h)),
    fun P h => o.mem _ (liftP P h), ?_⟩⟩
  · intro a b h k
    exact (sec a).symm.trans ((congrArg f (o.anti h k)).trans (sec b))
  · intro P h y hy
    exact o.trans (o.bound _ _ _ rfl)
      (o.bound (fun x => P (f x)) (liftP P h) (r y) (show P (f (r y)) from (sec y).symm ▸ hy))

theorem restrictImage (em : ∀ p : Prop, Decidable p) (g : A → X)
    (P : X → Prop) (h : ∀ x, P x → ∃ a, g a = x)
    (d : Subtype P) : ImageOf A (Subtype P) := by
  letI : DecidablePred P := fun x => em (P x)
  refine ⟨fun a => if ha : P (g a) then ⟨g a, ha⟩ else d, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := h x hx
  exact ⟨a, dif_pos hx⟩

theorem localInjection (em : ∀ p : Prop, Decidable p) (ac : ACwo.{u})
    (cl : Classification A) (f : X → Y) (hf : Onto f)
    (im : Nonempty Y → ImageOf A X) : Embeds Y X := by
  cases em (WO Y) with
  | isTrue w =>
    obtain ⟨j⟩ := ac Y w (fun y => {x // f x = y}) (fun y => by
      obtain ⟨x,h⟩ := hf y
      exact ⟨⟨x,h⟩⟩)
    exact ⟨fun y => (j y).val, fun {a b} e =>
      (j a).property.symm.trans ((congrArg f e).trans (j b).property)⟩
  | isFalse nw =>
    cases em (Nonempty Y) with
    | isFalse empty => exact ⟨fun y => False.elim (empty ⟨y⟩), fun {a _} _ => False.elim (empty ⟨a⟩)⟩
    | isTrue ne =>
      obtain ⟨g,hg⟩ := im ne
      have iy : ImageOf A Y := by
        refine ⟨fun a => f (g a), ?_⟩
        intro y
        obtain ⟨x,rfl⟩ := hf y
        obtain ⟨a,rfl⟩ := hg x
        exact ⟨a,rfl⟩
      obtain ⟨j,hj⟩ := (cl Y iy nw).1
      obtain ⟨k,hk⟩ := (cl X ⟨g,hg⟩ (fun w => nw (imageWO f hf w))).2
      exact ⟨fun y => k (j y), fun {_ _} e => hj (hk e)⟩

theorem allSetReduction (em : ∀ p : Prop, Decidable p) (ac : ACwo.{u})
    (cl : Classification A)
    (present : Nonempty X → ∃ I : Type u, WO I ∧
      ∃ s : A → I → X, ∀ x, ∃ i a, s a i = x)
    (f : X → Y) (hf : Onto f) : Embeds Y X := by
  cases em (Nonempty X) with
  | isFalse empty =>
    have noY : ∀ y : Y, False := fun y => (hf y).elim fun x _ => empty ⟨x⟩
    exact ⟨fun y => False.elim (noY y), fun {a _} _ => False.elim (noY a)⟩
  | isTrue ne =>
    obtain ⟨T,⟨o⟩,s,hs⟩ := present ne
    let hit := fun y i => ∃ a, f (s a i) = y
    have hits : ∀ y, ∃ i, hit y i := by
      intro y
      obtain ⟨x,rfl⟩ := hf y
      obtain ⟨i,a,rfl⟩ := hs x
      exact ⟨i,a,rfl⟩
    let idx := fun y => o.least (hit y) (hits y)
    let D := fun i => {y // idx y = i}
    let P := fun i x => (∃ a, s a i = x) ∧ idx (f x) = i
    let S := fun i => Subtype (P i)
    let F := fun i (x : S i) => (⟨f x.val,x.property.2⟩ : D i)
    have onto : ∀ i, Onto (F i) := by
      rintro i ⟨y,hi⟩
      change idx y = i at hi
      subst i
      obtain ⟨a,ha⟩ := (show hit y (idx y) from o.mem _ (hits y))
      exact ⟨⟨s a (idx y),⟨a,rfl⟩,congrArg idx ha⟩,Subtype.ext ha⟩
    let J := fun i => {j : D i → S i // Inj j}
    have candidates : ∀ i, Nonempty (J i) := by
      intro i
      have im : Nonempty (D i) → ImageOf A (S i) := by
        rintro ⟨y⟩
        obtain ⟨x,_⟩ := onto i y
        exact restrictImage em (fun a => s a i) (P i) (fun _ h => h.1) x
      obtain ⟨j,hj⟩ := localInjection em ac cl (F i) (onto i) im
      exact ⟨⟨j,hj⟩⟩
    obtain ⟨js⟩ := ac T ⟨o⟩ J candidates
    let j := fun y => ((js (idx y)).val ⟨y,rfl⟩).val
    have tag : ∀ y, idx (f (j y)) = idx y :=
      fun y => ((js (idx y)).val ⟨y,rfl⟩).property.2
    have same : ∀ i (a b : D i), ((js i).val a).val = ((js i).val b).val →
        a.val = b.val := fun i _ _ e => congrArg Subtype.val ((js i).property (Subtype.ext e))
    refine ⟨j, ?_⟩
    intro a b e
    have eq := (tag a).symm.trans ((congrArg (fun x => idx (f x)) e).trans (tag b))
    have move : ∀ i (h : idx a = i), j a = ((js i).val ⟨a,h⟩).val := by
      intro i h
      subst i
      rfl
    exact same (idx b) ⟨a,eq⟩ ⟨b,rfl⟩ ((move _ eq).symm.trans e)
end Partition
#print axioms Partition.imageWO
#print axioms Partition.restrictImage
#print axioms Partition.localInjection
#print axioms Partition.allSetReduction
