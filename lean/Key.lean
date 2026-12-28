import Std

/- Higher ranks are better. The candidate type need not be enumerated:
   we reason about given maximizers, not an algorithm to find them. -/
namespace Consent

variable {A : Type}

structure Order (A : Type) where
  rank : A → Nat
  strict : ∀ {x y}, rank x = rank y → x = y

def ok (v : Order A) (d x : A) : Prop := v.rank d ≤ v.rank x

def add (B : A → Prop) (v : Order A) (d x : A) : Prop :=
  B x ∧ ok v d x

def Best (c : Order A) (B : A → Prop) (x : A) : Prop :=
  B x ∧ ∀ z, B z → c.rank z ≤ c.rank x

theorem chairBound {B : A → Prop} {t l : Order A} {d x y : A}
    (hx : Best t (add B t d) x) (hy : Best l (add B l d) y) :
    t.rank y ≤ t.rank x := by
  by_cases h : ok t d y
  · exact hx.2 y ⟨hy.1.1, h⟩
  · have e := hx.1.2
    unfold ok at e h
    omega

theorem gainVeto {B : A → Prop} {c t l : Order A} {d x y : A}
    (hx : Best c (add B t d) x) (hy : Best c (add B l d) y)
    (gain : t.rank x < t.rank y) :
    t.rank d < t.rank x ∧ ¬ok l d x := by
  have a := hx.1.2
  unfold ok at a
  have no : ¬ok l d x := by
    intro h
    have xy := hx.2 y ⟨hy.1.1, Nat.le_trans a (Nat.le_of_lt gain)⟩
    have yx := hy.2 x ⟨hx.1.1, h⟩
    have eq : x = y := c.strict (Nat.le_antisymm yx xy)
    exact Nat.ne_of_lt gain (congrArg t.rank eq)
  refine ⟨?_, no⟩
  have ne : t.rank d ≠ t.rank x := by
    intro eq
    have e : d = x := t.strict eq
    apply no
    rw [e]
    exact Nat.le_refl _
  omega

-- B represents all voters except the entrant; c' may be a new chair.
theorem participation {B : A → Prop} {c c' v : Order A} {d x y : A}
    (hx : Best c B x) (hy : Best c' (add B v d) y)
    (chairs : c' = c ∨ c' = v) :
    v.rank x ≤ v.rank y := by
  by_cases h : ok v d x
  · have le := hy.2 x ⟨hx.1, h⟩
    rcases chairs with e | e
    · rw [e] at le
      have eq : x = y := c.strict (Nat.le_antisymm le (hx.2 y hy.1.1))
      exact Nat.le_of_eq (congrArg v.rank eq)
    · rw [e] at le
      exact le
  · have e := hy.1.2
    unfold ok at h e
    omega

-- One free voter can put exactly x above d. No assumption about
-- the original position of x or d in the order is needed.
theorem isolate (r : Order A) (M : Nat) (bound : ∀ z, r.rank z ≤ M) {d x : A} (ne : x ≠ d) :
    ∃ u : Order A, ∀ z, ok u d z ↔ z = x ∨ z = d := by
  classical
  let f := fun z => if z = x then M + 2 else if z = d then M + 1 else r.rank z
  have inj : ∀ {a b}, f a = f b → a = b := by
    intro a b e
    have ha := bound a
    have hb := bound b
    by_cases ax : a = x <;> by_cases bx : b = x <;>
      by_cases ad : a = d <;> by_cases bd : b = d <;>
      simp [f, ax, bx, ad, bd] at e <;> first | grind | exact r.strict e
  refine ⟨⟨f, inj⟩, ?_⟩
  intro z
  have hz := bound z
  have dn : d ≠ x := Ne.symm ne
  change f d ≤ f z ↔ _
  by_cases zx : z = x <;> by_cases zd : z = d <;>
    simp [f, dn, zx, zd] <;> omega

-- B holds fixed every voter except the deviator and one hidden voter u.
-- The replacement works for any resulting chair c' accepting x.
theorem exposure {B : A → Prop} {c t l u : Order A} {d x y : A}
    (bd : B d) (M : Nat) (bound : ∀ z, u.rank z ≤ M)
    (hx : Best c (add (add B u d) t d) x)
    (hy : Best c (add (add B u d) l d) y)
    (gain : t.rank x < t.rank y) :
    ∃ w : Order A, ok w d x ∧ t.rank d < t.rank x ∧
      ∀ c' : Order A, ok c' d x →
        Best c' (add (add B w d) t d) x ∧
        Best c' (add (add B w d) l d) d := by
  obtain ⟨better, veto⟩ := gainVeto hx hy gain
  have ne : x ≠ d := fun h => Nat.ne_of_lt better (congrArg t.rank h.symm)
  obtain ⟨w, hw⟩ := isolate u M bound ne
  have wx := (hw x).mpr (Or.inl rfl)
  refine ⟨w, wx, better, ?_⟩
  intro c' hc
  constructor
  · refine ⟨⟨⟨hx.1.1.1, wx⟩, hx.1.2⟩, ?_⟩
    intro z hz
    rcases (hw z).mp hz.1.2 with e | e
    · exact Nat.le_of_eq (congrArg c'.rank e)
    · rw [e]; exact hc
  · refine ⟨⟨⟨bd, Nat.le_refl _⟩, Nat.le_refl _⟩, ?_⟩
    intro z hz
    rcases (hw z).mp hz.1.2 with e | e
    · subst z; exact False.elim (veto hz.2)
    · exact Nat.le_of_eq (congrArg c'.rank e)

theorem cutoff (n : Nat) : (n + 1) / 2 + 1 < n - 1 ↔ 6 ≤ n := by
  omega

#print axioms chairBound
#print axioms gainVeto
#print axioms participation
#print axioms isolate
#print axioms exposure
#print axioms cutoff

end Consent
