import Order
namespace Cylinder

structure Spec (b e f z : ℕ) : Prop where
  big : 6 ≤ b
  mid : f ≤ z
  ins : z ≤ e
  one : e ≤ 1

def A (b e f i c : ℕ) : Prop :=
  c = i+e ∨ c = i+b+e+f ∨ c = i+2*b+e+f
def D (b e f i c : ℕ) : Prop :=
  c = i ∨ c = i+b+e ∨ c = i+2*b+e+f
def Mid (b f c : ℕ) : Prop :=
  c = 0 ∨ c = b+f ∨ (f = 1 ∧ c = 2*b+1)

inductive Placed (b e f z : ℕ) : ℕ → ℕ → Prop
| first {a c} (lt : a < b) (p : A b e f (perm b (b-1-a)) c) : Placed b e f z a c
| second {a c} (lo : b+z ≤ a) (hi : a < 2*b+z)
    (p : D b e f (b-1-perm b (a-(b+z))) c) : Placed b e f z a c
| middle {a c} (eq : a = b) (has : z = 1) (p : Mid b f c) : Placed b e f z a c
| last {a c} (eq : a = 2*b+1) (has : f = 1) (p : c = b) : Placed b e f z a c

def cutAt (b f z c : ℕ) :=
  if c = 0 ∨ (f = 1 ∧ c = b+1) then b+z else b

variable {b e f z a c x d : ℕ}
theorem Placed.bound (sp : Spec b e f z) (p : Placed b e f z a c) : c < 3*b+e+f := by
  obtain ⟨big,_,_,_⟩ := sp
  cases p with
  | first lt h =>
    have := perm_lt big (show b-1-a < b by omega)
    unfold A at h
    omega
  | second lo hi h =>
    unfold D at h
    omega
  | middle eq has h => unfold Mid at h; omega
  | last => omega

theorem Placed.same (sp : Spec b e f z) (p : Placed b e f z a c)
    (q : Placed b e f z a d) (ne : c ≠ d) : Gap (3*b+e+f) b c d := by
  obtain ⟨big,_,_,_⟩ := sp
  unfold Gap
  cases p <;> cases q <;> try omega
  · unfold A at *
    omega
  · unfold D at *
    omega
  · unfold Mid at *
    omega

theorem Placed.cross (sp : Spec b e f z) (p : Placed b e f z a c)
    (q : Placed b e f z x c) (lt : a < x) :
    a < cutAt b f z c ∧ cutAt b f z c ≤ x := by
  obtain ⟨big,_,_,_⟩ := sp
  unfold cutAt
  have i := perm_lt big (show b-1-a < b by omega)
  have j := perm_lt big (show b-1-x < b by omega)
  cases p <;> cases q <;> try (split <;> omega)
  · have := perm_ne big (show b-1-a < b by omega) (show b-1-x < b by omega) (by omega)
    unfold A at *
    omega
  · unfold A Mid at *
    split <;> omega
  · have h := perm_lt big (show a-(b+z) < b by omega)
    have g := perm_lt big (show x-(b+z) < b by omega)
    have := perm_ne big (show a-(b+z) < b by omega) (show x-(b+z) < b by omega) (by omega)
    unfold D at *
    omega
  · unfold D at *
    omega
  · unfold Mid D at *
    split <;> omega

  · unfold Mid at *
    omega

theorem Placed.near (sp : Spec b e f z) (p : Placed b e f z a c)
    (q : Placed b e f z x d) (lt : x = a+1) : Gap (3*b+e+f) 2 c d := by
  obtain ⟨big,_,_,_⟩ := sp
  unfold Gap
  cases p <;> cases q <;> try omega
  · have := perm_step big (show b-1-a < b by omega) (show b-1-x < b by omega) (by omega)
    unfold Gap A at *
    omega
  · have i : b-1-a = 0 := by omega
    have j : x-(b+z) = 0 := by omega
    unfold A D at *
    simp only [i,j,perm_zero big] at *
    omega
  · have i : b-1-a = 0 := by omega
    unfold A Mid at *
    simp only [i,perm_zero big] at *
    omega
  · have h := perm_lt big (show a-(b+z) < b by omega)
    have g := perm_lt big (show x-(b+z) < b by omega)
    have := perm_step big (show a-(b+z) < b by omega) (show x-(b+z) < b by omega) (by omega)
    unfold Gap D at *
    omega
  · have i := perm_last big (show a-(b+z)+1 = b by omega)
    unfold D at *
    simp only [i] at *
    omega
  · have i : x-(b+z) = 0 := by omega
    unfold Mid D at *
    simp only [i,perm_zero big] at *
    omega

theorem safe_of_placed {M : Board} (sp : Spec b e f z)
    (h : ∀ ⦃a c⦄, (a,c) ∈ M → Placed b e f z a c) :
    Safe (3*b+e+f) b b (cutAt b f z) M where
  large := by obtain ⟨_,_,_,_⟩ := sp; omega
  same _ _ _ p q := Placed.same sp (h p) (h q)
  near _ _ _ _ p q := Placed.near sp (h p) (h q)
  bounds c := by obtain ⟨_,_,_,_⟩ := sp; unfold cutAt; split <;> omega
  repeatCol _ _ _ p q := Placed.cross sp (h p) (h q)
end Cylinder
