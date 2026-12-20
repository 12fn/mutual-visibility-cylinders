import Complete
namespace Cylinder.Graph

/-- A step in P_s □ C_t, counted as vertical, clockwise or counterclockwise. -/
inductive Edge (s t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
| vert {a b c} (ha : a < s) (hb : b < s) (hc : c < t)
    (adj : a+1=b ∨ b+1=a) : Edge s t a c b c 1 0 0
| cw {a c d} (ha : a < s) (hc : c < t) (hd : d < t)
    (adj : c+1=d ∨ c+1=d+t) : Edge s t a c a d 0 1 0
| ccw {a c d} (ha : a < s) (hc : c < t) (hd : d < t)
    (adj : d+1=c ∨ d+1=c+t) : Edge s t a c a d 0 0 1

/-- The three final indices count the three step types. M is forbidden internally. -/
inductive Walk (s t : ℕ) (M : Board) (a c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
| nil (ha : a < s) (hc : c < t) : Walk s t M a c a c 0 0 0
| snoc {b d x y i j k l m n}
    (p : Walk s t M a c b d i j k) (e : Edge s t b d x y l m n)
    (ok : i+j+k=0 ∨ (b,d) ∉ M) : Walk s t M a c x y (i+l) (j+m) (k+n)

variable {s t a b c d x y i j k l m n : ℕ} {M : Board}

theorem Edge.rev (e : Edge s t a c b d l m n) : Edge s t b d a c l n m := by
  cases e with
  | vert ha hb hc adj => exact .vert hb ha hc adj.symm
  | cw ha hc hd adj => exact .ccw ha hd hc adj
  | ccw ha hc hd adj => exact .cw ha hd hc adj

theorem Edge.one (e : Edge s t a c b d l m n) : l+m+n=1 := by cases e <;> rfl

theorem Walk.cons (e : Edge s t x y a c l m n) (p : Walk s t M a c b d i j k)
    (ok : i+j+k=0 ∨ (a,c) ∉ M) : Walk s t M x y b d (i+l) (j+m) (k+n) := by
  induction p with
  | nil =>
    have h : x < s ∧ y < t := by cases e <;> omega
    exact .snoc (.nil h.1 h.2) e (.inl rfl)
  | @snoc b d u v i j k r g h p f clean ih =>
    have pos := f.one
    have free : (a,c) ∉ M := ok.resolve_left (by omega)
    have mid : (b,d) ∉ M := by
      rcases clean with z|z
      · cases p with
        | nil => exact free
        | snoc _ step _ => have := step.one; omega
      exact z
    rw [Nat.add_right_comm i r l,Nat.add_right_comm j g m,Nat.add_right_comm k h n]
    exact .snoc (ih (.inr free)) f (.inr mid)

theorem Walk.rev (p : Walk s t M a c b d i j k) : Walk s t M b d a c i k j := by
  induction p with
  | nil ha hc => exact .nil ha hc
  | snoc _ e ok ih =>
    exact Walk.cons e.rev ih (by rw [Nat.add_right_comm]; exact ok)

theorem Walk.vertical (p : Walk s t M a c b d i j k) : span a b ≤ i := by
  unfold span
  induction p with
  | nil => omega
  | snoc _ step _ ih => cases step <;> omega

/-- With at most half a turn in total we can cross the seam at most once
in net displacement. -/
theorem Walk.lift (p : Walk s t M a c b d i j k) (small : 2*(j+k) ≤ t) :
    c < t ∧ d < t ∧ (c+j = d+k ∨ c+j+t = d+k ∨ c+j = d+k+t) := by
  induction p with
  | nil => omega
  | snoc _ e _ ih =>
    have := ih (by omega)
    cases e <;> omega

def dist (t a c b d : ℕ) := span a b + min (span c d) (t-span c d)

theorem Walk.lower (p : Walk s t M a c b d i j k) (hc : c < t) (hd : d < t) :
    dist t a c b d ≤ i+j+k := by
  have v := p.vertical
  unfold dist span
  unfold span at v
  by_cases small : 2*(j+k) ≤ t
  · have := p.lift small
    omega
  omega

theorem Walk.straight (p : Walk s t M a c b d i j k) (hc : c < t) (hd : d < t)
    (best : i+j+k ≤ dist t a c b d) : span a b = i ∧ 2*(j+k) ≤ t ∧ (j=0 ∨ k=0) := by
  have v := p.vertical
  unfold dist span at best
  unfold span at *
  have small : 2*(j+k) ≤ t := by omega
  have := p.lift small
  omega

theorem Walk.trailAux (p : Walk s t M a c x y i j k) (b : ℕ)
    (endrow : x = row a b i) (hi : i ≤ span a b) (hj : 2*j ≤ t) (hk : k=0) :
    Trail (obstacles t M a b c) i j := by
  induction p with
  | nil => exact .start
  | @snoc r u v w i j k l m n p e ok ih =>
    have small := p.lift (by omega)
    have cu : col t c j = u := by unfold col; split <;> omega
    have bd := p.vertical
    have er : row a b i = r := by
      unfold span at hi bd
      unfold row at endrow ⊢
      cases e <;> split at endrow <;> split <;> omega
    have clear : ¬obstacles t M a b c i j := by
      rintro ⟨pos,mem⟩
      rw [cu,er] at mem
      exact (ok.resolve_left (by omega)) mem
    have path := ih er.symm (by omega) (by omega) (by omega)
    cases e
    · exact .east path clear
    · exact .north path clear
    · omega

theorem Walk.via (p : Walk s t M a c b d i j 0) (endrow : span a b = i) (hj : 2*j ≤ t) :
    Via t M a c b d := by
  subst i
  have := p.lift (by omega)
  exact ⟨j,hj,by omega,p.trailAux b (by unfold span row; split <;> omega) (le_refl _) hj rfl⟩
end Cylinder.Graph
