import Grid
namespace Cylinder

abbrev Board := Finset (ℕ × ℕ)

def Inside (s t : ℕ) (M : Board) : Prop :=
  ∀ ⦃a c⦄, (a,c) ∈ M → a < s ∧ c < t

def row (a b i : ℕ) := if a ≤ b then a+i else a-i
def col (t c j : ℕ) := if c+j < t then c+j else c+j-t
def span (a b : ℕ) := a-b+(b-a)

def obstacles (t : ℕ) (M : Board) (a b c : ℕ) (i j : ℕ) : Prop :=
  0 < i+j ∧ (row a b i, col t c j) ∈ M

/-- The column coordinate increases in the unwrapped arc. -/
def Via (t : ℕ) (M : Board) (a c b d : ℕ) : Prop :=
  ∃ w, 2*w ≤ t ∧ (c+w = d ∨ c+w = d+t) ∧
    Trail (obstacles t M a b c) (span a b) w

def Mutual (t : ℕ) (M : Board) : Prop :=
  ∀ ⦃a c b d⦄, (a,c) ∈ M → (b,d) ∈ M → Via t M a c b d ∨ Via t M b d a c

def Exact (s t n : ℕ) : Prop :=
  (∀ M, Inside s t M → Mutual t M → M.card ≤ n) ∧
  ∃ M, Inside s t M ∧ Mutual t M ∧ M.card = n

/-- Cyclic gaps in either direction are at least k. -/
def Gap (t k c d : ℕ) : Prop :=
  (c+k ≤ d ∧ d+k ≤ c+t) ∨ (d+k ≤ c ∧ c+k ≤ d+t)

theorem Gap.symm {t k c d} (h : Gap t k c d) : Gap t k d c := Or.symm h

structure Safe (t k m : ℕ) (cut : ℕ → ℕ) (M : Board) : Prop where
  large : 2 ≤ k ∧ t < 4*k
  same : ∀ ⦃a c d⦄, (a,c) ∈ M → (a,d) ∈ M → c ≠ d → Gap t k c d
  near : ∀ ⦃a c b d⦄, (a,c) ∈ M → (b,d) ∈ M → b = a+1 → Gap t 2 c d
  bounds : ∀ c, m ≤ cut c ∧ cut c ≤ m+1
  repeatCol : ∀ ⦃a b c⦄, (a,c) ∈ M → (b,c) ∈ M → a < b → a < cut c ∧ cut c ≤ b

variable {s t k m : ℕ} {cut : ℕ → ℕ} {M : Board} {a b c d w : ℕ}

theorem along {i j g : ℕ} (hc : c < t) (_hw : 2*w ≤ t)
    (hi : i < j) (_hj : j ≤ w) (h : Gap t g (col t c i) (col t c j)) :
    i + g ≤ j := by
  unfold Gap col at h
  split at h <;> split at h <;> omega

theorem diff {i j : ℕ} (hc : c < t) (hw : 2*w ≤ t)
    (hi : i < j) (hj : j ≤ w) : col t c i ≠ col t c j := by
  unfold col
  split <;> split <;> omega

theorem Safe.path (h : Safe t k m cut M) (u : (a,c) ∈ M) (v : (b,d) ∈ M)
    (hc : c < t) (hd : d < t) (hw : 2*w ≤ t) (endc : c+w = d ∨ c+w = d+t) :
    Trail (obstacles t M a b c) (span a b) w := by
  let B := fun i j => i ≤ span a b ∧ j ≤ w ∧ obstacles t M a b c i j
  have orig : ¬ B 0 0 := by simp [B, obstacles]
  have size := h.large
  have sB : Sparse B := by
    rintro i j l n ⟨hi,hj,_,p⟩ ⟨hl,hn,_,q⟩ different
    by_cases ar : Apart i l
    · exact .inl ar
    right
    have r : row a b i = row a b l ∧ j ≠ n ∨
        row a b i + 1 = row a b l ∨ row a b l + 1 = row a b i := by
      unfold Apart at ar
      unfold row
      unfold span at *
      split <;> omega
    have gap : Gap t 2 (col t c j) (col t c n) := by
      rcases r with ⟨e,ne⟩|e|e
      · rw [e] at p
        have de : col t c j ≠ col t c n := by
          rcases lt_or_gt_of_ne ne with f|f
          · exact diff hc hw f hn
          · exact Ne.symm (diff hc hw f hj)
        have := h.same p q de
        unfold Gap at *
        omega
      · exact h.near p q e.symm
      · exact (h.near q p e.symm).symm
    rcases lt_trichotomy j n with f|f|f
    · exact .inl (along hc hw f hn gap)
    · subst n
      unfold Gap at gap
      omega
    · exact .inr (along hc hw f hj gap.symm)
  have c0 : col t c 0 = c := by simp [col, hc]
  have cw : col t c w = d := by unfold col; split <;> omega
  have r0 : row a b 0 = a := by simp [row]
  have re : row a b (span a b) = b := by unfold row span; split <;> omega
  have good : Trail B (span a b) w := by
    by_contra no
    rcases blocked orig sB no with ⟨p,r,⟨_,_,pos,P⟩,⟨_,_,_,R⟩,le,lt⟩ |
      ⟨p,r,⟨_,_,pos,P⟩,⟨_,_,_,R⟩,le,lt⟩
    · rw [c0] at P
      rw [cw] at R
      have l := h.bounds c
      have g := h.bounds d
      have en : w = 0 → c = d := by omega
      by_cases asc : a ≤ b
      · simp only [row, if_pos asc] at P R
        have x := h.repeatCol u P (by omega)
        have y := h.repeatCol R v (by unfold span at lt; omega)
        by_cases z : w = 0
        · rw [en z] at x
          omega
        · omega
      · simp only [row, if_neg asc] at P R
        unfold span at lt
        have x := h.repeatCol P u (by omega)
        have y := h.repeatCol v R (by omega)
        by_cases z : w = 0
        · rw [en z] at x
          omega
        · omega
    · rw [r0] at P
      rw [re] at R
      rw [← c0] at u
      rw [← cw] at v
      have x := along hc hw (show 0 < p by omega) (show p ≤ w by omega)
        (h.same u P (diff hc hw (by omega) (by omega)))
      have y := along hc hw lt (le_refl w) (h.same R v (diff hc hw lt (le_refl w)))
      omega
  suffices ∀ i j, Trail B i j → i ≤ span a b → j ≤ w → Trail (obstacles t M a b c) i j from
    this _ _ good (le_refl _) (le_refl _)
  intro i j path
  induction path with
  | start => exact fun _ _ => .start
  | east _ ok ih =>
    intro x y
    exact .east (ih (by omega) y) fun o => ok ⟨by omega,y,o⟩
  | north _ ok ih =>
    intro x y
    exact .north (ih x (by omega)) fun o => ok ⟨x,by omega,o⟩

theorem Safe.mutual (h : Safe t k m cut M) (ins : Inside s t M) : Mutual t M := by
  intro a c b d u v
  have hc := (ins u).2
  have hd := (ins v).2
  have alt : (∃ w, 2*w ≤ t ∧ (c+w=d ∨ c+w=d+t)) ∨
      (∃ w, 2*w ≤ t ∧ (d+w=c ∨ d+w=c+t)) := by
    by_cases z : c ≤ d
    · by_cases f : 2*(d-c) ≤ t
      · exact .inl ⟨d-c,f,by omega⟩
      · exact .inr ⟨c+t-d,by omega,by omega⟩
    · by_cases f : 2*(c-d) ≤ t
      · exact .inr ⟨c-d,f,by omega⟩
      · exact .inl ⟨d+t-c,by omega,by omega⟩
  rcases alt with ⟨w,f,g⟩|⟨w,f,g⟩
  · exact .inl ⟨w,f,g,h.path u v hc hd f g⟩
  · exact .inr ⟨w,f,g,h.path v u hd hc f g⟩
end Cylinder
