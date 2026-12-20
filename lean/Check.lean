import Main
namespace Cylinder.Cert
abbrev Pt := ℕ × ℕ

def hit (t mask a c : ℕ) := (mask / 2^(a*t+c)) % 2

def clear (t mask a b c i j : ℕ) : Bool :=
  i+j == 0 || hit t mask (row a b i) (col t c j) == 0

/-- Read steps from the destination backwards. -/
def route (t mask a b c : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
| 0, i, j, _ => i+j == 0
| fuel+1, i, j, u =>
  if u % 2 = 0 then
    0 < i && clear t mask a b c (i-1) j && route t mask a b c fuel (i-1) j (u/2)
  else
    0 < j && clear t mask a b c i (j-1) && route t mask a b c fuel i (j-1) (u/2)

def directed (t mask : ℕ) (p q : Pt) (code : ℕ) : Bool :=
  let w := if p.2 ≤ q.2 then q.2-p.2 else q.2+t-p.2
  2*w ≤ t && (p.2+w == q.2 || p.2+w == q.2+t) &&
    route t mask p.1 q.1 p.2 (span p.1 q.1 + w) (span p.1 q.1) w code

def pair (t mask : ℕ) (p q : Pt) (u : ℕ) : Bool :=
  (p.1 != q.1 || p.2 != q.2) &&
    if u%2 = 0 then directed t mask p q (u/2) else directed t mask q p (u/2)

def across (t mask : ℕ) (p : Pt) : List Pt → List ℕ → Bool
| [], [] => true
| q::qs, u::us => pair t mask p q u && across t mask p qs us
| _, _ => false

def audit (t mask : ℕ) : ℕ → List Pt → List (List ℕ) → Bool
| _, [], [] => true
| i, p::ps, us::vs =>
  (p.1 ≤ i/3 && p.2 < t && hit t mask p.1 p.2 == 1) &&
    across t mask p ps us && audit t mask (i+1) ps vs
| _, _, _ => false

def check (t mask : ℕ) (ps : List Pt) (paths : List (List ℕ)) : Bool :=
  ps.length == 2*t && audit t mask 0 ps paths

variable {t mask a b c i j fuel u : ℕ} {M : Board} {p q : Pt} {ps : List Pt}
    {us : List ℕ} {vs : List (List ℕ)}
def Covers (t mask : ℕ) (M : Board) : Prop :=
  ∀ ⦃x y⦄, (x,y) ∈ M → hit t mask x y = 1

theorem clear_sound (h : Covers t mask M) (ok : clear t mask a b c i j) :
    ¬obstacles t M a b c i j := by
  rintro ⟨pos,mem⟩
  simp [clear, h mem] at ok
  omega

theorem route_sound (h : Covers t mask M) (ok : route t mask a b c fuel i j u) :
    Trail (obstacles t M a b c) i j := by
  induction fuel generalizing i j u with
  | zero =>
    simp [route] at ok
    obtain ⟨rfl,rfl⟩ := ok
    exact .start
  | succ f ih =>
    rw [route] at ok
    split at ok <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    · obtain ⟨⟨lt,r⟩,s⟩ := ok
      have := Trail.east (ih s) (clear_sound h r)
      rwa [Nat.sub_add_cancel lt] at this
    · obtain ⟨⟨lt,r⟩,s⟩ := ok
      have := Trail.north (ih s) (clear_sound h r)
      rwa [Nat.sub_add_cancel lt] at this

theorem directed_sound (h : Covers t mask M) (ok : directed t mask p q u) :
    Via t M p.1 p.2 q.1 q.2 := by
  simp only [directed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  exact ⟨_,ok.1.1,ok.1.2,route_sound h ok.2⟩

def Linked (t : ℕ) (M : Board) (p q : Pt) : Prop :=
  Via t M p.1 p.2 q.1 q.2 ∨ Via t M q.1 q.2 p.1 p.2

theorem pair_sound (h : Covers t mask M) (ok : pair t mask p q u) :
    p ≠ q ∧ Linked t M p q := by
  simp only [pair,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
  obtain ⟨ne,e⟩ := ok
  refine ⟨by rintro rfl; simp at ne, ?_⟩
  split at e
  · exact .inl (directed_sound h e)
  · exact .inr (directed_sound h e)

theorem across_sound (h : Covers t mask M) (ok : across t mask p ps us) :
    ∀ q ∈ ps, p ≠ q ∧ Linked t M p q := by
  induction ps generalizing us with
  | nil => simp
  | cons x xs ih =>
    cases us with
    | nil => simp [across] at ok
    | cons u us =>
      simp only [across,Bool.and_eq_true] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · exact pair_sound h ok.1
      exact ih ok.2 _ m

theorem checked_cells (ok : audit t mask i ps vs) :
    ∀ k (hk : k < ps.length), ps[k].1 ≤ (i+k)/3 ∧ ps[k].2 < t ∧
      hit t mask ps[k].1 ps[k].2 = 1 := by
  induction ps generalizing i vs with
  | nil => simp
  | cons p ps ih =>
    cases vs with
    | nil => simp [audit] at ok
    | cons us vs =>
      simp only [audit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      intro k hk
      cases k with
      | zero => exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2⟩
      | succ k =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih ok.2 k (by simpa using hk)

theorem checked_pairs (h : Covers t mask M) (ok : audit t mask i ps vs) :
    ps.Nodup ∧ ∀ p ∈ ps, ∀ q ∈ ps, Linked t M p q := by
  induction ps generalizing i vs with
  | nil => simp
  | cons x xs ih =>
    cases vs with
    | nil => simp [audit] at ok
    | cons us vs =>
      simp only [audit,Bool.and_eq_true] at ok
      obtain ⟨dup,links⟩ := ih ok.2
      have first := across_sound h ok.1.2
      refine ⟨List.nodup_cons.mpr ⟨fun mem => (first x mem).1 rfl,dup⟩,?_⟩
      intro p hp q hq
      rcases List.mem_cons.mp hp with rfl|y <;> rcases List.mem_cons.mp hq with rfl|z
      · exact .inl ⟨0,by omega,.inl rfl,by simp [span]; exact .start⟩
      · exact (first q z).2
      · exact Or.symm (first p y).2
      · exact links p y q z

theorem sound (ok : check t mask ps vs) (s : ℕ) : Exact s t (min (3*s) (2*t)) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨len,valid⟩ := ok
  let L := ps.take (3*s)
  have info : ∀ p ∈ L, p.1 < s ∧ p.2 < t ∧ hit t mask p.1 p.2 = 1 := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hp
    unfold L at *
    rw [List.getElem_take]
    rw [List.length_take] at hk
    have cell := checked_cells valid k (by omega)
    exact ⟨by omega,cell.2⟩
  have cv : Covers t mask L.toFinset := by
    intro x y mem
    exact (info _ (List.mem_toFinset.mp mem)).2.2
  obtain ⟨nd,links⟩ := checked_pairs cv valid
  refine ⟨fun _ => upper, L.toFinset, ?_, ?_, ?_⟩
  · intro x y mem
    have hp := info _ (List.mem_toFinset.mp mem)
    exact ⟨hp.1,hp.2.1⟩
  · intro x y v w m n
    exact links (x,y) (List.mem_of_mem_take (List.mem_toFinset.mp m))
      (v,w) (List.mem_of_mem_take (List.mem_toFinset.mp n))
  · rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup nd),List.length_take,len]
end Cylinder.Cert
