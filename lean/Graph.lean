import Walk
namespace Cylinder.Graph
variable {s t a b c d i j : ℕ} {M : Board}

theorem realize (ha : a < s) (hb : b < s) (hc : c < t)
    (path : Trail (obstacles t M a b c) i j) (hi : i ≤ span a b) (hj : 2*j ≤ t) :
    Walk s t M a c (row a b i) (col t c j) i j 0 := by
  have rb : ∀ i ≤ span a b, row a b i < s := by
    intro x bound
    unfold span at bound
    unfold row
    split <;> omega
  have cb : ∀ j, 2*j ≤ t → col t c j < t := by
    intro x bound
    unfold col
    split <;> omega
  have free : ∀ {i j}, ¬obstacles t M a b c i j →
      i+j+0 = 0 ∨ (row a b i, col t c j) ∉ M := by
    intro i j h
    by_cases z : i+j = 0
    · exact .inl z
    exact .inr fun mem => h ⟨by omega,mem⟩
  induction path with
  | start => simpa [row,col,hc] using (Walk.nil (M := M) ha hc)
  | @east i j _ ok ih =>
    have adj : row a b i + 1 = row a b (i+1) ∨ row a b (i+1) + 1 = row a b i := by
      unfold span at hi
      unfold row
      split <;> omega
    exact .snoc (ih (by omega) hj) (.vert (rb i (by omega)) (rb _ hi) (cb _ hj) adj) (free ok)
  | @north i j _ ok ih =>
    have adj : col t c j + 1 = col t c (j+1) ∨ col t c j + 1 = col t c (j+1) + t := by
      unfold col
      split_ifs <;> omega
    exact .snoc (ih hi (by omega)) (.cw (rb _ hi) (cb j (by omega)) (cb _ hj) adj) (free ok)

def Visible (s t : ℕ) (M : Board) (a c b d : ℕ) : Prop :=
  ∃ i j k, Walk s t M a c b d i j k ∧
    ∀ l m n, Walk s t ∅ a c b d l m n → i+j+k ≤ l+m+n

theorem realizeVia (ha : a < s) (hb : b < s) (hc : c < t) (hd : d < t)
    (via : Via t M a c b d) :
    ∃ i j k, Walk s t M a c b d i j k ∧ i+j+k = dist t a c b d := by
  obtain ⟨w,hw,eq,path⟩ := via
  have p := realize ha hb hc path (le_refl _) hw
  have r : row a b (span a b) = b := by unfold row span; split <;> omega
  have f : col t c w = d := by unfold col; split <;> omega
  rw [r,f] at p
  exact ⟨_,_,_,p,by unfold dist span; omega⟩

theorem attain (ha : a < s) (hb : b < s) (hc : c < t) (hd : d < t) :
    ∃ i j k, Walk s t ∅ a c b d i j k ∧ i+j+k = dist t a c b d := by
  have blank : ∀ a b c i j, Trail (obstacles t ∅ a b c) i j := by
    intro a b c i j
    induction i with
    | zero =>
      induction j with
      | zero => exact .start
      | succ _ ih => exact .north ih (by simp [obstacles])
    | succ _ ih => exact .east ih (by simp [obstacles])
  by_cases f : ∃ w, 2*w ≤ t ∧ (c+w=d ∨ c+w=d+t)
  · obtain ⟨w,h,e⟩ := f
    exact realizeVia ha hb hc hd ⟨w,h,e,blank _ _ _ _ _⟩
  have g : ∃ w, 2*w ≤ t ∧ (d+w=c ∨ d+w=c+t) := by
    by_cases l : c ≤ d
    · have h : ¬2*(d-c) ≤ t := fun x => f ⟨d-c,x,by omega⟩
      exact ⟨c+t-d,by omega,by omega⟩
    · have h : ¬2*(d+t-c) ≤ t := fun x => f ⟨d+t-c,x,by omega⟩
      exact ⟨c-d,by omega,by omega⟩
  obtain ⟨w,h,e⟩ := g
  obtain ⟨i,j,k,p,eq⟩ := realizeVia hb ha hd hc (M := ∅) ⟨w,h,e,blank _ _ _ _ _⟩
  exact ⟨_,_,_,p.rev,by unfold dist span at *; omega⟩

theorem equivalence (ha : a < s) (hb : b < s) (hc : c < t) (hd : d < t) :
    Visible s t M a c b d ↔ Via t M a c b d ∨ Via t M b d a c := by
  constructor
  · rintro ⟨i,j,k,p,short⟩
    obtain ⟨l,m,n,q,eq⟩ := attain ha hb hc hd
    obtain ⟨r,h,z⟩ := p.straight hc hd ((short _ _ _ q).trans_eq eq)
    rcases z with rfl|rfl
    · exact .inr (p.rev.via (by unfold span at *; omega) (by omega))
    · exact .inl (p.via r (by omega))
  · rintro (f|g)
    · obtain ⟨i,j,k,p,eq⟩ := realizeVia ha hb hc hd f
      exact ⟨_,_,_,p,fun _ _ _ q => eq.le.trans (q.lower hc hd)⟩
    · obtain ⟨i,j,k,p,eq⟩ := realizeVia hb ha hd hc g
      refine ⟨_,_,_,p.rev,?_⟩
      intro l m n q
      have := q.rev.lower hd hc
      omega

def MutualVisibility (s t : ℕ) (M : Board) : Prop :=
  ∀ ⦃a c b d⦄, (a,c) ∈ M → (b,d) ∈ M → Visible s t M a c b d

theorem mutual_iff (ins : Inside s t M) : MutualVisibility s t M ↔ Mutual t M :=
  ⟨fun h _ _ _ _ p q => (equivalence (ins p).1 (ins q).1 (ins p).2 (ins q).2).mp (h p q),
   fun h _ _ _ _ p q => (equivalence (ins p).1 (ins q).1 (ins p).2 (ins q).2).mpr (h p q)⟩

/-- Conjecture 2.6 with literal shortest walks in P_s □ C_t. -/
theorem korze_vesel (s t : ℕ) (ht : 12 ≤ t) :
    (∀ M, Inside s t M → MutualVisibility s t M → M.card ≤ min (3*s) (2*t)) ∧
    ∃ M, Inside s t M ∧ MutualVisibility s t M ∧ M.card = min (3*s) (2*t) := by
  obtain ⟨bound,M,ins,h,card⟩ := conjecture s t ht
  exact ⟨fun _ u v => bound _ u ((mutual_iff u).mp v),M,ins,(mutual_iff ins).mpr h,card⟩

#print axioms korze_vesel
end Cylinder.Graph
