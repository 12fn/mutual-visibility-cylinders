import Model
namespace Cylinder
open Finset
variable {s t a b c d e f : ℕ} {M : Board}

theorem noThree (ins : Inside s t M) (h : Mutual t M)
    (p : (a,d) ∈ M) (q : (b,d) ∈ M) (r : (c,d) ∈ M)
    (l : a < b) (g : b < c) : False := by
  have hd := (ins p).2
  rcases h p r with ⟨w,lw,ew,path⟩|⟨w,lw,ew,path⟩
  · obtain rfl : w = 0 := by omega
    apply path.straightX (b-a) (by unfold span; omega)
    refine ⟨by omega, ?_⟩
    simpa [col, hd, show row a c (b-a) = b by unfold row; split <;> omega] using q
  · obtain rfl : w = 0 := by omega
    apply path.straightX (c-b) (by unfold span; omega)
    refine ⟨by omega, ?_⟩
    simpa [col, hd, show row c a (c-b) = b by unfold row; split <;> omega] using q

theorem noFour (ins : Inside s t M) (h : Mutual t M)
    (p : (a,c) ∈ M) (q : (a,d) ∈ M) (r : (a,e) ∈ M) (z : (a,f) ∈ M)
    (cd : c < d) (de : d < e) (ef : e < f) : False := by
  have hf := (ins z).2
  rcases h p r with ⟨w,lw,ew,path⟩|⟨w,lw,ew,path⟩ <;> simp only [span, Nat.sub_self] at path
  · apply path.straightY (d-c) (by omega)
    refine ⟨by omega, ?_⟩
    simpa [row, show col t c (d-c) = d by unfold col; split <;> omega] using q
  · apply path.straightY (f-e) (by omega)
    refine ⟨by omega, ?_⟩
    simpa [row, show col t e (f-e) = f by unfold col; split <;> omega] using z

theorem upper (ins : Inside s t M) (h : Mutual t M) : M.card ≤ min (3*s) (2*t) := by
  classical
  apply le_min
  · let left := fun a c => ∃ d, (a,d) ∈ M ∧ d < c
    let right := fun a c => ∃ d, (a,d) ∈ M ∧ c < d
    let rank := fun a c => if left a c then (if right a c then 1 else 2) else (0 : ℕ)
    have inc : ∀ {a c d}, (a,c) ∈ M → (a,d) ∈ M → c < d → rank a c < rank a d := by
      intro a c d p q lt
      have l : left a d := ⟨c,p,lt⟩
      have r : right a c := ⟨d,q,lt⟩
      simp only [rank, if_pos l, if_pos r]
      split <;> split <;> try omega
      rename_i x y
      obtain ⟨i,u,il⟩ := x
      obtain ⟨j,v,jl⟩ := y
      exact (noFour ins h u p q v il lt jl).elim
    suffices M.card ≤ ((range 3) ×ˢ (range s)).card by simpa using this
    apply card_le_card_of_injOn (fun p => (rank p.1 p.2,p.1))
    · rintro ⟨a,c⟩ p
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [rank]; split <;> (try split) <;> omega),
        mem_range.mpr (ins p).1⟩
    · rintro ⟨a,c⟩ p ⟨b,d⟩ q e
      obtain ⟨e,rfl⟩ := Prod.mk.inj e
      rcases lt_trichotomy c d with f|rfl|f
      · exact ((inc p q f).ne e).elim
      · rfl
      · exact ((inc q p f).ne e.symm).elim
  · let earlier := fun a c => ∃ b, (b,c) ∈ M ∧ b < a
    let rank := fun a c => if earlier a c then 1 else (0 : ℕ)
    have inc : ∀ {a b c}, (a,c) ∈ M → (b,c) ∈ M → a < b → rank a c < rank b c := by
      intro a b c p q lt
      have l : earlier b c := ⟨a,p,lt⟩
      have r : ¬ earlier a c := by
        rintro ⟨i,u,il⟩
        exact noThree ins h u p q il lt
      simp [rank,l,r]
    suffices M.card ≤ ((range 2) ×ˢ (range t)).card by simpa using this
    apply card_le_card_of_injOn (fun p => (rank p.1 p.2,p.2))
    · rintro ⟨a,c⟩ p
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [rank]; split <;> omega),
        mem_range.mpr (ins p).2⟩
    · rintro ⟨a,c⟩ p ⟨b,d⟩ q e
      obtain ⟨e,rfl⟩ := Prod.mk.inj e
      rcases lt_trichotomy a b with f|rfl|f
      · exact ((inc p q f).ne e).elim
      · rfl
      · exact ((inc q p f).ne e.symm).elim
end Cylinder
