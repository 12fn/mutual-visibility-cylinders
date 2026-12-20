import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

namespace Cylinder

/-- The last cell may be occupied. The start is excluded from B in applications. -/
inductive Trail (B : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
| start : Trail B 0 0
| east {i j} : Trail B i j → ¬ B i j → Trail B (i+1) j
| north {i j} : Trail B i j → ¬ B i j → Trail B i (j+1)

variable {B : ℕ → ℕ → Prop} {x y : ℕ}

theorem Trail.straightX (h : Trail B x 0) : ∀ i < x, ¬ B i 0 := by
  induction x with
  | zero => omega
  | succ x ih =>
    cases h with
    | east path ok =>
      intro i hi
      by_cases e : i = x
      · exact e.symm ▸ ok
      · exact ih path i (by omega)

theorem Trail.straightY (h : Trail B 0 y) : ∀ j < y, ¬ B 0 j := by
  induction y with
  | zero => omega
  | succ y ih =>
    cases h with
    | north path ok =>
      intro j hj
      by_cases e : j = y
      · exact e.symm ▸ ok
      · exact ih path j (by omega)

def Apart (a b : ℕ) : Prop := a+2 ≤ b ∨ b+2 ≤ a

def Sparse (B : ℕ → ℕ → Prop) : Prop :=
  ∀ {i j k l}, B i j → B k l → i ≠ k ∨ j ≠ l → Apart i k ∨ Apart j l

def Shadow (B : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ p r, B p 0 ∧ B r y ∧ p + 2*y ≤ r ∧ r < x

theorem blocked {x y : ℕ} (orig : ¬ B 0 0) (sep : Sparse B) (bad : ¬ Trail B x y) :
    Shadow B x y ∨ Shadow (fun i j => B j i) y x := by
  match x, y with
  | 0, 0 => exact (bad .start).elim
  | x+1, 0 =>
    by_cases b : B x 0
    · exact .inl ⟨x,x,b,b,by omega,by omega⟩
    rcases blocked orig sep (x := x) (y := 0) (fun h => bad (.east h b)) with
       ⟨p,r,h,k,a,d⟩ | ⟨p,r,h,k,a,d⟩
    · exact .inl ⟨p,r,h,k,a,by omega⟩
    · omega
  | 0, y+1 =>
    by_cases b : B 0 y
    · exact .inr ⟨y,y,b,b,by omega,by omega⟩
    rcases blocked orig sep (x := 0) (y := y) (fun h => bad (.north h b)) with
       ⟨p,r,h,k,a,d⟩ | ⟨p,r,h,k,a,d⟩
    · omega
    · exact .inr ⟨p,r,h,k,a,by omega⟩
  | x+1, y+1 =>
    have left : B x (y+1) ∨ Shadow B x (y+1) ∨ Shadow (fun i j => B j i) (y+1) x := by
      by_cases b : B x (y+1)
      · exact .inl b
      exact .inr (blocked orig sep fun h => bad (.east h b))
    have down : B (x+1) y ∨ Shadow B (x+1) y ∨ Shadow (fun i j => B j i) y (x+1) := by
      by_cases b : B (x+1) y
      · exact .inl b
      exact .inr (blocked orig sep fun h => bad (.north h b))
    rcases left with a | ⟨p,r,h,k,e,d⟩ | ⟨p,r,h,k,e,d⟩
    · rcases down with b | ⟨q,s,u,v,f,g⟩ | ⟨q,s,u,v,f,g⟩
      · have := sep a b (by omega)
        unfold Apart at this
        omega
      · have := sep a v (by omega)
        unfold Apart at this
        exact .inl ⟨q,x,u,a,by omega,by omega⟩
      · exact .inr ⟨q,s,u,v,f,by omega⟩
    · exact .inl ⟨p,r,h,k,e,by omega⟩
    · rcases down with b | ⟨q,s,u,v,f,g⟩ | ⟨q,s,u,v,f,g⟩
      · have := sep k b (by omega)
        unfold Apart at this
        exact .inr ⟨p,y,h,b,by omega,by omega⟩
      · have hp : p ≠ 0 := by rintro rfl; exact orig h
        have hq : q ≠ 0 := by rintro rfl; exact orig u
        omega
      · exact .inr ⟨q,s,u,v,f,by omega⟩
termination_by x+y

end Cylinder
