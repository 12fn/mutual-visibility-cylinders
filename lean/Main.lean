import Layout
import Upper
namespace Cylinder
open Finset

def pick (b e f z a j : ℕ) : ℕ :=
  if a < b then
    let i := perm b (b-1-a)
    if j = 0 then i+e else if j = 1 then i+b+e+f else i+2*b+e+f
  else if a < b+z then
    if j = 0 then 2*b+1 else if j = 1 then 0 else b+f
  else if a < 2*b+z then
    let i := b-1-perm b (a-(b+z))
    if j = 0 then i else if j = 1 then i+b+e else i+2*b+e+f
  else b

/-- Skip slot zero of the central row if it is the two-mark row. -/
def slot (b f z n : ℕ) := if f < z ∧ 3*b ≤ n then n+1 else n

def point (b e f z n : ℕ) :=
  let i := slot b f z n
  (i/3, pick b e f z (i/3) (i%3))

variable {s t b e f z n l : ℕ}
structure Params (s b e f z : ℕ) : Prop extends Spec b e f z where
  insertMid : z = if 2*b < s then e else f

theorem Params.info (h : Params s b e f z) (hn : n < min (3*s) (2*(3*b+e+f))) :
    let i := slot b f z n
    i/3 < s ∧ (i/3 = b → z = 1 → i%3 = 0 → f = 1) ∧
    (2*b+z ≤ i/3 → f = 1 ∧ i/3 = 2*b+1 ∧ i%3 = 0) := by
  obtain ⟨⟨_,_,_,_⟩,hz⟩ := h
  dsimp [slot]
  split at hz <;> split <;> omega

theorem Params.placed (h : Params s b e f z) (hn : n < min (3*s) (2*(3*b+e+f))) :
    Placed b e f z (point b e f z n).1 (point b e f z n).2 := by
  have facts := h.info hn
  obtain ⟨⟨_,_,_,_⟩,_⟩ := h
  dsimp [point,pick]
  split
  · apply Placed.first (by omega)
    unfold A
    split_ifs <;> omega
  split
  · apply Placed.middle (by omega) (by omega)
    unfold Mid
    split_ifs <;> omega
  split
  · apply Placed.second (by omega) (by omega)
    unfold D
    split_ifs <;> omega
  exact Placed.last (by omega) (by omega) rfl

theorem Params.unique (h : Params s b e f z) (hn : n < min (3*s) (2*(3*b+e+f)))
    (hl : l < min (3*s) (2*(3*b+e+f))) (eq : point b e f z n = point b e f z l) : n = l := by
  obtain ⟨r,c⟩ := Prod.mk.inj eq
  change slot b f z n / 3 = slot b f z l / 3 at r
  change pick b e f z (slot b f z n / 3) (slot b f z n % 3) =
    pick b e f z (slot b f z l / 3) (slot b f z l % 3) at c
  rw [r] at c
  have a := h.info hn
  have d := h.info hl
  obtain ⟨⟨_,_,_,_⟩,_⟩ := h
  have u : slot b f z n % 3 = slot b f z l % 3 := by
    unfold pick at c
    dsimp only at c
    split_ifs at c <;> omega
  have v : slot b f z n = slot b f z l := by omega
  unfold slot at v
  split_ifs at v <;> omega

theorem Params.exact (h : Params s b e f z) :
    Exact s (3*b+e+f) (min (3*s) (2*(3*b+e+f))) := by
  let N := min (3*s) (2*(3*b+e+f))
  let M := (range N).image (point b e f z)
  have placed : ∀ ⦃a c⦄, (a,c) ∈ M → Placed b e f z a c := by
    intro a c mem
    obtain ⟨i,hi,u⟩ := mem_image.mp mem
    have := h.placed (mem_range.mp hi)
    rw [u] at this
    exact this
  have inside : Inside s (3*b+e+f) M := by
    intro a c mem
    refine ⟨?_,Placed.bound h.toSpec (placed mem)⟩
    obtain ⟨i,hi,u⟩ := mem_image.mp mem
    have : (point b e f z i).1 < s := (h.info (mem_range.mp hi)).1
    rw [u] at this
    exact this
  refine ⟨fun _ => upper, M, inside, (safe_of_placed h.toSpec placed).mutual inside, ?_⟩
  apply Eq.trans (card_image_of_injOn ?_) (card_range N)
  intro n hn l hl eq
  exact h.unique (mem_range.mp hn) (mem_range.mp hl) eq

theorem remaining (s t : ℕ) (ht : 18 ≤ t) : Exact s t (min (3*s) (2*t)) := by
  suffices ∀ b e f, 6 ≤ b → f ≤ e → e ≤ 1 → t = 3*b+e+f →
      Exact s t (min (3*s) (2*t)) by
    exact this (t/3) ((t%3+1)/2) (t%3/2) (by omega) (by omega) (by omega) (by omega)
  rintro b e f hb hf he rfl
  have h : Params s b e f (if 2*b < s then e else f) := by
    constructor
    · split <;> constructor <;> omega
    · rfl
  exact h.exact

#print axioms remaining
end Cylinder
