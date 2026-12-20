import Model
namespace Cylinder
/-- From the seam outwards, odds, the two smallest evens, then large evens
in descending order. The order of 0 and 2 depends on parity. -/
def perm (b i : ℕ) :=
  if i < b/2 then 2*i+1
  else if i = b/2 then 2 - 2*(b%2)
  else if i = b/2+1 then 2*(b%2)
  else 2*(b-i)+2

variable {b i j : ℕ}

theorem perm_zero (hb : 6 ≤ b) : perm b 0 = 1 := by
  unfold perm
  split <;> omega

theorem perm_last (hb : 6 ≤ b) (hi : i+1 = b) : perm b i = 4 := by
  unfold perm
  split_ifs <;> omega

theorem perm_lt (hb : 6 ≤ b) (hi : i < b) : perm b i < b := by
  unfold perm
  split_ifs <;> omega

theorem perm_ne (_hb : 6 ≤ b) (hi : i < b) (hj : j < b) (ne : i ≠ j) :
    perm b i ≠ perm b j := by
  unfold perm
  split_ifs <;> omega

theorem perm_step (hb : 6 ≤ b) (hi : i < b) (hj : j < b)
    (adj : i+1 = j ∨ j+1 = i) : Gap b 2 (perm b i) (perm b j) := by
  unfold Gap perm
  split_ifs <;> omega
end Cylinder
