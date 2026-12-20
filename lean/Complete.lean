import Small
namespace Cylinder
open Cert

/-- Korže–Vesel, Conjecture 2.6 (unwrapped shortest paths). -/
theorem conjecture (s t : ℕ) (ht : 12 ≤ t) : Exact s t (min (3*s) (2*t)) := by
  by_cases h : 18 ≤ t
  · exact remaining s t h
  have : t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 := by omega
  rcases this with e|e|e|e|e|e <;> subst t
  · exact small12 s
  · exact small13 s
  · exact small14 s
  · exact small15 s
  · exact small16 s
  · exact small17 s

#print axioms conjecture
end Cylinder
