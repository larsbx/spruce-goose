/-!
# The runtime of the Goose subset `tools/goose2lean.py` translates

Trusted, with the translator: these definitions are what an index, an indexed
update and an abort mean. Goose aborts the program on an index outside
`0 ≤ i < len`; here that is `none`, as is a failed `assert`.
-/

namespace GooseRt

/-- `a[i]`. -/
def idx {α : Type} (a : List α) (i : Int) : Option α :=
  if 0 ≤ i then a[i.toNat]? else none

/-- `a[i] = v`. -/
def setAt {α : Type} (a : List α) (i : Int) (v : α) : Option (List α) :=
  if 0 ≤ i ∧ i < a.length then some (a.set i.toNat v) else none

end GooseRt
