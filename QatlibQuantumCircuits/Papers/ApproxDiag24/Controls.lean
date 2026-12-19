module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Characters

/-!
# Words of control wires for a fixed target

The cumulative mask is the XOR of the coordinate vectors. These lists
record transitions rather than whole vertices of the Boolean cube.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*}

def supported (l : List V) (r : Mask V) : Prop := ∀ i ∉ l, r i = 0

theorem add_self_mask (r : Mask V) : r + r = 0 := by
  funext i
  exact (show ∀ a : ZMod 2, a+a=0 by decide) (r i)

theorem cancel_mask (r s : Mask V) : r+s+s = r := by rw [add_assoc,add_self_mask,add_zero]

variable [DecidableEq V]

def atom (i : V) : Mask V := Pi.single i 1

@[simp] theorem atom_self (i : V) : atom i i = 1 := by simp [atom]

theorem atom_other {i j : V} (h : j ≠ i) : atom i j = 0 := by simp [atom,h]

def delta (l : List V) : Mask V := (l.map atom).sum

@[simp] theorem delta_nil : delta ([] : List V) = 0 := rfl

@[simp] theorem delta_one (i : V) : delta [i] = atom i := by simp [delta]

@[simp] theorem delta_cons (i : V) (l : List V) : delta (i::l) = atom i + delta l := rfl

@[simp] theorem delta_append (l k : List V) : delta (l++k) = delta l + delta k := by
  simp [delta]

@[simp] theorem delta_reverse (l : List V) : delta l.reverse = delta l := by
  simp [delta,List.map_reverse]

theorem delta_off {i : V} {l : List V} (h : i ∉ l) : delta l i = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hne,hn⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [delta_cons,Pi.add_apply,atom_other hne,ih hn,zero_add]

def Reaches (xs : List V) (r : Mask V) : Prop :=
  ∃ l k, xs = l++k ∧ delta l = r

theorem Reaches.extend {xs : List V} {r : Mask V} (h : Reaches xs r) (ys : List V) :
    Reaches (xs++ys) r := by
  obtain ⟨l,k,rfl,he⟩ := h
  exact ⟨l,k++ys,List.append_assoc ..,he⟩

theorem supported_tail {i : V} {us : List V} {r : Mask V}
    (h : supported (i::us) r) (hr : r i = 0) : supported us r := by
  intro j hj
  by_cases he : j=i
  · rwa [he]
  · exact h j (by simp [he,hj])

theorem clear_support {i : V} {us : List V} {r : Mask V}
    (h : supported (i::us) r) (hr : r i = 1) : supported us (r+atom i) := by
  apply supported_tail (i := i)
  · intro j hj
    have he := (not_or.mp (mt List.mem_cons.mpr hj)).1
    rw [Pi.add_apply,h j hj,atom_other he,zero_add]
  · rw [Pi.add_apply,hr,atom_self]
    decide

end QatlibQuantumCircuits.ApproxDiag24
