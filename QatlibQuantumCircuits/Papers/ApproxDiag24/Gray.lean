module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Controls

/-!
# Reflected transitions and closure of the parity walk

No entry is required for a zero-dimensional subcube.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*}

def gray : List V → List V
  | [] => []
  | i::l => gray l ++ [i] ++ (gray l).reverse

def cycle : List V → List V
  | [] => []
  | i::l => gray (i::l) ++ [i]

theorem gray_controls {i : V} {l : List V} : i ∈ gray l ↔ i ∈ l := by
  induction l with
  | nil => simp [gray]
  | cons j l ih => simp [gray,ih]; tauto

theorem cycle_controls {i : V} {l : List V} : i ∈ cycle l ↔ i ∈ l := by
  cases l with
  | nil => simp [cycle]
  | cons j l => simp [cycle,gray_controls]; tauto

theorem gray_length (l : List V) : (gray l).length + 1 = 2^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gray,List.length_append,List.length_append,List.length_reverse,List.length_singleton,
      List.length_cons,pow_succ]
    omega

theorem cycle_length (i : V) (l : List V) : (cycle (i::l)).length = 2^(l.length+1) := by
  rw [cycle,List.length_append,List.length_singleton,gray_length,List.length_cons]

variable [DecidableEq V]

theorem cross (l k : List V) (i : V) :
    delta (l ++ k ++ [i] ++ k.reverse) = delta l + atom i := by
  simp only [delta_append,delta_reverse,delta_one]
  rw [add_right_comm _ (atom i),cancel_mask]

theorem gray_last (i : V) (l : List V) : delta (gray (i::l)) = atom i := by
  simpa [gray] using cross [] (gray l) i

theorem closed (l : List V) : delta (cycle l) = 0 := by
  cases l with
  | nil => rfl
  | cons i l => rw [cycle,delta_append,delta_one,gray_last,add_self_mask]

theorem gray_reaches {l : List V} {r : Mask V} (h : supported l r) :
    Reaches (gray l) r := by
  induction l generalizing r with
  | nil => exact ⟨[],[],rfl,by funext i; exact (h _ (by simp)).symm⟩
  | cons i l ih =>
    rw [gray]
    rcases binary (r i) with hr|hr
    · exact ((ih (supported_tail h hr)).extend _).extend _
    · obtain ⟨a,b,he,hb⟩ := ih (clear_support h hr)
      rw [he,List.reverse_append,← List.append_assoc]
      exact ⟨_,_,rfl,by rw [cross,hb,cancel_mask]⟩

theorem cycle_reaches {l : List V} {r : Mask V} (h : supported l r) :
    Reaches (cycle l) r := by
  cases l with
  | nil => exact gray_reaches h
  | cons i l => exact (gray_reaches h).extend [i]

end QatlibQuantumCircuits.ApproxDiag24
