module

public import QatlibQuantumCircuits.Papers.Hopps25.Assignment

/-!
# Decoding and encoding the full parity trace
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V H : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {s : Bool} {B A : Mat V} {ts : Assignment V} {ls : Layers V}

omit [DecidableEq V] in
theorem Valid.decode (hv : Valid G s B A ts) : ∃ ls, Mirrors ts ls := by
  induction ts generalizing A with
  | nil => exact ⟨[],.nil⟩
  | cons t ts ih =>
    obtain ⟨hs,_,_,ht⟩ := (show Supported G t.1 ∧ _ from hv)
    obtain ⟨gs,hg⟩ := hs.list
    obtain ⟨ls,hl⟩ := ih ht
    exact ⟨gs::ls,.cons hg hl⟩

def write : Mat V → Layers V → Assignment V
  | _, [] => []
  | M, gs::rest =>
    let N := circuitParity gs * M
    (encodeLayer gs,N) :: write N rest

theorem Legal.encode (hl : Legal G s ls) (hf : circuitParity ls.flatten * A = B) :
    Valid G s B A (write A ls) ∧ Mirrors (write A ls) ls := by
  induction ls generalizing A with
  | nil =>
    exact ⟨by simpa [write,Valid,circuitParity] using hf,.nil⟩
  | cons gs ls ih =>
    obtain ⟨⟨ho,hg⟩,hl⟩ := (legal_cons ..).mp hl
    rw [List.flatten_cons,circuitParity_append,mul_assoc] at hf
    obtain ⟨hv,hm⟩ := ih hl hf
    have hc := ho.2.1
    have he := hc.represents
    exact ⟨⟨(he.domain _).mpr hg,(he.cards s).mpr ho,(he.transition hc).mpr rfl,hv⟩,.cons he hm⟩

theorem Mirrors.read (hm : Mirrors ts ls) (hv : Valid G s B A ts) :
    Legal G s ls ∧ circuitParity ls.flatten * A = B ∧
      ∀ r, Seen A ts r ↔ Visits A ls.flatten r := by
  induction hm generalizing A with
  | nil =>
    exact ⟨by simp [Legal], by simpa [Valid,circuitParity] using hv,by simp [Seen]⟩
  | @cons t gs ts ls hr _ ih =>
    obtain ⟨hd,hc,ht,hv⟩ := (show Supported G t.1 ∧ _ from hv)
    have ho := (hr.cards _).mp hc
    have hx := (hr.transition ho.2.1).mp ht
    obtain ⟨hl,hf,hs⟩ := ih hv
    refine ⟨(legal_cons ..).mpr ⟨⟨ho,(hr.domain G).mp hd⟩,hl⟩,?_,
      boundary_step ho.2.1 A t hx ts ls hs⟩
    rwa [List.flatten_cons,circuitParity_append,mul_assoc,← hx]

omit [Fintype V] [DecidableEq V] in
theorem Legal.flatten_edges (hl : Legal G s ls) :
    ∀ g ∈ ls.flatten, G.Adj g.control g.target := by
  intro g hg
  obtain ⟨gs,ha,hb⟩ := List.mem_flatten.mp hg
  exact (hl gs ha).2 g hb

theorem Model.decode {J : Job V H} (h : Model J s ts) :
    ∃ ls, Mirrors ts ls ∧ Solution J s ls := by
  obtain ⟨ls,hm⟩ := h.1.decode
  obtain ⟨hl,hf,hs⟩ := hm.read h.1
  exact ⟨ls,hm,hl,hl.flatten_edges,hf,fun p hp => (hs _).mp (h.2 p hp)⟩

theorem Solution.encode {J : Job V H} (h : Solution J s ls) :
    Model J s (write J.start ls) ∧ Mirrors (write J.start ls) ls := by
  obtain ⟨hv,hm⟩ := h.1.encode h.2.2.1
  exact ⟨⟨hv,fun p hp => ((hm.read hv).2.2 _).mpr (h.2.2.2 p hp)⟩,hm⟩

theorem horizon_iff (J : Job V H) (s : Bool) (K c : ℕ) :
    (∃ ts, Model J s ts ∧ ts.length = K ∧ count ts = c) ↔
    ∃ ls, Solution J s ls ∧ ls.length = K ∧ ls.flatten.length = c := by
  constructor
  · rintro ⟨ts,h,rfl,rfl⟩
    obtain ⟨ls,hm,hs⟩ := h.decode
    exact ⟨ls,hs,hm.cost.1.symm,hm.cost.2.symm⟩
  · rintro ⟨ls,h,rfl,rfl⟩
    exact ⟨_,h.encode.1,h.encode.2.cost⟩

end QatlibQuantumCircuits.Hopps25
