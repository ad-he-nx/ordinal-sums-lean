module

public import ApplyRows

@[expose] public section

/-! Associate the checked packets with exactly the labelled leaves of
the prefix tree. The check is linear in the list of keys. -/
namespace Aigner.Runs.Scores
open Prefix
open scoped Classical

abbrev Key := Masks × ℕ × ℕ

def Packet.key (c : Packet) : Key := (c.d, c.q, c.h)

def keys : ℕ → Masks → Plan → List Key
  | 0, _, _ => []
  | _+1, _, .common => []
  | _+1, d, .score l => [(d,l.q,l.horizon)]
  | f+1, d, .fork bs => bs.flatMap (fun p => keys f (d++[p.1]) p.2)

lemma mem_keys {s d : Masks} {b : Plan} {l : Label} {f : ℕ}
    (c : verify f s b) (sc : Scored s b d l) : (d,l.q,l.horizon) ∈ keys f s b := by
  induction f generalizing s b with
  | zero => simp [verify] at c
  | succ f ih =>
    cases sc with
    | here => simp [keys]
    | @descend s bs m u d l mem child =>
      simp only [verify,Bool.and_eq_true,List.all_eq_true] at c
      rw [keys,List.mem_flatMap]
      exact ⟨(m,u),mem,ih (c.2 (m,u) mem) child⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem tree_ok : verify 8 [0,0,1] tree = true := by decide +kernel

theorem find_packet {cs : List Packet} {d : Masks} {l : Label}
    (align : cs.map Packet.key = keys 8 [0,0,1] tree) (check : cs.all Packet.verify)
    (s : Scored [0,0,1] tree d l) :
    ∃ c ∈ cs, c.d = d ∧ c.q = l.q ∧ c.h = l.horizon ∧ c.verify = true := by
  have mem := mem_keys tree_ok s
  rw [← align] at mem
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
  simp only [Packet.key,Prod.mk.injEq] at eq
  exact ⟨c,hc,eq.1,eq.2.1,eq.2.2,List.all_eq_true.mp check c hc⟩

theorem exists_packet {P : Type} [Fintype P] [PartialOrder P] {x y z : P}
    {idx : P → ℕ} (lc : Tails.RankLC P) (a : Early x y z idx) (o : Opening x y z)
    (b : AtMost P (1/3)) (pos : 0 < t x y z) (pad : ∃ v, 10 ≤ idx v)
    {cs : List Packet} (align : cs.map Packet.key = keys 8 [0,0,1] tree)
    (check : cs.all Packet.verify) :
    ∃ c ∈ cs, Realizes idx c.d ∧
      avg (combine x y z idx c.d.length c.q c.weights) ≤ 0 := by
  obtain ⟨d,l,sc,_,hd,ex⟩ := a.reaches_score o b pos pad
  obtain ⟨c,hc,rfl,eq,_,ck⟩ := find_packet align check sc
  rw [← eq] at ex
  exact ⟨c,hc,hd,(Packet.weighted x y z hd (c:=c) ck).nonpos lc a o hd ex⟩

end Aigner.Runs.Scores
