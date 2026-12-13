import Fujii.TangencyMeshPrimeCore

/-! A checkpointed integer sweep certifies every row and both ends of each strip. -/
open Fujii.SharpnessHardySigns (Gaussian point plus mulDiv mulDiv_error)
open Complex
namespace Fujii.Tangency.MeshPrimes

def advance (rs : List Seed) (vs : List Gaussian) : List Gaussian :=
  List.zipWith (fun r v ↦ mulDiv r.rotor v scale) rs vs

def live (rs : List Seed) (j : ℕ) : List Gaussian := rs.map fun r ↦ orbit r j

theorem advance_live (rs : List Seed) (j : ℕ) : advance rs (live rs j) = live rs (j+1) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (List.cons (mulDiv r.rotor (orbit r j) scale)) ih

def total : List Gaussian → Gaussian
  | [] => (0,0)
  | x::xs => plus x (total xs)

/-- Round each coordinate of the sum down once to the decimal unit. -/
def output (vs : List Gaussian) : Gaussian := mulDiv (total vs) (10^24,0) scale

theorem output_error (vs : List Gaussian) : ‖point (total vs) scale - point (output vs) (10^24)‖ ≤ 2/10^24 := by
  have h := mulDiv_error (total vs) (10^24,0) scale_pos (by norm_num : 0 < (10:ℤ)^24)
  have h1 : point (10^24,0) (10^24) = 1 := by apply Complex.ext <;> norm_num [point]
  rw [h1,mul_one] at h
  simpa only [output,Int.cast_pow,Int.cast_ofNat] using h

/-- Compare all displayed integer pairs, then compare all 96 outgoing prime states. -/
def checkRows (rs : List Seed) (last : List Gaussian) : List Gaussian → List Gaussian → Bool
  | vs, [] => decide (last = vs)
  | vs, c::cs => decide (c = output vs) && checkRows rs last (advance rs vs) cs

theorem checkRows_sound (rs : List Seed) (last cs : List Gaussian) (j : ℕ)
    (h : checkRows rs last (live rs j) cs = true) :
    last = live rs (j+cs.length) ∧ ∀ m, m < cs.length → cs[m]! = output (live rs (j+m)) := by
  induction cs generalizing j with
  | nil => simpa [checkRows] using h
  | cons c cs ih =>
    simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,advance_live] at h
    obtain ⟨hend,hrow⟩ := ih (j+1) h.2
    constructor
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hend
    · intro m hm
      cases m with
      | zero => simpa using h.1
      | succ n =>
        rw [List.getElem!_cons_succ]
        simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hrow n (by simpa using hm)

/-- Strip `k` has 32 entries at `32*k,...,32*k+31`. Its last state starts strip `k+1`. -/
def verifyStrip (rs : List Seed) (a : Array (List Gaussian)) (t : Array (Array Gaussian)) (k : ℕ) : Bool :=
  decide (k+1 < a.size ∧ k < t.size ∧ t[k]!.size = 32) && checkRows rs a[k+1]! a[k]! t[k]!.toList

theorem verifyStrip_sound {rs : List Seed} {a : Array (List Gaussian)} {t : Array (Array Gaussian)}
    {k : ℕ} (ha : a[k]! = live rs (32*k)) (hv : verifyStrip rs a t k = true) :
    a[k+1]! = live rs (32*(k+1)) ∧ ∀ m, m < 32 → (t[k]!)[m]! = output (live rs (32*k+m)) := by
  simp only [verifyStrip,Bool.and_eq_true,decide_eq_true_eq,ha] at hv
  obtain ⟨⟨_,_,hlen⟩,hc⟩ := hv
  have hh := checkRows_sound rs a[k+1]! t[k]!.toList (32*k) hc
  simp only [Array.length_toList,Array.getElem!_toList,hlen] at hh
  simpa only [Nat.mul_add,Nat.mul_one] using hh

/-- Passing all 48 finite checks fixes the row order at every positive head node. -/
theorem head_lookup {rs : List Seed} {a : Array (List Gaussian)} {t : Array (Array Gaussian)}
    (h₀ : a[0]! = rs.map (fun r ↦ initial r.prime)) (hs : ∀ k : Fin 48, verifyStrip rs a t k = true)
    (j : ℕ) (hj : j < 1536) : (t[j/32]!)[j%32]! = output (live rs j) := by
  have anchors_ok : ∀ k, k ≤ 48 → a[k]! = live rs (32*k) := by
    intro k
    induction k with
    | zero => intro _; simpa [live,orbit] using h₀
    | succ k ih => intro h; exact (verifyStrip_sound (ih (by omega)) (hs ⟨k, by omega⟩)).1
  have hk : j/32 < 48 := by omega
  have he := (verifyStrip_sound (anchors_ok (j/32) hk.le) (hs ⟨j/32,hk⟩)).2 (j%32) (by omega)
  simpa only [Nat.div_add_mod] using he

private theorem point_plus (x y : Gaussian) : point (plus x y) scale = point x scale + point y scale := by
  apply Complex.ext <;> simp [point,plus,add_div]

/-- Norm error of the integer sum, including every signed term in list order. -/
theorem total_live_error (rs : List Seed) (j : ℕ)
    (h : ∀ r ∈ rs, r.prime ∈ Certificate.primes ∧ LogOK r.prime r.logNum ∧ rotorCheck r = true) :
    ‖(rs.map (fun r ↦ term r.prime j)).sum - point (total (live rs j)) scale‖ ≤ rs.length*termBudget j := by
  induction rs with
  | nil => simp [live,total,point]; rfl
  | cons r rs ih =>
    obtain ⟨hp,hl,hc⟩ := h r List.mem_cons_self
    have hr := orbit_error hp hl hc j
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [live,List.map_cons,List.sum_cons,total,point_plus,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add hr ht).trans_eq (by ring))

end Fujii.Tangency.MeshPrimes
