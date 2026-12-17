import H2.Endpoints
namespace H2
set_option maxHeartbeats 3000000
def debt (k : Nat) := if k = 5 then 3030790 else if k = 6 then 2517312
  else if k = 7 then 2153207 else 1881325
def slope := 11535000
def bits (d : Nat) := if d = 35 then 37 else 42
structure Entry where
  D : Nat

def entries : List Entry := [⟨15⟩,⟨20⟩,⟨24⟩,⟨40⟩,⟨52⟩,⟨35⟩]

def Entry.gap (x : Entry) := if x.D = 35 then lthree else ltwo
def Entry.logUp (x : Entry) := match x.D with
  | 15 | 20 | 40 => up 5 1 2
  | 35 => up 5 1 2 + up 7 1 2
  | 52 => up 13 1 3
  | _ => 0
def yCost := 2*(slope + debt 5 - debt 6) / 100000 + 1
def q := 460000
def two (d k : Nat) : Nat :=
  if k = 5 then match d with
    | 20 | 52 => 77*(q/184)
    | 24 | 40 => 113*(q/184)
    | _ => 7*(q/92)
  else match d with
    | 20 | 52 => 45*(q/92)
    | 24 | 40 => (6*slope*q)/10^8
    | _ => yCost*(q/1000)
def three (d : Nat) := if d%3 = 0 then 7*(q/23) else 5*(q/46)
def factor (k : Nat) := if k = 5 then 1 else 2
def base (x : Entry) (k : Nat) :=
  (if k = 5 then arch12*q else arch6*q) +
  two x.D k*utwo + (q/4+three x.D)*uthree + 9*(q/46)*x.logUp - feeSaving*q

def shift : Nat := 0
/-- Integer form of 100000 times the comparison. -/
def linear (x : Entry) (k : Nat) :=
  300000*base x k
def margin (k : Nat) := 9605000*k-3*debt k
def den (k : Nat) := margin k * (factor k*q)
def num (x : Entry) (k : Nat) := linear x k * k + shift * den k

def Entry.heightUp (x : Entry) (k : Nat) := num x k / den k + 1
def Entry.binaryUp (x : Entry) (k : Nat) := 1000*num x k / (utwo*den k) + 1
/-- Bisect the gap comparison. Both sides of the resulting cut are checked below. -/
def orderFloor (x : Entry) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel+1, l, r =>
    let k := (l+r)/2
    if x.gap*k*den k ≤ 2000*num x k then orderFloor x fuel k r
    else orderFloor x fuel l k
def Entry.last (x : Entry) := orderFloor x 7 8 128

def Entry.reciprocal (x : Entry) :=
  (x.last-1)*num x x.last / (100000*den x.last) + 1

def tight (x : Entry) (k : Nat) : Bool :=
  let h := x.heightUp k
  let b := x.binaryUp k
  let n := num x k
  let d := den k
  decide (0 < d ∧ (h-1)*d ≤ n ∧ n < h*d ∧
          h*1000 < ltwo*b ∧ (b-1)*utwo*d ≤ 1000*n)

def row (x : Entry) : Bool :=
  tight x 5 && tight x 6 && tight x 7 && tight x 8 &&
  decide (num x 6 * den 5 < num x 5 * den 6 ∧ num x 7 * den 6 < num x 6 * den 7 ∧
    num x 8 * den 7 < num x 7 * den 8 ∧
    0 < linear x 8 ∧ 3000000 * den 5 < num x 5 ∧
    (1300000-shift)*(2*q)*9605000 < linear x 8 ∧
    bits x.D*utwo*den 5 < 1000*num x 5 ∧ 1000*num x 6 < bits x.D*ltwo*den 6 ∧
    8 ≤ x.last ∧ 2000*num x (x.last+1) < x.gap*(x.last+1)*den (x.last+1))

theorem lastIncluded : entries.all (fun x =>
    decide (x.gap*x.last*den x.last ≤ 2000*num x x.last)) = true := by decide +kernel

theorem table : entries.all row = true := by decide +kernel
theorem row_valid (x : Entry) (hx : x ∈ entries) : row x = true :=
  List.all_eq_true.mp table x hx

theorem affine_ratio {a b c d k l : Nat} (ha : 0 < a) (hd : 0 < d)
    (hk : d < c*k) (hl : k < l) :
    (a*l + b*(c*l-d))*(c*k-d) < (a*k + b*(c*k-d))*(c*l-d) := by
  have hw := Nat.mul_le_mul_left c (Nat.le_of_lt hl)
  have f := Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos ha hd)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm b, Nat.add_lt_add_iff_right]
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_mul_mul_comm a l, Nat.mul_mul_mul_comm a k,
      Nat.mul_comm l k, Nat.mul_right_comm a l d, Nat.mul_right_comm a k d]
  have z : a*l*d < a*l*(c*k) :=
    Nat.mul_lt_mul_of_pos_left hk (Nat.mul_pos ha (by omega))
  rw [Nat.mul_mul_mul_comm, Nat.mul_comm l k,Nat.mul_right_comm a l d] at z
  omega

theorem tailForm (x : Entry) (k : Nat) (hk : 8 ≤ k) :
    num x k = linear x 8*k + (shift*(2*q))*(9605000*k-5643975) ∧
    den k = (9605000*k-5643975)*(2*q) := by
  have l : linear x k = linear x 8 := by
    simp [linear,base,two, show k ≠ 5 by omega]
  have h : den k = (9605000*k-5643975)*(2*q) := by
    simp [den, margin, debt, factor, show k ≠ 5 by omega, show k ≠ 6 by omega, show k ≠ 7 by omega]
  exact ⟨by rw [num,l,h,Nat.mul_assoc shift,Nat.mul_comm (2*q)],h⟩

theorem strict_tail (x : Entry) (hx : x ∈ entries) {k l : Nat} (hk : 8 ≤ k) (hl : k < l) :
    num x l * den k < num x k * den l := by
  have cert := row_valid x hx
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at cert
  have hp : 0 < linear x 8 := cert.2.2.2.2.1
  clear cert
  have h := affine_ratio (b:=shift*(2*q)) hp (show 0 < 5643975 by decide)
    (show 5643975 < 9605000*k by omega) hl
  obtain ⟨a,b⟩ := tailForm x k hk
  obtain ⟨c,d⟩ := tailForm x l (by omega)
  rw [a,b,c,d,← Nat.mul_assoc,← Nat.mul_assoc (linear x 8*k + _)]
  exact Nat.mul_lt_mul_of_pos_right h (by decide)

theorem strict_step (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 5 ≤ k) :
    num x (k+1) * den k < num x k * den (k+1) := by
  have cert := row_valid x hx
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at cert
  by_cases a : k = 5
  · subst k
    exact cert.2.1
  by_cases b : k = 6
  · subst k
    exact cert.2.2.1
  by_cases c : k = 7
  · subst k
    exact cert.2.2.2.1
  clear cert
  exact strict_tail x hx (by omega) (by omega)

theorem den_pos (k : Nat) (hk : 5 ≤ k) : 0 < den k := by
  have h : debt k ≤ 3030790 := by
    unfold debt
    split
    · decide
    split
    · decide
    split <;> decide
  unfold den margin
  have h1 := Nat.mul_le_mul_left 3 h
  have h2 := Nat.mul_le_mul_left 9605000 hk
  apply Nat.mul_pos
  · exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by decide) h2))
  · exact Nat.mul_pos (by unfold factor; split <;> decide) (by decide)

theorem transport {a b c d t u : Nat} (h : c*b < a*d)
    (hd : 0 < d) (hu : 0 < u) (h0 : u*a < t*b) : u*c < t*d := by
  have p := Nat.mul_lt_mul_of_pos_left h hu
  have r := Nat.mul_lt_mul_of_pos_right h0 hd
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at p
  rw [Nat.mul_right_comm t] at r
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans p r)

theorem coverage (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k) :
    1000 * num x k < bits x.D * ltwo * den k := by
  induction hk with
  | refl =>
    have h := row_valid x hx
    simp only [row,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2.2.2.2.2.2.2.2.1
  | @step k hk ih =>
    change 6 ≤ k at hk
    exact transport (strict_step x hx k (by omega)) (den_pos (k+1) (by omega)) (by decide) ih

theorem firstOrder (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 5 ≤ k) :
    1000 * num x k < bits x.D * ltwo * den k ↔ 6 ≤ k := by
  refine ⟨fun h => ?_, coverage x hx k⟩
  have c := row_valid x hx
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at c
  have f := c.2.2.2.2.2.2.2.1
  clear c
  by_cases h5 : k = 5
  · subst k
    have le : bits x.D*ltwo*den 5 ≤ bits x.D*utwo*den 5 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show ltwo ≤ utwo by decide +kernel))
    exact False.elim (Nat.not_lt_of_ge le (Nat.lt_trans f h))
  omega

def finiteRecip (x : Entry) := (List.range (x.last+1)).all fun k =>
  decide (k < 5 ∨ (k-1)*num x k < x.reciprocal*100000*den k)
theorem finiteRecipTable : entries.all finiteRecip = true := by decide +kernel

theorem reciprocal (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 5 ≤ k)
    (gap : x.gap*k*den k ≤ 2000*num x k) :
    k ≤ x.last ∧ (k-1)*num x k < x.reciprocal*100000*den k := by
  have c := row_valid x hx
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at c
  have n0 := c.2.2.2.2.2.2.2.2.2.1
  have t := c.2.2.2.2.2.2.2.2.2.2
  clear c
  have stop (j : Nat) (hj : x.last+1 ≤ j) :
      2000*num x j < x.gap*(x.last+1)*den j := by
    induction hj with
    | refl => exact t
    | @step j hj ih =>
      change x.last + 1 ≤ j at hj
      exact transport (strict_step x hx j (by omega)) (den_pos (j+1) (by omega)) (by decide) ih
  have kn : k ≤ x.last := by
    by_cases h : x.last+1 ≤ k
    · have r := Nat.mul_le_mul_right (den k) (Nat.mul_le_mul_left x.gap h)
      have := stop k h
      omega
    omega
  have w := List.all_eq_true.mp (List.all_eq_true.mp finiteRecipTable x hx) k
    (List.mem_range.mpr (by omega))
  exact ⟨kn,(of_decide_eq_true w).resolve_left (by omega)⟩

theorem smallHeight (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 5 ≤ k) :
    (if k = 5 then 3000000 else 1300000) * den k < num x k := by
  have c := row_valid x hx
  simp only [row,Bool.and_eq_true,decide_eq_true_eq] at c
  split
  · subst k
    exact c.2.2.2.2.2.1
  have r := c.2.2.2.2.2.2.1
  clear c
  have f : factor k = 2 := by simp [factor,show k ≠ 5 by assumption]
  have g : linear x k = linear x 8 := by
    simp [linear,base,two,show k ≠ 5 by assumption]
  have e : den k ≤ 9605000*k*(2*q) := by
    rw [den,f]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have w := Nat.mul_lt_mul_of_pos_right r (Nat.lt_of_lt_of_le (by decide) hk)
  rw [Nat.mul_assoc, Nat.mul_assoc] at w
  have m := Nat.mul_le_mul_left (1300000-shift) e
  rw [Nat.mul_comm (9605000*k)] at m
  have v := Nat.lt_of_le_of_lt m w
  have v' := Nat.add_lt_add_right v (shift*den k)
  rw [← Nat.add_mul] at v'
  rw [num,g]
  exact v'

/-- The extra 4/230 in the denominator charges fifth orders in B and C. -/
def splitCost := (16*slope - (82082528+35414709))/200000 + 1
def thinCost (x : Entry) := if x.D = 35 then splitCost*(q/1000) else (5*slope*q)/10^8 +
  (if x.D = 24 ∨ x.D = 40 then 9*(q/46) else 0)
def thinBase (x : Entry) :=
  smallArch*q + thinCost x*utwo + (q/4+three x.D)*uthree + 9*(q/46)*x.logUp - feeSaving*q
def thinDen (x : Entry) := 2*margin 5*230 - (if x.D = 35 then 3 else 4)*15*10^8
def thinNum (x : Entry) := 15*230*thinBase x
theorem thinCoverage : entries.all (fun x =>
    decide ((if x.D = 35 then bits x.D ≥ 27 else 2*bits x.D ≥ 9*9) ∧ 13*10^8 < bits x.D*ltwo ∧
      0 < thinDen x ∧ 10^8*thinNum x < bits x.D*ltwo*q*thinDen x)) = true := by decide +kernel

end H2
