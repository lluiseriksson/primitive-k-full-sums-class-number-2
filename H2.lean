import H2.Parity
import H2.Powers
import H2.Pivot
namespace H2
abbrev Triple := Z × Z × Z
def solution (d k : Nat) (t : Triple) : Prop :=
  let (x,y,z) := t
  x ≠ (0,0) ∧ y ≠ (0,0) ∧ z ≠ (0,0) ∧ add x (add y z) = (0,0) ∧
  twoGen d (x,y) (1,0) ∧ full d k x ∧ full d k y ∧ full d k z

theorem lowerOrder {d j k : Nat} {t : Triple} (hj : j ≤ k)
    (ht : solution d k t) : solution d j t := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨a,b,c,h,r,u,v,w⟩ := ht
  have f {x} (hx : full d k x) : full d j x :=
    fun P p hP n hn => hx P p hP n (Nat.le_trans hn hj)
  exact ⟨a,b,c,h,r,f u,f v,f w⟩

def heightSq (d : Nat) (t : Triple) :=
  max (N d t.1) (max (N d t.2.1) (N d t.2.2))
def smallTerm (d : Nat) (t : Triple) :=
  let n := min (N d t.1) (min (N d t.2.1) (N d t.2.2))
  if d = 35 then n ≤ 1 else n^3 ≤ heightSq d t

/-- Separate statements for the compiled exhaustion and the two analytic bounds. -/
def Exhaustion (d : Nat) :=
  ∀ t, solution d 5 t → heightSq d t ≤ 2^(2*bits d) → False
def Comparison (e : Entry) :=
  ∀ k ≥ 5, ∀ t, solution e.D k t → ∀ b : Nat, 1000*num e k < b*ltwo*den k →
    heightSq e.D t < 2^(2*b)
def Refined (e : Entry) :=
  ∀ t, solution e.D 5 t → smallTerm e.D t → ∀ b : Nat,
    (if e.D = 35 then b ≥ 27 else 2*b ≥ 9*9) → 13*10^8 < b*ltwo → 0 < thinDen e →
    10^8*thinNum e < b*ltwo*q*thinDen e → heightSq e.D t ≤ 2^(2*b)

theorem classifiedRange (e : Entry) (he : e ∈ entries)
    (search : Exhaustion e.D) (spectral : Comparison e)
    (k : Nat) (hk : k ≥ 6) (t : Triple) (ht : solution e.D k t) : False :=
  search t (lowerOrder (by omega) ht)
    (Int.le_of_lt (spectral k (by omega) t ht (bits e.D) (coverage e he k hk)))

theorem residual (e : Entry) (he : e ∈ entries) (search : Exhaustion e.D)
    (spectral : Comparison e) (refinement : Refined e)
    (k : Nat) (hk : k ≥ 5) (t : Triple) (ht : solution e.D k t) :
    k = 5 ∧ 2^(2*bits e.D) < heightSq e.D t ∧
    heightSq e.D t < 2^(2*e.binaryUp 5) ∧ ¬ smallTerm e.D t := by
  have hf : k = 5 := by
    by_cases h : 6 ≤ k
    · exact False.elim (classifiedRange e he search spectral k h t ht)
    omega
  subst k
  have c := row_valid e he
  simp only [row,Bool.and_eq_true,tight,decide_eq_true_eq] at c
  obtain ⟨_,_,a,b,_⟩ := c.1.1.1.1
  have g := Nat.mul_le_mul_right (den 5) (Nat.le_of_lt b)
  rw [Nat.mul_comm ltwo] at g
  have cut : 1000*num e 5 < e.binaryUp 5 * ltwo * den 5 := by
    have hh := Nat.mul_lt_mul_of_pos_left a (show 0 < 1000 by decide)
    rw [← Nat.mul_assoc 1000,Nat.mul_comm 1000 (e.heightUp 5)] at hh
    exact Nat.lt_of_lt_of_le hh g
  refine ⟨rfl,Int.lt_of_not_ge (search t ht),spectral 5 (by decide) t ht _ cut,?_⟩
  intro small
  have h := List.all_eq_true.mp thinCoverage e he
  simp only [decide_eq_true_eq] at h
  exact search t ht (refinement t ht small (bits e.D) h.1 h.2.1 h.2.2.1 h.2.2.2)

end H2

namespace H2

theorem inertTest (x : Z) : span 35 (2,0) x ↔ N 35 x % 2 = 0 := by
  have eq : span 35 (2,0) x ↔ x.1%2 = 0 ∧ x.2%2 = 0 := by
    constructor
    · rintro ⟨a,rfl⟩
      simp [mul]
    · intro h
      exact ⟨(x.1/2,x.2/2),by apply Prod.ext <;> simp [mul] <;> omega⟩
  rw [eq]
  change _ ↔ (x.1*x.1 + 1*x.1*x.2 - (-9)*x.2*x.2)%2 = 0
  rw [Int.sub_emod,Int.add_emod,Int.one_mul,Int.mul_emod x.1 x.1,Int.mul_emod x.1 x.2,
    Int.mul_emod _ x.2, Int.mul_emod (-9) x.2]
  have h : x.1%2=0 ∨ x.1%2=1 := by omega
  have f : x.2%2=0 ∨ x.2%2=1 := by omega
  rcases h with h|h <;> rcases f with f|f <;> rw [h,f] <;> decide

theorem inertPrime : NonzeroPrime 35 (span 35 (2,0)) where
  proper := by rw [inertTest]; decide
  nonzero := ⟨(2,0),(inertTest _).mpr (by decide),by decide⟩
  sub := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨add a (neg b),by apply Prod.ext <;> dsimp only [mul,add,neg] <;> expandInt⟩
  absorb := by
    rintro x ⟨a,rfl⟩ y
    exact ⟨mul 35 a y,by apply Prod.ext <;> dsimp only [mul] <;> expandInt⟩
  prime := by
    intro x y
    rw [inertTest,inertTest,inertTest,normStep,Int.mul_emod]
    intro h
    by_cases hz : N 35 x % 2 = 0
    · exact .inl hz
    rw [show N 35 x % 2 = 1 by omega] at h
    omega

theorem noSignedTwo (e : Entry) (he : e ∈ entries) (x : Z)
    (hs : x = (2,0) ∨ x = (-2,0)) : ¬full e.D 5 x := by
  intro h
  have nn : N e.D x = 4 := by rcases hs with rfl|rfl <;> simp [N,binaryNorm]
  have impossible : ¬ (2:Int)^5 ∣ N e.D x := by rw [nn]; decide
  apply impossible
  by_cases a : e.D = 35
  · rw [a] at h ⊢
    have div : span 35 (2,0) x := by
      rw [inertTest]
      rcases hs with rfl|rfl <;> decide
    apply powerNorm (P:=span 35 (2,0)) _ (h _ inertPrime div 5 (by decide))
    rintro z w ⟨b,rfl⟩ _
    exact ⟨cross 35 b w, by apply Prod.ext <;> dsimp only [mul,conj,cross] <;> expandInt⟩
  have hq : Q e.D x := by
    rw [qTest e he]
    rcases hs with rfl|rfl <;> simp [primeOf,a]
  simpa [primeOf,a] using forcedNorm e he 5 x h hq

theorem twoUnits (e : Entry) (he : e ∈ entries) (x y z : Z)
    (sx : N e.D x = 1) (sy : N e.D y = 1) :
    ¬ solution e.D 5 (x,y,z) := by
  rintro ⟨_,_,hn,hs,_,_,_,hz⟩
  have unitSign (u : Z) (hu : N e.D u = 1) : u = (1,0) ∨ u = (-1,0) := by
    rcases normSmall e he u (by omega) with rfl|f
    · simp [N,binaryNorm] at hu
    exact f
  apply noSignedTwo e he z _ hz
  obtain ⟨a,b⟩ := z
  rcases unitSign x sx with rfl|rfl <;> rcases unitSign y sy with rfl|rfl <;>
    simp [add] at hs hn ⊢ <;> omega

end H2
