import H2.Caps
namespace H2
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

macro "expandInt" : tactic => `(tactic| (simp only [Int.two_mul, Int.pow_succ,Int.pow_zero, Int.one_mul, Int.mul_one,
    Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg] at *; (try simp only [
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] at *); (repeat' first | constructor | omega)))

def binaryNorm (t c a b : Int) := a*a+t*a*b-c*b*b

theorem productNorm (t c a b e f : Int) :
    binaryNorm t c (a*e+c*b*f) (a*f+b*(e+t*f)) =
      binaryNorm t c a b * binaryNorm t c e f := by
  dsimp only [binaryNorm]
  expandInt

theorem idealMinors (t c a b e f : Int) :
    let D := a*f-b*e
    let E := a*(e+t*f)-c*b*f
    a*(a+t*b)-b*(c*b) = binaryNorm t c a b ∧
    e*(e+t*f)-f*(c*f) = binaryNorm t c e f ∧
    a*(e+t*f)-b*(c*f) = E ∧
    (c*b)*f-(a+t*b)*e = t*D-E ∧
    (c*b)*(e+t*f)-(a+t*b)*(c*f) = -c*D := by
  dsimp only [binaryNorm]
  expandInt

theorem residueKey (t c a b e f : Int) :
    let x := a*e+c*b*f
    let y := a*f+b*(e+t*f)
    x*(e+t*f)-c*y*f = a*binaryNorm t c e f ∧
    y*e-x*f = b*binaryNorm t c e f := by
  dsimp only [binaryNorm]
  expandInt

theorem binaryResidue (a b c : Nat) (h : (a+b+c)%2 = 0) :
    a%2=0 ∨ b%2=0 ∨ c%2=0 := by omega
abbrev Z := Int × Int
def neg (x : Z) : Z := (-x.1,-x.2)
def add (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def mul (D : Nat) (x y : Z) : Z :=
  (x.1*y.1+(-(((D+D%2)/4:Nat):Int))*x.2*y.2,x.1*y.2+x.2*y.1+((D%2:Nat):Int)*x.2*y.2)
def N (D : Nat) (x : Z) : Int := binaryNorm (D%2:Nat) (-(((D+D%2)/4:Nat):Int)) x.1 x.2
def conj (D : Nat) (x : Z) : Z := (x.1+((D%2:Nat):Int)*x.2,-x.2)

theorem normStep (d : Nat) (x y : Z) : N d (mul d x y) = N d x * N d y := by
  dsimp only [N,binaryNorm,mul]
  expandInt

def primeOf (d : Nat) : Int := if d = 35 then 3 else 2
def rootOf (d : Nat) : Int := if d = 20 ∨ d = 52 then 1 else 0
def delta (d : Nat) : Z := if d = 15 ∨ d = 35 then (0,1) else (2,0)
def removeSquare (d : Nat) (x : Z) : Z :=
  if d = 35 then (x.1/9+x.2,-(x.1/9)) else if d = 15 then (x.1/4+x.2,-(x.1/4)) else (x.1/2,x.2/2)
theorem cancelQ (d : Nat) (x : Z) :
    removeSquare d (mul d (delta d) x) = x := by
  by_cases h : d = 15
  · subst d
    apply Prod.ext <;> simp [mul,delta,removeSquare] <;> omega
  · by_cases j : d = 35
    · subst d
      apply Prod.ext <;> simp [mul,delta,removeSquare] <;> omega
    · simp [mul,delta,removeSquare,h,j]

def commonIndex (d : Nat) (x y : Z) :=
  let v := mul d x (conj d y)
  Nat.gcd (Nat.gcd (N d x).natAbs (N d y).natAbs) (Nat.gcd v.1.natAbs v.2.natAbs)
end H2
