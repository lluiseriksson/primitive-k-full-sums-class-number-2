import H2.Ring
namespace H2
set_option maxHeartbeats 6000000

abbrev Ideal := Z → Prop
abbrev Pair := Z × Z
def span (d : Nat) (g : Z) : Ideal := fun x => ∃ a, x = mul d g a
def lin (d : Nat) (u : Pair) (a b : Z) := add (mul d u.1 a) (mul d u.2 b)
def twoGen (d : Nat) (u : Pair) : Ideal := fun x => ∃ a b, x = lin d u a b
def rowMul (d : Nat) (a : Z) (u : Pair) : Pair := (mul d a u.1,mul d a u.2)
def combination (d : Nat) (u v : Pair) (a b c f : Z) :=
  add (lin d (rowMul d u.1 v) a b) (lin d (rowMul d u.2 v) c f)
def prodIdeal (d : Nat) (u v : Pair) : Ideal :=
  fun x => ∃ a b c f, x = combination d u v a b c f
def rootPair (p r : Int) : Pair := ((p,0),(-r,1))
def fixed (d : Nat) := rootPair (primeOf d) (rootOf d)
def Q (d : Nat) := twoGen d (fixed d)
def roots (d : Nat) := ([2,3] : List Nat).flatMap fun p =>
  ((List.range p).filter fun r => (r*r+p-d%2*r+(d+1)/4)%p == 0).map fun (r : Nat) =>
    ((p:Int),(r:Int))

theorem normForm (e : Entry) (he : e ∈ entries) (a b : Int) :
    4*N e.D (a,b) = (2*a+((e.D%2:Nat):Int)*b)^2 + (e.D:Int)*b^2 := by
  have cert : (e.D:Int) = 2*2*(((e.D+e.D%2)/4:Nat):Int)-
      ((e.D%2:Nat):Int)*((e.D%2:Nat):Int) := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [cert,show (4:Int)=2*2 by decide]
  dsimp only [N,binaryNorm]
  expandInt

theorem normSmall (e : Entry) (he : e ∈ entries) (x : Z) (h : N e.D x < 4) :
    x = (0,0) ∨ x = (1,0) ∨ x = (-1,0) := by
  obtain ⟨a,b⟩ := x
  have eq := normForm e he a b
  have minD : (15:Int) ≤ e.D := by
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sq (z : Int) : 0 ≤ z^2 := by
    rw [Int.pow_succ,Int.pow_one]
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
  have hsq := sq (2*a+((e.D%2:Nat):Int)*b)
  have bound (z : Int) (hz : 1 ≤ z) : 1 ≤ z^2 := by
    rw [Int.pow_succ,Int.pow_one]
    exact Int.mul_pos hz hz
  have hb : b = 0 := by
    by_cases hz : b = 0
    · exact hz
    have pb : 1 ≤ b^2 := by
      by_cases w : 0 < b
      · exact bound b w
      simpa [Int.pow_succ,Int.pow_zero,Int.mul_neg,Int.neg_mul] using bound (-b) (by omega)
    have := Int.mul_le_mul_of_nonneg_right minD (sq b)
    omega
  subst b
  simp [N,binaryNorm] at h
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    by_cases h1 : a ≥ 2
    · have := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ a by omega)
      omega
    by_cases h2 : a ≤ -2
    · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ -a by omega)
      rw [Int.mul_neg,Int.mul_neg] at this
      omega
    omega
  simp
  omega

theorem qTest (e : Entry) (he : e ∈ entries) (x : Z) :
    Q e.D x ↔ (x.1+rootOf e.D*x.2)%primeOf e.D = 0 := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,f⟩,rfl⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [lin,fixed,rootPair,mul,add,rootOf,primeOf] <;> omega
  · intro h
    refine ⟨((x.1+rootOf e.D*x.2)/primeOf e.D,0),(x.2,0),?_⟩
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Prod.ext <;>
      simp [lin,fixed,rootPair,mul,add,Int.neg_mul,primeOf,rootOf] at * <;> omega

theorem qPrime (e : Entry) (he : e ∈ entries) (x y : Z) :
    Q e.D (mul e.D x y) → Q e.D x ∨ Q e.D y := by
  simp only [qTest e he]
  let r := rootOf e.D
  have rel : ((-(((e.D+e.D%2)/4:Nat):Int))+r*((e.D%2:Nat):Int)-r*r)%primeOf e.D=0 := by
    unfold r
    simp [entries] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have eq : (mul e.D x y).1+r*(mul e.D x y).2 =
      (x.1+r*x.2)*(y.1+r*y.2)+
      ((-(((e.D+e.D%2)/4:Nat):Int))+r*((e.D%2:Nat):Int)-r*r)*x.2*y.2 := by
    dsimp only [mul]
    expandInt
  change (_ + r * _)%primeOf e.D = 0 → _
  rw [eq,Int.add_emod,Int.mul_emod,Int.mul_emod _ y.2,Int.mul_emod _ x.2,rel]
  intro h
  change (x.1+r*x.2)%primeOf e.D = 0 ∨ (y.1+r*y.2)%primeOf e.D = 0
  generalize x.1+r*x.2 = u at *
  generalize y.1+r*y.2 = v at *
  simp only [Int.zero_mul,Int.zero_emod,Int.add_zero] at h
  by_cases a : e.D = 35
  · simp only [primeOf,a,ite_true] at h ⊢
    have hu : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
    rcases hu with hu|hu|hu <;> rw [hu] at h <;> omega
  · simp only [primeOf,a,ite_false] at h ⊢
    have hu : u%2=0 ∨ u%2=1 := by omega
    rcases hu with hu|hu <;> rw [hu] at h <;> omega

theorem nonPrincipal (e : Entry) (he : e ∈ entries) (g : Z) : Q e.D ≠ span e.D g := by
  intro eq
  have hg : Q e.D g := by
    rw [eq]
    exact ⟨(1,0),by simp [mul]⟩
  have hh : primeOf e.D = 2 ∨ primeOf e.D = 3 := by unfold primeOf; split <;> simp
  have h2 : Q e.D (primeOf e.D,0) := (qTest e he _).mpr (by simp)
  have ht : Q e.D (-rootOf e.D,1) := (qTest e he _).mpr (by simp [show -rootOf e.D + rootOf e.D = 0 by omega])
  rw [eq] at h2 ht
  obtain ⟨u,hu⟩ := h2
  obtain ⟨v,hv⟩ := ht
  have n : 0 < N e.D g * N e.D u ∧ N e.D g * N e.D u ≤ 9 := by
    rw [← normStep,← hu]
    rcases hh with h|h <;> simp [N,binaryNorm,h]
  have gl : 4 ≤ N e.D g := by
    by_cases small : N e.D g < 4
    · rw [qTest e he] at hg
      rcases normSmall e he g small with rfl|rfl|rfl <;> rcases hh with h|h <;> simp [N,binaryNorm,h] at hg n
    omega
  have ul : N e.D u < 4 := by
    by_cases big : N e.D u ≥ 4
    · have := Int.mul_le_mul_of_nonneg_right gl (show 0 ≤ N e.D u by omega)
      omega
    omega
  rcases normSmall e he u ul with rfl|rfl|rfl
  · simp [mul] at hu
    omega
  all_goals
    simp [mul] at hu hv
    obtain ⟨a,b⟩ := hu
    have v1 : g.1 = 2 ∨ g.1 = -2 ∨ g.1 = 3 ∨ g.1 = -3 := by omega
    have v2 : g.2 = 0 := by omega
    rcases v1 with w | w | w | w <;> simp [v2,w] at hv <;> omega

def divTest (d : Nat) (g x : Z) :=
  let v := mul d (conj d g) x
  decide (x = mul d g (v.1/N d g,v.2/N d g))
def witness (d : Nat) (pr : Int × Int) : Z × Int × Int × Int × Int :=
  if d = 35 then
    if pr.2 = 0 then ((0,1),1,0,0,1) else ((3,0),0,-1,1,0)
  else if pr.1 = 2 then match d with
    | 15 => if pr.2 = 0 then ((0,1),1,0,0,1) else ((2,0),0,1,-1,-1)
    | 20 => ((2,0),-1,0,-1,-1)
    | 24 => ((2,0),-1,0,0,-1)
    | 40 => ((2,0),-2,0,0,-1)
    | _ => ((2,0),-3,0,-1,-1)
  else if d = 15 then ((-2,1),1,0,1,2)
  else if d = 24 then ((0,1),0,-1,1,0)
  else ((2*pr.2-3,1),0,-1,1,0)
def productTest (d : Nat) (pr : Int × Int) :=
  let u := fixed d
  let v := rootPair pr.1 pr.2
  let (g,a,b,c,f) := witness d pr
  decide (N d g = primeOf d*pr.1 ∧ 0 < N d g ∧ 0 < pr.1 ∧
    g = combination d u v (a,0) (b,0) (c,0) (f,0)) &&
    divTest d g (mul d u.1 v.1) && divTest d g (mul d u.1 v.2) &&
    divTest d g (mul d u.2 v.1) && divTest d g (mul d u.2 v.2)

theorem minkowskiTable : entries.all (fun e =>
    decide (4*e.D*10000*100 < 46^2*314^2 ∧ (primeOf e.D,rootOf e.D) ∈ roots e.D ∧
      (witness e.D (primeOf e.D,rootOf e.D)).1 = delta e.D) &&
    (roots e.D).all (productTest e.D)) = true := by decide +kernel

theorem linClosed (d : Nat) (u : Pair) (a b y : Z) :
    mul d (lin d u a b) y = lin d u (mul d a y) (mul d b y) := by
  apply Prod.ext <;> dsimp only [lin,mul,add] <;> expandInt

theorem factorOut (d : Nat) (g : Z) (u : Pair) (a b : Z)
    (ha : divTest d g u.1 = true) (hb : divTest d g u.2 = true) :
    span d g (lin d u a b) := by
  simp only [divTest,decide_eq_true_eq] at ha hb
  have f {x y : Z} (hx : u.1 = mul d g x) (hy : u.2 = mul d g y) :
      span d g (lin d u a b) := by
    refine ⟨lin d (x,y) a b,?_⟩
    unfold lin
    rw [hx,hy]
    apply Prod.ext <;> dsimp only [mul,add] <;> expandInt
  exact f ha hb

theorem pairPrincipal (e : Entry) (he : e ∈ entries) (pr : Int × Int) (hp : pr ∈ roots e.D) :
    let g := (witness e.D pr).1
    0 < N e.D g ∧ prodIdeal e.D (fixed e.D) (rootPair pr.1 pr.2) = span e.D g := by
  have cert := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp minkowskiTable e he)).2 pr hp)
  unfold productTest at cert
  generalize witness e.D pr = w at *
  obtain ⟨g,a,b,c,f⟩ := w
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨_,hgpos,_,hg⟩,h1⟩,h2⟩,h3⟩,h4⟩ := cert
  refine ⟨hgpos,funext fun x => propext ?_⟩
  constructor
  · rintro ⟨i,j,k,l,rfl⟩
    let u := fixed e.D
    let v := rootPair pr.1 pr.2
    obtain ⟨r,hr⟩ := factorOut e.D g (rowMul e.D u.1 v) i j h1 h2
    obtain ⟨s,hs⟩ := factorOut e.D g (rowMul e.D u.2 v) k l h3 h4
    exact ⟨add r s,by
      unfold combination
      rw [hr,hs]
      apply Prod.ext <;> dsimp only [add,mul] <;> expandInt⟩
  · rintro ⟨y,rfl⟩
    refine ⟨mul e.D (a,0) y,mul e.D (b,0) y,mul e.D (c,0) y,mul e.D (f,0) y,?_⟩
    change mul e.D g y = _
    rw [hg]
    unfold combination
    rw [← linClosed,← linClosed]
    generalize lin _ _ _ _ = x
    generalize lin _ _ _ _ = z
    apply Prod.ext <;> dsimp only [add,mul] <;> expandInt

theorem qSquare (e : Entry) (he : e ∈ entries) :
    prodIdeal e.D (fixed e.D) (fixed e.D) = span e.D (delta e.D) := by
  have h := List.all_eq_true.mp minkowskiTable e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have p := (pairPrincipal e he _ h.1.2.1).2
  rw [h.1.2.2] at p
  exact p
end H2
