import H2.Minors
namespace H2
set_option maxHeartbeats 6000000
structure NonzeroPrime (d : Nat) (P : Ideal) : Prop where
  proper : ¬P (1,0)
  nonzero : ∃ x, P x ∧ 0 < N d x
  sub : ∀ {x y}, P x → P y → P (add x (neg y))
  absorb : ∀ {x}, P x → ∀ y, P (mul d x y)
  prime : ∀ {x y}, P (mul d x y) → P x ∨ P y

/-- Membership in the additive span of products of n elements of P. -/
inductive InPower (d : Nat) (P : Ideal) : Nat → Z → Prop where
  | base (x) : InPower d P 0 x
  | term {x y n} : P x → InPower d P n y → InPower d P (n+1) (mul d x y)
  | sub {x y n} : InPower d P n x → InPower d P n y → InPower d P n (add x (neg y))

def full (d k : Nat) (x : Z) := ∀ P, NonzeroPrime d P → P x → ∀ j ≤ k, InPower d P j x

theorem qIdeal (e : Entry) (he : e ∈ entries) : NonzeroPrime e.D (Q e.D) where
  proper := by
    rw [qTest e he]
    simp [primeOf]
    split <;> decide
  nonzero := ⟨(primeOf e.D,0),(qTest e he _).mpr (by simp),by
    simp [N,binaryNorm,primeOf]
    split <;> decide⟩
  sub := by
    rintro x y ⟨a,b,rfl⟩ ⟨c,f,rfl⟩
    refine ⟨add a (neg c),add b (neg f),?_⟩
    apply Prod.ext <;> dsimp only [add,neg,lin,mul] <;> expandInt
  absorb := by
    rintro x ⟨a,b,rfl⟩ y
    exact ⟨_,_,linClosed _ _ a b y⟩
  prime := qPrime e he _ _

def multiple (p : Int) (x : Z) := ∃ a : Z, x = mul 0 (p,0) a

theorem scalarSub {p : Int} {x y : Z} (hx : multiple p x) (hy : multiple p y) :
    multiple p (add x (neg y)) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨add a (neg b),by apply Prod.ext <;> dsimp only [mul,add,neg] <;> expandInt⟩

theorem scalarMul (d : Nat) {p q : Int} {x y : Z} (hx : multiple p x) (hy : multiple q y) :
    multiple (p*q) (mul d x y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨mul d a b,by apply Prod.ext <;> dsimp only [mul] <;> expandInt⟩

def cross (d : Nat) (x y : Z) := mul d x (conj d y)
theorem powerCross {d : Nat} {P : Ideal} {p : Int}
    (pair : ∀ x y, P x → P y → multiple p (cross d x y))
    {n : Nat} {x : Z} (hx : InPower d P n x) :
    ∀ y, InPower d P n y → multiple (p^n) (cross d x y) := by
  induction hx with
  | base x =>
    intro y _
    exact ⟨cross d x y,by simp [mul]⟩
  | @sub x u n _ _ ih ih' =>
    intro y hy
    have eq : cross d (add x (neg u)) y = add (cross d x y) (neg (cross d u y)) := by
      apply Prod.ext <;> dsimp only [cross,mul,conj,add,neg] <;> expandInt
    rw [eq]
    exact scalarSub (ih _ hy) (ih' _ hy)
  | @term x u n hpx _ ih =>
    intro y hy
    generalize h : n+1 = m at hy
    induction hy with
    | base => contradiction
    | @term y v l hpy hv _ =>
      have he := Nat.succ.inj h
      subst l
      have eq : cross d (mul d x u) (mul d y v) =
          mul d (cross d x y) (cross d u v) := by
        apply Prod.ext <;> dsimp only [cross,conj,mul] <;> expandInt
      rw [eq,Int.pow_succ,Int.mul_comm (p^n)]
      exact scalarMul d (pair _ _ hpx hpy) (ih v hv)
    | @sub y v l _ _ a b =>
      have eq : cross d (mul d x u) (add y (neg v)) =
          add (cross d (mul d x u) y) (neg (cross d (mul d x u) v)) := by
        generalize mul d x u = w
        apply Prod.ext <;> dsimp only [cross,conj,mul,add,neg] <;> expandInt
      rw [eq]
      exact scalarSub (a h) (b h)

theorem powerNorm {d : Nat} {P : Ideal} {p : Int}
    (pair : ∀ x y, P x → P y → multiple p (cross d x y))
    {n : Nat} {x : Z} (hx : InPower d P n x) : p^n ∣ N d x := by
  obtain ⟨a,ha⟩ := powerCross pair hx x hx
  have eq : cross d x x = (N d x,0) := by
    apply Prod.ext <;> dsimp only [cross,conj,mul,N,binaryNorm] <;> expandInt
  rw [eq] at ha
  exact ⟨a.1,by simpa [mul] using congrArg Prod.fst ha⟩

theorem qCross (e : Entry) (he : e ∈ entries) (x y : Z) (hx : Q e.D x) (hy : Q e.D y) :
    multiple (primeOf e.D) (cross e.D x y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,f,rfl⟩ := hy
  let v := cross e.D (lin e.D (fixed e.D) a b) (lin e.D (fixed e.D) c f)
  refine ⟨(v.1/primeOf e.D,v.2/primeOf e.D),?_⟩
  have key (z w : Z) :
      cross e.D (lin e.D (fixed e.D) a b) (lin e.D (fixed e.D) z w) =
      let u := primeOf e.D
      let g := (-rootOf e.D,1)
      add (mul 0 (u,0) (add (cross e.D a (lin e.D (fixed e.D) z w))
        (cross e.D (mul e.D g b) z)))
        (mul 0 (N e.D g,0) (cross e.D b w)) := by
    apply Prod.ext <;> dsimp only [lin,fixed,rootPair,cross,mul,conj,add,N,binaryNorm] <;> expandInt
  dsimp only [v]
  rw [key]
  generalize cross _ a _ = i
  generalize cross _ (mul _ _ _) _ = j
  generalize cross _ b _ = k
  simp [entries] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply Prod.ext <;> simp [mul,add,N,binaryNorm,primeOf,rootOf] <;> omega

theorem forcedNorm (e : Entry) (he : e ∈ entries) (k : Nat) (x : Z)
    (hx : full e.D k x) (h : Q e.D x) : primeOf e.D ^ k ∣ N e.D x :=
  powerNorm (qCross e he) (hx _ (qIdeal e he) h k (Nat.le_refl k))

end H2
