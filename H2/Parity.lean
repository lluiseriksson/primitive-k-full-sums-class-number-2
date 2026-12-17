import H2.Classes
namespace H2

/-- Only the class group laws and the semantics of the ideal class map.
The map can be extended arbitrarily off nonzero ideals. -/
structure Model (d : Nat) (G : Type) where
  one : G
  op : G → G → G
  cls : Ideal → G
  left : ∀ a, op one a = a
  right : ∀ a, op a one = a
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  pair : ∀ u v, u.1 ≠ (0,0) → v.1 ≠ (0,0) →
    cls (prodIdeal d u v) = op (cls (twoGen d u)) (cls (twoGen d v))
  trivial : ∀ I : Ideal, (∃ x, I x ∧ 0 < N d x) →
    (cls I = one ↔ ∃ g, I = span d g)

def word {G : Type} {d : Nat} (m : Model d G) (l : List (Int × Int)) :=
  l.foldr (fun p a => m.op (m.cls (twoGen d (rootPair p.1 p.2))) a) m.one

def smallRep {G : Type} {d : Nat} (m : Model d G) :=
  ∀ c, ∃ l, (∀ p ∈ l, p ∈ roots d) ∧ word m l = c

variable {G : Type} {e : Entry}
def special (m : Model e.D G) := m.cls (Q e.D)

theorem nonzeroClass (he : e ∈ entries) (m : Model e.D G) :
    special (e:=e) m ≠ m.one := by
  intro h
  have hw : ∃ x, Q e.D x ∧ 0 < N e.D x :=
    ⟨(primeOf e.D,0),(qTest e he _).mpr (by simp),by
      simp [N,binaryNorm,primeOf]
      split <;> decide⟩
  obtain ⟨g,hg⟩ := (m.trivial _ hw).mp h
  exact nonPrincipal e he g hg

theorem smallCancel (he : e ∈ entries) (m : Model e.D G)
    (p : Int × Int) (hp : p ∈ roots e.D) :
    m.op (special (e:=e) m) (m.cls (twoGen e.D (rootPair p.1 p.2))) = m.one := by
  obtain ⟨h,hg⟩ := pairPrincipal e he p hp
  have first : (rootPair p.1 p.2).1 ≠ (0,0) := by
    have hc := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp minkowskiTable e he)).2 p hp)
    simp only [productTest,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp [rootPair]
    omega
  unfold special Q
  rw [← m.pair _ _ (by simp [fixed,rootPair,primeOf]; split <;> decide) first,hg]
  exact (m.trivial _ ⟨_,⟨(1,0),by simp [mul]⟩,h⟩).mpr ⟨_,rfl⟩

theorem orderTwo (he : e ∈ entries) (m : Model e.D G) :
    m.op (special (e:=e) m) (special (e:=e) m) = m.one := by
  have cert := List.all_eq_true.mp minkowskiTable e he
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  exact smallCancel he m _ cert.1.2.1

theorem classNumberTwo (he : e ∈ entries) (m : Model e.D G) (hm : smallRep m) :
    special (e:=e) m ≠ m.one ∧ m.op (special (e:=e) m) (special (e:=e) m) = m.one ∧
    ∀ x, x = m.one ∨ x = special (e:=e) m := by
  have sq := orderTwo he m
  refine ⟨nonzeroClass he m,sq,?_⟩
  intro x
  obtain ⟨l,h,rfl⟩ := hm x
  induction l with
  | nil => exact .inl rfl
  | cons p l ih =>
    have hp := smallCancel he m p (h p (by simp))
    have equal := congrArg (m.op (special (e:=e) m)) hp
    rw [← m.assoc,sq,m.left,m.right] at equal
    change m.op (m.cls (twoGen e.D (rootPair p.1 p.2))) (word m l) = _ ∨
      m.op (m.cls (twoGen e.D (rootPair p.1 p.2))) (word m l) = _
    rw [equal]
    rcases ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) with t|t
    · exact .inr (by rw [t,m.right])
    · exact .inl (by rw [t,sq])

/-- An exponent list is a list of (class, positive valuation) pairs. -/
def repetitions {d : Nat} (m : Model d G) (a : G) : Nat → G
  | 0 => m.one
  | n+1 => m.op a (repetitions m a n)
def classProduct {d : Nat} (m : Model d G) (l : List (G × Nat)) :=
  l.foldr (fun p b => m.op (repetitions m p.1 p.2) b) m.one
def paritySum {d : Nat} (m : Model d G) [DecidableEq G] (l : List (G × Nat)) :=
  l.foldr (fun p b => (if p.1 = m.one then 0 else p.2) + b) 0
def encode (m : Model e.D G) (n : Nat) :=
  if n%2 = 0 then m.one else special (e:=e) m

theorem parityLaw (he : e ∈ entries) (m : Model e.D G) (i j : Nat) :
    m.op (encode (e:=e) m i) (encode (e:=e) m j) = encode (e:=e) m (i+j) := by
  unfold encode
  split <;> split <;> split <;>
    first | omega | exact m.left _ | exact m.right _ | exact orderTwo he m

theorem principalParity [DecidableEq G] (he : e ∈ entries) (m : Model e.D G)
    (hm : smallRep m) (l : List (G × Nat)) :
    classProduct m l = m.one ↔ paritySum m l % 2 = 0 := by
  have rep (a : G) (n : Nat) :
      repetitions m a n = encode (e:=e) m (if a = m.one then 0 else n) := by
    induction n with
    | zero => simp [repetitions,encode]
    | succ n ih =>
      rw [repetitions,ih]
      by_cases h : a = m.one
      · simp [h,m.left]
      simp only [ite_eq_right h]
      have h' := ((classNumberTwo he m hm).2.2 a).resolve_left h
      rw [Nat.add_comm n,← parityLaw he m,h']
      rfl
  have eq : classProduct m l = encode (e:=e) m (paritySum m l) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      change m.op (repetitions m p.1 p.2) (classProduct m l) =
        encode (e:=e) m ((if p.1 = m.one then 0 else p.2) + paritySum m l)
      rw [ih,rep,parityLaw he m]
  rw [eq]
  unfold encode
  split
  · simp_all
  · simp_all [nonzeroClass he m]

theorem fullCriterion [DecidableEq G] (he : e ∈ entries) (m : Model e.D G)
    (hm : smallRep m) (I : Ideal) (hI : ∃ x, I x ∧ 0 < N e.D x)
    (l : List (G × Nat)) (factorization : m.cls I = classProduct m l) (k : Nat) :
    ((∃ g, I = span e.D g) ∧ ∀ p ∈ l, k ≤ p.2) ↔
    ((∀ p ∈ l, k ≤ p.2) ∧ paritySum m l % 2 = 0) := by
  rw [← m.trivial I hI,factorization,principalParity he m hm,and_comm]

end H2
