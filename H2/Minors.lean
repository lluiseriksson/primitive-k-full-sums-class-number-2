import H2.Classes
namespace H2
set_option maxHeartbeats 8000000
def scalarIn (d : Nat) (x y : Z) (n : Int) := twoGen d (x,y) (n,0)
theorem linearIn {d : Nat} {x y : Z} {i j : Int} (a : Int)
    (hi : scalarIn d x y i) (hj : scalarIn d x y j) : scalarIn d x y (i+a*j) := by
  obtain ⟨r,s,hr⟩ := hi
  obtain ⟨u,v,hu⟩ := hj
  refine ⟨add r (mul d (a,0) u),add s (mul d (a,0) v),?_⟩
  have eq : (i+a*j,0) = add (i,0) (mul d (a,0) (j,0)) := by simp [mul,add]
  rw [eq,hr,hu]
  apply Prod.ext <;> dsimp only [lin,mul,add] <;> expandInt

theorem gcdIn {d : Nat} {x y : Z} {i j : Nat}
    (hi : scalarIn d x y i) (hj : scalarIn d x y j) :
    scalarIn d x y (Nat.gcd i j) := by
  induction i,j using Nat.gcd.induction with
  | H0 => simpa
  | H1 m n hm ih =>
    rw [Nat.gcd_rec]
    apply ih _ hi
    have eq : ((n%m:Nat):Int) = n + (-((n/m:Nat):Int))*m := by
      have h := congrArg Int.ofNat (Nat.mod_add_div n m)
      simp [Int.ofNat_eq_natCast,Int.mul_neg,Int.mul_comm] at *
      omega
    rw [eq]
    exact linearIn _ hj hi

theorem absoluteIn {d : Nat} {x y : Z} {i : Int}
    (hi : scalarIn d x y i) : scalarIn d x y i.natAbs := by
  rcases Int.natAbs_eq i with h|h
  · rw [← h]
    exact hi
  have eq : (i.natAbs:Int) = i + (-2)*i := by omega
  rw [eq]
  exact linearIn _ hi hi

theorem indexIn (d : Nat) (x y : Z) : scalarIn d x y (commonIndex d x y) := by
  unfold commonIndex
  dsimp only
  apply gcdIn
  · apply gcdIn <;> apply absoluteIn
    · refine ⟨conj d x,(0,0),?_⟩
      apply Prod.ext <;> dsimp only [lin,mul,conj,add,N,binaryNorm] <;> expandInt
    · refine ⟨(0,0),conj d y,?_⟩
      apply Prod.ext <;> dsimp only [lin,mul,conj,add,N,binaryNorm] <;> expandInt
  · apply gcdIn <;> apply absoluteIn
    · refine ⟨((conj d y).1,0),(0,-x.2),?_⟩
      apply Prod.ext <;> dsimp only [lin,mul,conj,add] <;> expandInt
    · refine ⟨(-y.2,0),(x.2,0),?_⟩
      apply Prod.ext <;> dsimp only [lin,mul,conj,add] <;> expandInt

def tr (d : Nat) (v : Z) := 2*v.1+((d%2:Nat):Int)*v.2

theorem normOfSum (d : Nat) (x y a b : Z) :
    N d (lin d (x,y) a b) = N d x*N d a + N d y*N d b +
      tr d (mul d (mul d x (conj d y)) (mul d a (conj d b))) := by
  have h (u v : Z) : N d (add u v) = N d u + N d v + tr d (mul d u (conj d v)) := by
    dsimp only [N,binaryNorm,add,tr,conj,mul]
    expandInt
  unfold lin
  rw [h,normStep,normStep]
  congr 2
  apply Prod.ext <;> dsimp only [mul,conj] <;> expandInt

theorem indexDividesNorm (d : Nat) (x y a b : Z) :
    (commonIndex d x y : Int) ∣ N d (lin d (x,y) a b) := by
  rw [normOfSum]
  let v := mul d x (conj d y)
  let g := commonIndex d x y
  have gg : g ∣ commonIndex d x y := Nat.dvd_refl _
  unfold commonIndex at gg
  simp only [Nat.dvd_gcd_iff,← Int.ofNat_dvd_left] at gg
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := gg
  refine Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
    (Int.dvd_mul_of_dvd_left h2)) ?_
  generalize mul d a (conj d b) = w
  unfold tr mul
  exact Int.dvd_add
    (Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left h3)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h4))))
    (Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h3)
      (Int.dvd_mul_of_dvd_left h4)) (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h4))))

theorem comaximalIff (d : Nat) (x y : Z) :
    twoGen d (x,y) (1,0) ↔ commonIndex d x y = 1 := by
  constructor
  · rintro ⟨a,b,h⟩
    have hd := indexDividesNorm d x y a b
    rw [← h,Int.ofNat_dvd_left] at hd
    simpa [N,binaryNorm] using hd
  · intro h
    have hh := indexIn d x y
    rw [h] at hh
    exact hh
end H2
