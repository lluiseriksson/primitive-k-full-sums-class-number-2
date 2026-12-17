import H2.Caps
namespace H2

theorem increment : 4*slope < 31262342+14878602 := by decide
theorem starts :
    4*(5*slope-debt 5) ≤ 149420226+69156625 ∧
    4*(6*slope-debt 6) ≤ 181849129+84921635 ∧
    4*(7*slope-debt 7) ≤ 213938527+100428661 ∧
    4*(8*slope-debt 8) ≤ 245818291+115776409 := by decide

theorem propagate {g k m : Nat} (hm : k ≤ m)
    (hg : slope*m ≤ g + debt k) : (slope*k-debt k)*m ≤ g*k := by
  have a := Nat.mul_le_mul_right k hg
  rw [Nat.add_mul, Nat.mul_right_comm] at a
  rw [Nat.sub_mul]
  have b := Nat.mul_le_mul_left (debt k) hm
  omega

theorem debt_antitone {k l : Nat} (hk : k ≥ 5) (hl : k ≤ l) :
    0 < debt l ∧ debt l ≤ debt k ∧ debt k ≤ 3030790 := by
  unfold debt
  split <;> split <;> repeat first | omega | split

theorem word121 {n u s : Nat} (hu : s ≤ u) (hn : n ≤ u) :
    3*(s : Int) - 2*u ≤ min (s : Int) (2*s-2*n) + min (s : Int) (2*n) := by
  omega

theorem word22 {s n : Nat} :
    min (0 : Int) (2*s-3*n) ≤ -(2*(n : Int)) + s + min (2*(n : Int)-s) (s-n) := by
  omega

def dyadic (l : Nat) (close : Bool) :=
  18*l - (if close then 116 else 108)

theorem closeCosts : dyadic 8 true = 28 ∧
    dyadic 19 true = 226 ∧ dyadic 20 false = 252 := by decide

theorem ternaryCosts :
    5*46*4*slope + 10*10^8 < 20*10^8 + 23*10^8 + 46*(99465213+61121364) ∧
    10*46*slope + 28*10^8 < 56*10^8+23*10^8+46*12001123 ∧
    20*46*slope < 10*10^8+23*10^8+46*(99465213+61121364) ∧
    10*23*slope < 14*10^8+23*(50000000+12001123) := by decide

theorem oddCosts :
    6*46*slope < 9*10^8+23*(82082528+35414709) ∧
    8*46*slope + 6*10^8 < 36*10^8+46*(44200000+12001123) := by decide

theorem dyadicTwelve :
    5*368*slope < (28+92)*10^8+92*(82082528+35414709) ∧
    15*368*slope+6*dyadic 16 false*10^8 < (6*226+368)*10^8 ∧
    6*368*slope+(dyadic 16 false+144)*10^8 < (2*226+184)*10^8 := by decide

theorem dyadicSix :
    2*(slope+3030790-2517312) < (yCost*100000) ∧ 2*(slope+2517312-2153207) < (yCost*100000) ∧
    2*(slope+2153207-1881325) < (yCost*100000) ∧ 2*slope < (yCost*100000) ∧
    dyadic 8 false*1000 < 368*yCost ∧
    dyadic 20 false*10^8 < 368*6*slope ∧
    (6*slope*q)/10^8*10^8 = 6*slope*q := by decide +kernel

theorem lighterDifferent :
    dyadic 15 true = 154 ∧
    15*368*slope+6*dyadic 12 false*10^8 < (6*154+368)*10^8 ∧
    6*368*slope+(dyadic 12 false+72)*10^8 < (2*154+184)*10^8 ∧
    6*92*slope < 45*10^8+46*(44200000+12001123) ∧
    7*92*slope < 45*10^8+46*(45500000+19000000) ∧
    dyadic 16 false = 180 := by decide

theorem thinLosses :
    4*46*slope < 9*10^8+23*(44200000+12001123) ∧
    8*slope < 5*slope+(82082528+35414709)/2 ∧
    16*slope < 2*splitCost*100000+82082528+35414709 ∧
    15*1000 < 92*splitCost ∧ splitCost*100000 < 5*slope ∧
    48*10^8 < 92*5*slope ∧ 66*10^8 < 92*5*slope+18*10^8 ∧
    5*slope*q/10^8*10^8 = 5*slope*q := by decide +kernel

end H2
