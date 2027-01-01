import Heddon.Boxes
open Real Finset
namespace Square
abbrev V := Fin 15
abbrev K := Fin 7
def dataV : V → Fin 6 → ℕ := ![
  ![0,0,0,0,0,0],
  ![1,1,0,0,0,1], ![0,1,1,0,1,0], ![0,0,1,1,0,1], ![1,0,0,1,1,0],
  ![1,1,1,1,0,0],
  ![1,0,1,0,1,1], ![0,1,0,1,1,1],
  ![0,1,1,1,1,1], ![1,0,1,1,1,1], ![1,1,0,1,1,1], ![1,1,1,0,1,1],
  ![1,1,1,1,2,0], ![1,1,1,1,0,2], ![1,1,1,1,2,2]]
def key : V → K := ![0,1,1,1,1,2,3,3,4,4,4,4,5,5,6]
def repV : K → V := ![0,1,5,6,8,12,14]
def num : Layer → K | .two => 2 | .three => 3 | .four => 4
noncomputable def pt (i : V) : Row := fun j => dataV i j
noncomputable def level (k : K) : ℝ := cost (pt (repV k))
noncomputable def cross (i j : V) (c : ℝ) : Row :=
  let r := (c-level (key i))/(level (key j)-level (key i))
  fun n => (1-r)*pt i n + r*pt j n
def Candidate (k : K) (y : Row) : Prop :=
  (∃ i, key i = k ∧ y = pt i) ∨
  ∃ i j, key i < k ∧ k < key j ∧ y = cross i j (level k)
namespace Box
def ptB (i : V) : R := fun j => lit (dataV i j)
def lv (k : K) := dot (ptB (repV k))
def crossB (i j : V) (k : K) : R :=
  let r := quot (sub (lv k) (lv (key i))) (sub (lv (key j)) (lv (key i)))
  fun n => plus (mul (sub (lit 1) r) (ptB i n)) (mul r (ptB j n))
def checkV (k : K) (p : R → Bool) :=
  (List.finRange 15).all fun i => if key i = k then p (ptB i) else true
def checkX (k : K) (p : R → Bool) :=
  (List.finRange 15).all fun i =>
   if key i < k then (List.finRange 15).all fun j =>
     if k < key j then p (crossB i j k) else true
   else true
def quad (a : I) := mul a a
def cube (a : I) := mul (quad a) a
def moment (c : I) (y : R) :=
  let z := mul c (dec 500)
  let a := fun i => sub (y i) z
  let b := fun i => sub z (y i)
  let q := fun i => plus (quad (a i)) (quad (b i))
  let m := sub (dot (fun i => cube (a i))) (dot (fun i => cube (b i)))
  le (plus (plus (mul (lit 600) (dot q)) (mul (lit 140) m))
        (mul (lit 49) (dot (fun i => quad (q i))))) (lit 400)
def refB (a b : I) : R := fun i => if i.val < 4 then a else b
def chi (x : I) (r y : R) := dot fun i => e (mul x (y i)) (r i)
def testH (c : I) (y : R) (x a b limit : ℕ) :=
  let r := refB (dec a) (dec b)
  lt (plus (dot r) (chi (dec x) r y)) (plus (plus (lit 2) (mul c (dec x))) (dec limit))
def base (k : Layer) (y : R) :=
  let c := lv (num k)
  let h := testH c y
  moment c y && match k with
  | .two => h 1000 700 700 290 && h 1500 1100 1170 580 && h 5150 4620 5170 3660 &&
    h 5150 4750 4940 3750
  | .three => h 1000 750 940 290 && h 1500 1150 1540 580 && h 5150 4620 6450 3640
  | .four => h 1000 860 1180 290 && h 1500 1300 1940 580 && h 5150 4660 8090 3640
def noStarB (y : R) := testH (lv 2) y 5150 4470 5340 3640
def starB := testH (lv 2) (ptB 5) 5150 4750 4940 3378
def sideB (y : R) := lt (chi (dec 3400) (fun _ => dec 3400) y) (dec 800)
def matchB (y : R) :=
  (List.finRange 6).all (fun i =>
    if i.val < 4 then le (dec 250) (y i) else le (lit 1) (y i) && le (y i) (dec 1750)) &&
    le (mul (lit 6) (plus (y 4) (y 5))) (lit 17)
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
theorem strict : (List.finRange 7).all (fun i => (List.finRange 7).all fun j =>
    if i < j then lt (lv i) (lv j) else true) = true := by decide +kernel
end Box
end Square
