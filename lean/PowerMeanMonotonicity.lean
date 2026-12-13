/-
  PowerMeanMonotonicity.lean
  Lean 4.36.0 (Init-only, zero external dependencies, -DwarningAsError=true)
  Axiom budget: strictly <= {propext, Quot.sound} (strictly constructive kernel proofs only).

  Machine-checked algebraic core and exact rational/integer witness certificates
  for the complete phase diagram of Audenaert-Kittaneh (2012/2017) Conjecture 2
  and Schatten-q distance monotonicity of weighted matrix power means.
-/

namespace PowerMeanMonotonicity

/-- Exact rational arithmetic with arbitrary-precision integers (Init-only). -/
structure Q where
  num : Int
  den : Int
  den_pos : 0 < den
deriving DecidableEq

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, by omega⟩

def mkPos (n : Int) (d : Int) (h : 0 < d := by omega) : Q := ⟨n, d, h⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def pow (a : Q) : Nat → Q
  | 0 => ofInt 1
  | n + 1 => mul a (pow a n)

/-- Exact quotient a / b for strictly positive b (b.num > 0). -/
def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.den_pos hb⟩

def isNeg (a : Q) : Bool := decide (a.num < 0)
def isPos (a : Q) : Bool := decide (0 < a.num)

/-- Semantic rational equality: a.num * b.den = b.num * a.den. -/
def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den

/-- Semantic strict inequality a < b. -/
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

theorem isNeg_iff_lt_zero (a : Q) : a.isNeg = true ↔ lt a (ofInt 0) := by
  simp [isNeg, lt, ofInt]

theorem isPos_iff_gt_zero (a : Q) : a.isPos = true ↔ lt (ofInt 0) a := by
  simp [isPos, lt, ofInt]

end Q

/-- Constructive multivariate polynomial normalizer over Int (Init-only, 0 Classical.choice). -/
inductive Poly where
  | const : Int → Poly
  | var : Nat → Poly
  | add : Poly → Poly → Poly
  | sub : Poly → Poly → Poly
  | neg : Poly → Poly
  | mul : Poly → Poly → Poly

namespace Poly

def eval (env : Nat → Int) : Poly → Int
  | const c => c
  | var i => env i
  | add p q => eval env p + eval env q
  | sub p q => eval env p - eval env q
  | neg p => -(eval env p)
  | mul p q => eval env p * eval env q

abbrev Mon := List Nat
abbrev NF := List (Mon × Int)

def insertMon (x : Nat) : Mon → Mon
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMon x ys

def mergeMon : Mon → Mon → Mon
  | [], ys => ys
  | x :: xs, ys => insertMon x (mergeMon xs ys)

def cmpMon : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if x > y then .gt else cmpMon xs ys

def insertTerm (m : Mon) (c : Int) : NF → NF
  | [] => if c = 0 then [] else [(m, c)]
  | (m2, c2) :: ys =>
    match cmpMon m m2 with
    | .lt => if c = 0 then (m2, c2) :: ys else (m, c) :: (m2, c2) :: ys
    | .gt => (m2, c2) :: insertTerm m c ys
    | .eq =>
      let c' := c + c2
      if c' = 0 then ys else (m2, c') :: ys

def addNF (xs ys : NF) : NF :=
  xs.foldl (fun acc (m, c) => insertTerm m c acc) ys

def negNF : NF → NF
  | [] => []
  | (m, c) :: xs => (m, -c) :: negNF xs

def mulTerm (m : Mon) (c : Int) (ys : NF) : NF :=
  if c = 0 then [] else ys.foldl (fun acc (m2, c2) => insertTerm (mergeMon m m2) (c * c2) acc) []

def mulNF (xs ys : NF) : NF :=
  xs.foldl (fun acc (m1, c1) => addNF acc (mulTerm m1 c1 ys)) []

def norm : Poly → NF
  | const c => if c = 0 then [] else [([], c)]
  | var i => [([i], 1)]
  | add p q => addNF (norm p) (norm q)
  | sub p q => addNF (norm p) (negNF (norm q))
  | neg p => negNF (norm p)
  | mul p q => mulNF (norm p) (norm q)

def evalMon (env : Nat → Int) : Mon → Int
  | [] => 1
  | i :: ms => env i * evalMon env ms

def evalNF (env : Nat → Int) : NF → Int
  | [] => 0
  | (m, c) :: xs => c * evalMon env m + evalNF env xs

theorem evalMon_insert (env : Nat → Int) (x : Nat) :
    ∀ ys, evalMon env (insertMon x ys) = env x * evalMon env ys
  | [] => by simp [insertMon, evalMon]
  | y :: ys => by
    unfold insertMon
    split
    · simp [evalMon]
    · simp only [evalMon, evalMon_insert env x ys]
      rw [← Int.mul_assoc, Int.mul_comm (env y) (env x), Int.mul_assoc]

theorem evalMon_merge (env : Nat → Int) :
    ∀ xs ys, evalMon env (mergeMon xs ys) = evalMon env xs * evalMon env ys
  | [], ys => by simp [mergeMon, evalMon]
  | x :: xs, ys => by
    simp only [mergeMon, evalMon, evalMon_insert, evalMon_merge env xs ys, Int.mul_assoc]

theorem cmpMon_eq (xs ys : Mon) (h : cmpMon xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [cmpMon] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [cmpMon] at h
    | cons y ys =>
      unfold cmpMon at h
      split at h
      · contradiction
      · split at h
        · contradiction
        · have hxy : x = y := by omega
          subst hxy
          exact congrArg (List.cons x) (ih ys h)

theorem evalNF_insertTerm (env : Nat → Int) (m : Mon) (c : Int) :
    ∀ ys, evalNF env (insertTerm m c ys) = c * evalMon env m + evalNF env ys
  | [] => by
    unfold insertTerm
    split
    · rename_i hc; subst hc; simp [evalNF]
    · simp [evalNF]
  | (m2, c2) :: ys => by
    unfold insertTerm
    cases hcmp : cmpMon m m2
    · dsimp only
      split
      · rename_i hc; subst hc; simp [evalNF]
      · simp [evalNF]
    · have hm := cmpMon_eq m m2 hcmp
      subst hm
      dsimp only
      split
      · rename_i hc0
        simp only [evalNF]
        have hsum : c * evalMon env m + c2 * evalMon env m = 0 := by
          rw [← Int.add_mul, hc0, Int.zero_mul]
        omega
      · simp only [evalNF, Int.add_mul]
        omega
    · dsimp only
      simp only [evalNF, evalNF_insertTerm env m c ys]
      omega

theorem evalNF_add_fold (env : Nat → Int) :
    ∀ (xs acc : NF),
      evalNF env (xs.foldl (fun a (m, c) => insertTerm m c a) acc) =
        evalNF env acc + evalNF env xs
  | [], acc => by simp [evalNF]
  | (m, c) :: xs, acc => by
    simp only [List.foldl]
    rw [evalNF_add_fold env xs, evalNF_insertTerm, evalNF]
    omega

theorem evalNF_add (env : Nat → Int) (xs ys : NF) :
    evalNF env (addNF xs ys) = evalNF env xs + evalNF env ys := by
  unfold addNF
  rw [evalNF_add_fold]
  omega

theorem evalNF_neg (env : Nat → Int) : ∀ xs, evalNF env (negNF xs) = -(evalNF env xs)
  | [] => by simp [negNF, evalNF]
  | (m, c) :: xs => by
    simp only [negNF, evalNF, evalNF_neg env xs, Int.neg_mul]
    omega

theorem evalNF_mulTerm_fold (env : Nat → Int) (m : Mon) (c : Int) :
    ∀ (ys acc : NF),
      evalNF env (ys.foldl (fun a (m2, c2) => insertTerm (mergeMon m m2) (c * c2) a) acc) =
        evalNF env acc + c * evalMon env m * evalNF env ys
  | [], acc => by simp [evalNF]
  | (m2, c2) :: ys, acc => by
    simp only [List.foldl]
    rw [evalNF_mulTerm_fold env m c ys, evalNF_insertTerm, evalMon_merge]
    have hmul : c * evalMon env m * evalNF env ((m2, c2) :: ys) =
        c * evalMon env m * (c2 * evalMon env m2) + c * evalMon env m * evalNF env ys := by
      simp only [evalNF, Int.mul_add]
    have hterm : c * c2 * (evalMon env m * evalMon env m2) = c * evalMon env m * (c2 * evalMon env m2) := by
      rw [Int.mul_assoc c c2, ← Int.mul_assoc c2, Int.mul_comm c2 (evalMon env m), Int.mul_assoc, Int.mul_assoc]
    omega

theorem evalNF_mulTerm (env : Nat → Int) (m : Mon) (c : Int) (ys : NF) :
    evalNF env (mulTerm m c ys) = c * evalMon env m * evalNF env ys := by
  unfold mulTerm
  split
  · rename_i hc
    subst hc
    simp [evalNF]
  · rw [evalNF_mulTerm_fold]
    simp [evalNF]

theorem evalNF_mul_fold (env : Nat → Int) (ys : NF) :
    ∀ (xs acc : NF),
      evalNF env (xs.foldl (fun a (m1, c1) => addNF a (mulTerm m1 c1 ys)) acc) =
        evalNF env acc + evalNF env xs * evalNF env ys
  | [], acc => by simp [evalNF]
  | (m1, c1) :: xs, acc => by
    simp only [List.foldl]
    rw [evalNF_mul_fold env ys xs]
    rw [evalNF_add, evalNF_mulTerm, evalNF, Int.add_mul]
    omega

theorem evalNF_mul (env : Nat → Int) (xs ys : NF) :
    evalNF env (mulNF xs ys) = evalNF env xs * evalNF env ys := by
  unfold mulNF
  rw [evalNF_mul_fold]
  simp [evalNF]

theorem evalNF_norm (env : Nat → Int) : ∀ p, evalNF env (norm p) = eval env p
  | const c => by
    unfold norm
    split
    · rename_i hc; subst hc; simp [evalNF, eval]
    · simp [evalNF, evalMon, eval]
  | var i => by simp [norm, evalNF, evalMon, eval]
  | add p q => by simp [norm, eval, evalNF_add, evalNF_norm]
  | sub p q => by
    simp only [norm, eval, evalNF_add, evalNF_neg, evalNF_norm]
    omega
  | neg p => by simp [norm, eval, evalNF_neg, evalNF_norm]
  | mul p q => by simp [norm, eval, evalNF_mul, evalNF_norm]

theorem sound (env : Nat → Int) (p q : Poly) (h : norm p = norm q) : eval env p = eval env q := by
  rw [← evalNF_norm env p, ← evalNF_norm env q, h]

end Poly

/-- Real 2x2 symmetric matrix over Int: [[a11, a12], [a12, a22]]. -/
structure Sym2 where
  a11 : Int
  a12 : Int
  a22 : Int
deriving DecidableEq

namespace Sym2

def add (X Y : Sym2) : Sym2 := ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a22 + Y.a22⟩
def sub (X Y : Sym2) : Sym2 := ⟨X.a11 - Y.a11, X.a12 - Y.a12, X.a22 - Y.a22⟩
def smul (c : Int) (X : Sym2) : Sym2 := ⟨c * X.a11, c * X.a12, c * X.a22⟩
def sq (X : Sym2) : Sym2 :=
  ⟨X.a11 * X.a11 + X.a12 * X.a12, X.a12 * (X.a11 + X.a22), X.a12 * X.a12 + X.a22 * X.a22⟩

def tr (X : Sym2) : Int := X.a11 + X.a22
def det (X : Sym2) : Int := X.a11 * X.a22 - X.a12 * X.a12

/-- Frobenius inner product Tr(X Y) for 2x2 symmetric matrices. -/
def trProd (X Y : Sym2) : Int := X.a11 * Y.a11 + 2 * X.a12 * Y.a12 + X.a22 * Y.a22

/-- Tr(A (B C)) = Tr(A B C) for 2x2 symmetric matrices A, B, C. -/
def tr3 (A B C : Sym2) : Int :=
  let bc11 := B.a11 * C.a11 + B.a12 * C.a12
  let bc12 := B.a11 * C.a12 + B.a12 * C.a22
  let bc21 := B.a12 * C.a11 + B.a22 * C.a12
  let bc22 := B.a12 * C.a12 + B.a22 * C.a22
  A.a11 * bc11 + A.a12 * bc21 + A.a12 * bc12 + A.a22 * bc22

/-- Tr(A H B H) for 2x2 symmetric matrices A, B, H. -/
def trAHBH (A B H : Sym2) : Int :=
  let ah11 := A.a11 * H.a11 + A.a12 * H.a12
  let ah12 := A.a11 * H.a12 + A.a12 * H.a22
  let ah21 := A.a12 * H.a11 + A.a22 * H.a12
  let ah22 := A.a12 * H.a12 + A.a22 * H.a22
  let bh11 := B.a11 * H.a11 + B.a12 * H.a12
  let bh12 := B.a11 * H.a12 + B.a12 * H.a22
  let bh21 := B.a12 * H.a11 + B.a22 * H.a12
  let bh22 := B.a12 * H.a12 + B.a22 * H.a22
  ah11 * bh11 + ah12 * bh21 + ah21 * bh12 + ah22 * bh22

/-- Constructive nonnegativity of an integer square (0 Classical.choice). -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]
    omega

/--
  Theorem 5 (Algebraic Core): Universal p = 1/2 master identity for arbitrary 2x2 symmetric A, B
  and arbitrary integer weights t, s with D = t + s:
    (t A + s B)^2 - D^2 B^2 = t D (A^2 - B^2) - t s (A - B)^2.
-/
theorem half_master_identity (A B : Sym2) (t s : Int) :
    let D := t + s
    let C := add (smul t A) (smul s B)
    sub (sq C) (smul (D * D) (sq B)) =
      sub (smul (t * D) (sub (sq A) (sq B))) (smul (t * s) (sq (sub A B))) := by
  cases A with
  | mk a11 a12 a22 =>
    cases B with
    | mk b11 b12 b22 =>
      let env : Nat → Int := fun
        | 0 => a11 | 1 => a12 | 2 => a22
        | 3 => b11 | 4 => b12 | 5 => b22
        | 6 => t   | 7 => s   | _ => 0
      let pa11 := Poly.var 0; let pa12 := Poly.var 1; let pa22 := Poly.var 2
      let pb11 := Poly.var 3; let pb12 := Poly.var 4; let pb22 := Poly.var 5
      let pt := Poly.var 6; let ps := Poly.var 7
      let pD := Poly.add pt ps
      let pc11 := Poly.add (Poly.mul pt pa11) (Poly.mul ps pb11)
      let pc12 := Poly.add (Poly.mul pt pa12) (Poly.mul ps pb12)
      let pc22 := Poly.add (Poly.mul pt pa22) (Poly.mul ps pb22)
      let ph11 := Poly.sub pa11 pb11; let ph12 := Poly.sub pa12 pb12; let ph22 := Poly.sub pa22 pb22
      simp only [add, sub, smul, sq]
      congr 1
      · exact Poly.sound env
          (Poly.sub (Poly.add (Poly.mul pc11 pc11) (Poly.mul pc12 pc12))
            (Poly.mul (Poly.mul pD pD) (Poly.add (Poly.mul pb11 pb11) (Poly.mul pb12 pb12))))
          (Poly.sub (Poly.mul (Poly.mul pt pD) (Poly.sub (Poly.add (Poly.mul pa11 pa11) (Poly.mul pa12 pa12))
            (Poly.add (Poly.mul pb11 pb11) (Poly.mul pb12 pb12))))
            (Poly.mul (Poly.mul pt ps) (Poly.add (Poly.mul ph11 ph11) (Poly.mul ph12 ph12))))
          (by decide)
      · exact Poly.sound env
          (Poly.sub (Poly.mul pc12 (Poly.add pc11 pc22))
            (Poly.mul (Poly.mul pD pD) (Poly.mul pb12 (Poly.add pb11 pb22))))
          (Poly.sub (Poly.mul (Poly.mul pt pD) (Poly.sub (Poly.mul pa12 (Poly.add pa11 pa22))
            (Poly.mul pb12 (Poly.add pb11 pb22))))
            (Poly.mul (Poly.mul pt ps) (Poly.mul ph12 (Poly.add ph11 ph22))))
          (by decide)
      · exact Poly.sound env
          (Poly.sub (Poly.add (Poly.mul pc12 pc12) (Poly.mul pc22 pc22))
            (Poly.mul (Poly.mul pD pD) (Poly.add (Poly.mul pb12 pb12) (Poly.mul pb22 pb22))))
          (Poly.sub (Poly.mul (Poly.mul pt pD) (Poly.sub (Poly.add (Poly.mul pa12 pa12) (Poly.mul pa22 pa22))
            (Poly.add (Poly.mul pb12 pb12) (Poly.mul pb22 pb22))))
            (Poly.mul (Poly.mul pt ps) (Poly.add (Poly.mul ph12 ph12) (Poly.mul ph22 ph22))))
          (by decide)

/--
  Theorem 5 (Contraction Factor): For arbitrary t, D:
    t * D + t * (D - t) = D^2 - (D - t)^2 <= D^2.
-/
theorem contraction_factor_identity (t D : Int) :
    t * D + t * (D - t) = D * D - (D - t) * (D - t) := by
  let env : Nat → Int := fun | 0 => t | 1 => D | _ => 0
  let pt := Poly.var 0; let pD := Poly.var 1
  exact Poly.sound env
    (Poly.add (Poly.mul pt pD) (Poly.mul pt (Poly.sub pD pt)))
    (Poly.sub (Poly.mul pD pD) (Poly.mul (Poly.sub pD pt) (Poly.sub pD pt)))
    (by decide)

theorem contraction_factor_le_one (t D : Int) :
    t * D + t * (D - t) ≤ D * D := by
  have hsq : 0 ≤ (D - t) * (D - t) := sq_nonneg (D - t)
  have hid := contraction_factor_identity t D
  omega

/--
  Theorem 4/5 (p = 1/2 Sum-of-Squares Identity):
  For arbitrary 2x2 symmetric matrices A, B with H = A - B:
    2 Tr(A (A^2 - B^2) (A - B)) = 2 Tr(A^2 (A - B)^2) + 2 Tr(A (A - B) B (A - B)).
-/
theorem half_sos_identity (A B : Sym2) :
    let H := sub A B
    2 * tr3 A (sub (sq A) (sq B)) H =
      2 * trProd (sq A) (sq H) + 2 * trAHBH A B H := by
  cases A with
  | mk a11 a12 a22 =>
    cases B with
    | mk b11 b12 b22 =>
      let env : Nat → Int := fun
        | 0 => a11 | 1 => a12 | 2 => a22
        | 3 => b11 | 4 => b12 | 5 => b22 | _ => 0
      let pa11 := Poly.var 0; let pa12 := Poly.var 1; let pa22 := Poly.var 2
      let pb11 := Poly.var 3; let pb12 := Poly.var 4; let pb22 := Poly.var 5
      let ph11 := Poly.sub pa11 pb11; let ph12 := Poly.sub pa12 pb12; let ph22 := Poly.sub pa22 pb22
      let pa2_11 := Poly.add (Poly.mul pa11 pa11) (Poly.mul pa12 pa12)
      let pa2_12 := Poly.mul pa12 (Poly.add pa11 pa22)
      let pa2_22 := Poly.add (Poly.mul pa12 pa12) (Poly.mul pa22 pa22)
      let pb2_11 := Poly.add (Poly.mul pb11 pb11) (Poly.mul pb12 pb12)
      let pb2_12 := Poly.mul pb12 (Poly.add pb11 pb22)
      let pb2_22 := Poly.add (Poly.mul pb12 pb12) (Poly.mul pb22 pb22)
      let d11 := Poly.sub pa2_11 pb2_11; let d12 := Poly.sub pa2_12 pb2_12; let d22 := Poly.sub pa2_22 pb2_22
      let bc11 := Poly.add (Poly.mul d11 ph11) (Poly.mul d12 ph12)
      let bc12 := Poly.add (Poly.mul d11 ph12) (Poly.mul d12 ph22)
      let bc21 := Poly.add (Poly.mul d12 ph11) (Poly.mul d22 ph12)
      let bc22 := Poly.add (Poly.mul d12 ph12) (Poly.mul d22 ph22)
      let p_tr3 := Poly.add (Poly.add (Poly.add (Poly.mul pa11 bc11) (Poly.mul pa12 bc21)) (Poly.mul pa12 bc12)) (Poly.mul pa22 bc22)
      let ph2_11 := Poly.add (Poly.mul ph11 ph11) (Poly.mul ph12 ph12)
      let ph2_12 := Poly.mul ph12 (Poly.add ph11 ph22)
      let ph2_22 := Poly.add (Poly.mul ph12 ph12) (Poly.mul ph22 ph22)
      let p_trP := Poly.add (Poly.add (Poly.mul pa2_11 ph2_11) (Poly.mul (Poly.mul (Poly.const 2) pa2_12) ph2_12)) (Poly.mul pa2_22 ph2_22)
      let ah11 := Poly.add (Poly.mul pa11 ph11) (Poly.mul pa12 ph12)
      let ah12 := Poly.add (Poly.mul pa11 ph12) (Poly.mul pa12 ph22)
      let ah21 := Poly.add (Poly.mul pa12 ph11) (Poly.mul pa22 ph12)
      let ah22 := Poly.add (Poly.mul pa12 ph12) (Poly.mul pa22 ph22)
      let bh11 := Poly.add (Poly.mul pb11 ph11) (Poly.mul pb12 ph12)
      let bh12 := Poly.add (Poly.mul pb11 ph12) (Poly.mul pb12 ph22)
      let bh21 := Poly.add (Poly.mul pb12 ph11) (Poly.mul pb22 ph12)
      let bh22 := Poly.add (Poly.mul pb12 ph12) (Poly.mul pb22 ph22)
      let p_ahbh := Poly.add (Poly.add (Poly.add (Poly.mul ah11 bh11) (Poly.mul ah12 bh21)) (Poly.mul ah21 bh12)) (Poly.mul ah22 bh22)
      simp only [sub, sq, tr3, trProd, trAHBH]
      exact Poly.sound env
        (Poly.mul (Poly.const 2) p_tr3)
        (Poly.add (Poly.mul (Poly.const 2) p_trP) (Poly.mul (Poly.const 2) p_ahbh))
        (by decide)

theorem half_sos_term1_nonneg (a1 a2 : Int) (H : Sym2) :
    0 ≤ trProd (sq ⟨a1, 0, a2⟩) (sq H) := by
  cases H with
  | mk h11 h12 h22 =>
    have h1 : 0 ≤ (a1 * h11) * (a1 * h11) := sq_nonneg _
    have h2 : 0 ≤ (a1 * h12) * (a1 * h12) := sq_nonneg _
    have h3 : 0 ≤ (a2 * h12) * (a2 * h12) := sq_nonneg _
    have h4 : 0 ≤ (a2 * h22) * (a2 * h22) := sq_nonneg _
    have heq :
        trProd (sq ⟨a1, 0, a2⟩) (sq ⟨h11, h12, h22⟩) =
          (a1 * h11) * (a1 * h11) + (a1 * h12) * (a1 * h12) +
          (a2 * h12) * (a2 * h12) + (a2 * h22) * (a2 * h22) := by
      let env : Nat → Int := fun | 0 => a1 | 1 => a2 | 2 => h11 | 3 => h12 | 4 => h22 | _ => 0
      let pa1 := Poly.var 0; let pa2 := Poly.var 1
      let ph11 := Poly.var 2; let ph12 := Poly.var 3; let ph22 := Poly.var 4
      let z := Poly.const 0
      simp only [trProd, sq]
      exact Poly.sound env
        (Poly.add
          (Poly.add
            (Poly.mul (Poly.add (Poly.mul pa1 pa1) (Poly.mul z z)) (Poly.add (Poly.mul ph11 ph11) (Poly.mul ph12 ph12)))
            (Poly.mul (Poly.mul (Poly.const 2) (Poly.mul z (Poly.add pa1 pa2))) (Poly.mul ph12 (Poly.add ph11 ph22))))
          (Poly.mul (Poly.add (Poly.mul z z) (Poly.mul pa2 pa2)) (Poly.add (Poly.mul ph12 ph12) (Poly.mul ph22 ph22))))
        (Poly.add (Poly.add (Poly.add
          (Poly.mul (Poly.mul pa1 ph11) (Poly.mul pa1 ph11))
          (Poly.mul (Poly.mul pa1 ph12) (Poly.mul pa1 ph12)))
          (Poly.mul (Poly.mul pa2 ph12) (Poly.mul pa2 ph12)))
          (Poly.mul (Poly.mul pa2 ph22) (Poly.mul pa2 ph22)))
        (by decide)
    omega

theorem quad_psd_nonneg (b11 b12 b22 x y : Int)
    (hb11 : 0 ≤ b11) (hb22 : 0 ≤ b22) (hdet : b12 * b12 ≤ b11 * b22) :
    0 ≤ b11 * x * x + 2 * b12 * x * y + b22 * y * y := by
  by_cases h0 : b11 = 0
  · subst h0
    have h12 : b12 = 0 := by
      have hs : 0 ≤ b12 * b12 := sq_nonneg b12
      have hsq0 : b12 * b12 = 0 := by omega
      exact (Int.mul_eq_zero.mp hsq0).elim id id
    subst h12
    have hy2 : 0 ≤ y * y := sq_nonneg y
    have hm : 0 ≤ b22 * (y * y) := Int.mul_nonneg hb22 hy2
    have heq : 0 * x * x + 2 * 0 * x * y + b22 * y * y = b22 * (y * y) := by
      simp [Int.mul_assoc]
    omega
  · have hb11_pos : 0 < b11 := by omega
    have h1 : 0 ≤ (b11 * x + b12 * y) * (b11 * x + b12 * y) := sq_nonneg _
    have h2 : 0 ≤ (b11 * b22 - b12 * b12) * (y * y) :=
      Int.mul_nonneg (by omega) (sq_nonneg y)
    have hid :
        b11 * (b11 * x * x + 2 * b12 * x * y + b22 * y * y) =
          (b11 * x + b12 * y) * (b11 * x + b12 * y) + (b11 * b22 - b12 * b12) * (y * y) := by
      let env : Nat → Int := fun | 0 => b11 | 1 => b12 | 2 => b22 | 3 => x | 4 => y | _ => 0
      let p11 := Poly.var 0; let p12 := Poly.var 1; let p22 := Poly.var 2
      let px := Poly.var 3; let py := Poly.var 4
      exact Poly.sound env
        (Poly.mul p11 (Poly.add (Poly.add (Poly.mul (Poly.mul p11 px) px) (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) p12) px) py)) (Poly.mul (Poly.mul p22 py) py)))
        (Poly.add (Poly.mul (Poly.add (Poly.mul p11 px) (Poly.mul p12 py)) (Poly.add (Poly.mul p11 px) (Poly.mul p12 py)))
          (Poly.mul (Poly.sub (Poly.mul p11 p22) (Poly.mul p12 p12)) (Poly.mul py py)))
        (by decide)
    have hprod : 0 ≤ b11 * (b11 * x * x + 2 * b12 * x * y + b22 * y * y) := by omega
    by_cases hge : 0 ≤ b11 * x * x + 2 * b12 * x * y + b22 * y * y
    · exact hge
    · have hpos : 0 < b11 * (-(b11 * x * x + 2 * b12 * x * y + b22 * y * y)) :=
        Int.mul_pos hb11_pos (by omega)
      have hneg : b11 * (-(b11 * x * x + 2 * b12 * x * y + b22 * y * y)) =
          -(b11 * (b11 * x * x + 2 * b12 * x * y + b22 * y * y)) := Int.mul_neg _ _
      omega

theorem half_sos_term2_nonneg (a1 a2 : Int) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (B H : Sym2) (hb11 : 0 ≤ B.a11) (hb22 : 0 ≤ B.a22) (hdet : B.a12 * B.a12 ≤ B.a11 * B.a22) :
    0 ≤ trAHBH ⟨a1, 0, a2⟩ B H := by
  cases B with
  | mk b11 b12 b22 =>
    cases H with
    | mk h11 h12 h22 =>
      have q1 := quad_psd_nonneg b11 b12 b22 h11 h12 hb11 hb22 hdet
      have q2 := quad_psd_nonneg b11 b12 b22 h12 h22 hb11 hb22 hdet
      have t1 : 0 ≤ a1 * (b11 * h11 * h11 + 2 * b12 * h11 * h12 + b22 * h12 * h12) :=
        Int.mul_nonneg ha1 q1
      have t2 : 0 ≤ a2 * (b11 * h12 * h12 + 2 * b12 * h12 * h22 + b22 * h22 * h22) :=
        Int.mul_nonneg ha2 q2
      have heq :
          trAHBH ⟨a1, 0, a2⟩ ⟨b11, b12, b22⟩ ⟨h11, h12, h22⟩ =
            a1 * (b11 * h11 * h11 + 2 * b12 * h11 * h12 + b22 * h12 * h12) +
            a2 * (b11 * h12 * h12 + 2 * b12 * h12 * h22 + b22 * h22 * h22) := by
        let env : Nat → Int := fun
          | 0 => a1 | 1 => a2 | 2 => b11 | 3 => b12 | 4 => b22
          | 5 => h11 | 6 => h12 | 7 => h22 | _ => 0
        let pa1 := Poly.var 0; let pa2 := Poly.var 1
        let pb11 := Poly.var 2; let pb12 := Poly.var 3; let pb22 := Poly.var 4
        let ph11 := Poly.var 5; let ph12 := Poly.var 6; let ph22 := Poly.var 7
        let z := Poly.const 0
        let ah11 := Poly.add (Poly.mul pa1 ph11) (Poly.mul z ph12)
        let ah12 := Poly.add (Poly.mul pa1 ph12) (Poly.mul z ph22)
        let ah21 := Poly.add (Poly.mul z ph11) (Poly.mul pa2 ph12)
        let ah22 := Poly.add (Poly.mul z ph12) (Poly.mul pa2 ph22)
        let bh11 := Poly.add (Poly.mul pb11 ph11) (Poly.mul pb12 ph12)
        let bh12 := Poly.add (Poly.mul pb11 ph12) (Poly.mul pb12 ph22)
        let bh21 := Poly.add (Poly.mul pb12 ph11) (Poly.mul pb22 ph12)
        let bh22 := Poly.add (Poly.mul pb12 ph12) (Poly.mul pb22 ph22)
        simp only [trAHBH]
        exact Poly.sound env
          (Poly.add (Poly.add (Poly.add (Poly.mul ah11 bh11) (Poly.mul ah12 bh21)) (Poly.mul ah21 bh12)) (Poly.mul ah22 bh22))
          (Poly.add
            (Poly.mul pa1 (Poly.add (Poly.add (Poly.mul (Poly.mul pb11 ph11) ph11) (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pb12) ph11) ph12)) (Poly.mul (Poly.mul pb22 ph12) ph12)))
            (Poly.mul pa2 (Poly.add (Poly.add (Poly.mul (Poly.mul pb11 ph12) ph12) (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pb12) ph12) ph22)) (Poly.mul (Poly.mul pb22 ph22) ph22))))
          (by decide)
      omega

theorem half_g_nonneg_psd (a1 a2 : Int) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (B : Sym2) (hb11 : 0 ≤ B.a11) (hb22 : 0 ≤ B.a22) (hdet : B.a12 * B.a12 ≤ B.a11 * B.a22) :
    let A : Sym2 := ⟨a1, 0, a2⟩
    let H := sub A B
    0 ≤ 2 * tr3 A (sub (sq A) (sq B)) H := by
  have hid := half_sos_identity ⟨a1, 0, a2⟩ B
  have h1 := half_sos_term1_nonneg a1 a2 (sub ⟨a1, 0, a2⟩ B)
  have h2 := half_sos_term2_nonneg a1 a2 ha1 ha2 B (sub ⟨a1, 0, a2⟩ B) hb11 hb22 hdet
  dsimp only at hid ⊢
  omega

end Sym2

-- ============================================================================
-- Theorem 4: Algebraic Cores (Kernel Decomposition & Rank-1 Discriminant)
-- ============================================================================

theorem twobytwo_spectral_decomp (r a1 a2 a1r a2r a1rm1 a2rm1 K B11 B22 B12 Br11 Br22 Br12 : Int) :
    let L12 := a1rm1 + a2rm1 + K
    r * a1rm1 * (a1 - B11) * (a1r - Br11) +
      r * a2rm1 * (a2 - B22) * (a2r - Br22) +
      2 * L12 * B12 * Br12 =
    (r * a1rm1 * (a1 - B11) * (a1r - Br11) + 2 * a1rm1 * B12 * Br12) +
    (r * a2rm1 * (a2 - B22) * (a2r - Br22) + 2 * a2rm1 * B12 * Br12) +
    2 * K * B12 * Br12 := by
  let env : Nat → Int := fun
    | 0 => r | 1 => a1 | 2 => a2 | 3 => a1r | 4 => a2r | 5 => a1rm1 | 6 => a2rm1
    | 7 => K | 8 => B11 | 9 => B22 | 10 => B12 | 11 => Br11 | 12 => Br22 | 13 => Br12 | _ => 0
  let pr := Poly.var 0; let pa1 := Poly.var 1; let pa2 := Poly.var 2
  let pa1r := Poly.var 3; let pa2r := Poly.var 4; let pa1m := Poly.var 5; let pa2m := Poly.var 6
  let pK := Poly.var 7; let pB11 := Poly.var 8; let pB22 := Poly.var 9; let pB12 := Poly.var 10
  let pBr11 := Poly.var 11; let pBr22 := Poly.var 12; let pBr12 := Poly.var 13
  let pL12 := Poly.add (Poly.add pa1m pa2m) pK
  let t1 := Poly.mul (Poly.mul (Poly.mul pr pa1m) (Poly.sub pa1 pB11)) (Poly.sub pa1r pBr11)
  let t2 := Poly.mul (Poly.mul (Poly.mul pr pa2m) (Poly.sub pa2 pB22)) (Poly.sub pa2r pBr22)
  exact Poly.sound env
    (Poly.add (Poly.add t1 t2) (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pL12) pB12) pBr12))
    (Poly.add (Poly.add
      (Poly.add t1 (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pa1m) pB12) pBr12))
      (Poly.add t2 (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pa2m) pB12) pBr12)))
      (Poly.mul (Poly.mul (Poly.mul (Poly.const 2) pK) pB12) pBr12))
    (by decide)

theorem kr_identity_r3 (x y : Int) :
    (x * x + x * y + y * y) - x * x - y * y = x * y := by
  omega

theorem kr_identity_r4 (x y : Int) :
    (x * x * x + x * x * y + x * y * y + y * y * y) - x * x * x - y * y * y =
      x * y * (x + y) := by
  let env : Nat → Int := fun | 0 => x | 1 => y | _ => 0
  let px := Poly.var 0; let py := Poly.var 1
  exact Poly.sound env
    (Poly.sub (Poly.sub
      (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.mul px px) px) (Poly.mul (Poly.mul px px) py))
        (Poly.mul (Poly.mul px py) py)) (Poly.mul (Poly.mul py py) py))
      (Poly.mul (Poly.mul px px) px)) (Poly.mul (Poly.mul py py) py))
    (Poly.mul (Poly.mul px py) (Poly.add px py))
    (by decide)

theorem kr_identity_r5 (x y : Int) :
    (x * x * x * x + x * x * x * y + x * x * y * y + x * y * y * y + y * y * y * y) -
      x * x * x * x - y * y * y * y = x * y * (x * x + x * y + y * y) := by
  let env : Nat → Int := fun | 0 => x | 1 => y | _ => 0
  let px := Poly.var 0; let py := Poly.var 1
  let p4 := fun a b c d => Poly.mul (Poly.mul (Poly.mul a b) c) d
  exact Poly.sound env
    (Poly.sub (Poly.sub
      (Poly.add (Poly.add (Poly.add (Poly.add (p4 px px px px) (p4 px px px py))
        (p4 px px py py)) (p4 px py py py)) (p4 py py py py))
      (p4 px px px px)) (p4 py py py py))
    (Poly.mul (Poly.mul px py) (Poly.add (Poly.add (Poly.mul px px) (Poly.mul px py)) (Poly.mul py py)))
    (by decide)

theorem kr_nonneg_r3 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Int.mul_nonneg hx hy

theorem kr_nonneg_r4 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y * (x + y) :=
  Int.mul_nonneg (Int.mul_nonneg hx hy) (by omega)

theorem kr_nonneg_r5 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x * y * (x * x + x * y + y * y) := by
  have h1 : 0 ≤ x * x := Sym2.sq_nonneg x
  have h2 : 0 ≤ y * y := Sym2.sq_nonneg y
  have h3 : 0 ≤ x * y := Int.mul_nonneg hx hy
  exact Int.mul_nonneg h3 (by omega)

theorem offdiag_prod_nonneg (b1 b2 br1 br2 c s : Int)
    (hmono : 0 ≤ (b1 - b2) * (br1 - br2)) :
    0 ≤ ((b1 - b2) * c * s) * ((br1 - br2) * c * s) := by
  have hcs : 0 ≤ (c * s) * (c * s) := Sym2.sq_nonneg (c * s)
  have hid : ((b1 - b2) * c * s) * ((br1 - br2) * c * s) =
      ((b1 - b2) * (br1 - br2)) * ((c * s) * (c * s)) := by
    let env : Nat → Int := fun | 0 => b1 - b2 | 1 => br1 - br2 | 2 => c | 3 => s | _ => 0
    let pd := Poly.var 0; let pdr := Poly.var 1; let pc := Poly.var 2; let ps := Poly.var 3
    exact Poly.sound env
      (Poly.mul (Poly.mul (Poly.mul pd pc) ps) (Poly.mul (Poly.mul pdr pc) ps))
      (Poly.mul (Poly.mul pd pdr) (Poly.mul (Poly.mul pc ps) (Poly.mul pc ps)))
      (by decide)
  rw [hid]
  exact Int.mul_nonneg hmono hcs

theorem rank1_discriminant_identity (p a y yp : Int) :
    let Q := (1 - a * y) * (1 - a * yp) + 2 * p * a * (1 - a) * y * yp
    let B := y + yp - 2 * p * y * yp
    let A := (1 - 2 * p) * y * yp
    4 * A * Q = (2 * A * a - B) * (2 * A * a - B) + 4 * A - B * B := by
  let env : Nat → Int := fun | 0 => p | 1 => a | 2 => y | 3 => yp | _ => 0
  let pp := Poly.var 0; let pa := Poly.var 1; let py := Poly.var 2; let pyp := Poly.var 3
  let one := Poly.const 1; let two := Poly.const 2; let four := Poly.const 4
  let pQ := Poly.add
    (Poly.mul (Poly.sub one (Poly.mul pa py)) (Poly.sub one (Poly.mul pa pyp)))
    (Poly.mul (Poly.mul (Poly.mul (Poly.mul (Poly.mul two pp) pa) (Poly.sub one pa)) py) pyp)
  let pB := Poly.sub (Poly.add py pyp) (Poly.mul (Poly.mul (Poly.mul two pp) py) pyp)
  let pA := Poly.mul (Poly.mul (Poly.sub one (Poly.mul two pp)) py) pyp
  let pV := Poly.sub (Poly.mul (Poly.mul two pA) pa) pB
  exact Poly.sound env
    (Poly.mul (Poly.mul four pA) pQ)
    (Poly.sub (Poly.add (Poly.mul pV pV) (Poly.mul four pA)) (Poly.mul pB pB))
    (by decide)

theorem thm2_exact_identity (p z zp : Int) :
    z * z * zp * (1 - zp)
    + z * z * (2 * zp - z) * (1 - zp)
    + 2 * p * z * (1 - z) * (2 - z) * zp
    = -(z * z * z) * (1 - zp)
    + 2 * p * z * (1 - z) * (2 - z) * zp
    + 3 * z * z * zp * (1 - zp) := by
  let env : Nat → Int := fun | 0 => p | 1 => z | 2 => zp | _ => 0
  let pp := Poly.var 0; let pz := Poly.var 1; let pzp := Poly.var 2
  let one := Poly.const 1; let two := Poly.const 2; let three := Poly.const 3
  let pz2 := Poly.mul pz pz
  let pz3 := Poly.mul pz2 pz
  let omzp := Poly.sub one pzp
  let off := Poly.mul (Poly.mul (Poly.mul (Poly.mul (Poly.mul two pp) pz) (Poly.sub one pz)) (Poly.sub two pz)) pzp
  let lhs := Poly.add (Poly.add
    (Poly.mul (Poly.mul pz2 pzp) omzp)
    (Poly.mul (Poly.mul pz2 (Poly.sub (Poly.mul two pzp) pz)) omzp)) off
  let rhs := Poly.add (Poly.add
    (Poly.mul (Poly.neg pz3) omzp) off)
    (Poly.mul (Poly.mul (Poly.mul (Poly.mul three pz) pz) pzp) omzp)
  exact Poly.sound env lhs rhs (by decide)

-- ============================================================================
-- Exact Rational Counterexample Certificates (Verified via Q + kernel decide)
-- ============================================================================

def g_q2_posInt (z y1 y2 c s : Q) (p : Nat) (hp : 0 < p)
    (hzp : 0 < (Q.sub (Q.ofInt 1) (Q.pow z p)).num)
    (hzpm1 : 0 < (Q.pow z (p - 1)).num) : Q :=
  let c2 := Q.mul c c
  let s2 := Q.mul s s
  let cs := Q.mul c s
  let Y11 := Q.add (Q.mul y1 c2) (Q.mul y2 s2)
  let Y22 := Q.add (Q.mul y1 s2) (Q.mul y2 c2)
  let Y12 := Q.mul (Q.sub y1 y2) cs
  let zp := Q.pow z p
  let yp1 := Q.pow y1 p
  let yp2 := Q.pow y2 p
  let Yp11 := Q.add (Q.mul yp1 c2) (Q.mul yp2 s2)
  let Yp22 := Q.add (Q.mul yp1 s2) (Q.mul yp2 c2)
  let Yp12 := Q.mul (Q.sub yp1 yp2) cs
  let one := Q.ofInt 1
  let L11 : Q := ⟨1, Int.ofNat p, Int.ofNat_lt.mpr hp⟩
  let L22 := Q.divPos L11 (Q.pow z (p - 1)) hzpm1
  let L12 := Q.divPos (Q.sub one z) (Q.sub one zp) hzp
  let t1 := Q.mul (Q.mul (Q.sub one Y11) L11) (Q.sub one Yp11)
  let t2 := Q.mul (Q.mul (Q.sub z Y22) L22) (Q.sub zp Yp22)
  let t3 := Q.mul (Q.mul (Q.ofInt 2) L12) (Q.mul Y12 Yp12)
  Q.add (Q.add t1 t2) t3

theorem pyth_99_20_101 :
    Q.eqv (Q.add (Q.pow (Q.mkPos 99 101) 2) (Q.pow (Q.mkPos 20 101) 2)) (Q.ofInt 1) := by
  simp only [Q.eqv]; decide

theorem thm2_witness_p3_neg :
    Q.lt (g_q2_posInt (Q.mkPos 1 8) (Q.ofInt 1) (Q.mkPos 1 1000)
          (Q.mkPos 99 101) (Q.mkPos 20 101) 3 (by omega) (by decide) (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

theorem pyth_12_5_13 :
    Q.eqv (Q.add (Q.pow (Q.mkPos 12 13) 2) (Q.pow (Q.mkPos 5 13) 2)) (Q.ofInt 1) := by
  simp only [Q.eqv]; decide

theorem thm2_witness_p4_neg :
    Q.lt (g_q2_posInt (Q.mkPos 1 4) (Q.ofInt 1) (Q.mkPos 1 1000)
          (Q.mkPos 12 13) (Q.mkPos 5 13) 4 (by omega) (by decide) (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

theorem pyth_15_8_17 :
    Q.eqv (Q.add (Q.pow (Q.mkPos 15 17) 2) (Q.pow (Q.mkPos 8 17) 2)) (Q.ofInt 1) := by
  simp only [Q.eqv]; decide

theorem thm2_witness_p6_neg :
    Q.lt (g_q2_posInt (Q.mkPos 1 4) (Q.ofInt 1) (Q.mkPos 1 1000)
          (Q.mkPos 15 17) (Q.mkPos 8 17) 6 (by omega) (by decide) (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

def g_q2_5_2 (u v c s : Q)
    (hzp : 0 < (Q.sub (Q.ofInt 1) (Q.pow u 5)).num)
    (hu3 : 0 < (Q.pow u 3).num) : Q :=
  let one := Q.ofInt 1
  let z := Q.pow u 2
  let zp := Q.pow u 5
  let y1 := one
  let y2 := Q.pow v 2
  let yp1 := one
  let yp2 := Q.pow v 5
  let c2 := Q.mul c c
  let s2 := Q.mul s s
  let cs := Q.mul c s
  let Y11 := Q.add (Q.mul y1 c2) (Q.mul y2 s2)
  let Y22 := Q.add (Q.mul y1 s2) (Q.mul y2 c2)
  let Y12 := Q.mul (Q.sub y1 y2) cs
  let Yp11 := Q.add (Q.mul yp1 c2) (Q.mul yp2 s2)
  let Yp22 := Q.add (Q.mul yp1 s2) (Q.mul yp2 c2)
  let Yp12 := Q.mul (Q.sub yp1 yp2) cs
  let L11 := Q.mkPos 2 5
  let L22 := Q.divPos L11 (Q.pow u 3) hu3
  let L12 := Q.divPos (Q.sub one z) (Q.sub one zp) hzp
  let t1 := Q.mul (Q.mul (Q.sub one Y11) L11) (Q.sub one Yp11)
  let t2 := Q.mul (Q.mul (Q.sub z Y22) L22) (Q.sub zp Yp22)
  let t3 := Q.mul (Q.mul (Q.ofInt 2) L12) (Q.mul Y12 Yp12)
  Q.add (Q.add t1 t2) t3

theorem pyth_899_60_901 :
    Q.eqv (Q.add (Q.pow (Q.mkPos 899 901) 2) (Q.pow (Q.mkPos 60 901) 2)) (Q.ofInt 1) := by
  simp only [Q.eqv]; decide

theorem thm2_witness_p5_2_neg :
    Q.lt (g_q2_5_2 (Q.mkPos 1 10) (Q.mkPos 1 1000) (Q.mkPos 899 901) (Q.mkPos 60 901)
          (by decide) (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

def sym2_p2_data (z y1 y2 c s : Q) (hz : 0 < z.num) (h1z : 0 < (Q.add (Q.ofInt 1) z).num) :
    (Q × Q × Q) × (Q × Q × Q) :=
  let one := Q.ofInt 1
  let c2 := Q.mul c c
  let s2 := Q.mul s s
  let cs := Q.mul c s
  let Y11 := Q.add (Q.mul y1 c2) (Q.mul y2 s2)
  let Y22 := Q.add (Q.mul y1 s2) (Q.mul y2 c2)
  let Y12 := Q.mul (Q.sub y1 y2) cs
  let y1s := Q.mul y1 y1
  let y2s := Q.mul y2 y2
  let Yp11 := Q.add (Q.mul y1s c2) (Q.mul y2s s2)
  let Yp22 := Q.add (Q.mul y1s s2) (Q.mul y2s c2)
  let Yp12 := Q.mul (Q.sub y1s y2s) cs
  let D11 := Q.mul (Q.mkPos 1 2) (Q.sub one Yp11)
  let D22 := Q.mul (Q.divPos (Q.mkPos 1 2) z hz) (Q.sub (Q.mul z z) Yp22)
  let D12 := Q.neg (Q.mul (Q.divPos one (Q.add one z) h1z) Yp12)
  let M11 := Q.sub one Y11
  let M22 := Q.sub z Y22
  let M12 := Q.neg Y12
  ((M11, M12, M22), (D11, D12, D22))

theorem thm3_witness_q1_p2_neg :
    let ((M11, M12, M22), (D11, D12, D22)) :=
      sym2_p2_data (Q.mkPos 1 100) (Q.ofInt 2) (Q.mkPos 1 100) (Q.mkPos 12 13) (Q.mkPos 5 13)
        (by decide) (by decide)
    let detM := Q.sub (Q.mul M11 M22) (Q.mul M12 M12)
    let num := Q.add (Q.mul (Q.sub M11 M22) (Q.sub D11 D22)) (Q.mul (Q.ofInt 4) (Q.mul M12 D12))
    Q.lt detM (Q.ofInt 0) ∧ Q.lt num (Q.ofInt 0) := by
  refine ⟨?_, ?_⟩
  · rw [← Q.isNeg_iff_lt_zero]; decide
  · rw [← Q.isNeg_iff_lt_zero]; decide

theorem thm3_witness_q4_p2_neg :
    let ((M11, M12, M22), (D11, D12, D22)) :=
      sym2_p2_data (Q.mkPos 1 500) (Q.mkPos 1 2) (Q.mkPos 1 1000) (Q.mkPos 12 13) (Q.mkPos 5 13)
        (by decide) (by decide)
    let M2_11 := Q.add (Q.mul M11 M11) (Q.mul M12 M12)
    let M2_12 := Q.mul M12 (Q.add M11 M22)
    let M2_22 := Q.add (Q.mul M12 M12) (Q.mul M22 M22)
    let M3_11 := Q.add (Q.mul M2_11 M11) (Q.mul M2_12 M12)
    let M3_12 := Q.add (Q.mul M2_11 M12) (Q.mul M2_12 M22)
    let M3_22 := Q.add (Q.mul M2_12 M12) (Q.mul M2_22 M22)
    let g4 := Q.add (Q.add (Q.mul M3_11 D11) (Q.mul M3_22 D22)) (Q.mul (Q.ofInt 2) (Q.mul M3_12 D12))
    Q.lt (Q.ofInt 0) M3_22 ∧ Q.lt g4 (Q.ofInt 0) := by
  refine ⟨?_, ?_⟩
  · rw [← Q.isPos_iff_gt_zero]; decide
  · rw [← Q.isNeg_iff_lt_zero]; decide

theorem thm3_witness_qinf_p2_neg :
    let ((M11, M12, M22), (D11, D12, D22)) :=
      sym2_p2_data (Q.mkPos 1 500) (Q.mkPos 1 2) (Q.mkPos 1 1000) (Q.mkPos 12 13) (Q.mkPos 5 13)
        (by decide) (by decide)
    let trM := Q.add M11 M22
    let detM := Q.sub (Q.mul M11 M22) (Q.mul M12 M12)
    let disc := Q.add (Q.pow (Q.sub M11 M22) 2) (Q.mul (Q.ofInt 4) (Q.mul M12 M12))
    let trD := Q.add D11 D22
    let num := Q.add (Q.mul (Q.sub M11 M22) (Q.sub D11 D22)) (Q.mul (Q.ofInt 4) (Q.mul M12 D12))
    Q.lt (Q.ofInt 0) trM ∧ Q.lt detM (Q.ofInt 0) ∧ Q.lt trD (Q.ofInt 0) ∧
      Q.lt (Q.ofInt 0) (Q.sub (Q.mul (Q.mul trD trD) disc) (Q.mul num num)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Q.isPos_iff_gt_zero]; decide
  · rw [← Q.isNeg_iff_lt_zero]; decide
  · rw [← Q.isNeg_iff_lt_zero]; decide
  · rw [← Q.isPos_iff_gt_zero]; decide

def g_q2_invInt (a b1 b2 c s : Q) (r : Nat) (h1a : 0 < (Q.sub (Q.ofInt 1) a).num) : Q :=
  let one := Q.ofInt 1
  let c2 := Q.mul c c
  let s2 := Q.mul s s
  let cs := Q.mul c s
  let B11 := Q.add (Q.mul b1 c2) (Q.mul b2 s2)
  let B22 := Q.add (Q.mul b1 s2) (Q.mul b2 c2)
  let B12 := Q.mul (Q.sub b1 b2) cs
  let br1 := Q.pow b1 r
  let br2 := Q.pow b2 r
  let Br11 := Q.add (Q.mul br1 c2) (Q.mul br2 s2)
  let Br22 := Q.add (Q.mul br1 s2) (Q.mul br2 c2)
  let Br12 := Q.mul (Q.sub br1 br2) cs
  let ar := Q.pow a r
  let L11 := Q.ofInt (Int.ofNat r)
  let L22 := Q.mul L11 (Q.pow a (r - 1))
  let L12 := Q.divPos (Q.sub one ar) (Q.sub one a) h1a
  let t1 := Q.mul (Q.mul (Q.sub one Br11) L11) (Q.sub one B11)
  let t2 := Q.mul (Q.mul (Q.sub ar Br22) L22) (Q.sub a B22)
  let t3 := Q.mul (Q.mul (Q.ofInt 2) L12) (Q.mul B12 Br12)
  Q.add (Q.add t1 t2) t3

theorem thm4_witness_p1_6_neg :
    Q.lt (g_q2_invInt (Q.mkPos 1 100) (Q.mkPos 9 5) (Q.mkPos 1 100)
          (Q.mkPos 5 13) (Q.mkPos 12 13) 6 (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

theorem pyth_3_4_5 :
    Q.eqv (Q.add (Q.pow (Q.mkPos 3 5) 2) (Q.pow (Q.mkPos 4 5) 2)) (Q.ofInt 1) := by
  simp only [Q.eqv]; decide

def g_q2_m1 (z y1 y2 c s : Q) (hz : 0 < z.num) (hy1 : 0 < y1.num) (hy2 : 0 < y2.num) : Q :=
  let one := Q.ofInt 1
  let c2 := Q.mul c c
  let s2 := Q.mul s s
  let cs := Q.mul c s
  let Y11 := Q.add (Q.mul y1 c2) (Q.mul y2 s2)
  let Y22 := Q.add (Q.mul y1 s2) (Q.mul y2 c2)
  let Y12 := Q.mul (Q.sub y1 y2) cs
  let zp := Q.divPos one z hz
  let yp1 := Q.divPos one y1 hy1
  let yp2 := Q.divPos one y2 hy2
  let Yp11 := Q.add (Q.mul yp1 c2) (Q.mul yp2 s2)
  let Yp22 := Q.add (Q.mul yp1 s2) (Q.mul yp2 c2)
  let Yp12 := Q.mul (Q.sub yp1 yp2) cs
  let L11 := Q.ofInt (-1)
  let L22 := Q.neg (Q.mul z z)
  let L12 := Q.neg z
  let t1 := Q.mul (Q.mul (Q.sub one Y11) L11) (Q.sub one Yp11)
  let t2 := Q.mul (Q.mul (Q.sub z Y22) L22) (Q.sub zp Yp22)
  let t3 := Q.mul (Q.mul (Q.ofInt 2) L12) (Q.mul Y12 Yp12)
  Q.add (Q.add t1 t2) t3

theorem thm4_witness_pm1_neg :
    Q.lt (g_q2_m1 (Q.mkPos 1 10) (Q.ofInt 10) (Q.mkPos 1 100) (Q.mkPos 3 5) (Q.mkPos 4 5)
          (by decide) (by decide) (by decide))
         (Q.ofInt 0) := by
  rw [← Q.isNeg_iff_lt_zero]
  decide

theorem thm5_witness_qinf_p1_4_neg :
    let a := Q.mkPos 1 100
    let b1 := Q.mkPos 4 3
    let b2 := Q.mkPos 1 100
    let c := Q.mkPos 20 101
    let s := Q.mkPos 99 101
    let one := Q.ofInt 1
    let c2 := Q.mul c c
    let s2 := Q.mul s s
    let cs := Q.mul c s
    let z2 := Q.pow a 4
    let y1 := Q.pow b1 4
    let y2 := Q.pow b2 4
    let Y11 := Q.add (Q.mul y1 c2) (Q.mul y2 s2)
    let Y22 := Q.add (Q.mul y1 s2) (Q.mul y2 c2)
    let Y12 := Q.mul (Q.sub y1 y2) cs
    let B11 := Q.add (Q.mul b1 c2) (Q.mul b2 s2)
    let B22 := Q.add (Q.mul b1 s2) (Q.mul b2 c2)
    let B12 := Q.mul (Q.sub b1 b2) cs
    let L11 := Q.ofInt 4
    let L22 := Q.mul (Q.ofInt 4) (Q.pow a 3)
    let L12 := Q.divPos (Q.sub one z2) (Q.sub one a) (by decide)
    let D11 := Q.mul L11 (Q.sub one B11)
    let D22 := Q.mul L22 (Q.sub a B22)
    let D12 := Q.neg (Q.mul L12 B12)
    let M11 := Q.sub one Y11
    let M22 := Q.sub z2 Y22
    let M12 := Q.neg Y12
    let trM := Q.add M11 M22
    let detM := Q.sub (Q.mul M11 M22) (Q.mul M12 M12)
    let disc := Q.add (Q.pow (Q.sub M11 M22) 2) (Q.mul (Q.ofInt 4) (Q.mul M12 M12))
    let trD := Q.add D11 D22
    let num := Q.add (Q.mul (Q.sub M11 M22) (Q.sub D11 D22)) (Q.mul (Q.ofInt 4) (Q.mul M12 D12))
    Q.lt trM (Q.ofInt 0) ∧ Q.lt detM (Q.ofInt 0) ∧ Q.lt (Q.ofInt 0) trD ∧
      Q.lt (Q.ofInt 0) (Q.sub (Q.mul (Q.mul trD trD) disc) (Q.mul num num)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Q.isNeg_iff_lt_zero]; decide
  · rw [← Q.isNeg_iff_lt_zero]; decide
  · rw [← Q.isPos_iff_gt_zero]; decide
  · rw [← Q.isPos_iff_gt_zero]; decide

end PowerMeanMonotonicity
