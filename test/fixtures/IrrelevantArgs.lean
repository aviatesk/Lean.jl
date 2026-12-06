import Init
def Kirr (x : Nat) (_y : Nat) : Nat := x
def Firr (n : Nat) (_h : n = n) : Nat := n + 1
def Girr (p : Prop) (_h : p) (n : Nat) : Nat := n
structure Boxed (n : Nat) where
  val : Nat
  pf : val = n
def mkBoxed (n m : Nat) (h : m = n) : Boxed n := ⟨m, h⟩
theorem keepTrue : Girr True trivial 7 = 7 := rfl
def applyTo (f : Nat → Nat) (x : Nat) : Nat := f x
def twice (f : Nat → Nat → Nat) : Nat := f 1 2
