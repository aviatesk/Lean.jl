universe u

mutual
  inductive ForestTree (α : Type u) where
    | leaf : α → ForestTree α
    | node : Forest α → ForestTree α

  inductive Forest (α : Type u) where
    | trees : List (ForestTree α) → Forest α
end

noncomputable def ForestTree.pick {α : Type u} (fallback : α) (t : ForestTree α) : α :=
  @ForestTree.rec α (fun _ => α) (fun _ => α) (fun _ => α)
    id (fun _ result => result) (fun _ result => result)
    fallback (fun _ _ result _ => result) t

theorem ForestTree.pick_node {α : Type u} (fallback x : α) :
    (node (Forest.trees [leaf x])).pick fallback = x := rfl

mutual
  inductive IsEven : Nat → Prop where
    | zero : IsEven 0
    | succ (n : Nat) : IsOdd n → IsEven n.succ

  inductive IsOdd : Nat → Prop where
    | succ (n : Nat) : IsEven n → IsOdd n.succ
end

theorem even_or_odd_checks (n : Nat) (h : IsEven n) : True :=
  @IsEven.rec (fun _ _ => True) (fun _ _ => True)
    True.intro (fun _ _ ih => ih) (fun _ _ ih => ih) n h

def WrappedProp (P : Prop) (_ : Nat) : Prop := P

structure WithWrappedProof where
  value : Nat
  proof : WrappedProp (value = value) 0

structure PairTree where
  children : List (Nat × PairTree)
