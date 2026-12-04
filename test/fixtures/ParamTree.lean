universe u

inductive ParamTree (α : Type u) where
  | leaf : α → ParamTree α
  | branch : List (ParamTree α) → ParamTree α

noncomputable def ParamTree.pick {α : Type u} (fallback : α) (tree : ParamTree α) : α :=
  @ParamTree.rec α (fun _ => α) (fun _ => α)
    id (fun _ result => result) fallback (fun _ _ head _ => head) tree

theorem ParamTree.pick_branch {α : Type u} (fallback x : α) :
    (branch [leaf x]).pick fallback = x := rfl

theorem ParamTree.pick_empty {α : Type u} (fallback : α) :
    (branch []).pick fallback = fallback := rfl
