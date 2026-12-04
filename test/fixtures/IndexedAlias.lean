def PredicateOn (α : Type) := α → Prop

inductive IsPoint (α : Type) (point : α) : PredicateOn α where
  | here : IsPoint α point point
