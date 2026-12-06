prelude
import Init.Prelude
universe u v
inductive ForwardPair (α : Type u) where
  | mk : α → α → ForwardPair α

def forwardInner {α : Type u} {β : Type v} (p : ForwardPair α) (f : α → α → β) : β :=
  match p with
  | .mk a b => f b a

def forwardOuter {α : Type u} {β : Type v} (p : ForwardPair α) (f : α → α → β → β) (x : β) : β :=
  @forwardInner α (β → β) p (fun b a => f b a) x

axiom A : Type
axiom B : Type
axiom a : A
axiom b : A
axiom x : B
axiom f : A → A → B → B
axiom P : B → Prop
axiom proof : P (f b a x)
theorem forwardedMatcher : P (forwardOuter (ForwardPair.mk a b) f x) := proof

theorem forwardedPolymorphic {α : Type u} {β : Type v} (a b : α) (x : β)
    (f : α → α → β → β) (P : β → Prop) (h : P (f b a x)) :
    P (forwardOuter (ForwardPair.mk a b) f x) := h
