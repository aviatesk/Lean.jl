import Init
noncomputable def List.kernelTestMap.{u,v} {α : Type u} {β : Type v} (f : α → β) (xs : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ rest => f a :: rest) xs
noncomputable def List.kernelTestFoldr.{u,v} {α : Type u} {β : Type v} (f : α → β → β) (z : β) (xs : List α) : β :=
  List.rec (motive := fun _ => β) z (fun x _ acc => f x acc) xs
noncomputable def List.kernelTestEmpty.{u,v} {α : Type u} {β : Type v} (_ : α → β) (_ : List α) : List β := []
noncomputable def List.kernelTestInit.{u,v} {α : Type u} {β : Type v} (_ : α → β → β) (z : β) (_ : List α) : β := z
noncomputable def List.kernelTestZipShortest.{u,v,w} {α : Type u} {β : Type v} {γ : Type w}
    (f : Option α → Option β → γ) (xs : List α) (ys : List β) : List γ :=
  List.rec (motive := fun _ => List β → List γ) (fun _ => [])
    (fun x _ ih zs => List.rec (motive := fun _ => List γ) []
      (fun y tail _ => f (some x) (some y) :: ih tail) zs) xs ys
noncomputable def List.kernelTestIndex.{u} {α : Type u} (fallback : α) (xs : List α) (n : Nat) : α :=
  List.rec (motive := fun _ => Nat → α) (fun _ => fallback)
    (fun x _ rest i => Nat.casesOn i x rest) xs n
def List.kernelTestDefault.{u} {α : Type u} (fallback : α) (_ : List α) (_ : Nat) : α := fallback
