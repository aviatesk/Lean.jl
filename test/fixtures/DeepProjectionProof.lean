import Lean
import DeepProjection

open Lean Elab Command

-- Generate the primitive projection directly: Lean deliberately does not
-- synthesize accessors for structures in Prop with data fields.
run_cmd do
  let p := mkConst ``DeepP
  let mut ty := p
  for _ in [:65] do
    ty := Expr.forallE `x p ty BinderInfo.default
  let value := Expr.proj ``DeepProjection 1 (mkConst ``deepH)
  liftCoreM <| addDecl <| Declaration.thmDecl {
    name := `deepProjectionTest
    levelParams := []
    type := ty
    value := value
  }
