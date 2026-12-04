inductive Workload.Tree where
  | leaf
  | branch (children : List Workload.Tree)
