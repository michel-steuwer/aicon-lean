# Lean 4 Session Notes

## FunType — curried function type from a list

```lean
def FunType : List Type → Type → Type :=
  fun l r => l.foldr (fun t1 t2 => t1 → t2) r

example : FunType [Nat, Bool] String = (Nat → Bool → String) := rfl
```

## ProdType — product type from a list

```lean
def ProdType : List Type → Type
  | [] => Unit
  | [t] => t
  | t :: ts => t × ProdType ts

example : ProdType [Nat, Bool] = (Nat × Bool) := by simp [ProdType]
```

## Placeholders / unimplemented values

Use `sorry` — typechecks as any type, compiles with a warning.

## Checking type equality

```lean
example : FunType [Nat, Bool] String = (Nat → Bool → String) := rfl
-- If rfl fails, mark definition @[reducible] or use: by simp [FunType]
```

## HList — heterogeneous list

```lean
inductive HList : List Type → Type 1 where
  | nil  : HList []
  | cons : α → HList αs → HList (α :: αs)

-- Nice notation
syntax "h[" term,* "]" : term
macro_rules
  | `(h[])           => `(HList.nil)
  | `(h[$x])         => `(HList.cons $x HList.nil)
  | `(h[$x, $xs,*])  => `(HList.cons $x h[$xs,*])
```

Universe note: `HList` must live in `Type 1` because its elements are in `Type`.

## Type aliases

Use `abbrev` (not `def`) so Lean unfolds it automatically during type checking:

```lean
abbrev MySensor := Sensor Nat
```

## Notation for custom types

```lean
notation:25 ts " |-> " r => Interconnect ts r
-- Usage: [Int, Bool] |-> Int
```

## Interconnect structure

```lean
structure Interconnect (ts : List Type) (r : Type) where
  c : FunType ts r
```

## Estimator structure

```lean
structure Estimator (t : Type) (ts : List (List Type)) where
  value : t
  f : FunType ([t] ++ (ts.map ProdType) ++ [Time]) t
```

## Multi-line comments

```lean
/- This is a
   multi-line comment -/
-- They also nest: /- outer /- inner -/ still comment -/
```

## Dedup on List Type

`List.dedup` requires `DecidableEq`, which is not available for `Type`.
Workaround: handle duplicates structurally (e.g. pattern matching) or accept them.

## Graph design — typed edges

```lean
inductive Node (t : Type) : Type 1 where
  | sensor    : Sensor t → Node t
  | action    : Action t → Node t
  | estimator : ∀ ts, Estimator t ts → Node t

-- Type-safe edge: node of type t connects to interconnect at index idx
structure Edge (t : Type) where
  {ts  : List Type}
  {r   : Type}
  node         : Node t
  interconnect : Interconnect ts r
  idx          : Fin ts.length
  h            : ts.get idx = t  -- proof that types match

structure AiconGraph where
  edges : List (Σ t, Edge t)
```

Construction requires explicit `ts` and `r` fields, and `by simp` for the `Fin` bound proof:

```lean
⟨S2, {
  ts := [S2, E1], r := R1,
  node         := .sensor EEPoseS,
  interconnect := DirectMeasurement,
  idx := ⟨0, by simp⟩,
  h   := rfl }⟩
```

## Hypergraph design — merged Interconnect + Edge

```lean
inductive NodeList : List Type → Type 1 where
  | nil  : NodeList []
  | cons : Node t → NodeList ts → NodeList (t :: ts)

-- Nice notation
syntax "nl[" term,* "]" : term
macro_rules
  | `(nl[])           => `(NodeList.nil)
  | `(nl[$x])         => `(NodeList.cons $x NodeList.nil)
  | `(nl[$x, $xs,*])  => `(NodeList.cons $x nl[$xs,*])

-- Hyperedge: combines function and connected nodes
structure Interconnect (ts : List Type) (r : Type) : Type 1 where
  c     : FunType ts r
  nodes : NodeList ts

structure AiconHypergraph : Type 1 where
  interconnects : List (Σ ts r, Interconnect ts r)
```

Named interconnect definitions take nodes as explicit parameters (avoids implicit variable inference issues):

```lean
def DirectMeasurement (s2 : Node S2) (e1 : Node E1) : Interconnect [S2, E1] R1 := {
  c := fun (_ : S2) (_ : E1) => sorry
  nodes := nl[s2, e1] }
```

Graph construction:

```lean
def myGraph : AiconHypergraph := {
  interconnects := [
    ⟨[S2, E1], R1,
      DirectMeasurement
        (.sensor EEPoseS)
        (.estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE)⟩,
    ...
  ]
}
```

## Key Lean 4 gotchas encountered

- `rfl` for type equality requires `@[reducible]` on the definition, or use `by simp [Def]`
- `omega` cannot prove `i < list.length` — use `by simp` instead
- `List.dedup` requires `DecidableEq Type` which is unavailable
- Implicit structure fields (`{f}`) in anonymous constructors `{ ... }` sometimes need explicit provision
- `variable` only adds a variable as implicit param if it appears **directly** in the definition's body/type — transitive uses through named functions don't count
- When named definitions are used in heterogeneous lists, their extra implicit params (from the body) cannot be synthesized — fix by passing those values as explicit parameters
- Universe levels: structures containing `Type`-valued fields live in `Type 1`
