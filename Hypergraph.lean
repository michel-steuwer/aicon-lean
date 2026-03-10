def FunType : List Type → Type → Type :=
  fun l r => l.foldr (fun t1 t2 => t1 → t2) r

def ProdType : List Type → Type
  | [] => Unit
  | [t] => t
  | t :: ts => t × ProdType ts

def Time : Type := Int

structure Sensor (t : Type) where
  state: t
  measure : Unit -> t

structure Action (t : Type) where
  state: t
  next: t -> t

structure Estimator
  (t : Type)
  (ts : List (List Type))
where
  value: t
  f : FunType ([t] ++ (ts.map ProdType) ++ [Time]) t

inductive Node (t : Type) : Type 1 where
  | sensor    : Sensor t → Node t
  | action    : Action t → Node t
  | estimator : ∀ ts, Estimator t ts → Node t

inductive NodeList : List Type → Type 1 where
  | nil  : NodeList []
  | cons : Node t → NodeList ts → NodeList (t :: ts)

syntax "nl[" term,* "]" : term
macro_rules
  | `(nl[])           => `(NodeList.nil)
  | `(nl[$x])         => `(NodeList.cons $x NodeList.nil)
  | `(nl[$x, $xs,*])  => `(NodeList.cons $x nl[$xs,*])

structure Interconnect (ts : List Type) (r : Type) : Type 1 where
  c     : FunType ts r
  nodes : NodeList ts

structure AiconHypergraph : Type 1 where
  interconnects : List (Σ ts r, Interconnect ts r)

variable {S1 S2 S3 A1 A2 E1 E2 E3 E4 R1 R2 R3 R4 R5 R6 : Type}

def EEForceS : Sensor S1 := {
  state := sorry
  measure := fun _ => sorry
}

def EEPoseS : Sensor S2 := {
  state := sorry
  measure := fun _ => sorry
}

def DrawerPosS : Sensor S3 := {
  state := sorry
  measure := fun _ => sorry
}

def GripperA : Action A1 := {
  state := sorry
  next := fun a => a
}

def VeloEEA : Action A2 := {
  state := sorry
  next := fun a => a
}

def EEPoseE : Estimator E1 [ [S2], [S1, A1, E2, E3], [A2], [E2, E3] ] := {
  value := sorry
  f := fun (e : E1) (_ : S2) (_ : S1 × A1 × E2 × E3) (_ : A2) (_ : E2 × E3) (_ : Time) => e
}

def DrawerPosE : Estimator E2 [ [S3], [S1, A1, E1, E3], [E1, E3], [E3, E4] ] := {
  value := sorry
  f := fun (e : E2) (_ : S3) (_ : S1 × A1 × E1 × E3) (_ : E1 × E3) (_ : E3 × E4) (_ : Time) => e
}

def GraspedE : Estimator E3 [ [E1, E2], [S1, A1, E1, E2], [E2, E4] ] := {
  value := sorry
  f := fun (e : E3) (_ : E1 × E2) (_ : S1 × A1 × E1 × E2) (_ : E2 × E4) (_ : Time) => e
}

def KinematicJointE : Estimator E4 [ [E2, E3] ] := {
  value := sorry
  f := fun (e : E4) (_ : E2 × E3) (_ : Time) => e
}

def DirectMeasurement (s2 : Node S2) (e1 : Node E1) : Interconnect [S2, E1] R1 := {
  c := fun (_ : S2) (_ : E1) => sorry
  nodes := nl[s2, e1] }

def ForwardKinematics (a2 : Node A2) (e1 : Node E1) : Interconnect [A2, E1] R2 := {
  c := fun (_ : A2) (_ : E1) => sorry
  nodes := nl[a2, e1] }

def DrawerDirectMeasurement (e2 : Node E2) (s3 : Node S3) : Interconnect [E2, S3] R3 := {
  c := fun (_ : E2) (_ : S3) => sorry
  nodes := nl[e2, s3] }

def GraspedLikelihood (e3 : Node E3) (e1 : Node E1) (e2 : Node E2)
    (s1 : Node S1) (a1 : Node A1) : Interconnect [E3, E1, E2, S1, A1] R4 := {
  c := fun (_ : E3) (_ : E1) (_ : E2) (_ : S1) (_ : A1) => sorry
  nodes := nl[e3, e1, e2, s1, a1] }

def GraspedDrawerKinematics (e2 : Node E2) (e1 : Node E1) (e3 : Node E3)
    : Interconnect [E2, E1, E3] R5 := {
  c := fun (_ : E2) (_ : E1) (_ : E3) => sorry
  nodes := nl[e2, e1, e3] }

def DrawerKinematics (e4 : Node E4) (e2 : Node E2) (e3 : Node E3)
    : Interconnect [E4, E2, E3] R6 := {
  c := fun (_ : E4) (_ : E2) (_ : E3) => sorry
  nodes := nl[e4, e2, e3] }

def myGraph : AiconHypergraph := {
  interconnects := [
    ⟨[S2, E1], R1,
      DirectMeasurement
        (.sensor EEPoseS)
        (.estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE)⟩,
    ⟨[A2, E1], R2,
      ForwardKinematics
        (.action VeloEEA)
        (.estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE)⟩,
    ⟨[E2, S3], R3,
      DrawerDirectMeasurement
        (.estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE)
        (.sensor DrawerPosS)⟩,
    ⟨[E3, E1, E2, S1, A1], R4,
      GraspedLikelihood
        (.estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE)
        (.estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE)
        (.estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE)
        (.sensor EEForceS)
        (.action GripperA)⟩,
    ⟨[E2, E1, E3], R5,
      GraspedDrawerKinematics
        (.estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE)
        (.estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE)
        (.estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE)⟩,
    ⟨[E4, E2, E3], R6,
      DrawerKinematics
        (.estimator [[E2, E3]] KinematicJointE)
        (.estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE)
        (.estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE)⟩
  ]
}
