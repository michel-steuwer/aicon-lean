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


structure Interconnect
  (ts : List Type)
  (r : Type)
where
  c : FunType ts r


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

def DirectMeasurement : Interconnect [S2, E1] R1 := {
  c := fun (_ : S2) (_ : E1) => sorry
}
def ForwardKinematics : Interconnect [A2, E1] R2 := {
  c := fun (_ : A2) (_ : E1) => sorry
}
def DrawerDirectMeasurement : Interconnect [E2, S3] R3 := {
  c := fun (_ : E2) (_ : S3) => sorry
}
def GraspedLikelihood : Interconnect [E3, E1, E2, S1, A1] R4 := {
  c := fun (_ : E3) (_ : E1) (_ : E2) (_ : S1) (_ : A1) => sorry
}
def GraspedDrawerKinematics : Interconnect [E2, E1, E3] R5 := {
  c := fun (_ : E2) (_ : E1) (_ : E3) => sorry
}
def DrawerKinnematics : Interconnect [E4, E2, E3] R6 := {
  c := fun (_ : E4) (_ : E2) (_ : E3) => sorry
}

inductive NodeOf (t : Type) : Type 1 where
  | sensor    : Sensor t → NodeOf t
  | action    : Action t → NodeOf t
  | estimator : ∀ ts, Estimator t ts → NodeOf t

structure Edge (t : Type) where
  {ts  : List Type}
  {r   : Type}
  node         : NodeOf t
  interconnect : Interconnect ts r
  idx      : Fin ts.length
  h            : ts.get idx = t  -- proof that types match

structure AiconGraph where
  edges : List (Σ t, Edge t)

def myGraph : AiconGraph := {
  edges := [
    -- DirectMeasurement [S2, E1]
    ⟨S2, {
      ts := [S2, E1], r := R1,
      node := .sensor EEPoseS,
      interconnect := DirectMeasurement,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨E1, {
      ts := [S2, E1], r := R1,
      node := .estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE,
      interconnect := DirectMeasurement,
      idx := ⟨1, by simp⟩, h := rfl }⟩,

    -- ForwardKinematics [A2, E1]
    ⟨A2, {
      ts := [A2, E1], r := R2,
      node := .action VeloEEA,
      interconnect := ForwardKinematics,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨E1, {
      ts := [A2, E1], r := R2,
      node := .estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE,
      interconnect := ForwardKinematics,
      idx := ⟨1, by simp⟩, h := rfl }⟩,

    -- DrawerDirectMeasurement [E2, S3]
    ⟨E2, {
      ts := [E2, S3], r := R3,
      node := .estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE,
      interconnect := DrawerDirectMeasurement,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨S3, {
      ts := [E2, S3], r := R3,
      node := .sensor DrawerPosS,
      interconnect := DrawerDirectMeasurement,
      idx := ⟨1, by simp⟩, h := rfl }⟩,

    -- GraspedLikelihood [E3, E1, E2, S1, A1]
    ⟨E3, {
      ts := [E3, E1, E2, S1, A1], r := R4,
      node := .estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE,
      interconnect := GraspedLikelihood,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨E1, {
      ts := [E3, E1, E2, S1, A1], r := R4,
      node := .estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE,
      interconnect := GraspedLikelihood,
      idx := ⟨1, by simp⟩, h := rfl }⟩,
    ⟨E2, {
      ts := [E3, E1, E2, S1, A1], r := R4,
      node := .estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE,
      interconnect := GraspedLikelihood,
      idx := ⟨2, by simp⟩, h := rfl }⟩,
    ⟨S1, {
      ts := [E3, E1, E2, S1, A1], r := R4,
      node := .sensor EEForceS,
      interconnect := GraspedLikelihood,
      idx := ⟨3, by simp⟩, h := rfl }⟩,
    ⟨A1, {
      ts := [E3, E1, E2, S1, A1], r := R4,
      node := .action GripperA,
      interconnect := GraspedLikelihood,
      idx := ⟨4, by simp⟩, h := rfl }⟩,

    -- GraspedDrawerKinematics [E2, E1, E3]
    ⟨E2, {
      ts := [E2, E1, E3], r := R5,
      node := .estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE,
      interconnect := GraspedDrawerKinematics,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨E1, {
      ts := [E2, E1, E3], r := R5,
      node := .estimator [[S2], [S1, A1, E2, E3], [A2], [E2, E3]] EEPoseE,
      interconnect := GraspedDrawerKinematics,
      idx := ⟨1, by simp⟩, h := rfl }⟩,
    ⟨E3, {
      ts := [E2, E1, E3], r := R5,
      node := .estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE,
      interconnect := GraspedDrawerKinematics,
      idx := ⟨2, by simp⟩, h := rfl }⟩,

    -- DrawerKinnematics [E4, E2, E3]
    ⟨E4, {
      ts := [E4, E2, E3], r := R6,
      node := .estimator [[E2, E3]] KinematicJointE,
      interconnect := DrawerKinnematics,
      idx := ⟨0, by simp⟩, h := rfl }⟩,
    ⟨E2, {
      ts := [E4, E2, E3], r := R6,
      node := .estimator [[S3], [S1, A1, E1, E3], [E1, E3], [E3, E4]] DrawerPosE,
      interconnect := DrawerKinnematics,
      idx := ⟨1, by simp⟩, h := rfl }⟩,
    ⟨E3, {
      ts := [E4, E2, E3], r := R6,
      node := .estimator [[E1, E2], [S1, A1, E1, E2], [E2, E4]] GraspedE,
      interconnect := DrawerKinnematics,
      idx := ⟨2, by simp⟩, h := rfl }⟩
  ]
}

