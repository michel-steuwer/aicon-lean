def FunType : List Type → Type → Type :=
  fun l r => l.foldr (fun t1 t2 => t1 → t2) r

example : FunType [Nat, Bool] String = (Nat → Bool → String) := rfl

def ProdType : List Type → Type
  | [] => Unit
  | [t] => t
  | t :: ts => t × ProdType ts

example : ProdType [Nat, Bool] = (Nat × Bool) := by
  simp [ProdType]

def Time : Type := Int

structure Sensor (t : Type) where
  state: t
  measure : Unit -> t

structure Action (t : Type) where
  state: t
  next: t -> t

structure Interconnect
  (ts : List Type)
  (r : Type)
where
  c : FunType ts r

notation:25 ts " |-> " r => Interconnect ts r

#check [[Int, Bool] |-> Int, [Int, Bool] |-> Int]

inductive Interconnections : List ((List Type) × Type) → Type 1 where
    | nil  : Interconnections []
    | cons : (ts |-> r) → Interconnections rest → Interconnections ((ts, r) :: rest)

syntax "i[" term,* "]" : term

macro_rules
  | `(i[])      => `(Interconnections.nil)
  | `(i[$x])    => `(Interconnections.cons $x Interconnections.nil)
  | `(i[$x, $xs,*]) => `(Interconnections.cons $x i[$xs,*])

structure Estimator
  (t : Type)
  {iss : List ((List Type) × Type)} (is: Interconnections iss)
where
  value: t
  f : FunType ([t] ++ (iss.map Prod.fst).flatten ++ [Time]) t

variable {S2 S3 A1 A2 E1 E2 E3 E4 R1 R2 R3 R4 R5 R6 : Type}
variable (s2 : S2) (s3 : S3) (a1 : A1) (a2 : A2) (e1 : E1) (e2 : E2) (e3 : E3) (e4 : E4)
variable (t : Time)

abbrev S1 := Int
def s1 : S1 := 0

def EEForceS : Sensor S1 := {
  state := 0
  measure := fun _ => 0
}
def EEPoseS : Sensor S2 := sorry
def DrawerPosS : Sensor S3 := sorry

def GripperA : Action A1 := sorry
def VeloEEA : Action A2 := sorry

def DirectMeasurement : Interconnect [S2, E1] R1 := sorry
def ForwardKinematics : Interconnect [A2, E1] R2 := sorry
def DrawerDirectMeasurement : Interconnect [E2, S3] R3 := sorry
def GraspedLikelihood : Interconnect [E3, E1, E2, S1, A1] R4 := sorry
def GraspedDrawerKinematics : Interconnect [E2, E1, E3] R5 := sorry
def DrawerKinnematics : Interconnect [E4, E2, E3] R6 := sorry

def EEPoseE : @Estimator E1 [
  ([S2, E1], R1),
  ([E3, E1, E2, S1, A1], R4),
  ([A2, E1], R2),
  ([E2, E1, E3], R5)
  ] i[
      DirectMeasurement,
      GraspedLikelihood,
      ForwardKinematics,
      GraspedDrawerKinematics ] := sorry
def DrawerPositionE : @Estimator E2 [

  ] i[] := sorry
def GraspedE : Estimator E3 i[] := sorry
def KinematicJoint : Estimator E4 i[] := sorry

-- example : E1 := EEPoseE.f e1 s2 e1 e3 e1 e2 s1 a1 a2 e1 e2 e1 e3 t 
