import Virial.RandomConnectedIncidence

/-!
# The two 22 by 22 cubic layouts, enumerated by incidence on each side
-/
noncomputable section
open Finset
open scoped Classical
namespace Virial.RandomMatching.Connected
open Inverse Inverse.Estimation Inverse.Lift Stein Forcing Route

namespace Window

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def baseSideIn (r : V × F) : E :=
  match r.1.val with
  | 0 => if r.2.val = 0 then 0 else if r.2.val = 1 then 1 else 2
  | 1 => if r.2.val = 0 then 3 else if r.2.val = 1 then 4 else 5
  | 2 => if r.2.val = 0 then 6 else if r.2.val = 1 then 7 else 8
  | 3 => if r.2.val = 0 then 9 else if r.2.val = 1 then 10 else 11
  | 4 => if r.2.val = 0 then 12 else if r.2.val = 1 then 13 else 14
  | 5 => if r.2.val = 0 then 15 else if r.2.val = 1 then 16 else 17
  | 6 => if r.2.val = 0 then 18 else if r.2.val = 1 then 19 else 20
  | 7 => if r.2.val = 0 then 21 else if r.2.val = 1 then 22 else 23
  | 8 => if r.2.val = 0 then 24 else if r.2.val = 1 then 25 else 26
  | 9 => if r.2.val = 0 then 27 else if r.2.val = 1 then 28 else 29
  | 10 => if r.2.val = 0 then 30 else if r.2.val = 1 then 31 else 32
  | 11 => if r.2.val = 0 then 33 else if r.2.val = 1 then 34 else 35
  | 12 => if r.2.val = 0 then 36 else if r.2.val = 1 then 37 else 38
  | 13 => if r.2.val = 0 then 39 else if r.2.val = 1 then 40 else 41
  | 14 => if r.2.val = 0 then 42 else if r.2.val = 1 then 43 else 44
  | 15 => if r.2.val = 0 then 45 else if r.2.val = 1 then 46 else 47
  | 16 => if r.2.val = 0 then 48 else if r.2.val = 1 then 49 else 50
  | 17 => if r.2.val = 0 then 51 else if r.2.val = 1 then 52 else 53
  | 18 => if r.2.val = 0 then 54 else if r.2.val = 1 then 55 else 56
  | 19 => if r.2.val = 0 then 57 else if r.2.val = 1 then 58 else 59
  | 20 => if r.2.val = 0 then 60 else if r.2.val = 1 then 61 else 62
  | _ => if r.2.val = 0 then 63 else if r.2.val = 1 then 64 else 65

def baseSideOut (e : E) : V × F :=
  match e.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (1,0)
  | 4 => (1,1)
  | 5 => (1,2)
  | 6 => (2,0)
  | 7 => (2,1)
  | 8 => (2,2)
  | 9 => (3,0)
  | 10 => (3,1)
  | 11 => (3,2)
  | 12 => (4,0)
  | 13 => (4,1)
  | 14 => (4,2)
  | 15 => (5,0)
  | 16 => (5,1)
  | 17 => (5,2)
  | 18 => (6,0)
  | 19 => (6,1)
  | 20 => (6,2)
  | 21 => (7,0)
  | 22 => (7,1)
  | 23 => (7,2)
  | 24 => (8,0)
  | 25 => (8,1)
  | 26 => (8,2)
  | 27 => (9,0)
  | 28 => (9,1)
  | 29 => (9,2)
  | 30 => (10,0)
  | 31 => (10,1)
  | 32 => (10,2)
  | 33 => (11,0)
  | 34 => (11,1)
  | 35 => (11,2)
  | 36 => (12,0)
  | 37 => (12,1)
  | 38 => (12,2)
  | 39 => (13,0)
  | 40 => (13,1)
  | 41 => (13,2)
  | 42 => (14,0)
  | 43 => (14,1)
  | 44 => (14,2)
  | 45 => (15,0)
  | 46 => (15,1)
  | 47 => (15,2)
  | 48 => (16,0)
  | 49 => (16,1)
  | 50 => (16,2)
  | 51 => (17,0)
  | 52 => (17,1)
  | 53 => (17,2)
  | 54 => (18,0)
  | 55 => (18,1)
  | 56 => (18,2)
  | 57 => (19,0)
  | 58 => (19,1)
  | 59 => (19,2)
  | 60 => (20,0)
  | 61 => (20,1)
  | 62 => (20,2)
  | 63 => (21,0)
  | 64 => (21,1)
  | _ => (21,2)

def baseSide : V × F ≃ E :=
  ⟨baseSideIn,baseSideOut, by
    change ∀ i : V × F, baseSideOut (baseSideIn i) = i
    decide +kernel, by
    change ∀ i : E, baseSideIn (baseSideOut i) = i
    decide +kernel⟩

def columnAIn (r : V × F) : E :=
  match r.1.val with
  | 0 => if r.2.val = 0 then 0 else if r.2.val = 1 then 3 else 57
  | 1 => if r.2.val = 0 then 1 else if r.2.val = 1 then 6 else 12
  | 2 => if r.2.val = 0 then 2 else if r.2.val = 1 then 9 else 13
  | 3 => if r.2.val = 0 then 4 else if r.2.val = 1 then 7 else 23
  | 4 => if r.2.val = 0 then 5 else if r.2.val = 1 then 10 else 15
  | 5 => if r.2.val = 0 then 8 else if r.2.val = 1 then 11 else 17
  | 6 => if r.2.val = 0 then 16 else if r.2.val = 1 then 22 else 28
  | 7 => if r.2.val = 0 then 19 else if r.2.val = 1 then 25 else 29
  | 8 => if r.2.val = 0 then 20 else if r.2.val = 1 then 21 else 24
  | 9 => if r.2.val = 0 then 18 else if r.2.val = 1 then 26 else 27
  | 10 => if r.2.val = 0 then 14 else if r.2.val = 1 then 33 else 36
  | 11 => if r.2.val = 0 then 30 else if r.2.val = 1 then 34 else 37
  | 12 => if r.2.val = 0 then 31 else if r.2.val = 1 then 35 else 38
  | 13 => if r.2.val = 0 then 32 else if r.2.val = 1 then 42 else 45
  | 14 => if r.2.val = 0 then 39 else if r.2.val = 1 then 43 else 46
  | 15 => if r.2.val = 0 then 40 else if r.2.val = 1 then 44 else 47
  | 16 => if r.2.val = 0 then 41 else if r.2.val = 1 then 51 else 54
  | 17 => if r.2.val = 0 then 48 else if r.2.val = 1 then 52 else 55
  | 18 => if r.2.val = 0 then 49 else if r.2.val = 1 then 53 else 56
  | 19 => if r.2.val = 0 then 50 else if r.2.val = 1 then 60 else 63
  | 20 => if r.2.val = 0 then 58 else if r.2.val = 1 then 61 else 64
  | _ => if r.2.val = 0 then 59 else if r.2.val = 1 then 62 else 65

def columnAOut (e : E) : V × F :=
  match e.val with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (0,1)
  | 4 => (3,0)
  | 5 => (4,0)
  | 6 => (1,1)
  | 7 => (3,1)
  | 8 => (5,0)
  | 9 => (2,1)
  | 10 => (4,1)
  | 11 => (5,1)
  | 12 => (1,2)
  | 13 => (2,2)
  | 14 => (10,0)
  | 15 => (4,2)
  | 16 => (6,0)
  | 17 => (5,2)
  | 18 => (9,0)
  | 19 => (7,0)
  | 20 => (8,0)
  | 21 => (8,1)
  | 22 => (6,1)
  | 23 => (3,2)
  | 24 => (8,2)
  | 25 => (7,1)
  | 26 => (9,1)
  | 27 => (9,2)
  | 28 => (6,2)
  | 29 => (7,2)
  | 30 => (11,0)
  | 31 => (12,0)
  | 32 => (13,0)
  | 33 => (10,1)
  | 34 => (11,1)
  | 35 => (12,1)
  | 36 => (10,2)
  | 37 => (11,2)
  | 38 => (12,2)
  | 39 => (14,0)
  | 40 => (15,0)
  | 41 => (16,0)
  | 42 => (13,1)
  | 43 => (14,1)
  | 44 => (15,1)
  | 45 => (13,2)
  | 46 => (14,2)
  | 47 => (15,2)
  | 48 => (17,0)
  | 49 => (18,0)
  | 50 => (19,0)
  | 51 => (16,1)
  | 52 => (17,1)
  | 53 => (18,1)
  | 54 => (16,2)
  | 55 => (17,2)
  | 56 => (18,2)
  | 57 => (0,2)
  | 58 => (20,0)
  | 59 => (21,0)
  | 60 => (19,1)
  | 61 => (20,1)
  | 62 => (21,1)
  | 63 => (19,2)
  | 64 => (20,2)
  | _ => (21,2)

def columnA : V × F ≃ E :=
  ⟨columnAIn,columnAOut, by
    change ∀ i : V × F, columnAOut (columnAIn i) = i
    decide +kernel, by
    change ∀ i : E, columnAIn (columnAOut i) = i
    decide +kernel⟩

def columnBIn (r : V × F) : E :=
  match r.1.val with
  | 0 => if r.2.val = 0 then 6 else if r.2.val = 1 then 9 else 57
  | 1 => if r.2.val = 0 then 3 else if r.2.val = 1 then 10 else 12
  | 2 => if r.2.val = 0 then 4 else if r.2.val = 1 then 7 else 13
  | 3 => if r.2.val = 0 then 0 else if r.2.val = 1 then 11 else 23
  | 4 => if r.2.val = 0 then 1 else if r.2.val = 1 then 8 else 15
  | 5 => if r.2.val = 0 then 2 else if r.2.val = 1 then 5 else 17
  | 6 => if r.2.val = 0 then 16 else if r.2.val = 1 then 22 else 28
  | 7 => if r.2.val = 0 then 19 else if r.2.val = 1 then 25 else 29
  | 8 => if r.2.val = 0 then 20 else if r.2.val = 1 then 21 else 24
  | 9 => if r.2.val = 0 then 18 else if r.2.val = 1 then 26 else 27
  | 10 => if r.2.val = 0 then 14 else if r.2.val = 1 then 33 else 36
  | 11 => if r.2.val = 0 then 30 else if r.2.val = 1 then 34 else 37
  | 12 => if r.2.val = 0 then 31 else if r.2.val = 1 then 35 else 38
  | 13 => if r.2.val = 0 then 32 else if r.2.val = 1 then 42 else 45
  | 14 => if r.2.val = 0 then 39 else if r.2.val = 1 then 43 else 46
  | 15 => if r.2.val = 0 then 40 else if r.2.val = 1 then 44 else 47
  | 16 => if r.2.val = 0 then 41 else if r.2.val = 1 then 51 else 54
  | 17 => if r.2.val = 0 then 48 else if r.2.val = 1 then 52 else 55
  | 18 => if r.2.val = 0 then 49 else if r.2.val = 1 then 53 else 56
  | 19 => if r.2.val = 0 then 50 else if r.2.val = 1 then 60 else 63
  | 20 => if r.2.val = 0 then 58 else if r.2.val = 1 then 61 else 64
  | _ => if r.2.val = 0 then 59 else if r.2.val = 1 then 62 else 65

def columnBOut (e : E) : V × F :=
  match e.val with
  | 0 => (3,0)
  | 1 => (4,0)
  | 2 => (5,0)
  | 3 => (1,0)
  | 4 => (2,0)
  | 5 => (5,1)
  | 6 => (0,0)
  | 7 => (2,1)
  | 8 => (4,1)
  | 9 => (0,1)
  | 10 => (1,1)
  | 11 => (3,1)
  | 12 => (1,2)
  | 13 => (2,2)
  | 14 => (10,0)
  | 15 => (4,2)
  | 16 => (6,0)
  | 17 => (5,2)
  | 18 => (9,0)
  | 19 => (7,0)
  | 20 => (8,0)
  | 21 => (8,1)
  | 22 => (6,1)
  | 23 => (3,2)
  | 24 => (8,2)
  | 25 => (7,1)
  | 26 => (9,1)
  | 27 => (9,2)
  | 28 => (6,2)
  | 29 => (7,2)
  | 30 => (11,0)
  | 31 => (12,0)
  | 32 => (13,0)
  | 33 => (10,1)
  | 34 => (11,1)
  | 35 => (12,1)
  | 36 => (10,2)
  | 37 => (11,2)
  | 38 => (12,2)
  | 39 => (14,0)
  | 40 => (15,0)
  | 41 => (16,0)
  | 42 => (13,1)
  | 43 => (14,1)
  | 44 => (15,1)
  | 45 => (13,2)
  | 46 => (14,2)
  | 47 => (15,2)
  | 48 => (17,0)
  | 49 => (18,0)
  | 50 => (19,0)
  | 51 => (16,1)
  | 52 => (17,1)
  | 53 => (18,1)
  | 54 => (16,2)
  | 55 => (17,2)
  | 56 => (18,2)
  | 57 => (0,2)
  | 58 => (20,0)
  | 59 => (21,0)
  | 60 => (19,1)
  | 61 => (20,1)
  | 62 => (21,1)
  | 63 => (19,2)
  | 64 => (20,2)
  | _ => (21,2)

def columnB : V × F ≃ E :=
  ⟨columnBIn,columnBOut, by
    change ∀ i : V × F, columnBOut (columnBIn i) = i
    decide +kernel, by
    change ∀ i : E, columnBIn (columnBOut i) = i
    decide +kernel⟩

def witness (h s : Bool) : V × F ≃ E :=
  if s then (if h then columnB else columnA) else baseSide

def testVector (i : V) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 3
  | 7 => 4
  | 8 => 4
  | 9 => 4
  | 10 => 1
  | 11 => 0
  | 12 => 0
  | 13 => -2
  | 14 => -3
  | 15 => -3
  | 16 => -4
  | 17 => -4
  | 18 => -4
  | 19 => -3
  | 20 => -2
  | _ => -2

end Window
end Virial.RandomMatching.Connected
