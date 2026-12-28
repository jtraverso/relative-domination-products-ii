import Relative.RealTree
namespace Relative.NineCheck
open ShapeTree
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 12000000

def part0 : Branch :=
  (.cut 1 8
   (.cut 2 8
    (.cut 3 8
     .none
     (.swap 0 3))
    (.swap 0 2))
   (.swap 0 1))
theorem checked0 : valid floorM (less ceilM 0 8) part0 = true := by decide +kernel

def part1 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 0 (vec 0 4 8 1 5 2 6 3 7))
             (.swap 1 2))
            (.swap 2 3))
           (.cut 1 3
            (.cut 2 3
             (.found 10 (vec 0 4 8 1 5 2 6 3 7))
             (.swap 1 2))
            (.cut 2 3
             (.found 37 (vec 0 4 8 1 5 2 6 3 7))
             (.found 38 (vec 0 4 8 1 5 2 6 3 7)))))
          (.swap 1 3))
         (.swap 1 2))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 11 (vec 0 4 8 1 5 2 6 3 7))
             (.found 113 (vec 0 4 8 1 5 2 6 3 7)))
            (.swap 2 3))
           (.cut 1 3
            (.cut 2 3
             (.found 28 (vec 0 4 8 1 5 2 6 3 7))
             (.found 43 (vec 0 4 8 1 5 2 6 3 7)))
            (.cut 2 3
             (.found 82 (vec 0 4 8 1 5 2 6 3 7))
             (.found 65 (vec 0 4 8 1 5 2 6 3 7)))))
          (.swap 2 3))
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 54 (vec 0 4 8 1 5 2 6 3 7))
             (.swap 1 2))
            (.cut 2 3
             (.found 115 (vec 0 4 8 1 5 2 6 3 7))
             (.found 117 (vec 0 4 8 1 5 2 6 3 7))))
           (.cut 1 3
            (.cut 2 3
             (.found 59 (vec 0 4 8 1 5 2 6 3 7))
             (.swap 1 2))
            (.cut 2 3
             (.found 85 (vec 0 4 8 1 5 2 6 3 7))
             (.found 76 (vec 0 4 8 1 5 2 6 3 7)))))
          (.big 0 (six 0 1 2 3 4 8)))))
       (.swap 1 2))
      (.swap 2 3))
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 10 (vec 0 4 8 5 1 6 2 3 7))
             (.dom 0 3 5))
            (.dom 0 3 6))
           (.cut 1 3
            (.cut 2 3
             (.found 1 (vec 0 4 8 1 2 5 6 3 7))
             (.dom 0 3 5))
            (.dom 0 3 6)))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 113 (vec 0 4 8 3 7 5 1 6 2))
             (.dom 0 3 5))
            (.dom 0 3 6))
           (.cut 1 3
            (.cut 2 3
             (.found 147 (vec 0 4 8 3 7 1 2 5 6))
             (.dom 0 3 5))
            (.dom 0 3 6))))
         (.dom 0 3 5))
        (.dom 0 3 6))
       (.swap 1 2))
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 37 (vec 0 4 8 5 1 6 2 7 3))
             (.dom 0 2 5))
            (.dom 0 3 6))
           (.dom 0 2 7))
          (.dom 0 2 5))
         (.dom 0 3 5))
        (.dom 0 2 7))
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 38 (vec 0 4 8 5 1 6 2 7 3))
             (.dom 0 2 5))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 2 7)))))
    (.swap 1 3))
   (.swap 1 2))
theorem checked1 : valid (more floorM 0 8) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 5) part1 = true := by decide +kernel

def part2 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 4 (vec 0 4 8 5 1 2 6 3 7))
          (.found 9 (vec 0 4 8 5 1 2 6 3 7)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 7 (vec 5 1 4 2 6 0 8 3 7))
          (.found 130 (vec 5 1 4 2 6 3 7 0 8)))
         (.cut 2 3
          (.found 15 (vec 5 1 4 2 6 3 7 0 8))
          (.found 32 (vec 5 1 4 2 6 3 7 0 8)))))
       (.swap 2 3))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 36 (vec 0 4 8 2 6 5 1 3 7))
          (.found 89 (vec 0 4 8 2 6 3 7 5 1)))
         (.cut 2 3
          (.found 130 (vec 5 4 1 0 8 2 6 3 7))
          (.found 131 (vec 5 1 4 2 6 3 7 0 8))))
        (.cut 1 3
         (.cut 2 3
          (.found 88 (vec 5 1 4 2 6 0 8 3 7))
          (.found 137 (vec 5 1 4 2 6 0 8 3 7)))
         (.cut 2 3
          (.found 46 (vec 5 1 4 2 6 0 8 3 7))
          (.found 133 (vec 5 1 4 2 6 3 7 0 8)))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 94 (vec 0 4 8 2 6 3 7 5 1))
          (.found 98 (vec 0 4 8 2 6 3 7 5 1)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 137 (vec 5 4 1 0 8 2 6 3 7))
          (.found 140 (vec 5 1 4 2 6 0 8 3 7)))
         (.cut 2 3
          (.found 143 (vec 5 1 4 0 8 2 6 3 7))
          (.found 135 (vec 5 1 4 2 6 3 7 0 8)))))))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 35 (vec 0 1 8 4 5 2 6 3 7))
          (.found 129 (vec 0 1 8 4 5 2 6 3 7)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 24 (vec 0 1 8 5 4 2 6 3 7))
          (.found 33 (vec 0 1 8 2 6 5 4 3 7)))
         (.cut 2 3
          (.found 79 (vec 0 1 8 5 4 2 6 3 7))
          (.found 77 (vec 0 1 8 2 6 3 7 5 4)))))
       (.swap 2 3))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 93 (vec 0 1 8 4 5 2 6 3 7))
          (.found 136 (vec 0 1 8 2 6 4 5 3 7)))
         (.cut 2 3
          (.found 134 (vec 0 1 8 4 5 2 6 3 7))
          (.found 142 (vec 0 1 8 2 6 3 7 4 5))))
        (.cut 1 3
         (.cut 2 3
          (.found 95 (vec 0 1 8 2 6 4 5 3 7))
          (.found 138 (vec 0 1 8 2 6 4 5 3 7)))
         (.cut 2 3
          (.found 84 (vec 0 1 8 2 6 5 4 3 7))
          (.found 78 (vec 0 1 8 2 6 3 7 5 4)))))
       (.big 0 (six 0 1 2 3 4 8)))))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 9 (vec 0 4 8 5 1 6 2 7 3))
          (.found 2 (vec 0 4 8 2 3 6 7 5 1)))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 129 (vec 0 1 8 4 5 6 2 7 3))
          (.found 148 (vec 0 1 8 4 5 2 3 6 7)))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))))
   (.swap 2 3))
theorem checked2 : valid (more (more floorM 0 8) 4 5) (less (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 6) 4 7) 5 6) part2 = true := by decide +kernel

def part3 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 36 (vec 5 4 1 6 2 0 8 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 12 (vec 5 1 4 6 2 0 8 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6)))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 92 (vec 0 4 8 5 1 3 7 6 2))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 51 (vec 5 4 1 0 8 6 2 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))))
      (.dom 0 3 5))
     (.dom 0 3 6))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 89 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 3 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 3 6)))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 94 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 2 5))
         (.dom 0 3 6))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.dom 0 3 5))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 98 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked3 : valid (more (more (more floorM 0 8) 4 5) 5 6) (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 6) 4 7) part3 = true := by decide +kernel

def part4 : Branch :=
  (.swap 2 3)
theorem checked4 : valid (more (more (more floorM 0 8) 4 5) 4 7) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 6) part4 = true := by decide +kernel

def part5 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 13 (vec 0 4 8 5 1 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 15 (vec 5 4 1 0 8 6 2 3 7))
          (.dom 0 3 4)))
        (.cut 1 3
         (.cut 2 3
          (.found 14 (vec 5 4 1 6 2 0 8 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 50 (vec 5 1 4 2 6 3 7 0 8))
          (.dom 0 3 4))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 30 (vec 0 4 8 5 1 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 46 (vec 5 4 1 0 8 3 7 6 2))
          (.dom 0 3 4)))
        (.cut 1 3
         (.cut 2 3
          (.found 34 (vec 5 4 1 0 8 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 114 (vec 5 1 4 3 7 0 8 2 6))
          (.dom 0 3 4)))))
      (.swap 1 2))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 24 (vec 0 4 8 5 1 6 2 3 7))
          (.dom 0 3 4))
         (.cut 2 3
          (.found 45 (vec 5 1 4 0 8 3 7 6 2))
          (.dom 0 3 4)))
        (.cut 1 3
         (.cut 2 3
          (.found 44 (vec 5 1 4 0 8 2 6 3 7))
          (.dom 0 3 4))
         (.cut 2 3
          (.found 125 (vec 5 1 4 0 8 2 6 3 7))
          (.dom 0 3 4))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 134 (vec 0 4 8 1 5 3 7 6 2))
          (.dom 0 3 4))
         (.cut 2 3
          (.found 132 (vec 5 1 4 0 8 3 7 6 2))
          (.dom 0 3 4)))
        (.cut 1 3
         (.cut 2 3
          (.found 146 (vec 5 1 4 0 8 3 7 2 6))
          (.dom 0 3 4))
         (.cut 2 3
          (.found 122 (vec 5 1 4 0 8 3 7 2 6))
          (.dom 0 3 4)))))
      (.dom 0 3 4)))
    (.swap 1 2))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 30 (vec 5 4 1 0 8 6 2 7 3))
          (.dom 0 2 5))
         (.cut 2 3
          (.found 29 (vec 5 4 1 7 3 0 8 6 2))
          (.dom 0 2 5)))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 33 (vec 0 4 8 5 1 6 2 7 3))
          (.dom 0 2 5))
         (.dom 0 3 4))
        (.dom 0 2 7))
       (.dom 0 2 5)))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 42 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked5 : valid (more (more (more floorM 0 8) 4 5) 4 6) (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 7) 5 6) part5 = true := by decide +kernel

def part6 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 21 (vec 5 4 1 6 2 0 8 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 20 (vec 5 6 4 1 2 0 8 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6)))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 23 (vec 5 4 1 6 2 0 8 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 22 (vec 4 5 6 0 8 1 2 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))))
      (.dom 0 3 5))
     (.dom 0 3 6))
    (.swap 1 2))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 96 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 2 5))
         (.dom 0 3 6))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.dom 0 3 5))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 101 (vec 5 4 1 6 2 7 3 0 8))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked6 : valid (more (more (more (more floorM 0 8) 4 5) 4 6) 5 6) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 7) part6 = true := by decide +kernel

def part7 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 55 (vec 0 4 8 5 1 6 2 7 3))
           (.swap 1 2))
          (.swap 2 3))
         (.cut 1 3
          (.cut 2 3
           (.found 56 (vec 5 4 1 6 2 0 8 7 3))
           (.dom 0 2 4))
          (.dom 0 1 4)))
        (.swap 1 3))
       (.swap 1 2))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 79 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 2 4))
          (.swap 2 3))
         (.cut 1 3
          (.cut 2 3
           (.found 125 (vec 5 4 1 0 8 6 2 7 3))
           (.dom 0 2 4))
          (.dom 0 1 4)))
        (.dom 0 2 4))
       (.dom 0 3 4)))
     (.swap 1 2))
    (.swap 2 3))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 61 (vec 5 4 1 6 2 0 8 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.cut 1 3
          (.cut 2 3
           (.found 62 (vec 4 5 6 0 8 7 3 1 2))
           (.dom 0 2 4))
          (.dom 0 1 4)))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 77 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 0 1 4)))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.swap 1 2))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 70 (vec 5 4 1 6 2 7 3 0 8))
           (.dom 0 2 5))
          (.dom 0 3 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 0 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 72 (vec 5 4 1 6 2 7 3 0 8))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7)))))
theorem checked7 : valid (more (more (more (more floorM 0 8) 4 5) 4 6) 4 7) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) part7 = true := by decide +kernel

def part8 : Branch :=
  (.swap 1 3)
theorem checked8 : valid (more (more floorM 0 8) 7 8) (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) 6 8) part8 = true := by decide +kernel

def part9 : Branch :=
  (.swap 1 2)
theorem checked9 : valid (more (more floorM 0 8) 6 8) (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 5 8) part9 = true := by decide +kernel

def part10 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 4 (vec 0 8 4 5 1 2 6 3 7))
          (.found 9 (vec 0 8 4 5 1 2 6 3 7)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 7 (vec 5 1 8 2 6 0 4 3 7))
          (.found 130 (vec 5 1 8 2 6 3 7 0 4)))
         (.cut 2 3
          (.found 15 (vec 5 1 8 2 6 3 7 0 4))
          (.found 32 (vec 5 1 8 2 6 3 7 0 4)))))
       (.swap 2 3))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 36 (vec 0 8 4 2 6 5 1 3 7))
          (.found 89 (vec 0 8 4 2 6 3 7 5 1)))
         (.cut 2 3
          (.found 130 (vec 5 8 1 0 4 2 6 3 7))
          (.found 131 (vec 5 1 8 2 6 3 7 0 4))))
        (.cut 1 3
         (.cut 2 3
          (.found 88 (vec 5 1 8 2 6 0 4 3 7))
          (.found 137 (vec 5 1 8 2 6 0 4 3 7)))
         (.cut 2 3
          (.found 46 (vec 5 1 8 2 6 0 4 3 7))
          (.found 133 (vec 5 1 8 2 6 3 7 0 4)))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 94 (vec 0 8 4 2 6 3 7 5 1))
          (.found 98 (vec 0 8 4 2 6 3 7 5 1)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 137 (vec 5 8 1 0 4 2 6 3 7))
          (.found 140 (vec 5 1 8 2 6 0 4 3 7)))
         (.cut 2 3
          (.found 143 (vec 5 1 8 0 4 2 6 3 7))
          (.found 135 (vec 5 1 8 2 6 3 7 0 4)))))))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 35 (vec 0 1 4 8 5 2 6 3 7))
          (.found 129 (vec 0 1 4 8 5 2 6 3 7)))
         (.swap 2 3))
        (.cut 1 3
         (.cut 2 3
          (.found 24 (vec 0 1 4 5 8 2 6 3 7))
          (.found 33 (vec 0 1 4 2 6 5 8 3 7)))
         (.cut 2 3
          (.found 79 (vec 0 1 4 5 8 2 6 3 7))
          (.found 77 (vec 0 1 4 2 6 3 7 5 8)))))
       (.swap 2 3))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 93 (vec 0 1 4 8 5 2 6 3 7))
          (.found 136 (vec 0 1 4 2 6 8 5 3 7)))
         (.cut 2 3
          (.found 134 (vec 0 1 4 8 5 2 6 3 7))
          (.found 142 (vec 0 1 4 2 6 3 7 8 5))))
        (.cut 1 3
         (.cut 2 3
          (.found 95 (vec 0 1 4 2 6 8 5 3 7))
          (.found 138 (vec 0 1 4 2 6 8 5 3 7)))
         (.cut 2 3
          (.found 84 (vec 0 1 4 2 6 5 8 3 7))
          (.found 78 (vec 0 1 4 2 6 3 7 5 8)))))
       (.big 0 (six 0 1 2 3 4 8)))))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 9 (vec 0 8 4 5 1 6 2 7 3))
          (.found 2 (vec 0 8 4 2 3 6 7 5 1)))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 129 (vec 0 1 4 8 5 6 2 7 3))
          (.found 148 (vec 0 1 4 8 5 2 3 6 7)))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))))
   (.swap 2 3))
theorem checked10 : valid (more (more floorM 0 8) 5 8) (less (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) 4 6) 4 7) 5 6) part10 = true := by decide +kernel

def part11 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 36 (vec 5 8 1 6 2 0 4 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 12 (vec 5 1 8 6 2 0 4 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6)))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 92 (vec 0 8 4 5 1 3 7 6 2))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 51 (vec 5 8 1 0 4 6 2 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))))
      (.dom 0 3 5))
     (.dom 0 3 6))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 89 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 3 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 3 6)))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 94 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 2 5))
         (.dom 0 3 6))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.dom 0 3 5))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 98 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked11 : valid (more (more (more floorM 0 8) 5 8) 5 6) (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) 4 6) 4 7) part11 = true := by decide +kernel

def part12 : Branch :=
  (.swap 2 3)
theorem checked12 : valid (more (more (more floorM 0 8) 5 8) 4 7) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) 4 6) part12 = true := by decide +kernel

def part13 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 7 (vec 0 4 8 6 2 5 1 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8))
        (.cut 1 3
         (.cut 2 3
          (.found 8 (vec 0 4 8 6 2 5 1 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8)))
       (.dom 3 5 6))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 12 (vec 0 2 8 4 6 5 1 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8))
        (.cut 1 3
         (.cut 2 3
          (.found 25 (vec 0 2 8 4 6 1 5 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8)))
       (.dom 3 5 6)))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 12 (vec 0 1 4 8 5 6 2 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8))
        (.cut 1 3
         (.cut 2 3
          (.found 25 (vec 0 1 4 8 5 2 6 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8)))
       (.dom 3 5 6))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 53 (vec 0 1 2 8 5 4 6 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8))
        (.cut 1 3
         (.cut 2 3
          (.found 60 (vec 0 1 2 8 5 4 6 3 7))
          (.dom 3 4 5))
         (.dom 3 6 8)))
       (.big 0 (six 0 1 2 3 4 8)))))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 130 (vec 0 4 8 6 2 7 3 5 1))
          (.dom 3 4 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 51 (vec 0 4 1 6 2 8 5 7 3))
          (.dom 3 4 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 130 (vec 0 8 4 5 1 7 3 6 2))
          (.dom 0 2 5))
         (.dom 3 6 8))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 51 (vec 0 8 2 5 1 4 6 7 3))
          (.dom 0 2 5))
         (.dom 3 6 8))
        (.dom 0 2 7))
       (.dom 0 2 5)))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 131 (vec 0 4 8 7 3 6 2 5 1))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked13 : valid (more (more (more floorM 0 8) 5 8) 4 6) (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) 4 7) 5 6) part13 = true := by decide +kernel

def part14 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 88 (vec 0 4 8 6 2 5 1 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 25 (vec 5 6 8 1 2 4 0 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6)))
       (.dom 3 5 6))
      (.dom 0 3 5))
     (.dom 0 3 6))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 137 (vec 0 4 8 6 2 5 1 7 3))
          (.dom 0 3 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 3 6)))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 137 (vec 0 8 4 5 1 6 2 7 3))
          (.dom 0 2 5))
         (.dom 0 3 6))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.dom 0 3 5))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 140 (vec 0 4 8 6 2 5 1 7 3))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked14 : valid (more (more (more (more floorM 0 8) 5 8) 4 6) 5 6) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) 4 7) part14 = true := by decide +kernel

def part15 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 15 (vec 0 4 8 6 2 7 3 5 1))
           (.dom 2 4 5))
          (.dom 3 6 8))
         (.dom 2 7 8))
        (.dom 3 5 6))
       (.dom 2 5 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 29 (vec 0 4 1 8 5 6 2 7 3))
           (.dom 2 4 5))
          (.dom 3 6 8))
         (.dom 2 7 8))
        (.dom 3 5 6))
       (.dom 2 5 7)))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 32 (vec 0 4 8 6 2 7 3 5 1))
           (.dom 2 4 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 31 (vec 0 4 1 6 2 7 3 8 5))
           (.dom 2 4 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))))
    (.swap 2 3))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 46 (vec 0 4 8 6 2 5 1 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 2 7 8))
        (.dom 3 5 6))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 133 (vec 0 4 8 6 2 7 3 5 1))
           (.dom 0 3 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 3 6)))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 143 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 2 5))
          (.dom 0 3 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 0 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 135 (vec 0 4 8 6 2 7 3 5 1))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7)))))
theorem checked15 : valid (more (more (more (more floorM 0 8) 5 8) 4 6) 4 7) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 5) part15 = true := by decide +kernel

def part16 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 35 (vec 5 4 1 8 0 2 6 3 7))
            (.found 129 (vec 5 4 1 8 0 2 6 3 7)))
           (.swap 2 3))
          (.cut 1 3
           (.cut 2 3
            (.found 12 (vec 5 4 1 8 0 2 6 3 7))
            (.found 51 (vec 5 1 4 2 6 8 0 3 7)))
           (.cut 2 3
            (.found 29 (vec 5 1 4 8 0 2 6 3 7))
            (.found 31 (vec 5 1 4 2 6 3 7 8 0)))))
         (.dom 2 3 5))
        (.dom 2 3 5))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 47 (vec 0 1 4 5 8 2 6 3 7))
            (.found 48 (vec 0 1 4 5 8 2 6 3 7)))
           (.swap 2 3))
          (.cut 1 3
           (.cut 2 3
            (.found 26 (vec 0 1 4 5 8 2 6 3 7))
            (.found 27 (vec 0 1 4 5 8 2 6 3 7)))
           (.cut 2 3
            (.found 80 (vec 0 1 4 5 8 2 6 3 7))
            (.found 81 (vec 0 1 4 5 8 2 6 3 7)))))
         (.dom 2 3 5))
        (.dom 2 3 5)))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 129 (vec 5 4 1 8 0 6 2 7 3))
            (.found 148 (vec 5 4 1 8 0 2 3 6 7)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 48 (vec 0 1 4 5 8 6 2 7 3))
            (.found 49 (vec 0 1 4 5 8 2 3 6 7)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 2 3))
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 93 (vec 5 4 1 8 0 6 2 3 7))
            (.dom 0 3 5))
           (.dom 0 3 6))
          (.cut 1 3
           (.cut 2 3
            (.found 53 (vec 5 1 4 6 2 8 0 3 7))
            (.dom 0 3 5))
           (.dom 0 3 6)))
         (.dom 2 3 5))
        (.dom 0 3 5))
       (.dom 0 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 136 (vec 5 4 1 6 2 8 0 7 3))
            (.dom 0 3 5))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 3 6)))
     (.big 5 (six 1 4 5 6 7 8))))
   (.swap 2 3))
theorem checked16 : valid (more (more (more floorM 0 8) 5 8) 4 5) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 6) part16 = true := by decide +kernel

def part17 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 24 (vec 5 4 1 0 8 6 2 3 7))
           (.dom 3 4 5))
          (.dom 3 6 8))
         (.cut 1 3
          (.cut 2 3
           (.found 25 (vec 4 5 6 0 8 1 2 3 7))
           (.dom 3 4 5))
          (.dom 3 6 8)))
        (.dom 2 3 5))
       (.dom 2 3 5))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 26 (vec 0 4 1 5 8 6 2 3 7))
           (.dom 0 3 4))
          (.dom 3 6 8))
         (.cut 1 3
          (.cut 2 3
           (.found 39 (vec 0 1 4 5 8 2 6 3 7))
           (.dom 0 3 4))
          (.dom 3 6 8)))
        (.dom 2 3 5))
       (.dom 0 3 4)))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 33 (vec 5 4 1 6 2 0 8 7 3))
           (.dom 3 4 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 27 (vec 0 4 1 5 8 6 2 7 3))
           (.dom 0 3 4))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 134 (vec 5 4 1 8 0 7 3 6 2))
           (.dom 0 2 5))
          (.dom 3 6 8))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 142 (vec 5 4 1 7 3 6 2 8 0))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 95 (vec 5 4 1 6 2 8 0 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.cut 1 3
          (.cut 2 3
           (.found 60 (vec 5 4 6 8 0 1 2 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6)))
        (.dom 2 3 5))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 138 (vec 5 4 1 6 2 8 0 7 3))
           (.dom 0 3 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 3 6)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked17 : valid (more (more (more (more floorM 0 8) 5 8) 4 5) 4 6) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) 4 7) part17 = true := by decide +kernel

def part18 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 79 (vec 5 4 1 0 8 6 2 7 3))
           (.dom 2 4 5))
          (.dom 3 6 8))
         (.dom 2 7 8))
        (.dom 2 3 5))
       (.dom 2 3 5))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 80 (vec 0 4 1 5 8 6 2 7 3))
           (.dom 0 2 4))
          (.dom 3 6 8))
         (.dom 2 7 8))
        (.dom 0 2 4))
       (.dom 0 3 4)))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 77 (vec 5 4 1 6 2 7 3 0 8))
           (.dom 2 4 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 81 (vec 0 4 1 5 8 6 2 7 3))
           (.dom 0 2 4))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))))
    (.swap 2 3))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 84 (vec 5 4 1 6 2 0 8 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 2 7 8))
        (.dom 2 3 5))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 78 (vec 5 4 1 6 2 7 3 0 8))
           (.dom 0 3 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 3 6)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked18 : valid (more (more (more (more (more floorM 0 8) 5 8) 4 5) 4 6) 4 7) (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) 7 8) part18 = true := by decide +kernel

def part19 : Branch :=
  (.swap 2 3)
theorem checked19 : valid (more (more (more floorM 0 8) 5 8) 7 8) (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 6 8) part19 = true := by decide +kernel

def part20 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 13 (vec 0 8 4 5 1 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 15 (vec 5 8 1 0 4 6 2 3 7))
          (.dom 0 3 8)))
        (.cut 1 3
         (.cut 2 3
          (.found 14 (vec 5 8 1 6 2 0 4 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 50 (vec 5 1 8 2 6 3 7 0 4))
          (.dom 0 3 8))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 30 (vec 0 8 4 5 1 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 46 (vec 5 8 1 0 4 3 7 6 2))
          (.dom 0 3 8)))
        (.cut 1 3
         (.cut 2 3
          (.found 34 (vec 5 8 1 0 4 6 2 3 7))
          (.swap 1 2))
         (.cut 2 3
          (.found 114 (vec 5 1 8 3 7 0 4 2 6))
          (.dom 0 3 8)))))
      (.swap 1 2))
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 24 (vec 0 8 4 5 1 6 2 3 7))
          (.dom 0 3 8))
         (.cut 2 3
          (.found 45 (vec 5 1 8 0 4 3 7 6 2))
          (.dom 0 3 8)))
        (.cut 1 3
         (.cut 2 3
          (.found 44 (vec 5 1 8 0 4 2 6 3 7))
          (.dom 0 3 8))
         (.cut 2 3
          (.found 125 (vec 5 1 8 0 4 2 6 3 7))
          (.dom 0 3 8))))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 134 (vec 0 8 4 1 5 3 7 6 2))
          (.dom 0 3 8))
         (.cut 2 3
          (.found 132 (vec 5 1 8 0 4 3 7 6 2))
          (.dom 0 3 8)))
        (.cut 1 3
         (.cut 2 3
          (.found 146 (vec 5 1 8 0 4 3 7 2 6))
          (.dom 0 3 8))
         (.cut 2 3
          (.found 122 (vec 5 1 8 0 4 3 7 2 6))
          (.dom 0 3 8)))))
      (.dom 0 3 8)))
    (.swap 1 2))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 30 (vec 5 8 1 0 4 6 2 7 3))
          (.dom 0 2 5))
         (.cut 2 3
          (.found 29 (vec 5 8 1 7 3 0 4 6 2))
          (.dom 0 2 5)))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 33 (vec 0 8 4 5 1 6 2 7 3))
          (.dom 0 2 5))
         (.dom 0 3 8))
        (.dom 0 2 7))
       (.dom 0 2 5)))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 42 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked20 : valid (more (more (more floorM 0 8) 5 8) 6 8) (less (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 5) 4 6) 4 7) 5 6) part20 = true := by decide +kernel

def part21 : Branch :=
  (.cut 5 7
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 21 (vec 5 8 1 6 2 0 4 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 20 (vec 5 6 8 1 2 0 4 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6)))
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 23 (vec 5 8 1 6 2 0 4 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))
        (.cut 1 3
         (.cut 2 3
          (.found 22 (vec 8 5 6 0 4 1 2 3 7))
          (.dom 0 3 5))
         (.dom 0 3 6))))
      (.dom 0 3 5))
     (.dom 0 3 6))
    (.swap 1 2))
   (.cut 6 7
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 96 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 2 5))
         (.dom 0 3 6))
        (.dom 0 2 7))
       (.dom 0 2 5))
      (.dom 0 3 5))
     (.dom 0 2 7))
    (.cut 0 1
     (.cut 0 2
      (.cut 0 3
       (.cut 1 2
        (.cut 1 3
         (.cut 2 3
          (.found 101 (vec 5 8 1 6 2 7 3 0 4))
          (.dom 0 2 5))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 1 6))
      (.dom 0 1 7))
     (.dom 0 2 7))))
theorem checked21 : valid (more (more (more (more floorM 0 8) 5 8) 6 8) 5 6) (less (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 5) 4 6) 4 7) part21 = true := by decide +kernel

def part22 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 15 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 2 4 5))
          (.dom 1 4 6))
         (.dom 1 7 8))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 29 (vec 0 8 3 4 7 5 1 6 2))
           (.dom 2 4 5))
          (.dom 1 4 6))
         (.dom 1 7 8)))
       (.dom 2 5 7))
      (.dom 1 6 7))
     (.swap 1 2))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 46 (vec 0 8 4 5 1 7 3 6 2))
           (.dom 0 2 5))
          (.dom 1 4 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 5 7))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 143 (vec 0 8 4 7 3 5 1 6 2))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 32 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 1 7 8))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 31 (vec 0 8 3 5 1 6 2 4 7))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 1 7 8)))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.swap 1 2))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 133 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 0 2 5))
          (.dom 0 3 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 0 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 135 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7)))))
theorem checked22 : valid (more (more (more (more floorM 0 8) 5 8) 6 8) 4 7) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 5) 4 6) part22 = true := by decide +kernel

def part23 : Branch :=
  (.swap 1 2)
theorem checked23 : valid (more (more (more (more floorM 0 8) 5 8) 6 8) 4 6) (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 5) part23 = true := by decide +kernel

def part24 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 24 (vec 5 8 1 0 4 6 2 3 7))
           (.dom 3 5 8))
          (.dom 3 4 6))
         (.cut 1 3
          (.cut 2 3
           (.found 25 (vec 5 8 1 4 0 6 2 3 7))
           (.dom 3 5 8))
          (.dom 3 4 6)))
        (.dom 2 3 5))
       (.dom 2 3 5))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 26 (vec 0 8 1 5 4 6 2 3 7))
           (.dom 0 3 8))
          (.dom 3 4 6))
         (.cut 1 3
          (.cut 2 3
           (.found 39 (vec 0 1 8 5 4 2 6 3 7))
           (.dom 0 3 8))
          (.dom 3 4 6)))
        (.dom 2 3 5))
       (.dom 0 3 8)))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 33 (vec 5 8 1 6 2 0 4 7 3))
           (.dom 3 5 8))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 27 (vec 0 8 1 5 4 6 2 7 3))
           (.dom 0 3 8))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 134 (vec 5 8 1 4 0 7 3 6 2))
           (.dom 0 2 5))
          (.dom 3 4 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 142 (vec 5 8 1 7 3 6 2 4 0))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 95 (vec 5 8 1 6 2 4 0 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.cut 1 3
          (.cut 2 3
           (.found 60 (vec 5 6 8 1 2 4 0 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6)))
        (.dom 2 3 5))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 138 (vec 5 8 1 6 2 4 0 7 3))
           (.dom 0 3 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 3 6)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked24 : valid (more (more (more (more floorM 0 8) 5 8) 6 8) 4 5) (less (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 6) 4 7) part24 = true := by decide +kernel

def part25 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 45 (vec 0 4 8 5 1 7 3 6 2))
           (.dom 2 4 5))
          (.dom 1 4 6))
         (.dom 1 7 8))
        (.dom 2 3 5))
       (.dom 2 3 5))
      (.dom 1 6 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 90 (vec 0 4 8 5 1 7 3 6 2))
           (.dom 2 4 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 1 6 7)))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 132 (vec 0 4 8 5 1 7 3 6 2))
           (.dom 0 2 5))
          (.dom 1 4 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 139 (vec 0 4 8 5 1 7 3 6 2))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 132 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 1 7 8))
        (.dom 2 3 5))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 139 (vec 0 8 4 5 1 6 2 7 3))
           (.dom 0 3 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 3 6)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked25 : valid (more (more (more (more (more floorM 0 8) 5 8) 6 8) 4 5) 4 7) (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 6) part25 = true := by decide +kernel

def part26 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 41 (vec 0 4 8 5 1 6 2 3 7))
           (.dom 3 4 5))
          (.dom 3 4 6))
         (.cut 1 3
          (.cut 2 3
           (.found 39 (vec 4 5 6 8 0 1 2 3 7))
           (.dom 3 4 5))
          (.dom 3 4 6)))
        (.dom 1 3 6))
       (.dom 2 3 5))
      (.dom 1 3 6))
     (.swap 1 2))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 141 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 2 5))
          (.dom 3 4 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 144 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 100 (vec 0 4 8 5 1 6 2 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.cut 1 3
          (.cut 2 3
           (.found 69 (vec 5 6 4 8 0 1 2 3 7))
           (.dom 0 3 5))
          (.dom 0 3 6)))
        (.dom 1 3 6))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.big 6 (six 2 4 5 6 7 8)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked26 : valid (more (more (more (more (more floorM 0 8) 5 8) 6 8) 4 5) 4 6) (less (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) 4 7) part26 = true := by decide +kernel

def part27 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 116 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 2 4 5))
          (.dom 1 4 6))
         (.dom 1 7 8))
        (.dom 1 3 6))
       (.dom 2 3 5))
      (.dom 1 3 6))
     (.swap 1 2))
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 111 (vec 0 4 8 5 1 7 3 6 2))
           (.dom 0 2 5))
          (.dom 1 4 6))
         (.dom 0 2 7))
        (.dom 0 2 5))
       (.dom 2 3 5))
      (.dom 0 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 105 (vec 0 4 8 7 3 5 1 6 2))
           (.dom 0 2 5))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 0 2 7))))
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 118 (vec 0 4 8 5 1 6 2 7 3))
           (.dom 0 3 5))
          (.dom 0 3 6))
         (.dom 1 7 8))
        (.dom 1 3 6))
       (.dom 0 3 5))
      (.dom 0 3 6))
     (.big 6 (six 2 4 5 6 7 8)))
    (.big 5 (six 1 4 5 6 7 8))))
theorem checked27 : valid (more (more (more (more (more (more floorM 0 8) 5 8) 6 8) 4 5) 4 6) 4 7) (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 7 8) part27 = true := by decide +kernel

def part28 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 55 (vec 0 8 4 5 1 6 2 7 3))
             (.swap 1 2))
            (.swap 2 3))
           (.cut 1 3
            (.cut 2 3
             (.found 56 (vec 5 8 1 6 2 0 4 7 3))
             (.dom 0 2 8))
            (.dom 0 1 8)))
          (.swap 1 3))
         (.swap 1 2))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 79 (vec 0 8 4 5 1 6 2 7 3))
             (.dom 0 2 8))
            (.swap 2 3))
           (.cut 1 3
            (.cut 2 3
             (.found 125 (vec 5 8 1 0 4 6 2 7 3))
             (.dom 0 2 8))
            (.dom 0 1 8)))
          (.dom 0 2 8))
         (.dom 0 3 8)))
       (.swap 1 2))
      (.swap 2 3))
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 61 (vec 5 8 1 6 2 0 4 7 3))
             (.dom 0 3 5))
            (.dom 0 3 6))
           (.cut 1 3
            (.cut 2 3
             (.found 62 (vec 8 5 6 0 4 7 3 1 2))
             (.dom 0 2 8))
            (.dom 0 1 8)))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 77 (vec 0 8 4 5 1 6 2 7 3))
             (.dom 0 3 5))
            (.dom 0 3 6))
           (.dom 0 1 8)))
         (.dom 0 3 5))
        (.dom 0 3 6))
       (.swap 1 2))
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 70 (vec 5 8 1 6 2 7 3 0 4))
             (.dom 0 2 5))
            (.dom 0 3 6))
           (.dom 0 2 7))
          (.dom 0 2 5))
         (.dom 0 3 5))
        (.dom 0 2 7))
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 72 (vec 5 8 1 6 2 7 3 0 4))
             (.dom 0 2 5))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 2 7)))))
    (.swap 1 3))
   (.swap 1 2))
theorem checked28 : valid (more (more (more (more floorM 0 8) 5 8) 6 8) 7 8) (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 4 5) part28 = true := by decide +kernel

def part29 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 79 (vec 5 8 1 0 4 6 2 7 3))
            (.dom 2 5 8))
           (.dom 3 4 6))
          (.dom 2 4 7))
         (.dom 2 3 5))
        (.dom 2 3 5))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 80 (vec 0 8 1 5 4 6 2 7 3))
            (.dom 0 2 8))
           (.dom 3 4 6))
          (.dom 2 4 7))
         (.dom 0 2 8))
        (.dom 0 3 8)))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 77 (vec 5 8 1 6 2 7 3 0 4))
            (.dom 2 5 8))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 81 (vec 0 8 1 5 4 6 2 7 3))
            (.dom 0 2 8))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 2 3))
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 84 (vec 5 8 1 6 2 0 4 7 3))
            (.dom 0 3 5))
           (.dom 0 3 6))
          (.dom 2 4 7))
         (.dom 2 3 5))
        (.dom 0 3 5))
       (.dom 0 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 78 (vec 5 8 1 6 2 7 3 0 4))
            (.dom 0 3 5))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 3 6)))
     (.big 5 (six 1 4 5 6 7 8))))
   (.swap 2 3))
theorem checked29 : valid (more (more (more (more (more floorM 0 8) 5 8) 6 8) 7 8) 4 5) (less (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) 4 6) part29 = true := by decide +kernel

def part30 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 116 (vec 0 8 4 5 1 6 2 7 3))
            (.dom 2 5 8))
           (.dom 1 6 8))
          (.dom 1 4 7))
         (.dom 1 3 6))
        (.dom 2 3 5))
       (.dom 1 3 6))
      (.swap 1 2))
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 111 (vec 0 8 4 5 1 7 3 6 2))
            (.dom 0 2 5))
           (.dom 1 6 8))
          (.dom 0 2 7))
         (.dom 0 2 5))
        (.dom 2 3 5))
       (.dom 0 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 105 (vec 0 8 4 7 3 5 1 6 2))
            (.dom 0 2 5))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 0 2 7))))
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 118 (vec 0 8 4 5 1 6 2 7 3))
            (.dom 0 3 5))
           (.dom 0 3 6))
          (.dom 1 4 7))
         (.dom 1 3 6))
        (.dom 0 3 5))
       (.dom 0 3 6))
      (.big 6 (six 2 4 5 6 7 8)))
     (.big 5 (six 1 4 5 6 7 8))))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 126 (vec 0 4 8 5 1 6 2 7 3))
            (.dom 2 4 5))
           (.dom 1 4 6))
          (.dom 1 4 7))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.swap 1 2))
     (.swap 2 3))
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 119 (vec 0 4 8 5 1 6 2 7 3))
            (.dom 0 3 5))
           (.dom 0 3 6))
          (.dom 1 4 7))
         (.dom 1 3 6))
        (.dom 0 3 5))
       (.dom 0 3 6))
      (.big 6 (six 2 4 5 6 7 8)))
     (.big 5 (six 1 4 5 6 7 8)))))
theorem checked30 : valid (more (more (more (more (more (more floorM 0 8) 5 8) 6 8) 7 8) 4 5) 4 6) (less (less (less (less ceilM 1 8) 2 8) 3 8) 4 8) part30 = true := by decide +kernel

def part31 : Branch :=
  (.tri 0)
theorem checked31 : valid (more (more floorM 0 8) 4 8) (less (less (less ceilM 1 8) 2 8) 3 8) part31 = true := by decide +kernel

def part32 : Branch :=
  (.swap 1 3)
theorem checked32 : valid (more (more floorM 0 8) 3 8) (less (less ceilM 1 8) 2 8) part32 = true := by decide +kernel

def part33 : Branch :=
  (.swap 1 2)
theorem checked33 : valid (more (more floorM 0 8) 2 8) (less ceilM 1 8) part33 = true := by decide +kernel

def part34 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 4 (vec 0 8 4 1 5 2 6 3 7))
            (.found 9 (vec 0 8 4 1 5 2 6 3 7)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 36 (vec 0 8 4 2 6 1 5 3 7))
            (.found 89 (vec 0 8 4 2 6 3 7 1 5)))
           (.cut 2 3
            (.found 92 (vec 0 8 4 1 5 2 6 3 7))
            (.found 91 (vec 0 8 4 2 6 3 7 1 5))))
          (.cut 1 3
           (.cut 2 3
            (.found 40 (vec 0 8 4 2 6 1 5 3 7))
            (.found 106 (vec 0 8 4 2 6 1 5 3 7)))
           (.swap 0 1)))
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 94 (vec 0 8 4 2 6 3 7 1 5))
            (.found 98 (vec 0 8 4 2 6 3 7 1 5)))
           (.swap 2 3))
          (.cut 1 3
           (.cut 2 3
            (.found 124 (vec 0 8 4 2 6 1 5 3 7))
            (.found 110 (vec 0 8 4 2 6 3 7 1 5)))
           (.cut 2 3
            (.found 127 (vec 0 8 4 1 5 2 6 3 7))
            (.found 104 (vec 0 8 4 2 6 3 7 1 5)))))))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 16 (vec 0 8 4 1 5 2 6 3 7))
            (.found 87 (vec 0 8 4 1 5 2 6 3 7)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 58 (vec 0 8 4 1 5 2 6 3 7))
            (.found 99 (vec 0 8 4 1 5 2 6 3 7)))
           (.cut 2 3
            (.found 108 (vec 0 8 4 1 5 2 6 3 7))
            (.found 120 (vec 0 8 4 1 5 2 6 3 7))))
          (.cut 1 3
           (.cut 2 3
            (.found 67 (vec 0 8 4 1 5 2 6 3 7))
            (.found 102 (vec 0 8 4 1 5 2 6 3 7)))
           (.big 1 (six 0 1 2 3 5 8))))
         (.big 0 (six 0 1 2 3 4 8)))))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 9 (vec 0 8 4 1 5 6 2 7 3))
            (.found 2 (vec 0 8 4 2 3 6 7 1 5)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 87 (vec 0 8 4 1 5 6 2 7 3))
            (.found 145 (vec 0 8 4 1 5 2 3 6 7)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 0 1))
    (.swap 0 1))
   (.swap 2 3))
theorem checked34 : valid (more (more floorM 0 8) 1 8) (less (less (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 5) 4 6) part34 = true := by decide +kernel

def part35 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 7 (vec 0 4 8 6 2 1 5 3 7))
            (.dom 1 3 4))
           (.cut 2 3
            (.found 130 (vec 0 8 4 1 5 3 7 6 2))
            (.dom 1 3 4)))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 12 (vec 0 2 8 4 6 1 5 3 7))
            (.dom 1 3 4))
           (.cut 2 3
            (.found 51 (vec 0 8 2 1 5 4 6 3 7))
            (.dom 1 3 4)))
          (.dom 1 3 4))
         (.dom 1 3 6)))
       (.dom 1 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 130 (vec 0 4 8 6 2 7 3 1 5))
            (.dom 1 3 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 3 6)))
     (.dom 6 7 8))
    (.dom 3 6 8))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 15 (vec 0 4 8 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 32 (vec 0 4 8 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 3 6 8)))
theorem checked35 : valid (more (more (more floorM 0 8) 1 8) 4 6) (less (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 5) part35 = true := by decide +kernel

def part36 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 5 (vec 0 4 8 2 6 3 7 5 1))
            (.found 6 (vec 0 4 8 2 6 3 7 5 1)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 14 (vec 4 0 5 8 1 2 6 3 7))
            (.found 34 (vec 4 0 5 2 6 8 1 3 7)))
           (.cut 2 3
            (.found 50 (vec 8 0 1 4 5 2 6 3 7))
            (.found 114 (vec 8 0 1 2 6 3 7 4 5))))
          (.cut 1 3
           (.cut 2 3
            (.found 44 (vec 8 0 1 2 6 4 5 3 7))
            (.found 146 (vec 8 0 1 2 6 3 7 4 5)))
           (.swap 0 1)))
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 56 (vec 4 0 5 8 1 2 6 3 7))
            (.found 86 (vec 4 0 5 2 6 3 7 8 1)))
           (.swap 2 3))
          (.cut 1 3
           (.cut 2 3
            (.found 125 (vec 8 0 1 2 6 4 5 3 7))
            (.found 122 (vec 8 0 1 2 6 3 7 4 5)))
           (.cut 2 3
            (.found 128 (vec 8 0 1 2 6 3 7 4 5))
            (.found 123 (vec 8 0 1 2 6 3 7 4 5)))))))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 17 (vec 0 1 8 4 5 2 6 3 7))
            (.found 18 (vec 0 1 8 4 5 2 6 3 7)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 57 (vec 0 1 8 4 5 2 6 3 7))
            (.found 66 (vec 0 1 8 2 6 4 5 3 7)))
           (.cut 2 3
            (.found 83 (vec 0 1 8 4 5 2 6 3 7))
            (.found 121 (vec 0 1 8 2 6 3 7 4 5))))
          (.cut 1 3
           (.cut 2 3
            (.found 68 (vec 0 1 8 2 6 4 5 3 7))
            (.found 75 (vec 0 1 8 2 6 4 5 3 7)))
           (.big 1 (six 0 1 2 3 5 8))))
         (.big 0 (six 0 1 2 3 4 8)))))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 6 (vec 0 4 8 6 2 7 3 5 1))
            (.found 3 (vec 0 4 8 2 3 6 7 5 1)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 18 (vec 0 1 8 4 5 6 2 7 3))
            (.found 19 (vec 0 1 8 4 5 2 3 6 7)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 0 1))
    (.swap 0 1))
   (.swap 2 3))
theorem checked36 : valid (more (more (more floorM 0 8) 1 8) 4 5) (less (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) 4 6) part36 = true := by decide +kernel

def part37 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 14 (vec 0 4 8 5 1 6 2 3 7))
            (.dom 1 3 4))
           (.cut 2 3
            (.found 50 (vec 5 1 4 8 0 3 7 6 2))
            (.dom 0 3 4)))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 25 (vec 0 4 8 2 6 5 1 3 7))
            (.dom 1 3 4))
           (.dom 0 3 4))
          (.dom 1 3 4))
         (.dom 1 3 6)))
       (.dom 1 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 34 (vec 0 4 8 6 2 5 1 7 3))
            (.dom 1 3 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 3 6)))
     (.dom 6 7 8))
    (.dom 3 6 8))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 56 (vec 0 4 8 5 1 6 2 7 3))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 86 (vec 0 4 8 6 2 7 3 5 1))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 3 6 8)))
theorem checked37 : valid (more (more (more (more floorM 0 8) 1 8) 4 5) 4 6) (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 6 8) 7 8) part37 = true := by decide +kernel

def part38 : Branch :=
  (.swap 2 3)
theorem checked38 : valid (more (more (more floorM 0 8) 1 8) 7 8) (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 6 8) part38 = true := by decide +kernel

def part39 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 13 (vec 0 8 4 1 5 6 2 3 7))
           (.found 15 (vec 6 8 2 0 4 1 5 3 7)))
          (.swap 0 1))
         (.swap 0 1))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 30 (vec 0 8 4 1 5 6 2 3 7))
           (.found 46 (vec 6 8 2 0 4 3 7 1 5)))
          (.cut 2 3
           (.found 42 (vec 0 8 4 1 5 3 7 6 2))
           (.found 143 (vec 6 8 2 3 7 0 4 1 5))))
         (.swap 0 1)))
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 24 (vec 0 8 4 6 2 1 5 3 7))
           (.found 45 (vec 6 2 8 0 4 3 7 1 5)))
          (.cut 2 3
           (.found 33 (vec 0 8 4 1 5 6 2 3 7))
           (.found 90 (vec 6 2 8 0 4 3 7 1 5))))
         (.cut 1 3
          (.cut 2 3
           (.found 41 (vec 6 2 8 0 4 1 5 3 7))
           (.found 116 (vec 6 2 8 0 4 1 5 3 7)))
          (.swap 0 1)))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 134 (vec 0 8 4 2 6 3 7 1 5))
           (.found 132 (vec 6 2 8 0 4 3 7 1 5)))
          (.cut 2 3
           (.found 142 (vec 0 8 4 3 7 1 5 2 6))
           (.found 139 (vec 6 2 8 0 4 3 7 1 5))))
         (.cut 1 3
          (.cut 2 3
           (.found 141 (vec 6 2 8 0 4 1 5 3 7))
           (.found 111 (vec 6 2 8 0 4 3 7 1 5)))
          (.cut 2 3
           (.found 144 (vec 6 2 8 0 4 1 5 3 7))
           (.found 105 (vec 6 2 8 3 7 0 4 1 5)))))))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 21 (vec 0 8 4 1 5 6 2 3 7))
           (.found 32 (vec 6 8 2 0 4 1 5 3 7)))
          (.swap 0 1))
         (.swap 0 1))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 96 (vec 0 8 4 1 5 3 7 6 2))
           (.found 133 (vec 6 8 2 0 4 1 5 3 7)))
          (.cut 2 3
           (.found 101 (vec 0 8 4 1 5 3 7 6 2))
           (.found 135 (vec 6 8 2 0 4 1 5 3 7))))
         (.swap 0 1)))
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 95 (vec 0 8 4 1 5 2 6 3 7))
           (.found 132 (vec 6 8 2 0 4 1 5 3 7)))
          (.cut 2 3
           (.found 138 (vec 0 8 4 1 5 2 6 3 7))
           (.found 139 (vec 6 8 2 0 4 1 5 3 7))))
         (.cut 1 3
          (.cut 2 3
           (.found 100 (vec 6 2 8 0 4 1 5 3 7))
           (.found 118 (vec 6 2 8 0 4 1 5 3 7)))
          (.big 1 (six 0 1 2 3 5 8))))
        (.big 0 (six 0 1 2 3 4 8)))))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 30 (vec 6 8 2 0 4 1 5 7 3))
           (.found 29 (vec 6 8 2 7 3 0 4 1 5)))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 23 (vec 0 8 4 1 5 6 2 7 3))
           (.found 31 (vec 6 8 2 0 4 1 5 7 3)))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))))
    (.swap 0 1))
   (.swap 0 1))
theorem checked39 : valid (more (more (more floorM 0 8) 1 8) 6 8) (less (less (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 7 8) 4 5) 4 6) 4 7) part39 = true := by decide +kernel

def part40 : Branch :=
  (.cut 5 6
   (.cut 5 7
    (.cut 6 7
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 15 (vec 0 8 4 1 5 6 2 7 3))
           (.dom 1 2 4))
          (.dom 1 2 4))
         (.dom 1 7 8))
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 29 (vec 0 8 3 4 7 1 5 6 2))
           (.dom 1 2 4))
          (.dom 1 2 4))
         (.dom 1 7 8)))
       (.dom 1 2 7))
      (.dom 1 2 7))
     (.cut 0 1
      (.cut 0 2
       (.cut 0 3
        (.cut 1 2
         (.cut 1 3
          (.cut 2 3
           (.found 46 (vec 0 8 4 6 2 7 3 1 5))
           (.dom 1 2 4))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 0 1 6))
       (.dom 0 1 7))
      (.dom 1 2 7)))
    (.dom 2 7 8))
   (.dom 6 7 8))
theorem checked40 : valid (more (more (more (more floorM 0 8) 1 8) 6 8) 4 7) (less (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 7 8) 4 5) 4 6) part40 = true := by decide +kernel

def part41 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 24 (vec 6 8 2 0 4 1 5 3 7))
            (.dom 1 3 4))
           (.cut 2 3
            (.found 33 (vec 6 8 2 1 5 0 4 3 7))
            (.dom 1 3 4)))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 26 (vec 0 8 2 6 4 1 5 3 7))
            (.dom 1 3 4))
           (.cut 2 3
            (.found 27 (vec 0 8 2 6 4 1 5 3 7))
            (.dom 1 3 4)))
          (.dom 1 3 4))
         (.dom 1 3 6)))
       (.dom 1 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 134 (vec 6 8 2 4 0 7 3 1 5))
            (.dom 1 3 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 3 6)))
     (.dom 6 7 8))
    (.dom 3 6 8))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 45 (vec 0 4 8 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 132 (vec 0 4 8 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 3 6 8)))
theorem checked41 : valid (more (more (more (more floorM 0 8) 1 8) 6 8) 4 6) (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 7 8) 4 5) part41 = true := by decide +kernel

def part42 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 14 (vec 0 8 4 1 5 6 2 3 7))
            (.dom 3 4 8))
           (.dom 3 4 6))
          (.swap 0 1))
         (.dom 3 5 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 25 (vec 0 8 4 2 6 1 5 3 7))
            (.dom 3 4 8))
           (.dom 3 4 6))
          (.cut 1 3
           (.cut 2 3
            (.found 39 (vec 2 0 1 8 6 4 5 3 7))
            (.dom 3 4 8))
           (.dom 3 4 6)))
         (.dom 3 5 6)))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 20 (vec 0 1 8 4 5 6 2 3 7))
            (.dom 3 4 8))
           (.dom 3 4 6))
          (.swap 0 1))
         (.dom 3 5 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 60 (vec 0 1 8 4 5 2 6 3 7))
            (.dom 3 4 8))
           (.dom 3 4 6))
          (.cut 1 3
           (.cut 2 3
            (.found 69 (vec 0 1 2 8 6 4 5 3 7))
            (.dom 3 4 8))
           (.big 1 (six 0 1 2 3 5 8))))
         (.big 0 (six 0 1 2 3 4 8)))))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 34 (vec 0 8 4 6 2 1 5 7 3))
            (.dom 3 4 8))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 22 (vec 8 0 1 6 2 4 5 7 3))
            (.dom 3 4 8))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 0 1))
    (.swap 0 1))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 50 (vec 0 4 8 5 1 7 3 6 2))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 7 8))
         (.dom 3 5 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 114 (vec 0 4 8 7 3 6 2 5 1))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 6 7 8)))
theorem checked42 : valid (more (more (more (more floorM 0 8) 1 8) 6 8) 4 5) (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 7 8) 4 6) part42 = true := by decide +kernel

def part43 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 44 (vec 0 4 8 6 2 5 1 3 7))
            (.dom 1 3 4))
           (.dom 3 4 6))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 39 (vec 0 4 8 6 2 5 1 3 7))
            (.dom 1 3 4))
           (.dom 0 3 4))
          (.dom 1 3 4))
         (.dom 1 3 6)))
       (.dom 1 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 146 (vec 0 4 8 6 2 7 3 5 1))
            (.dom 1 3 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 3 6)))
     (.dom 6 7 8))
    (.dom 3 6 8))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 125 (vec 0 4 8 6 2 5 1 7 3))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 122 (vec 0 4 8 6 2 7 3 5 1))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 3 6 8)))
theorem checked43 : valid (more (more (more (more (more floorM 0 8) 1 8) 6 8) 4 5) 4 6) (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 7 8) part43 = true := by decide +kernel

def part44 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 55 (vec 0 8 4 1 5 6 2 7 3))
            (.found 56 (vec 6 8 2 7 3 0 4 1 5)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 79 (vec 0 8 4 6 2 1 5 7 3))
            (.found 125 (vec 6 8 2 0 4 7 3 1 5)))
           (.dom 0 1 8))
          (.cut 1 3
           (.cut 2 3
            (.found 116 (vec 6 8 2 0 4 1 5 7 3))
            (.found 128 (vec 6 2 8 0 4 1 5 3 7)))
           (.dom 0 1 8)))
         (.dom 0 1 8)))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 61 (vec 0 8 4 1 5 6 2 7 3))
            (.found 86 (vec 6 8 2 0 4 1 5 7 3)))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 2 3))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 84 (vec 0 8 4 1 5 6 2 7 3))
            (.found 122 (vec 6 8 2 0 4 1 5 7 3)))
           (.dom 0 1 8))
          (.cut 1 3
           (.cut 2 3
            (.found 118 (vec 6 8 2 0 4 1 5 7 3))
            (.found 123 (vec 6 2 8 0 4 1 5 3 7)))
           (.big 1 (six 0 1 2 3 5 8))))
         (.big 0 (six 0 1 2 3 4 8)))))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 61 (vec 6 8 2 7 3 0 4 1 5))
            (.found 62 (vec 8 6 7 0 4 1 5 2 3)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 63 (vec 0 8 4 1 5 6 2 7 3))
            (.found 64 (vec 8 6 7 0 4 1 5 2 3)))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))))
     (.swap 0 1))
    (.swap 0 1))
   (.swap 2 3))
theorem checked44 : valid (more (more (more (more floorM 0 8) 1 8) 6 8) 7 8) (less (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 4 5) 4 6) part44 = true := by decide +kernel

def part45 : Branch :=
  (.cut 4 7
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 79 (vec 6 8 2 0 4 1 5 7 3))
            (.dom 1 3 4))
           (.dom 1 6 8))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 80 (vec 0 8 2 6 4 1 5 7 3))
            (.dom 1 3 4))
           (.dom 0 1 8))
          (.dom 1 3 4))
         (.dom 0 1 8)))
       (.dom 1 3 6))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 84 (vec 6 8 2 7 3 0 4 1 5))
            (.dom 1 3 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 3 6)))
     (.dom 6 7 8))
    (.dom 3 6 8))
   (.cut 5 6
    (.cut 5 7
     (.cut 6 7
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 116 (vec 0 8 4 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 1 2 4))
          (.dom 1 3 4))
         (.dom 1 3 6))
        (.dom 1 2 7))
       (.dom 1 2 7))
      (.cut 0 1
       (.cut 0 2
        (.cut 0 3
         (.cut 1 2
          (.cut 1 3
           (.cut 2 3
            (.found 118 (vec 0 8 4 6 2 7 3 1 5))
            (.dom 1 2 4))
           (.dom 0 1 6))
          (.dom 0 1 7))
         (.dom 0 1 6))
        (.dom 0 1 7))
       (.dom 1 2 7)))
     (.dom 2 7 8))
    (.dom 3 6 8)))
theorem checked45 : valid (more (more (more (more (more floorM 0 8) 1 8) 6 8) 7 8) 4 6) (less (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) 4 5) part45 = true := by decide +kernel

def part46 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 56 (vec 0 8 4 1 5 6 2 7 3))
             (.dom 2 4 8))
            (.dom 3 4 6))
           (.dom 2 4 7))
          (.dom 3 5 6))
         (.dom 2 5 7))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 62 (vec 8 0 1 6 2 7 3 4 5))
             (.dom 2 4 8))
            (.dom 3 4 6))
           (.dom 2 4 7))
          (.dom 3 5 6))
         (.dom 2 5 7)))
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 86 (vec 0 8 4 6 2 7 3 1 5))
             (.dom 2 4 8))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 64 (vec 8 0 1 6 2 7 3 4 5))
             (.dom 2 4 8))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))))
      (.swap 0 1))
     (.swap 0 1))
    (.swap 2 3))
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 125 (vec 0 8 4 6 2 1 5 7 3))
             (.dom 1 3 4))
            (.dom 1 6 8))
           (.dom 1 3 4))
          (.dom 1 3 6))
         (.dom 2 5 7))
        (.dom 1 3 6))
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 122 (vec 0 8 4 6 2 7 3 1 5))
             (.dom 1 3 4))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 1 3 6)))
      (.dom 6 7 8))
     (.dom 3 6 8))
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 128 (vec 0 4 8 6 2 7 3 5 1))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.dom 1 3 4))
          (.dom 1 3 6))
         (.dom 1 2 7))
        (.dom 1 2 7))
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 123 (vec 0 4 8 6 2 7 3 5 1))
             (.dom 1 2 4))
            (.dom 0 1 6))
           (.dom 0 1 7))
          (.dom 0 1 6))
         (.dom 0 1 7))
        (.dom 1 2 7)))
      (.dom 2 7 8))
     (.dom 3 6 8))))
theorem checked46 : valid (more (more (more (more (more floorM 0 8) 1 8) 6 8) 7 8) 4 5) (less (less (less (less ceilM 2 8) 3 8) 4 8) 5 8) part46 = true := by decide +kernel

def part47 : Branch :=
  (.tri 1)
theorem checked47 : valid (more (more (more floorM 0 8) 1 8) 5 8) (less (less (less ceilM 2 8) 3 8) 4 8) part47 = true := by decide +kernel

def part48 : Branch :=
  (.tri 0)
theorem checked48 : valid (more (more (more floorM 0 8) 1 8) 4 8) (less (less ceilM 2 8) 3 8) part48 = true := by decide +kernel

def part49 : Branch :=
  (.swap 2 3)
theorem checked49 : valid (more (more (more floorM 0 8) 1 8) 3 8) (less ceilM 2 8) part49 = true := by decide +kernel

def part50 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 13 (vec 0 8 4 1 5 2 6 3 7))
             (.swap 0 2))
            (.swap 0 1))
           (.swap 0 1))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 30 (vec 0 8 4 1 5 2 6 3 7))
             (.swap 1 2))
            (.cut 2 3
             (.found 42 (vec 0 8 4 1 5 3 7 2 6))
             (.found 107 (vec 0 8 4 3 7 1 5 2 6))))
           (.swap 0 1)))
         (.swap 1 2))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 21 (vec 0 8 4 1 5 2 6 3 7))
             (.found 23 (vec 0 8 4 1 5 2 6 3 7)))
            (.swap 0 1))
           (.swap 0 1))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 96 (vec 0 8 4 1 5 3 7 2 6))
             (.found 97 (vec 0 8 4 1 5 3 7 2 6)))
            (.cut 2 3
             (.found 101 (vec 0 8 4 1 5 3 7 2 6))
             (.found 103 (vec 0 8 4 1 5 3 7 2 6))))
           (.swap 0 1)))
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 52 (vec 0 8 4 1 5 2 6 3 7))
             (.swap 1 2))
            (.cut 2 3
             (.found 109 (vec 0 8 4 1 5 2 6 3 7))
             (.found 112 (vec 0 8 4 1 5 2 6 3 7))))
           (.cut 1 3
            (.cut 2 3
             (.found 71 (vec 0 8 4 1 5 2 6 3 7))
             (.big 2 (six 0 1 2 3 6 8)))
            (.big 1 (six 0 1 2 3 5 8))))
          (.big 0 (six 0 1 2 3 4 8)))))
       (.swap 0 2))
      (.swap 0 1))
     (.swap 0 1))
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 15 (vec 0 8 4 1 5 2 6 7 3))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.cut 1 3
            (.cut 2 3
             (.found 32 (vec 0 8 4 1 5 2 6 7 3))
             (.dom 1 2 4))
            (.dom 1 2 4)))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 29 (vec 0 8 3 4 7 1 5 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.cut 1 3
            (.cut 2 3
             (.found 31 (vec 0 8 3 1 5 2 6 4 7))
             (.dom 1 2 4))
            (.dom 1 2 4))))
         (.dom 1 2 7))
        (.dom 1 2 7))
       (.dom 1 7 8))
      (.dom 2 7 8))
     (.dom 5 7 8)))
   (.swap 1 2))
theorem checked50 : valid (more (more (more floorM 0 8) 1 8) 2 8) (less (less (less (less (less (less ceilM 3 8) 4 8) 5 8) 6 8) 7 8) 4 5) part50 = true := by decide +kernel

def part51 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 14 (vec 0 8 4 1 5 2 6 3 7))
             (.found 34 (vec 0 8 4 2 6 1 5 3 7)))
            (.dom 2 3 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 2 3 5))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 20 (vec 0 1 8 4 5 2 6 3 7))
             (.found 22 (vec 8 0 1 2 6 4 5 3 7)))
            (.dom 2 3 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 2 3 5)))
       (.dom 4 7 8))
      (.swap 0 1))
     (.dom 3 5 8))
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 50 (vec 0 4 8 5 1 7 3 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 1 2 7))
        (.dom 1 2 7))
       (.dom 1 7 8))
      (.dom 2 7 8))
     (.dom 3 5 8)))
   (.dom 3 4 8))
theorem checked51 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 4 5) (less (less (less (less (less ceilM 3 8) 4 8) 5 8) 6 8) 7 8) part51 = true := by decide +kernel

def part52 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 55 (vec 0 8 4 1 5 2 6 7 3))
             (.swap 0 2))
            (.swap 0 1))
           (.swap 0 1))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 79 (vec 0 8 4 7 3 1 5 2 6))
             (.swap 1 2))
            (.cut 2 3
             (.found 116 (vec 7 8 3 0 4 1 5 2 6))
             (.found 126 (vec 7 3 8 0 4 1 5 2 6))))
           (.swap 0 1)))
         (.swap 1 2))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 61 (vec 0 8 4 1 5 2 6 7 3))
             (.found 77 (vec 2 8 6 0 4 1 5 7 3)))
            (.swap 0 1))
           (.swap 0 1))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 84 (vec 0 8 4 1 5 7 3 2 6))
             (.found 111 (vec 7 8 3 0 4 1 5 2 6)))
            (.cut 2 3
             (.found 118 (vec 7 8 3 0 4 1 5 2 6))
             (.found 119 (vec 7 3 8 0 4 1 5 2 6))))
           (.swap 0 1)))
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 70 (vec 0 8 4 1 5 2 6 7 3))
             (.swap 1 2))
            (.cut 2 3
             (.found 78 (vec 1 8 5 0 4 2 6 7 3))
             (.found 105 (vec 7 8 3 0 4 1 5 2 6))))
           (.cut 1 3
            (.cut 2 3
             (.found 72 (vec 0 8 4 1 5 2 6 7 3))
             (.big 2 (six 0 1 2 3 6 8)))
            (.big 1 (six 0 1 2 3 5 8))))
          (.big 0 (six 0 1 2 3 4 8)))))
       (.swap 0 2))
      (.swap 0 1))
     (.swap 0 1))
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 79 (vec 7 8 3 0 4 1 5 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.cut 1 3
            (.cut 2 3
             (.found 77 (vec 7 8 3 1 5 2 6 0 4))
             (.dom 1 2 4))
            (.dom 1 2 4)))
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 80 (vec 0 8 3 7 4 1 5 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.cut 1 3
            (.cut 2 3
             (.found 81 (vec 0 8 3 7 4 1 5 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))))
         (.dom 1 2 7))
        (.dom 1 2 7))
       (.dom 1 7 8))
      (.dom 2 7 8))
     (.dom 5 7 8)))
   (.swap 1 2))
theorem checked52 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 7 8) (less (less (less (less (less ceilM 3 8) 4 8) 5 8) 6 8) 4 5) part52 = true := by decide +kernel

def part53 : Branch :=
  (.cut 4 6
   (.cut 4 7
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 56 (vec 0 8 4 1 5 2 6 7 3))
             (.dom 2 4 8))
            (.dom 2 3 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 2 3 5))
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 62 (vec 8 0 1 2 6 7 3 4 5))
             (.dom 2 4 8))
            (.dom 2 3 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 2 3 5)))
       (.dom 4 7 8))
      (.swap 0 1))
     (.dom 3 5 8))
    (.cut 5 6
     (.cut 5 7
      (.cut 6 7
       (.cut 0 1
        (.cut 0 2
         (.cut 0 3
          (.cut 1 2
           (.cut 1 3
            (.cut 2 3
             (.found 125 (vec 0 8 4 7 3 1 5 2 6))
             (.dom 1 2 4))
            (.dom 1 2 4))
           (.dom 2 3 4))
          (.dom 2 3 5))
         (.dom 1 2 7))
        (.dom 1 2 7))
       (.dom 1 7 8))
      (.dom 2 7 8))
     (.dom 3 5 8)))
   (.dom 3 4 8))
theorem checked53 : valid (more (more (more (more (more floorM 0 8) 1 8) 2 8) 7 8) 4 5) (less (less (less (less ceilM 3 8) 4 8) 5 8) 6 8) part53 = true := by decide +kernel

def part54 : Branch :=
  (.tri 2)
theorem checked54 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 6 8) (less (less (less ceilM 3 8) 4 8) 5 8) part54 = true := by decide +kernel

def part55 : Branch :=
  (.tri 1)
theorem checked55 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 5 8) (less (less ceilM 3 8) 4 8) part55 = true := by decide +kernel

def part56 : Branch :=
  (.tri 0)
theorem checked56 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 4 8) (less ceilM 3 8) part56 = true := by decide +kernel

def part57 : Branch :=
  (.cut 4 8
   (.cut 5 8
    (.cut 6 8
     (.cut 7 8
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.cut 0 1
             (.cut 0 2
              (.cut 0 3
               (.cut 1 2
                (.cut 1 3
                 (.cut 2 3
                  (.found 55 (vec 0 8 4 1 5 2 6 3 7))
                  (.swap 0 2))
                 (.swap 0 1))
                (.swap 0 1))
               (.swap 1 3))
              (.swap 1 2))
             (.cut 0 2
              (.cut 0 3
               (.cut 1 2
                (.cut 1 3
                 (.cut 2 3
                  (.found 61 (vec 0 8 4 1 5 2 6 3 7))
                  (.found 63 (vec 0 8 4 1 5 2 6 3 7)))
                 (.swap 0 1))
                (.swap 0 1))
               (.swap 2 3))
              (.cut 0 3
               (.cut 1 2
                (.cut 1 3
                 (.cut 2 3
                  (.found 70 (vec 0 8 4 1 5 2 6 3 7))
                  (.swap 1 2))
                 (.cut 2 3
                  (.found 73 (vec 0 8 4 1 5 2 6 3 7))
                  (.found 74 (vec 0 8 4 1 5 2 6 3 7))))
                (.cut 1 3
                 (.cut 2 3
                  (.found 72 (vec 0 8 4 1 5 2 6 3 7))
                  (.big 2 (six 0 1 2 3 6 8)))
                 (.big 1 (six 0 1 2 3 5 8))))
               (.big 0 (six 0 1 2 3 4 8)))))
            (.swap 0 2))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 1 3))
        (.swap 1 2))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.cut 0 1
             (.cut 0 2
              (.cut 0 3
               (.cut 1 2
                (.cut 1 3
                 (.cut 2 3
                  (.found 56 (vec 0 8 4 1 5 2 6 3 7))
                  (.found 86 (vec 0 8 4 2 6 3 7 1 5)))
                 (.dom 2 3 4))
                (.dom 2 3 4))
               (.dom 2 3 5))
              (.dom 2 3 5))
             (.cut 0 2
              (.cut 0 3
               (.cut 1 2
                (.cut 1 3
                 (.cut 2 3
                  (.found 62 (vec 8 0 1 2 6 3 7 4 5))
                  (.found 64 (vec 8 0 1 2 6 3 7 4 5)))
                 (.dom 2 3 4))
                (.dom 2 3 4))
               (.dom 2 3 5))
              (.dom 2 3 5)))
            (.dom 4 6 8))
           (.dom 2 5 8))
          (.dom 3 5 8))
         (.dom 2 4 8))
        (.dom 3 4 8)))
      (.tri 3))
     (.tri 2))
    (.tri 1))
   (.tri 0))
theorem checked57 : valid (more (more (more (more floorM 0 8) 1 8) 2 8) 3 8) ceilM part57 = true := by decide +kernel

theorem glue {L H : M} {i j : V} {a b : Branch}
    (l : valid L (less H i j) a = true)
    (r : valid (more L i j) H b = true) : valid L H (.cut i j a b) = true := by
  rw [valid,l,r];rfl

def search : Branch :=
  (.cut 0 8 part0 (.cut 1 8 (.cut 2 8 (.cut 3 8 (.cut 4 8 (.cut 5 8 (.cut 6 8 (.cut 7 8 (.cut 4 5 part1 (.cut 4 6 (.cut 4 7 (.cut 5 6 part2 part3) part4) (.cut 4 7 (.cut 5 6 part5 part6) part7))) part8) part9) (.cut 6 8 (.cut 7 8 (.cut 4 5 (.cut 4 6 (.cut 4 7 (.cut 5 6 part10 part11) part12) (.cut 4 7 (.cut 5 6 part13 part14) part15)) (.cut 4 6 part16 (.cut 4 7 part17 part18))) part19) (.cut 7 8 (.cut 4 5 (.cut 4 6 (.cut 4 7 (.cut 5 6 part20 part21) part22) part23) (.cut 4 6 (.cut 4 7 part24 part25) (.cut 4 7 part26 part27))) (.cut 4 5 part28 (.cut 4 6 part29 part30))))) part31) part32) part33) (.cut 2 8 (.cut 3 8 (.cut 4 8 (.cut 5 8 (.cut 6 8 (.cut 7 8 (.cut 4 5 (.cut 4 6 part34 part35) (.cut 4 6 part36 part37)) part38) (.cut 7 8 (.cut 4 5 (.cut 4 6 (.cut 4 7 part39 part40) part41) (.cut 4 6 part42 part43)) (.cut 4 5 (.cut 4 6 part44 part45) part46))) part47) part48) part49) (.cut 3 8 (.cut 4 8 (.cut 5 8 (.cut 6 8 (.cut 7 8 (.cut 4 5 part50 part51) (.cut 4 5 part52 part53)) part54) part55) part56) part57))))

theorem checked : valid floorM ceilM search = true :=
  (glue checked0 (glue (glue (glue (glue (glue (glue (glue (glue checked1 (glue (glue (glue checked2 checked3) checked4) (glue (glue checked5 checked6) checked7))) checked8) checked9) (glue (glue (glue (glue (glue (glue checked10 checked11) checked12) (glue (glue checked13 checked14) checked15)) (glue checked16 (glue checked17 checked18))) checked19) (glue (glue (glue (glue (glue checked20 checked21) checked22) checked23) (glue (glue checked24 checked25) (glue checked26 checked27))) (glue checked28 (glue checked29 checked30))))) checked31) checked32) checked33) (glue (glue (glue (glue (glue (glue (glue (glue checked34 checked35) (glue checked36 checked37)) checked38) (glue (glue (glue (glue checked39 checked40) checked41) (glue checked42 checked43)) (glue (glue checked44 checked45) checked46))) checked47) checked48) checked49) (glue (glue (glue (glue (glue (glue checked50 checked51) (glue checked52 checked53)) checked54) checked55) checked56) checked57))))
end Relative.NineCheck
