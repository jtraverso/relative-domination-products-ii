import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q162 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 1 0 0 1 2 2))
           (.cut 6 7
            (.color (v 0 1 1 0 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.perm 5 6))
           (.join 0 5)))
         (.perm 3 4))
        (.perm 3 4))
       (.perm 3 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 0 1 1 2))
            (.perm 5 6))
           (.cut 6 7
            (.color (v 0 1 1 2 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 1 2 0 0 1))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 2 2 1 0 2))
           (.cut 6 7
            (.color (v 0 0 1 2 2 0 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 2 1 0 0 1))
           (.join 0 5))))
        (.perm 3 4))
       (.perm 3 4)))
     (.perm 5 6))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 1 0 1 2 2))
           (.cut 6 7
            (.color (v 0 1 1 2 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.join 0 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 1 2 1 0 2))
           (.cut 6 7
            (.color (v 0 1 1 0 2 0 1 2))
            (.join 0 7)))
          (.join 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.join 3 6))
           (.join 4 5))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.big 6 0 3))
           (.big 5 0 4)))
         (.join 4 5)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 0 1 1 2 2))
           (.perm 0 5))
          (.perm 0 5))
         (.perm 3 4))
        (.perm 3 4)))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 1 2 0 2 1 2))
            (.color (v 0 1 1 1 0 1 2 2)))
           (.cut 6 7
            (.color (v 0 1 1 2 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 0 1 1 2))
            (.join 0 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 10)
            (.focus (v 2 0 0 0 2 0 1 1)))
           (.cut 6 7
            (.focus (v 2 0 0 1 2 1 0 1))
            (.join 0 7)))
          (.join 4 5)))
        (.join 3 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 1 2 0 0 1 2))
            (.color (v 0 0 0 0 1 1 2 2)))
           (.perm 0 5))
          (.perm 0 5))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 11)
            (.focus (v 2 0 0 2 1 1 0 0)))
           (.perm 0 5))
          (.perm 0 5)))
        (.perm 3 4))))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 1 1 0 1 2 2))
           (.cut 6 7
            (.color (v 0 1 1 1 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.perm 5 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 1 2 1 0 2))
           (.cut 6 7
            (.color (v 0 0 1 1 2 0 1 2))
            (.join 0 7)))
          (.join 4 5)))
        (.perm 5 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.join 4 6))
           (.perm 0 5))
          (.perm 0 5))
         (.join 4 6))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.perm 0 6))
           (.perm 0 5))
          (.perm 0 5))
         (.perm 1 4))))
      (.perm 1 3))))
   (.perm 1 3))

theorem pass162 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) 2 4) 2 7) q162 = true := by
  decide +kernel

def q236 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.cut 6 7
           (.color (v 0 0 1 0 1 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.cut 6 7
           (.color (v 0 0 1 0 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.big 4 1 3))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 2 0 1 0 2 1 0)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.big 4 1 3))))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 2 0 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 1 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 2 0 0 1 2 1 0) (v 1 0 1 2 1 0 0 2))
           (.join 1 6))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 1 0 2 2 1)))
        (.join 1 4)))
      (.join 3 4))))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 2)))
        (.big 4 1 3))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.big 4 1 3))))
     (.big 3 2 4))))

theorem pass236 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) q236 = true := by
  decide +kernel

def q178 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 2 2 0 1 2 0 0) (v 1 0 1 1 0 0 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 2 0 1 1 2 0 0) (v 1 0 1 0 1 0 2 2))
          (.cut 6 7
           (.either (v 1 2 0 0 1 2 0 2) (v 1 1 1 2 0 0 2 0))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 3 4)))
      (.perm 3 4))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 2 0 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 0 1 1 2))
           (.join 0 6))
          (.join 0 5)))
        (.perm 6 7))
       (.focus (v 0 0 0 1 2 0 2 1)))
      (.perm 3 4))))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 2 1))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.join 0 6))
          (.join 0 5)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4)))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.cut 6 7
           (.either (v 1 2 0 0 1 2 0 2) (v 1 1 1 2 0 0 2 0))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.cut 5 6
         (.focus (v 0 0 0 2 1 0 2 1))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.cut 5 6
         (.focus (v 0 0 0 2 1 0 2 1))
         (.focus (v 0 0 0 2 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 2)))
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 1 0 2 1))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 2)))
        (.perm 3 4))))
     (.join 0 3))))

theorem pass178 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q178 = true := by
  decide +kernel

def q75 : Tree 8 :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 1 2 0 1 1 2 0) (v 1 0 1 1 2 0 0 2))
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 1 2))
             (.join 0 7)))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.color (v 0 1 2 0 2 1 2 1)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.perm 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 2 1 2 2))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 1 2 2 1)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.focus (v 2 0 1 2 0 0 1 0)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.color (v 0 1 2 0 2 1 2 1)))
           (.focus (v 0 0 0 0 2 2 2 1)))
          (.join 0 4))))
       (.focus (v 0 0 2 1 0 0 2 1)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 1 6))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 1 2 0 1 2))
             (.join 1 6))
            (.cut 6 7
             (.color (v 0 0 0 1 2 2 1 2))
             (.join 0 7)))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 1 6))
            (.color (v 0 1 0 0 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.big 6 0 1))
            (.perm 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.either (v 1 2 1 0 0 2 1 0) (v 1 0 1 1 2 0 0 2))
             (.join 1 6))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 1 2 2 1)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 1 6))
            (.perm 4 5))
           (.perm 4 5))
          (.focus (v 2 0 2 1 0 0 1 0)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 1 6))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 2 2 2 1)))
          (.join 0 4))))
       (.perm 2 3)))
     (.perm 2 3))
    (.perm 2 3))
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 2 0 1 1 2 2))
           (.perm 4 5))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 2 0 1 1 2 2))
           (.cut 5 7
            (.cut 6 7
             (.either (v 0 1 2 0 0 1 1 2) (v 1 2 0 1 2 0 2 0))
             (.join 0 6))
            (.perm 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 1 2 0 0 1 2 2) (v 1 0 0 1 2 0 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 1 2 2 1)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 2 0 1 1 2 2))
           (.perm 4 5))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 2 0 1 1 2 2))
           (.cut 5 7
            (.cut 6 7
             (.either (v 0 1 2 0 1 1 0 2) (v 1 0 0 1 2 2 2 0))
             (.join 0 6))
            (.perm 4 5)))
          (.join 0 4))))
       (.perm 6 7))
      (.focus (v 0 0 1 2 0 0 2 1)))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass75 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) q75 = true := by
  decide +kernel

def q83 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 1 2 2))
          (.cut 5 7
           (.color (v 0 1 2 0 1 1 2 2))
           (.color (v 0 1 1 0 1 2 2 2))))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 1 2 2))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 1 2))
            (.join 0 6))
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 1 2))
            (.join 0 6))))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 2 2))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 1 2))
            (.join 0 6))
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 1 2))
            (.join 0 6))))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 1 2 2))
          (.cut 5 7
           (.color (v 0 1 2 0 1 1 2 2))
           (.join 0 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 1 2 2))
          (.cut 5 7
           (.cut 6 7
            (.either (v 0 1 2 0 1 1 0 2) (v 1 0 0 1 2 2 2 0))
            (.join 0 6))
           (.join 0 5)))
         (.big 4 0 3))))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.focus (v 0 2 1 0 1 2 0 1)))
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 1 1 0 1 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.focus (v 0 2 1 0 1 2 0 1))
            (.big 6 0 1))
           (.cut 6 7
            (.color (v 0 1 1 0 1 2 1 2))
            (.big 6 0 1))))))
       (.cut 4 6
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.join 3 4))
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.big 4 0 3))))
      (.cut 4 5
       (.cut 4 6
        (.focus (v 0 0 2 1 0 0 2 1))
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 1 6))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 0 2 0 1 0 2))
            (.big 6 0 1))
           (.cut 6 7
            (.extra 18)
            (.big 6 0 1))))))
       (.join 3 4))))
    (.join 2 5))
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 0 1 2 2))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.color (v 0 0 0 1 1 2 2 2)))
           (.color (v 0 0 0 1 1 2 2 2))))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.focus (v 0 0 1 2 0 0 2 1))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.focus (v 0 0 2 1 0 0 2 1))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))))
    (.perm 2 3)))

theorem pass83 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) q83 = true := by
  decide +kernel

def q18 : Tree 8 :=
  (.cut 2 5
   (.cut 2 6
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.extra 4)
            (.perm 5 7))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.either (v 1 1 0 1 0 0 2 2) (v 1 1 1 0 2 2 0 0))
             (.perm 4 5))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 1 1 0 1 0 0 2 2) (v 1 0 1 0 2 2 2 0))
              (.either (v 0 1 0 1 2 2 0 2) (v 1 0 1 0 2 2 2 0)))
             (.cut 5 7
              (.either (v 1 0 1 0 0 0 2 2) (v 0 1 0 1 2 2 2 0))
              (.perm 4 5)))
            (.color (v 0 1 0 1 2 2 2 2)))))
         (.perm 4 7))
        (.perm 4 6))
       (.perm 4 5))
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.either (v 0 1 0 1 1 0 2 2) (v 1 1 1 0 0 2 0 2))
             (.cut 5 7
              (.either (v 0 1 0 1 1 0 2 2) (v 1 1 1 0 0 2 2 0))
              (.color (v 0 1 0 1 1 2 2 2))))
            (.perm 5 7))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.color (v 0 0 0 1 1 1 2 2))
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 1 0 1 1 2 2 2))))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.cut 5 7
              (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 2 2 0 0))
              (.color (v 0 1 0 1 1 2 2 2))))
            (.join 0 4))))
         (.perm 5 7))
        (.perm 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.color (v 0 0 0 1 1 1 2 2))
             (.perm 4 5))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.cut 5 7
              (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
              (.perm 4 5)))
            (.color (v 0 1 0 1 2 1 2 2))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.color (v 0 0 0 1 1 1 2 2))
             (.perm 4 5))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.cut 5 7
              (.either (v 0 1 0 1 0 1 2 2) (v 1 0 1 2 2 2 0 0))
              (.perm 4 5)))
            (.join 0 4))))
         (.perm 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.perm 4 5))
             (.perm 4 5))
            (.color (v 0 1 0 1 2 1 1 2)))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.perm 4 5))
             (.perm 4 5))
            (.cut 5 6
             (.color (v 0 1 0 1 2 2 1 2))
             (.perm 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.focus (v 0 0 0 2 2 2 2 1)))
            (.join 0 4))))
         (.big 3 0 2)))))
     (.perm 4 7))
    (.perm 4 6))
   (.perm 4 5))

theorem pass18 : verify extra order (more (more (more Initial 0 1) 0 2) 1 3) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q18 = true := by
  decide +kernel

def q111 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 2 0 2 1 2))
          (.color (v 0 1 2 0 1 0 2 2))))
        (.cut 5 7
         (.either (v 1 2 0 1 2 1 0 0) (v 1 0 1 1 0 0 2 2))
         (.join 1 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 2 1 2 0 1))
         (.cut 6 7
          (.color (v 0 1 2 0 1 0 2 1))
          (.join 0 7)))
        (.focus (v 2 0 1 2 0 1 1 0))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 0 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.cut 5 6
        (.focus (v 2 0 1 2 0 1 0 0))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.join 1 5)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.big 5 0 1)))
       (.cut 5 6
        (.focus (v 2 0 1 2 0 0 1 0))
        (.cut 5 7
         (.color (v 0 1 1 0 2 1 1 2))
         (.big 5 0 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.focus (v 0 2 1 0 2 0 1 0))
        (.cut 5 7
         (.color (v 0 1 2 0 1 2 2 0))
         (.join 1 5)))
       (.join 2 7))
      (.cut 4 7
       (.cut 5 6
        (.focus (v 0 2 1 0 2 0 1 0))
        (.cut 5 7
         (.color (v 0 1 0 2 1 0 0 2))
         (.join 1 5)))
       (.join 2 7)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.focus (v 0 2 1 0 2 0 1 0))
        (.cut 5 7
         (.color (v 0 1 0 2 1 0 0 2))
         (.big 5 0 1)))
       (.join 2 7))
      (.cut 4 7
       (.cut 5 6
        (.focus (v 0 2 1 0 2 0 1 0))
        (.cut 5 7
         (.color (v 0 1 0 2 1 0 0 2))
         (.big 5 0 1)))
       (.join 0 4)))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.color (v 0 1 2 0 1 2 0 2)))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 2 1 1 2))
         (.focus (v 0 0 0 2 0 1 2 1)))
        (.focus (v 2 0 1 2 0 1 1 0))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.cut 5 6
        (.focus (v 2 0 1 2 0 0 1 0))
        (.cut 5 7
         (.color (v 0 1 1 0 2 1 1 2))
         (.big 5 0 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.join 1 3)))

theorem pass111 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) q111 = true := by
  decide +kernel

def q102 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.extra 5)
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.color (v 0 0 0 1 1 2 2 2))))
        (.perm 5 7))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 2))))
     (.perm 5 7))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 1 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 2))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.perm 5 6))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.color (v 0 0 0 1 1 1 2 2)))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.big 4 0 2))))
     (.big 3 1 2))))

theorem pass102 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q102 = true := by
  decide +kernel

def q5 : Tree 8 :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.perm 3 5))
           (.perm 3 5))
          (.perm 3 4))
         (.perm 3 4))
        (.perm 3 4))
       (.color (v 0 0 1 2 1 1 1 2)))
      (.perm 4 6))
     (.perm 4 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.color (v 0 0 1 1 1 2 1 2)))
           (.cut 5 7
            (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
            (.color (v 0 0 1 1 1 2 2 2))))
          (.perm 3 4))
         (.perm 3 4))
        (.perm 3 4))
       (.cut 4 5
        (.color (v 0 0 1 2 2 1 1 2))
        (.perm 3 4)))
      (.perm 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.perm 4 5))
           (.perm 4 5))
          (.color (v 0 0 1 2 2 1 1 2)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.color (v 0 0 1 2 1 2 1 2)))
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.perm 4 5)))
          (.color (v 0 0 1 1 2 1 2 2))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.perm 3 5))
           (.perm 3 5))
          (.perm 3 4))
         (.perm 3 4)))
       (.cut 4 5
        (.color (v 0 0 1 2 1 2 1 2))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 0 1 2 1 2 1 2))
           (.perm 3 5))
          (.cut 5 6
           (.color (v 0 0 1 2 2 2 1 2))
           (.perm 3 5)))
         (.perm 3 4))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.perm 4 5))
           (.perm 4 5))
          (.color (v 0 0 1 1 2 1 1 2)))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.color (v 0 0 1 1 2 2 1 2))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.color (v 0 0 1 1 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 2 6))
            (.perm 2 5)))
          (.perm 2 4))))
       (.perm 2 3)))))
   (.big 2 0 1))

theorem pass5 : verify extra order (more (more (more (more (more Initial 0 1) 2 3) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) 1 7) q5 = true := by
  decide +kernel

def q101 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 1 0 1 0 2 2) (v 1 0 1 1 0 2 0 2))
         (.cut 5 7
          (.either (v 0 1 1 0 1 0 2 2) (v 1 0 1 1 0 2 2 0))
          (.color (v 0 1 1 0 1 2 2 2))))
        (.perm 5 7))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 2 0 1 2 2 0 0) (v 1 1 1 0 0 0 2 2))
          (.color (v 0 1 0 0 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.perm 5 7))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 1 2 0 1 2 1 0 0) (v 1 0 1 1 0 0 2 2))
         (.cut 5 7
          (.either (v 1 2 0 1 2 1 0 0) (v 1 0 1 1 0 0 2 2))
          (.join 1 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 0 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 0 0 1 0 2 2) (v 1 1 1 2 0 2 0 0))
          (.color (v 0 1 1 0 1 2 0 2)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.perm 5 6))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.color (v 0 0 0 1 1 1 2 2)))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.join 1 3))))

theorem pass101 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q101 = true := by
  decide +kernel

def q17 : Tree 8 :=
  (.cut 1 4
   (.cut 1 5
    (.cut 1 6
     (.cut 1 7
      (.cut 2 3
       (.cut 2 4
        (.cut 2 5
         (.cut 2 6
          (.cut 2 7
           (.cut 3 4
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.extra 3)
               (.perm 4 7))
              (.perm 4 6))
             (.perm 4 5))
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.either (v 0 0 0 1 1 0 2 2) (v 1 1 1 0 0 2 0 2))
                   (.cut 5 7
                    (.either (v 0 0 0 1 1 0 2 2) (v 1 1 1 0 0 2 2 0))
                    (.color (v 0 0 0 1 1 2 2 2))))
                  (.perm 3 4))
                 (.perm 3 4))
                (.perm 3 4))
               (.perm 5 7))
              (.perm 5 6))
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.color (v 0 0 0 1 1 1 2 2))
                   (.perm 4 5))
                  (.perm 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.color (v 0 0 0 1 1 1 2 2))
                    (.color (v 0 0 0 1 1 2 1 2)))
                   (.cut 5 7
                    (.color (v 0 0 0 1 1 1 2 2))
                    (.perm 4 5)))
                  (.color (v 0 0 0 1 2 1 2 2))))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.color (v 0 0 0 1 1 1 2 2))
                   (.perm 3 5))
                  (.perm 3 4))
                 (.perm 3 4)))
               (.perm 6 7))
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.color (v 0 0 0 1 1 1 2 2))
                    (.perm 4 5))
                   (.perm 4 5))
                  (.color (v 0 0 0 1 2 1 1 2)))
                 (.perm 5 6))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.color (v 0 0 0 1 1 1 2 2))
                    (.perm 4 5))
                   (.perm 4 5))
                  (.cut 5 6
                   (.color (v 0 0 0 1 2 2 1 2))
                   (.perm 4 5)))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.color (v 0 0 0 1 1 1 2 2))
                    (.color (v 0 0 0 1 1 2 1 2)))
                   (.focus (v 0 0 0 2 2 2 2 1)))
                  (.perm 3 4))))
               (.join 0 3)))))
           (.perm 1 2))
          (.perm 1 2))
         (.perm 1 2))
        (.perm 1 2))
       (.perm 1 2))
      (.perm 3 7))
     (.perm 3 6))
    (.perm 3 5))
   (.perm 3 4))

theorem pass17 : verify extra order (more (more Initial 0 1) 0 2) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q17 = true := by
  decide +kernel

def q3 : Tree 8 :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 1 2 0 2))
            (.cut 5 7
             (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 1 2 2 0))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.perm 3 4))
          (.perm 3 4))
         (.perm 3 4))
        (.perm 5 7))
       (.perm 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.cut 5 7
             (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.color (v 0 0 1 2 1 2 1 2)))
            (.cut 5 7
             (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.color (v 0 0 1 1 2 1 2 2))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.perm 2 5))
           (.perm 3 4))
          (.perm 3 4)))
        (.perm 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 0 0 1 1 0 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.either (v 0 0 1 1 0 2 1 2) (v 1 1 2 2 2 0 0 0)))
            (.cut 5 7
             (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.color (v 0 0 1 2 1 2 2 1)))
          (.perm 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 0 0 0 1 1 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.perm 2 5))
            (.perm 2 5))
           (.color (v 0 0 1 1 2 2 1 2)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 0 0 0 1 1 1 2 2) (v 1 1 2 2 2 0 0 0))
             (.perm 2 5))
            (.perm 2 5))
           (.perm 3 4))))
        (.color (v 0 0 1 2 1 2 2 2)))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 1 2 0 2))
            (.cut 5 7
             (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 1 2 2 0))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.perm 2 4))
          (.perm 2 4))
         (.perm 2 4))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 5 7))
   (.perm 5 6))

theorem pass3 : verify extra order (more (more (more Initial 0 1) 2 3) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) 1 7) 2 5) q3 = true := by
  decide +kernel

def q107 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 0 1 1 0 2 2))
        (.cut 5 7
         (.color (v 0 0 0 1 1 0 2 2))
         (.color (v 0 0 0 1 1 2 2 2))))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.focus (v 0 0 0 0 2 1 2 1))))
       (.join 2 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 0 1 1 1 2 2))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 0 5)))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.perm 6 7))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 0 2 1 1 2 0 0) (v 1 1 0 0 1 0 2 2))
         (.focus (v 0 0 0 2 0 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 0 2 0 1 2 1))))
       (.focus (v 0 0 0 2 1 0 2 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 2 6)))
        (.cut 5 7
         (.focus (v 0 0 0 2 2 0 2 1))
         (.focus (v 2 1 0 2 1 0 0 0))))
       (.join 2 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 2 0 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 1 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 2 6)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.join 2 3)))

theorem pass107 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 5) q107 = true := by
  decide +kernel

def q159 : Tree 8 :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 1 2 1 0 1 2 0 0) (v 1 0 1 1 0 0 2 2))
             (.cut 6 7
              (.either (v 1 2 1 0 1 0 2 0) (v 1 0 1 1 0 2 0 2))
              (.join 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.extra 7)
              (.perm 5 6))
             (.join 0 5)))
           (.perm 2 4))
          (.perm 2 4))
         (.perm 2 4))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 1 3))
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 2 0 0 1 1 2))
              (.perm 5 6))
             (.cut 6 7
              (.color (v 0 1 2 0 0 2 1 2))
              (.join 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 2 0 0 1 1 2))
              (.perm 5 6))
             (.join 0 5)))
           (.perm 3 4))
          (.perm 2 4))
         (.perm 2 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 2 2 0 1 1 2))
              (.perm 5 6))
             (.cut 6 7
              (.color (v 0 1 0 2 0 2 1 2))
              (.join 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 2 2 0 1 1 2))
              (.perm 5 6))
             (.join 0 5)))
           (.join 1 7))
          (.perm 2 4))
         (.perm 2 4)))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 1 3)))
   (.perm 5 6))

theorem pass159 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) q159 = true := by
  decide +kernel

def q41 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 1 0 2 2))
          (.color (v 0 1 0 1 1 2 0 2)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.join 2 3))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.join 2 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.join 2 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4)))
     (.join 2 3))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 1 1 0 2 1 2)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.join 2 4))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.join 2 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 1 2)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 0 2))))

theorem pass41 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) q41 = true := by
  decide +kernel

def q197 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 0 0 1 1 2))
           (.perm 5 6))
          (.cut 6 7
           (.color (v 0 1 2 0 0 2 1 2))
           (.join 0 7)))
         (.focus (v 0 2 1 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.join 1 3))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.focus (v 0 2 1 0 0 0 2 1))
         (.focus (v 0 2 1 0 0 2 2 1)))
        (.join 1 4))
       (.cut 4 7
        (.focus (v 0 0 0 2 1 2 1 0))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.focus (v 0 2 1 0 0 0 2 1))
         (.join 2 5))
        (.perm 3 4))
       (.perm 3 4)))
     (.join 1 3))
    (.join 2 3)))

theorem pass197 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 7) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) 2 6) q197 = true := by
  decide +kernel

def q2 : Tree 8 :=
  (.cut 2 5
   (.cut 2 6
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.extra 4)
            (.perm 5 7))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.either (v 0 0 0 0 1 1 2 2) (v 1 1 2 2 0 0 0 0))
             (.perm 4 5))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 2 2 2 0))
              (.either (v 0 0 1 1 2 2 0 2) (v 1 1 0 0 2 2 2 0)))
             (.cut 5 7
              (.either (v 1 1 0 0 0 0 2 2) (v 0 0 1 1 2 2 2 0))
              (.perm 4 5)))
            (.color (v 0 0 1 1 2 2 2 2)))))
         (.perm 2 3))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 4 7))
    (.perm 4 6))
   (.perm 4 5))

theorem pass2 : verify extra order (more (more Initial 0 1) 2 3) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) 1 7) 2 4) q2 = true := by
  decide +kernel

def q1 : Tree 8 :=
  (.cut 2 4
   (.cut 2 5
    (.cut 2 6
     (.cut 2 7
      (.extra 2)
      (.perm 3 7))
     (.perm 3 6))
    (.perm 3 5))
   (.perm 3 4))

theorem pass1 : verify extra order (more Initial 0 1) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) q1 = true := by
  decide +kernel

def q11 : Tree 8 :=
  (.perm 0 1)

theorem pass11 : verify extra order (more (more Initial 0 1) 1 2) (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) q11 = true := by
  decide +kernel

def q13 : Tree 8 :=
  (.perm 2 6)

theorem pass13 : verify extra order (more (more Initial 0 1) 0 6) (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) q13 = true := by
  decide +kernel

def q16 : Tree 8 :=
  (.perm 2 3)

theorem pass16 : verify extra order (more (more Initial 0 1) 0 3) (less Any 0 2) q16 = true := by
  decide +kernel

def q26 : Tree 8 :=
  (.perm 6 7)

theorem pass26 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) q26 = true := by
  decide +kernel

def q39 : Tree 8 :=
  (.perm 6 7)

theorem pass39 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q39 = true := by
  decide +kernel

def q53 : Tree 8 :=
  (.join 1 2)

theorem pass53 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) q53 = true := by
  decide +kernel

def q62 : Tree 8 :=
  (.perm 3 5)

theorem pass62 : verify extra order (more (more (more Initial 0 1) 0 2) 0 5) (less (less Any 0 3) 0 4) q62 = true := by
  decide +kernel

def q79 : Tree 8 :=
  (.perm 6 7)

theorem pass79 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q79 = true := by
  decide +kernel

def q104 : Tree 8 :=
  (.perm 5 6)

theorem pass104 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q104 = true := by
  decide +kernel

def q129 : Tree 8 :=
  (.perm 6 7)

theorem pass129 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q129 = true := by
  decide +kernel

def q146 : Tree 8 :=
  (.perm 0 1)

theorem pass146 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) q146 = true := by
  decide +kernel

def q158 : Tree 8 :=
  (.perm 6 7)

theorem pass158 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) q158 = true := by
  decide +kernel

def q172 : Tree 8 :=
  (.perm 1 2)

theorem pass172 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q172 = true := by
  decide +kernel

def q189 : Tree 8 :=
  (.perm 1 2)

theorem pass189 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) 2 6) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) q189 = true := by
  decide +kernel

def q210 : Tree 8 :=
  (.big 1 3 4)

theorem pass210 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) q210 = true := by
  decide +kernel

def q228 : Tree 8 :=
  (.perm 2 3)

theorem pass228 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) q228 = true := by
  decide +kernel

def q249 : Tree 8 :=
  (.perm 1 2)

theorem pass249 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 3) 2 4) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) q249 = true := by
  decide +kernel

def q262 : Tree 8 :=
  (.perm 5 6)

theorem pass262 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 6) (less Any 0 5) q262 = true := by
  decide +kernel

end Relative.Eight
