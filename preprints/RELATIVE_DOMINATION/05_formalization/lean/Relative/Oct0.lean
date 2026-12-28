import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q67 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
          (.either (v 1 0 1 0 0 2 1 2) (v 1 2 1 1 2 0 0 0)))
         (.cut 5 7
          (.either (v 0 1 2 0 1 2 2 0) (v 1 0 1 1 0 0 2 2))
          (.color (v 0 1 0 0 1 2 2 2))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 2 0 1 2 2 1))
          (.cut 6 7
           (.color (v 0 1 2 0 1 2 2 1))
           (.join 0 7)))
         (.focus (v 2 0 1 2 0 1 1 0))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.color (v 0 1 2 0 1 1 2 2))))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.join 0 5)))
        (.cut 5 6
         (.focus (v 2 0 1 2 0 0 1 0))
         (.cut 5 7
          (.color (v 0 1 2 0 1 2 2 1))
          (.join 0 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 1 2 0 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.focus (v 0 2 0 1 2 0 0 1)))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.color (v 0 1 0 2 1 2 0 2)))
         (.cut 5 7
          (.either (v 1 2 0 1 2 1 0 0) (v 1 0 1 1 0 0 2 2))
          (.join 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 2 1 2 0 1))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.join 0 7)))
         (.focus (v 2 0 1 2 0 1 1 0))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.color (v 0 1 0 2 1 2 0 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 1 5)))
        (.focus (v 2 0 2 1 0 1 0 0))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.color (v 0 0 1 0 1 1 2 2))))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.big 5 0 1)))
        (.cut 5 6
         (.focus (v 2 0 1 2 0 0 1 0))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.color (v 0 0 1 1 1 1 2 2)))
          (.big 5 0 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 2 0 2))
         (.focus (v 0 0 2 1 0 2 2 1)))
        (.cut 5 6
         (.color (v 0 1 2 0 1 0 2 0))
         (.focus (v 0 0 2 1 0 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 2 0 2))
         (.focus (v 0 0 2 1 0 2 2 1)))
        (.cut 5 6
         (.focus (v 0 2 1 0 2 0 1 0))
         (.focus (v 0 0 2 1 0 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 2 0 1 0 2 0))
         (.focus (v 0 0 2 1 0 2 2 1)))
        (.cut 5 6
         (.color (v 0 1 2 0 1 0 2 0))
         (.focus (v 0 0 2 1 0 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.focus (v 0 2 1 0 2 0 1 0))
         (.focus (v 0 0 2 1 0 2 2 1)))
        (.join 0 4)))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.color (v 0 1 0 2 1 2 0 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 2 1 2 0 1))
          (.cut 6 7
           (.color (v 0 1 0 2 1 0 2 1))
           (.join 0 7)))
         (.focus (v 2 0 2 1 0 1 1 0))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 1 0 2 1 2))
           (.color (v 0 1 0 2 1 0 2 2))))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.big 5 0 1)))
        (.cut 5 6
         (.focus (v 2 0 2 1 0 0 1 0))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.join 1 6))
          (.big 5 0 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.perm 2 3))))

theorem pass67 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) q67 = true := by
  decide +kernel

def q27 : Tree 8 :=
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
            (.color (v 0 0 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.color (v 0 1 0 1 2 0 0 2)))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.color (v 0 1 0 1 2 2 0 2))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.color (v 0 0 1 0 1 2 1 2)))
           (.focus (v 0 0 2 0 2 2 2 1)))
          (.join 1 4))))
       (.join 2 3))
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
            (.color (v 0 0 1 0 1 1 2 2))
            (.color (v 0 0 1 0 1 2 1 2)))
           (.cut 5 7
            (.color (v 0 1 0 1 0 0 2 2))
            (.color (v 0 0 1 1 1 2 2 2))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 0 2 1 1 2))
             (.perm 5 6))
            (.color (v 0 1 0 1 0 2 0 2)))
           (.focus (v 0 0 2 0 1 2 2 1))))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.color (v 0 0 1 0 1 2 1 2)))
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.join 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 1 2))
             (.color (v 0 0 1 0 1 1 2 2)))
            (.focus (v 0 0 2 0 1 1 2 1)))
           (.focus (v 0 0 2 0 1 2 2 1))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.color (v 0 0 1 0 1 2 1 2)))
           (.focus (v 0 0 2 0 2 2 2 1)))
          (.big 4 0 1))))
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
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 0 2 1 1 2))
             (.color (v 0 0 1 1 2 1 2 2)))
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 1 2))
             (.color (v 0 0 1 1 1 2 2 2))))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.color (v 0 0 1 1 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 1 6))
            (.perm 4 5)))
          (.cut 5 6
           (.color (v 0 0 1 1 2 1 2 2))
           (.focus (v 0 0 2 0 1 2 2 1)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 1 2))
             (.color (v 0 1 0 1 0 1 2 2)))
            (.focus (v 0 0 2 0 1 1 2 1)))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.color (v 0 0 1 1 1 2 1 2)))
           (.focus (v 0 0 2 0 2 2 2 1)))
          (.big 4 0 1))))
       (.join 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 1 0 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 0 1 2 0 1 2))
             (.perm 5 6))
            (.color (v 0 0 1 1 2 2 1 2)))
           (.perm 4 5)))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 1 0 1 2 2))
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
           (.focus (v 0 0 0 2 2 2 2 1)))
          (.big 4 0 1))))
       (.big 3 0 2)))))
   (.big 2 1 3))

theorem pass27 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) q27 = true := by
  decide +kernel

def q219 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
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
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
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
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 1 3))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.cut 6 7
           (.color (v 0 1 0 1 0 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 2 0 1 2 0 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 0 2 1 0 2 1 0) (v 1 1 0 1 2 0 0 2))
           (.join 2 6))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 1 3))))
     (.join 2 3)))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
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
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 3 4)))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 1 3))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.cut 6 7
           (.color (v 0 1 0 1 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.join 3 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 1 3))))
     (.big 3 2 4))))

theorem pass219 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) 3 4) q219 = true := by
  decide +kernel

def q254 : Tree 8 :=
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
            (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
            (.cut 6 7
             (.either (v 1 1 2 0 1 0 2 0) (v 1 1 0 1 0 2 0 2))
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
             (.color (v 0 0 1 2 0 2 1 2))
             (.join 0 7)))
           (.focus (v 0 0 2 1 0 2 2 1)))
          (.join 2 7))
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
             (.color (v 0 0 1 2 0 2 1 2))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.join 0 5)))
          (.focus (v 0 0 1 2 0 2 1 0)))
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
             (.join 0 6))
            (.join 0 5)))
          (.join 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.join 2 5))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.big 5 0 1)))
          (.perm 3 4))
         (.perm 3 4)))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 2 0 2 1 2))
             (.color (v 0 0 1 1 0 1 2 2)))
            (.focus (v 0 0 2 1 0 1 2 1)))
           (.focus (v 0 0 2 1 0 2 2 1)))
          (.join 2 7))
         (.join 3 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 2 1 0 0 2 1))
            (.join 2 5))
           (.join 3 5))
          (.join 2 7))
         (.perm 3 4))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 1 0 1 2 2))
            (.cut 6 7
             (.color (v 0 0 1 1 0 2 1 2))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 5 6))
            (.join 0 5)))
          (.focus (v 0 0 2 1 0 2 1 0)))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 4 6))
            (.join 2 5))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.big 5 0 1)))
          (.join 4 6))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 5 6))
            (.join 2 5))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 5 6))
            (.big 5 0 1)))
          (.perm 2 4))))
       (.perm 2 3))))
    (.perm 2 3))
   (.big 2 3 4))

theorem pass254 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) 2 3) 2 4) q254 = true := by
  decide +kernel

def q231 : Tree 8 :=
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
            (.color (v 0 1 0 1 0 1 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 0 0 2 0 2 1))
            (.cut 6 7
             (.color (v 0 0 1 0 2 1 2 1))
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
             (.color (v 0 0 1 0 2 1 2 1))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.big 5 0 3)))
          (.join 0 4))))
       (.perm 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 0 1 2 2))
            (.focus (v 2 0 0 1 2 0 1 0)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.focus (v 0 0 0 2 1 0 2 1)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 0 0 2 0 2 1))
            (.focus (v 2 0 0 1 2 0 1 0)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.join 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 0 1 2 2))
            (.join 3 5))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 0 2 1 0 2 1))
            (.join 3 5))
           (.cut 5 7
            (.focus (v 0 0 0 2 1 0 2 1))
            (.big 5 0 3))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 0 0 2 0 2 1))
            (.join 3 5))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.big 5 0 3)))
          (.join 0 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 2 0 1 2 2))
            (.perm 6 7))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 2 1 0 2 2 1))
             (.join 0 6))
            (.join 0 5)))
          (.perm 6 7))
         (.focus (v 0 0 0 1 2 0 2 1)))
        (.join 3 5))))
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
            (.perm 0 5))
           (.perm 0 5))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.focus (v 0 0 0 0 2 0 2 1))
            (.perm 0 5))
           (.perm 0 5))
          (.join 0 4))))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 2 3))
   (.perm 6 7))

theorem pass231 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 6) q231 = true := by
  decide +kernel

def q70 : Tree 8 :=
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
            (.cut 5 6
             (.either (v 1 0 0 1 0 0 2 2) (v 0 1 1 0 1 2 0 2))
             (.cut 5 7
              (.either (v 1 0 0 1 0 0 2 2) (v 0 1 1 0 1 2 2 0))
              (.color (v 0 1 1 0 1 2 2 2))))
            (.perm 5 7))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.color (v 0 0 1 0 1 1 2 2))
             (.cut 5 7
              (.color (v 0 0 1 0 1 1 2 2))
              (.join 0 5)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 1 2 0 1 2 2 0 0) (v 1 1 1 0 0 0 2 2))
              (.color (v 0 0 1 0 1 2 1 2)))
             (.focus (v 0 0 0 0 2 2 2 1)))
            (.big 4 0 3))))
         (.perm 5 7))
        (.perm 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.color (v 0 1 1 0 1 0 2 2))
             (.cut 5 7
              (.color (v 0 1 1 0 1 0 2 2))
              (.color (v 0 0 1 0 1 2 2 2))))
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
              (.focus (v 0 0 0 0 2 1 2 1))))
            (.join 3 4)))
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
            (.big 4 0 3))))
         (.perm 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 1 1 0 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
              (.color (v 0 1 1 0 1 2 0 2)))
             (.cut 5 7
              (.cut 6 7
               (.extra 7)
               (.perm 5 6))
              (.color (v 0 0 1 0 1 2 2 2))))
            (.join 3 4))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.cut 6 7
               (.either (v 1 1 0 2 1 0 2 0) (v 1 1 1 0 0 2 0 2))
               (.color (v 0 0 0 1 1 1 2 2))))
             (.cut 5 7
              (.color (v 0 0 1 0 1 1 2 2))
              (.join 0 5)))
            (.join 3 4))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.focus (v 0 0 0 0 2 2 2 1)))
            (.big 4 0 3))))
         (.join 3 4))))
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
              (.color (v 0 0 1 1 1 2 2 2))))
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 4))
         (.perm 1 3))
        (.perm 1 3))
       (.perm 1 3)))
     (.perm 1 2))
    (.perm 1 2))
   (.perm 1 2))

theorem pass70 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) q70 = true := by
  decide +kernel

def q186 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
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
          (.color (v 0 1 1 0 0 1 2 2))
          (.focus (v 2 0 0 1 2 0 1 0)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.focus (v 2 0 0 2 1 0 1 0)))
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
           (.either (v 0 1 1 2 0 1 0 2) (v 1 2 0 0 1 2 2 0))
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
          (.color (v 0 0 1 1 0 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 4 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))
       (.perm 3 4)))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 2 0 1 2 1))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
        (.focus (v 0 2 2 1 0 2 1 0)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.join 4 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
        (.join 4 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 0 5))
         (.perm 0 5))
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 1 0 2 1))
          (.perm 0 5))
         (.perm 0 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))))
     (.join 0 3))))

theorem pass186 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) q186 = true := by
  decide +kernel

def q203 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 0 2 1 2))
          (.color (v 0 1 1 0 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 0 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 0 2 2 1))
          (.join 0 6))
         (.big 5 0 4)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
         (.cut 6 7
          (.color (v 0 1 2 0 2 0 1 2))
          (.join 0 7)))
        (.join 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 2 0))
         (.join 4 5))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 1 0 1 2))
          (.join 0 6))
         (.big 5 0 4)))
       (.join 4 5)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 2 0 0 1 1 2 0) (v 1 0 2 1 0 1 0 2))
          (.color (v 0 0 0 1 1 1 2 2)))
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
          (.color (v 0 1 2 2 0 1 1 2))
          (.color (v 0 1 1 1 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 0 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 1 2))
          (.join 0 6))
         (.big 5 0 4)))
       (.join 1 7))
      (.cut 4 7
       (.focus (v 0 2 2 1 0 2 0 1))
       (.join 1 7)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 2 0 0 1 2))
          (.color (v 0 0 0 0 1 1 2 2)))
         (.perm 0 5))
        (.perm 0 5))
       (.join 1 7))
      (.perm 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 1 2))
          (.color (v 0 1 1 1 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 0 2 2 1))
          (.join 0 6))
         (.big 5 0 4)))
       (.focus (v 0 2 2 1 0 2 1 0)))
      (.join 2 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 0 1 2))
          (.color (v 0 0 0 0 1 1 2 2)))
         (.perm 0 5))
        (.perm 0 5))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 0 1 2))
          (.extra 29))
         (.perm 0 5))
        (.perm 0 5)))
      (.join 2 6)))
    (.join 0 3)))

theorem pass203 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 7) 3 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 3 4) q203 = true := by
  decide +kernel

def q19 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 1 0 1 0 1 0 2 2) (v 1 1 0 1 0 2 0 2))
         (.cut 5 7
          (.either (v 1 0 1 0 1 0 2 2) (v 1 1 0 1 0 2 2 0))
          (.color (v 0 0 1 0 1 2 2 2))))
        (.perm 5 7))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 1 0 1 0 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 2 1 2 2 0 0) (v 1 0 1 0 1 0 2 2))
          (.color (v 0 1 0 1 0 2 2 2))))
        (.join 1 4))))
     (.perm 5 7))
    (.perm 5 6))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.color (v 0 0 1 0 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 2 1))
           (.extra 8)))
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.focus (v 2 2 1 0 1 0 0 0))))
        (.focus (v 2 2 0 1 0 1 0 0))))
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
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 2 1))
           (.color (v 0 0 0 1 1 1 2 2))))
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.join 0 5)))
        (.join 1 4))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.color (v 0 1 0 1 0 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 2 1 2 1 0 0) (v 1 1 0 1 0 0 2 2))
          (.color (v 0 0 1 0 1 2 2 2))))
        (.focus (v 2 0 2 0 1 0 0 1)))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.color (v 0 0 0 1 1 1 2 2))))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.join 0 5)))
        (.cut 5 6
         (.focus (v 2 2 0 1 0 0 1 0))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 0 5)))
        (.join 1 4))))
     (.join 2 3))))

theorem pass19 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) q19 = true := by
  decide +kernel

def q169 : Tree 8 :=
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
         (.focus (v 0 0 0 0 0 2 2 1)))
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
         (.cut 5 7
          (.either (v 1 1 0 0 1 0 2 2) (v 1 1 1 2 0 2 0 0))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 0 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
          (.focus (v 2 2 2 0 1 0 1 0)))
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
          (.either (v 1 1 0 0 1 0 2 2) (v 1 1 1 2 0 2 0 0))
          (.cut 6 7
           (.either (v 1 1 0 0 1 2 0 2) (v 1 1 1 2 0 0 2 0))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.perm 5 6))
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.perm 5 6))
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
          (.join 0 5)))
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
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 0 5)))
        (.perm 3 4))))
     (.join 0 3))))

theorem pass169 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q169 = true := by
  decide +kernel

def q23 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 1 0 1 1 2 2))
         (.perm 4 5))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.either (v 1 2 1 2 0 1 0 0) (v 1 0 1 0 1 0 2 2))
          (.perm 4 5)))
        (.color (v 0 1 0 1 2 0 2 2))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 1 0 1 1 2 2))
         (.perm 4 5))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 2 1 2 2 0 0) (v 1 0 1 0 1 0 2 2))
          (.perm 4 5)))
        (.join 1 4))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 1 2 0 1 2))
           (.color (v 0 0 1 0 2 1 2 2)))
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.focus (v 0 2 0 2 0 0 1 1))))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 2 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 0 1 2 1 2))
           (.focus (v 0 0 2 0 1 2 1 1))))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.join 0 6))
          (.cut 6 7
           (.color (v 0 0 1 0 1 2 1 2))
           (.join 0 6))))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.perm 4 5))
         (.perm 4 5))
        (.focus (v 2 2 0 1 0 0 1 0)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 2 2 0 1 0 0 1 0)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.join 1 4))))
     (.join 2 3)))
   (.perm 4 5))

theorem pass23 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) 3 4) q23 = true := by
  decide +kernel

def q108 : Tree 8 :=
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
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.join 2 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 0 1 1 1 2 2))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.big 5 0 1)))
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
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 2 0 1 2 1)))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.cut 5 6
        (.focus (v 0 0 0 2 1 0 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 1 6))
         (.join 1 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 2 6)))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.join 2 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 2 0 1 2 1)))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 1 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 1 6))
         (.big 5 0 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 2 6)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 1)))
       (.big 4 0 2))))
    (.big 3 1 2)))

theorem pass108 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 3 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) q108 = true := by
  decide +kernel

def q181 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 2 2 0 1 2 0 0) (v 1 0 1 1 0 0 2 2))
         (.cut 6 7
          (.either (v 1 2 2 0 1 0 2 0) (v 1 1 0 1 0 2 0 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.perm 3 4))
      (.perm 3 4))
     (.perm 3 4))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 1 2 0 0 1 2 0) (v 1 1 0 2 1 0 0 2))
          (.color (v 0 1 1 2 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 0 1 1 2))
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 2 0 1 2))
          (.join 1 7))
         (.join 2 7))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 2 1))
          (.join 0 6))
         (.join 0 5))))
      (.perm 3 4))
     (.perm 3 4)))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 2 0 1 1 2 0 0) (v 1 0 1 0 1 0 2 2))
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 2 1))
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
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 2 1))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.join 0 6))
         (.join 0 5)))
       (.focus (v 0 0 0 2 1 0 2 1)))
      (.focus (v 0 0 0 1 2 0 2 1)))
     (.perm 3 4))))

theorem pass181 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) 3 5) q181 = true := by
  decide +kernel

def q206 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.focus (v 0 2 2 0 0 1 2 1)))
         (.focus (v 0 2 2 0 0 2 2 1)))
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
         (.cut 5 7
          (.focus (v 0 2 2 0 0 0 2 1))
          (.focus (v 0 2 2 0 0 1 2 1)))
         (.focus (v 0 2 2 0 0 2 2 1)))
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 2 0 0 0 2 1))
          (.join 4 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.big 6 0 3))
          (.big 5 0 4)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 2 0 0 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))
       (.perm 3 4)))
     (.join 1 3))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 3 5))
         (.focus (v 0 2 2 0 0 2 2 1)))
        (.join 1 4))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 2 0 0 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 0 6))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass206 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 7) q206 = true := by
  decide +kernel

def q128 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 1 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 1 1 0 1 1 2 2))
          (.color (v 0 0 0 1 1 2 2 2))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.join 1 3)))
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
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.big 3 1 2))))

theorem pass128 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) q128 = true := by
  decide +kernel

def q82 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 1 0 1 2 1 2))
           (.color (v 0 0 0 1 1 2 2 2))))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 0 0 1 1 2 2 2))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.cut 4 5
      (.cut 4 6
       (.focus (v 0 2 1 0 0 2 1 0))
       (.perm 0 4))
      (.perm 0 4)))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 1 6)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.focus (v 2 0 2 1 1 0 0 0))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 2 3)))
   (.perm 2 3))

theorem pass82 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) q82 = true := by
  decide +kernel

def q65 : Tree 8 :=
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
            (.either (v 0 1 0 0 1 0 2 2) (v 1 0 1 1 0 2 0 2))
            (.cut 5 7
             (.either (v 0 1 0 0 1 0 2 2) (v 1 0 1 1 0 2 2 0))
             (.color (v 0 1 0 0 1 2 2 2))))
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
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 5 7))
   (.perm 5 6))

theorem pass65 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q65 = true := by
  decide +kernel

def q252 : Tree 8 :=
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
             (.extra 5)
             (.perm 6 7))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.perm 2 4))
          (.perm 2 4))
         (.perm 2 4))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 5 7))
   (.perm 5 6))

theorem pass252 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q252 = true := by
  decide +kernel

def q34 : Tree 8 :=
  (.perm 5 7)

theorem pass34 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q34 = true := by
  decide +kernel

def q46 : Tree 8 :=
  (.perm 5 6)

theorem pass46 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) q46 = true := by
  decide +kernel

def q60 : Tree 8 :=
  (.perm 3 7)

theorem pass60 : verify extra order (more (more (more Initial 0 1) 0 2) 0 7) (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) q60 = true := by
  decide +kernel

def q73 : Tree 8 :=
  (.perm 5 6)

theorem pass73 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) q73 = true := by
  decide +kernel

def q99 : Tree 8 :=
  (.perm 2 3)

theorem pass99 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 1 3) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) q99 = true := by
  decide +kernel

def q121 : Tree 8 :=
  (.perm 6 7)

theorem pass121 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q121 = true := by
  decide +kernel

def q143 : Tree 8 :=
  (.big 2 3 7)

theorem pass143 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) q143 = true := by
  decide +kernel

def q156 : Tree 8 :=
  (.perm 1 2)

theorem pass156 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) 1 7) 2 3) q156 = true := by
  decide +kernel

def q168 : Tree 8 :=
  (.perm 2 3)

theorem pass168 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 3) (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) q168 = true := by
  decide +kernel

def q180 : Tree 8 :=
  (.perm 6 7)

theorem pass180 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q180 = true := by
  decide +kernel

def q208 : Tree 8 :=
  (.perm 1 2)

theorem pass208 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) q208 = true := by
  decide +kernel

def q224 : Tree 8 :=
  (.perm 5 7)

theorem pass224 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) q224 = true := by
  decide +kernel

def q245 : Tree 8 :=
  (.perm 6 7)

theorem pass245 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) 2 7) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 6) q245 = true := by
  decide +kernel

def q260 : Tree 8 :=
  (.perm 0 1)

theorem pass260 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 1 5) (less (less (less Any 0 5) 0 6) 0 7) q260 = true := by
  decide +kernel

end Relative.Eight
