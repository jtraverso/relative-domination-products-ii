import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q227 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.either (v 1 2 2 0 1 0 2 0) (v 1 1 0 1 0 2 0 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 1 2 0 0 1 2 0) (v 1 1 0 1 2 0 0 2))
          (.join 1 7))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 0 6))
         (.join 0 5))))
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
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 1 7))
         (.focus (v 0 0 2 0 1 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 0 6))
         (.join 0 5))))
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
       (.join 0 4))))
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
          (.color (v 0 1 2 1 0 2 2 1))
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
          (.color (v 0 0 0 0 1 2 2 1))
          (.join 0 6))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 1 0 1 2))
          (.join 1 6))
         (.cut 6 7
          (.color (v 0 0 0 0 1 2 1 2))
          (.join 0 7)))
        (.join 3 6))
       (.join 1 4)))
     (.cut 4 6
      (.focus (v 0 0 0 1 2 2 0 1))
      (.cut 4 7
       (.focus (v 0 0 1 0 2 2 1 0))
       (.join 0 4)))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 2 1))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 1 2 0 1 2))
          (.join 1 7))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 1 7))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.join 0 5)))
       (.join 0 4))))
    (.perm 2 3)))

theorem pass227 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) 3 5) q227 = true := by
  decide +kernel

def q243 : Tree 8 :=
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
          (.big 5 0 3)))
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
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 0 2 1 0 2))
           (.join 1 7))
          (.cut 6 7
           (.color (v 0 1 0 2 0 1 2 1))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 0 2 1 1 2))
           (.join 0 6))
          (.join 0 5))))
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
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.big 5 0 3)))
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
          (.big 5 0 4)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.big 5 0 4)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 0 2 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.big 4 1 3))))
     (.big 3 2 4))))

theorem pass243 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 6) 2 7) 3 4) q243 = true := by
  decide +kernel

def q194 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
         (.cut 6 7
          (.color (v 0 1 1 0 2 0 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 2 1))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 2 2))
         (.cut 6 7
          (.extra 28)
          (.join 0 7)))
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
         (.join 1 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 2)))
       (.perm 3 4))
      (.perm 3 4)))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.color (v 0 1 0 1 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.join 0 6))
         (.join 0 5)))
       (.join 1 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 2 1))
          (.extra 12))
         (.focus (v 0 0 0 1 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 0 6))
         (.join 0 5)))
       (.join 1 7)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.color (v 0 1 0 1 0 1 2 2)))
         (.join 1 5))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 0 6))
         (.big 5 0 2)))
       (.join 1 7))
      (.perm 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 0 1 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 2 1 0 2))
         (.cut 6 7
          (.color (v 0 1 1 0 2 0 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 2 1 2 2 1))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 1 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 2)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.focus (v 2 2 2 1 0 1 0 0)))
         (.join 1 5))
        (.focus (v 0 0 0 2 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 1 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.big 5 0 2)))
       (.perm 3 4))))
    (.join 0 3)))

theorem pass194 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q194 = true := by
  decide +kernel

def q256 : Tree 8 :=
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
             (.cut 5 7
              (.extra 5)
              (.perm 6 7))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.perm 5 7))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 0 1 1 2 2))
              (.perm 6 7))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 0 1 1 2 2))
              (.focus (v 0 0 0 0 2 1 2 1)))
             (.focus (v 0 0 0 0 2 2 2 1)))
            (.big 4 2 3))))
         (.perm 2 3))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 5 7))
    (.perm 5 6))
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
              (.color (v 0 0 1 1 0 1 2 2))
              (.perm 6 7))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.focus (v 0 0 0 0 2 0 2 1))
              (.focus (v 0 0 0 0 2 1 2 1)))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.join 2 4)))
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
              (.focus (v 0 0 0 0 2 0 2 1))
              (.focus (v 0 0 0 0 2 1 2 1)))
             (.focus (v 0 0 0 0 2 2 2 1)))
            (.big 4 2 3))))
         (.perm 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 1 1 0 1 2 2))
              (.focus (v 2 2 0 1 2 0 1 0)))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.focus (v 0 0 2 1 0 2 1 0)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.focus (v 0 0 0 0 2 0 2 1))
              (.focus (v 2 2 0 1 2 0 1 0)))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.join 2 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 1 1 0 1 2 2))
              (.join 3 5))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.join 3 4))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.focus (v 0 0 0 0 2 0 2 1))
              (.join 3 5))
             (.cut 5 7
              (.cut 6 7
               (.extra 7)
               (.join 0 6))
              (.join 0 5)))
            (.big 4 2 3))))
         (.big 3 4 5)))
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
              (.focus (v 0 0 0 0 2 0 2 1))
              (.join 4 5))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.join 2 4)))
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
              (.focus (v 0 0 0 0 2 0 2 1))
              (.join 4 5))
             (.cut 5 7
              (.cut 6 7
               (.extra 7)
               (.join 0 6))
              (.big 5 0 1)))
            (.big 4 2 3))))
         (.perm 2 3))
        (.perm 2 3)))
      (.perm 2 3))
     (.perm 6 7))
    (.big 2 4 7)))

theorem pass256 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) 2 4) q256 = true := by
  decide +kernel

def q122 : Tree 8 :=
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
          (.cut 6 7
           (.either (v 1 1 2 0 0 1 2 0) (v 1 1 0 1 2 0 0 2))
           (.color (v 0 1 1 0 2 1 2 2)))
          (.cut 6 7
           (.color (v 0 1 1 0 2 2 1 2))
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
          (.color (v 0 1 1 0 2 1 2 2))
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
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 1 2 0 0 1 2 0) (v 1 1 0 2 1 0 0 2))
           (.join 1 7))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 2 0 1 2))
           (.join 1 7))
          (.join 2 7))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 1 0 1 2))
           (.join 1 7))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 2 1))
           (.join 0 6))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 0 2 1 2 0))
           (.join 1 7))
          (.join 2 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.focus (v 0 2 1 0 2 2 1 0))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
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
          (.focus (v 0 0 0 2 0 0 2 1))
          (.color (v 0 1 0 0 1 2 1 2)))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 2 0 1 0 2 1 0) (v 1 0 1 1 2 0 0 2))
           (.join 1 6))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.perm 4 5))
         (.perm 4 5))
        (.focus (v 2 0 1 2 0 0 1 0)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.join 1 3)))
   (.perm 4 5))

theorem pass122 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) q122 = true := by
  decide +kernel

def q48 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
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
          (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 2 0 0 0))
          (.color (v 0 1 0 2 2 1 2 1)))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 0 2 2 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 0 1 2 0 1 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 1 2 2 1 2)))
         (.color (v 0 1 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 2 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.focus (v 0 0 0 2 2 1 2 1))))
        (.perm 3 4)))
      (.perm 3 4))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.color (v 0 1 0 2 1 1 2 2))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 1 2 2))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 1 2))
           (.join 0 6))
          (.focus (v 0 0 0 2 2 1 2 1))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 2 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 1 1 2 2 1)))))
      (.perm 3 4))))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
         (.perm 4 5))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
          (.color (v 0 1 0 2 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 1 0 1 1 1 2 2))
          (.perm 4 5)))
        (.color (v 0 1 0 1 2 1 2 2))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 1 1 1 2 2))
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
          (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
          (.perm 4 5))
         (.perm 4 5))
        (.color (v 0 1 0 2 1 2 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 1 1 2 2))
          (.color (v 0 1 0 2 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.cut 5 6
         (.color (v 0 1 0 1 2 1 2 2))
         (.focus (v 0 0 0 2 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 1 1 2 2))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.color (v 0 1 0 1 2 2 1 2))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 1 1 2 2))
          (.color (v 0 1 0 2 2 1 2 1)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 0 2))))

theorem pass48 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q48 = true := by
  decide +kernel

def q141 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.join 3 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 3 5)))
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
          (.color (v 0 0 1 0 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 1))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 1 2 0 1 2))
           (.join 2 6))
          (.join 3 5))
         (.focus (v 0 0 0 0 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.join 3 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 3 5)))
        (.join 2 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 0 5)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.join 3 5))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 1))))
     (.big 3 2 5)))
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
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.join 2 4)))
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
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 1))))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass141 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) q141 = true := by
  decide +kernel

def q233 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 4)))
       (.focus (v 0 2 1 2 0 2 1 0)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.join 4 5))
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.big 5 0 4)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.perm 0 5))
        (.perm 0 5))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 1 0 2 1))
         (.perm 0 5))
        (.perm 0 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.perm 0 5))
        (.perm 0 5))
       (.join 0 4))))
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
          (.color (v 0 1 2 1 0 2 2 1))
          (.join 0 6))
         (.big 5 0 4)))
       (.join 2 7))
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
       (.join 2 7))
      (.join 3 6))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 2 1))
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
         (.focus (v 0 0 0 0 2 0 2 1))
         (.join 4 5))
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.big 5 0 4)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 0 1 1 2 2))
         (.perm 0 5))
        (.perm 0 5))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 0 1 2))
          (.join 1 7))
         (.perm 0 5))
        (.perm 0 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.perm 0 5))
        (.perm 0 5))
       (.join 0 4))))
    (.perm 2 3)))

theorem pass233 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) q233 = true := by
  decide +kernel

def q218 : Tree 8 :=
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
           (.perm 5 7))
          (.perm 5 6))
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
        (.perm 5 7))
       (.perm 5 6))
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
             (.either (v 1 0 1 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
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
             (.color (v 0 1 0 1 0 1 2 2))
             (.focus (v 0 0 0 2 0 1 2 1)))
            (.focus (v 0 0 0 2 0 2 2 1)))
           (.join 3 4))
          (.perm 5 6))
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
             (.color (v 0 0 0 1 1 1 2 2))
             (.focus (v 0 0 0 0 2 1 2 1)))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.big 4 1 3))))
        (.big 3 2 4))))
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
           (.perm 1 4))
          (.perm 1 4))
         (.perm 1 4))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 5 7))
   (.perm 5 6))

theorem pass218 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) q218 = true := by
  decide +kernel

def q155 : Tree 8 :=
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
           (.cut 5 6
            (.color (v 0 1 1 2 0 1 2 0))
            (.cut 5 7
             (.color (v 0 1 1 0 2 1 0 2))
             (.join 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 0 1 2 2))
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
              (.color (v 0 0 1 2 0 1 1 2))
              (.join 0 6))
             (.join 0 5)))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 2 0 1 2 2))
             (.focus (v 2 0 0 2 1 0 1 0)))
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 0 1 2 0 1 1 2))
              (.join 0 6))
             (.join 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 2 1 2 2))
             (.perm 6 7))
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 1 0 2 1 0 2))
              (.join 0 6))
             (.join 0 5)))))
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
             (.color (v 0 0 1 1 0 1 2 2))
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
           (.perm 1 4))
          (.perm 1 4)))
        (.perm 1 3))
       (.perm 1 3)))
     (.perm 1 3))
    (.perm 1 2))
   (.perm 1 2))

theorem pass155 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) q155 = true := by
  decide +kernel

def q51 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.focus (v 0 2 0 2 2 1 0 1)))
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.cut 6 7
          (.color (v 0 1 0 1 1 2 0 2))
          (.join 1 6))))
       (.perm 3 4))
      (.perm 3 4))
     (.perm 3 4))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 2 0 1 2))
          (.join 1 6))
         (.focus (v 0 2 0 2 2 1 0 1)))
        (.cut 5 7
         (.color (v 0 1 0 2 2 1 1 2))
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 1 2))
          (.join 1 6))))
       (.focus (v 0 2 0 1 1 2 0 1)))
      (.perm 3 4))
     (.perm 3 4)))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.cut 6 7
          (.color (v 0 0 1 1 0 2 1 2))
          (.join 1 6))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 1 2 0 1 2))
          (.join 1 6))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 2 2 1 1 2))
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 1 2))
          (.join 1 6)))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.focus (v 0 0 0 2 2 1 2 1))))
       (.perm 3 4)))
     (.perm 3 4))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 0 2))
          (.join 1 6))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 2 2 1 1 2))
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 1 2))
          (.join 1 6))))
       (.focus (v 0 2 0 1 1 2 0 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 0 2))
          (.join 1 6))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 1 2))
          (.big 6 0 1))
         (.focus (v 0 0 0 2 2 1 2 1))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 2 1 0 2))
          (.join 1 6))
         (.focus (v 0 0 0 2 2 1 2 1)))
        (.focus (v 0 0 0 1 1 2 2 1)))))
     (.perm 3 4))))

theorem pass51 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 5) q51 = true := by
  decide +kernel

def q240 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.focus (v 0 0 2 0 1 0 2 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 2 0 2 1))
         (.join 2 5))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 1 0 2 1))
         (.join 2 5))
        (.join 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 2 0 2 1))
         (.join 2 5))
        (.cut 5 7
         (.focus (v 0 0 2 0 2 0 2 1))
         (.big 5 0 2)))
       (.big 4 1 3))))
    (.join 2 3))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.join 0 5)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 2)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.big 5 0 2)))
       (.big 4 1 3))))
    (.big 3 2 4)))

theorem pass240 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) q240 = true := by
  decide +kernel

def q253 : Tree 8 :=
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
            (.color (v 0 0 1 0 0 1 2 2))
            (.focus (v 2 2 0 1 2 0 1 0)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.focus (v 0 0 0 2 1 0 2 1)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 2 6))
            (.focus (v 2 2 0 2 1 0 1 0)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 3 4)))
        (.perm 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 2 0 1 2 2))
            (.perm 6 7))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 2 0 1 1 2))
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
            (.color (v 0 0 0 1 0 1 2 2))
            (.join 4 5))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.join 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 1 1 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 2 4))
         (.perm 2 4)))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 2 3))
   (.perm 6 7))

theorem pass253 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q253 = true := by
  decide +kernel

def q88 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 0 0 1 2 1 2)))
        (.cut 5 7
         (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
         (.color (v 0 1 1 0 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 2 0 2 1 1 2))
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.color (v 0 1 2 0 2 1 1 2))
         (.focus (v 2 0 1 2 1 0 0 0)))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 1 0 0 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 2 0 2 1 1 2))
         (.cut 6 7
          (.color (v 0 1 0 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.color (v 0 1 2 0 2 1 1 2))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 1 0 0 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 0 5)))
       (.big 4 0 3))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.color (v 0 0 1 2 1 0 0 2))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.perm 5 6))
         (.cut 6 7
          (.color (v 0 1 0 2 0 2 1 2))
          (.join 0 7)))
        (.focus (v 0 2 0 1 0 2 2 1))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.color (v 0 0 1 2 1 0 0 2))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.extra 19))
         (.cut 6 7
          (.color (v 0 1 0 2 0 2 1 2))
          (.join 0 7)))
        (.focus (v 0 2 0 1 0 2 2 1))))
      (.join 3 4))))
   (.perm 5 6))

theorem pass88 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) 3 5) q88 = true := by
  decide +kernel

def q132 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 1 0 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 1 1 0 1 1 2 2))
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
          (.focus (v 0 0 0 2 0 0 2 1))
          (.color (v 0 1 1 0 1 2 1 2)))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 1 6))))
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
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 2 5))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 1 5)))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.join 2 3))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 2 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.join 1 5)))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.big 3 1 2))))

theorem pass132 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) q132 = true := by
  decide +kernel

def q204 : Tree 8 :=
  (.cut 3 5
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
          (.focus (v 0 2 1 0 0 1 2 1)))
         (.focus (v 0 2 1 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.join 1 3))
    (.join 2 3))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 1 0 0 0 2 1))
          (.focus (v 0 2 1 0 0 1 2 1)))
         (.focus (v 0 2 1 0 0 2 2 1)))
        (.join 1 4))
       (.join 2 4))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 1 0 0 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))
       (.perm 3 4)))
     (.join 1 3))
    (.join 2 3)))

theorem pass204 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 7) 3 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) q204 = true := by
  decide +kernel

def q144 : Tree 8 :=
  (.cut 2 4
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
              (.color (v 0 0 0 0 1 1 2 2))
              (.perm 4 5))
             (.perm 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.color (v 0 0 0 0 1 1 2 2))
               (.color (v 0 0 0 0 1 2 1 2)))
              (.focus (v 0 0 0 0 2 2 2 1)))
             (.join 0 4))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.perm 0 2))
     (.perm 0 2))
    (.perm 0 2))
   (.perm 0 2))

theorem pass144 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) q144 = true := by
  decide +kernel

def q6 : Tree 8 :=
  (.perm 0 1)

theorem pass6 : verify extra order (more (more Initial 0 1) 1 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) q6 = true := by
  decide +kernel

def q7 : Tree 8 :=
  (.perm 0 1)

theorem pass7 : verify extra order (more (more Initial 0 1) 1 6) (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) q7 = true := by
  decide +kernel

def q8 : Tree 8 :=
  (.perm 0 1)

theorem pass8 : verify extra order (more (more Initial 0 1) 1 5) (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q8 = true := by
  decide +kernel

def q9 : Tree 8 :=
  (.perm 0 1)

theorem pass9 : verify extra order (more (more Initial 0 1) 1 4) (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q9 = true := by
  decide +kernel

def q10 : Tree 8 :=
  (.perm 0 1)

theorem pass10 : verify extra order (more (more Initial 0 1) 1 3) (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) q10 = true := by
  decide +kernel

def q12 : Tree 8 :=
  (.perm 2 7)

theorem pass12 : verify extra order (more (more Initial 0 1) 0 7) (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) q12 = true := by
  decide +kernel

def q14 : Tree 8 :=
  (.perm 2 5)

theorem pass14 : verify extra order (more (more Initial 0 1) 0 5) (less (less (less Any 0 2) 0 3) 0 4) q14 = true := by
  decide +kernel

def q21 : Tree 8 :=
  (.perm 5 7)

theorem pass21 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) 2 6) q21 = true := by
  decide +kernel

def q29 : Tree 8 :=
  (.perm 4 7)

theorem pass29 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 1 7) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) q29 = true := by
  decide +kernel

def q42 : Tree 8 :=
  (.join 1 2)

theorem pass42 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) q42 = true := by
  decide +kernel

def q54 : Tree 8 :=
  (.perm 3 5)

theorem pass54 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) q54 = true := by
  decide +kernel

def q63 : Tree 8 :=
  (.perm 3 4)

theorem pass63 : verify extra order (more (more (more Initial 0 1) 0 2) 0 4) (less Any 0 3) q63 = true := by
  decide +kernel

def q85 : Tree 8 :=
  (.perm 1 2)

theorem pass85 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) q85 = true := by
  decide +kernel

def q109 : Tree 8 :=
  (.perm 6 7)

theorem pass109 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q109 = true := by
  decide +kernel

def q133 : Tree 8 :=
  (.big 2 3 5)

theorem pass133 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) 2 7) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) q133 = true := by
  decide +kernel

def q147 : Tree 8 :=
  (.perm 0 1)

theorem pass147 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 1 5) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) q147 = true := by
  decide +kernel

def q163 : Tree 8 :=
  (.perm 1 2)

theorem pass163 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) 2 4) q163 = true := by
  decide +kernel

def q173 : Tree 8 :=
  (.perm 1 2)

theorem pass173 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q173 = true := by
  decide +kernel

def q190 : Tree 8 :=
  (.perm 1 2)

theorem pass190 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) q190 = true := by
  decide +kernel

def q211 : Tree 8 :=
  (.perm 3 4)

theorem pass211 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 4) (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) q211 = true := by
  decide +kernel

def q229 : Tree 8 :=
  (.perm 2 3)

theorem pass229 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q229 = true := by
  decide +kernel

def q250 : Tree 8 :=
  (.perm 6 7)

theorem pass250 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) q250 = true := by
  decide +kernel

def q263 : Tree 8 :=
  (.big 0 6 7)

theorem pass263 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 5) Any q263 = true := by
  decide +kernel

end Relative.Eight
