import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q161 : Tree 8 :=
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
            (.either (v 1 0 2 0 1 2 0 2) (v 1 2 0 1 0 2 2 0))
            (.color (v 0 1 1 0 0 1 2 2)))
           (.cut 6 7
            (.color (v 0 1 2 0 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.join 0 6))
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
            (.color (v 0 1 2 2 0 1 1 2))
            (.color (v 0 1 1 2 0 1 2 2)))
           (.cut 6 7
            (.color (v 0 1 0 2 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 1 2 0 0 1))
           (.join 0 5)))
         (.join 1 7))
        (.perm 3 4))
       (.perm 3 4)))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 1 0 2 1 2))
            (.color (v 0 1 1 2 0 1 2 2)))
           (.focus (v 2 0 0 1 2 0 1 0)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 0 2 2 1))
            (.join 0 6))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 0 0 2 1 1 2))
            (.focus (v 2 0 1 0 2 1 0 0)))
           (.focus (v 2 0 0 1 2 0 1 0)))
          (.cut 5 7
           (.focus (v 2 0 0 2 1 0 0 1))
           (.join 0 5))))
        (.join 2 6))
       (.perm 3 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 1 2 0 1 2 2))
           (.cut 6 7
            (.color (v 0 1 2 1 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 2 0 1 1 2))
            (.join 0 6))
           (.join 0 5)))
         (.join 1 7))
        (.join 2 6))
       (.perm 3 4))))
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
           (.cut 6 7
            (.color (v 0 1 2 0 0 2 1 2))
            (.color (v 0 0 0 1 0 1 2 2)))
           (.cut 6 7
            (.color (v 0 1 2 0 0 2 1 2))
            (.join 0 7)))
          (.join 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.color (v 0 0 0 1 0 1 2 2)))
           (.join 4 5))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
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
        (.perm 2 4)))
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
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 27)
            (.focus (v 2 0 0 0 2 0 1 1)))
           (.join 4 5))
          (.cut 5 7
           (.cut 6 7
            (.focus (v 2 0 2 1 0 0 0 1))
            (.join 0 6))
           (.big 5 0 4)))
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
        (.perm 2 4))))
     (.perm 2 3)))
   (.perm 1 3))

theorem pass161 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) q161 = true := by
  decide +kernel

def q230 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 1 0 1 2 2))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.join 0 6))
           (.join 0 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.either (v 1 2 0 0 1 2 1 0) (v 1 0 2 1 1 0 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 1 1 0 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 0 2 2 2 1))
            (.join 0 6))
           (.join 0 5)))
         (.join 1 4)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 0 2 2 1 1))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 0 2 2 2 1))
            (.join 0 6))
           (.join 0 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 0 2 2 2 1))
            (.join 1 6))
           (.cut 6 7
            (.focus (v 2 2 0 2 0 1 0 1))
            (.join 0 7)))
          (.focus (v 0 0 1 0 2 2 2 1)))
         (.join 0 4))))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 1 0 1 2 2))
           (.cut 6 7
            (.color (v 0 1 2 2 0 1 2 1))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 1 2 0 2 2 1))
            (.join 0 6))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 2 0 1 2 0))
            (.join 1 7))
           (.join 3 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 0 0 1 2 2 1))
            (.join 0 6))
           (.join 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 1 0 1 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 0 1 2 1 2))
            (.join 0 7)))
          (.join 2 6))
         (.join 1 4)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 0 0 1 2 2 1 0))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 0 2 2 0 1))
            (.join 0 6))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 0 1 2 2 1 0))
           (.join 3 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 0 1 2 0 1 2))
            (.join 0 6))
           (.join 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 0 2 2 0 1))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 0 2 1 2))
            (.join 0 7)))
          (.join 2 6))
         (.join 0 4))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.either (v 0 1 2 2 0 1 0 2) (v 1 0 2 2 1 0 2 0))
            (.color (v 0 1 2 2 0 1 2 2)))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 2 0 1 1 2))
            (.join 0 6))
           (.join 0 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 2 0 1 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 0 1 2 1 2))
            (.join 0 7)))
          (.join 2 6))
         (.join 1 4)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 0 1 2 2 1 1))
           (.perm 6 7))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 0 1 2 2 0 1))
            (.join 0 6))
           (.join 0 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 0 1 2 2 0 1))
            (.join 1 6))
           (.cut 6 7
            (.extra 13)
            (.join 0 7)))
          (.join 2 6))
         (.join 0 4))))))
    (.perm 2 3))
   (.perm 2 3))

theorem pass230 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q230 = true := by
  decide +kernel

def q40 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
          (.color (v 0 1 0 1 1 2 0 2)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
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
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.focus (v 0 2 0 2 1 0 0 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.focus (v 2 0 2 1 0 1 0 0))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4)))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 2 0 2))
         (.cut 5 7
          (.focus (v 0 2 0 1 2 0 0 1))
          (.join 1 5)))
        (.focus (v 0 2 0 2 1 0 0 1)))
       (.cut 4 7
        (.focus (v 2 0 2 0 1 0 1 0))
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 0 1 2 0 0 1))
          (.focus (v 0 0 0 1 2 1 2 1)))
         (.cut 5 7
          (.focus (v 0 2 0 1 2 0 0 1))
          (.join 1 5)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 0 1 2 0 0 1))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.color (v 0 0 1 1 1 1 2 2))))
         (.cut 5 7
          (.focus (v 0 2 0 1 2 0 0 1))
          (.big 5 0 1)))
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 0 2 1 0 0 1))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 0 2 0 2 1 0 0 1))
          (.big 5 0 1))))
       (.perm 3 4))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.color (v 0 0 1 1 0 2 1 2)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.color (v 0 1 0 1 2 1 1 2)))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.cut 5 6
         (.focus (v 2 0 2 1 0 0 1 0))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 1 2)))
         (.focus (v 0 0 2 0 0 2 2 1)))
        (.perm 3 4))))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 0 2 2))
         (.cut 5 7
          (.cut 6 7
           (.either (v 0 1 2 0 1 2 2 0) (v 1 0 1 2 0 1 0 2))
           (.perm 5 6))
          (.join 1 5)))
        (.focus (v 0 2 0 2 1 0 0 1)))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 1 1 0 2))
           (.focus (v 0 0 0 1 2 2 1 1)))
          (.cut 6 7
           (.extra 14)
           (.focus (v 0 0 0 1 2 2 1 1))))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 1 1 0 2))
           (.join 1 6))
          (.big 5 0 1)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 2 1 1 2))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 1 1 1 2))
           (.perm 5 6))
          (.focus (v 0 0 0 1 2 1 2 1)))
         (.focus (v 0 0 0 1 2 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 1 2 1 1 2))
           (.perm 5 6))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1)))))))))

theorem pass40 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) q40 = true := by
  decide +kernel

def q80 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 1 0 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.either (v 0 1 2 0 2 1 2 0) (v 1 0 2 1 2 0 0 2))
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 2 1))
          (.join 0 7)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 2 1))
          (.join 0 6))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 2 1 2 2))
         (.focus (v 2 0 1 2 1 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.color (v 0 1 2 0 1 1 2 2)))
         (.focus (v 2 0 1 2 0 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.cut 4 5
     (.focus (v 0 2 0 1 0 2 0 1))
     (.focus (v 0 2 1 0 2 2 1 0))))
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
          (.color (v 0 0 1 0 1 2 1 2))
          (.join 1 6)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 2 0 1 2 1 0 0 0))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 1 2 0 1 2))
          (.join 1 6))
         (.cut 6 7
          (.extra 17)
          (.join 0 7)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.color (v 0 1 1 0 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.big 6 0 1))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 0 2))
          (.join 1 6))
         (.focus (v 2 0 1 2 1 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 2 0 2 1 0 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.join 0 5)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.color (v 0 1 1 0 1 2 1 2)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.cut 4 5
     (.cut 4 6
      (.focus (v 0 0 2 1 0 0 2 1))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 1 0 1 2))
          (.join 1 6))
         (.focus (v 2 0 0 2 0 1 0 1)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 0 1 1 2))
          (.big 6 0 1))
         (.cut 6 7
          (.focus (v 0 2 0 1 0 2 0 1))
          (.big 6 0 1))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 0 2))
          (.join 1 6))
         (.focus (v 2 0 1 2 1 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1)))))
     (.join 3 4))))

theorem pass80 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) 3 5) q80 = true := by
  decide +kernel

def q130 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
         (.color (v 0 1 1 0 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 1 2 0 0 1 2 0) (v 1 0 1 1 2 0 0 2))
          (.color (v 0 1 1 0 2 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 1 0 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 2 1))
          (.join 0 6))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 2 1 2 2))
         (.focus (v 2 0 1 2 1 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.cut 5 7
         (.color (v 0 1 1 0 1 1 2 2))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 0 2 2 1 2))
          (.color (v 0 1 2 0 1 1 2 2)))
         (.focus (v 2 0 1 2 0 0 1 0)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 1 2 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 1 0 1 2))
          (.join 1 7))
         (.join 2 7))
        (.cut 5 7
         (.focus (v 0 2 2 0 2 1 1 0))
         (.join 2 7)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 2 0 1 2))
          (.join 1 7))
         (.join 2 7))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.focus (v 0 2 1 0 1 2 1 0)))
     (.focus (v 0 2 1 0 2 2 1 0))))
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
          (.color (v 0 1 1 0 1 2 0 2))
          (.join 1 6))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 1 2 0 1 2))
          (.join 1 6))
         (.focus (v 0 2 2 0 2 1 0 1)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.color (v 0 1 1 0 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.big 6 0 1))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 2 1 0 2))
          (.join 1 6))
         (.focus (v 0 2 2 0 2 1 0 1)))
        (.focus (v 0 0 0 0 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.color (v 0 1 1 0 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.join 0 5)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.color (v 0 1 1 0 1 2 1 2)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.join 1 3)))

theorem pass130 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) 3 5) q130 = true := by
  decide +kernel

def q66 : Tree 8 :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.either (v 1 2 1 0 2 1 0 0) (v 1 0 1 1 0 0 2 2))
           (.cut 5 7
            (.either (v 1 2 1 0 2 1 0 0) (v 1 0 1 1 0 0 2 2))
            (.color (v 0 1 0 0 1 2 2 2))))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
            (.color (v 0 1 2 0 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.focus (v 0 0 0 0 2 1 2 1))))
          (.focus (v 2 0 1 2 0 1 0 0))))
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
            (.color (v 0 0 1 0 1 1 2 2))
            (.color (v 0 1 2 0 1 2 1 2)))
           (.focus (v 0 0 0 0 2 2 2 1)))
          (.join 0 4))))
       (.perm 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
            (.color (v 0 1 2 0 1 2 0 2)))
           (.cut 5 7
            (.either (v 1 2 1 0 2 1 0 0) (v 1 0 1 1 0 0 2 2))
            (.color (v 0 1 0 0 1 2 2 2))))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 2 0 1 2 0 1))
            (.cut 6 7
             (.color (v 0 0 0 1 2 2 1 2))
             (.join 0 7)))
           (.focus (v 0 0 0 0 1 2 2 1))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
            (.color (v 0 1 2 0 1 2 0 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.color (v 0 1 2 0 1 2 0 2))))
          (.focus (v 2 0 1 2 0 1 0 0))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.focus (v 2 2 0 1 0 0 1 0)))
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.join 0 5)))
          (.focus (v 2 0 2 1 0 0 1 0)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 0 1 1 2 2))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 2 2 2 1)))
          (.join 0 4))))
       (.focus (v 0 2 1 0 2 1 0 0))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.either (v 1 2 1 0 2 1 0 0) (v 1 0 1 1 0 0 2 2))
           (.cut 5 7
            (.either (v 1 2 1 0 2 1 0 0) (v 1 0 1 1 0 0 2 2))
            (.join 1 5)))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 1 0 1 2 2))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.join 1 5)))
          (.focus (v 2 0 2 1 0 1 0 0))))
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
          (.join 0 4))))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 2 3))
   (.perm 6 7))

theorem pass66 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q66 = true := by
  decide +kernel

def q20 : Tree 8 :=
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
        (.perm 5 7))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 0 1 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 2 2))))
        (.big 4 0 1))))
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
          (.color (v 0 0 1 1 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.color (v 0 0 1 1 1 2 2 2))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.color (v 0 0 1 1 1 2 2 1))
          (.color (v 0 0 1 1 1 2 2 2))))))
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
         (.cut 5 7
          (.color (v 0 1 0 1 0 1 2 2))
          (.join 0 5)))
        (.big 4 0 1))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 1 0 1 1 1 2 2))
          (.color (v 0 0 1 1 1 2 2 2))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
           (.perm 5 6))
          (.color (v 0 1 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.join 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 0 1 2 0 2 2 0) (v 1 1 0 0 2 2 0 2))
           (.color (v 0 0 0 1 1 1 2 2)))
          (.focus (v 0 0 0 2 1 1 2 1)))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 0 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.big 4 0 1))))
     (.big 3 0 2))))

theorem pass20 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) q20 = true := by
  decide +kernel

def q81 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.join 2 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 1 2 0 0 1 2 0) (v 1 1 0 1 2 0 0 2))
          (.extra 9))
         (.join 2 5))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 2 5)))
       (.join 3 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.big 5 0 2)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 0 1 0 2 1))
          (.color (v 0 1 1 0 1 1 2 2)))
         (.join 2 5))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.cut 4 5
     (.focus (v 0 2 0 1 0 2 0 1))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 1 0 0 2 1))
         (.join 2 5))
        (.cut 5 7
         (.focus (v 0 0 2 1 0 0 2 1))
         (.big 5 0 2)))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 1 0 0 2 1))
         (.join 2 5))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.join 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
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
          (.join 1 6))
         (.join 2 5)))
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
         (.join 2 5)))
       (.join 3 4)))
     (.cut 4 6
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
          (.join 1 6))
         (.big 5 0 2)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.join 3 4)))

theorem pass81 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) q81 = true := by
  decide +kernel

def q248 : Tree 8 :=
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
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 0 2 0 2 1))
             (.focus (v 0 0 0 0 2 1 2 1)))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.join 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 1 0 0 1 2 2))
             (.perm 6 7))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 0 2 0 2 1))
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
             (.color (v 0 1 1 0 0 1 2 2))
             (.focus (v 2 0 0 1 2 0 1 0)))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.focus (v 0 2 2 1 0 2 1 0)))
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
             (.big 5 0 3)))
           (.join 0 4))))
        (.big 3 4 5)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 1 1 0 1 2 2))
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
             (.color (v 0 0 0 0 1 1 2 2))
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
        (.perm 1 3))
       (.perm 1 3)))
     (.perm 1 3))
    (.perm 1 2))
   (.perm 1 2))

theorem pass248 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 3) 2 5) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 4) q248 = true := by
  decide +kernel

def q170 : Tree 8 :=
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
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
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass170 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q170 = true := by
  decide +kernel

def q59 : Tree 8 :=
  (.cut 1 3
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
            (.perm 0 2))
           (.perm 0 2))
          (.perm 0 2))
         (.perm 0 2))
        (.perm 0 2))
       (.perm 0 1))
      (.perm 0 1))
     (.perm 0 1))
    (.perm 0 1))
   (.perm 0 1))

theorem pass59 : verify extra order (more (more (more Initial 0 1) 0 2) 1 2) (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) q59 = true := by
  decide +kernel

def q95 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 2 1 2))
          (.perm 4 5))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 7)))
          (.perm 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 2 1 2))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 6))
           (.perm 4 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 1 0 2 1 2 2))
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 6))
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 6))))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 2 1 2))
          (.perm 4 5))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.cut 6 7
            (.color (v 0 1 2 0 2 2 1 2))
            (.join 0 7)))
          (.perm 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 2 1 2))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 1 1 2))
            (.join 0 6))
           (.perm 4 5)))
         (.big 4 0 3))))
      (.join 1 7))
     (.join 2 6))
    (.perm 4 5))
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
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))
      (.join 1 7))
     (.join 2 6))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.focus (v 0 2 1 0 0 0 2 1))
           (.perm 0 5))
          (.perm 0 5))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))
      (.join 1 7))
     (.perm 2 3))))

theorem pass95 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 6) q95 = true := by
  decide +kernel

def q120 : Tree 8 :=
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
       (.join 1 4)))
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
       (.big 4 0 2))))
    (.perm 6 7))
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
          (.color (v 0 0 0 1 2 1 1 2))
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
         (.focus (v 0 0 0 2 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.perm 4 5)))
       (.join 1 4)))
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
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 1 6))
         (.focus (v 0 0 0 2 1 1 2 1)))
        (.perm 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 0 2 2 1 2 1)))
        (.focus (v 0 0 0 2 2 2 2 1)))
       (.big 4 0 2))))
    (.big 3 1 2)))

theorem pass120 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 3 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q120 = true := by
  decide +kernel

def q110 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
         (.cut 6 7
          (.either (v 1 1 2 0 1 0 2 0) (v 1 0 1 1 0 2 0 2))
          (.color (v 0 1 1 0 1 2 2 2))))
        (.cut 5 7
         (.either (v 0 1 1 0 1 0 2 2) (v 1 0 2 1 0 2 2 0))
         (.color (v 0 1 1 0 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 2 0 1 2 2 1))
         (.cut 6 7
          (.color (v 0 1 1 0 2 2 1 2))
          (.join 0 7)))
        (.focus (v 2 0 1 2 0 1 1 0))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 1 1 0 2 2 1 2))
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
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 2 0 1 2 2 0))
         (.cut 6 7
          (.color (v 0 0 1 2 0 2 1 2))
          (.join 1 7)))
        (.focus (v 0 2 1 0 2 1 1 0)))
       (.join 2 7))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 2 2 1 0))
         (.cut 6 7
          (.color (v 0 1 2 0 1 1 2 0))
          (.join 1 7)))
        (.focus (v 0 2 1 0 2 1 1 0)))
       (.join 2 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 2 0 1))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 2 1 0 2 1 1 0)))
       (.join 0 4)))))
   (.perm 5 6))

theorem pass110 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) 3 5) q110 = true := by
  decide +kernel

def q47 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 2 0 0 0))
         (.perm 3 5))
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
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 0 1 2 0 1 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 1 2 2 1 2)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 2 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 3 5)))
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
           (.color (v 0 1 0 1 2 2 2 1))
           (.join 0 6))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 2 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 1 2))
           (.join 0 6))
          (.cut 6 7
           (.color (v 0 1 0 1 2 2 1 2))
           (.join 0 6))))))
      (.perm 3 4))))
   (.perm 4 5))

theorem pass47 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q47 = true := by
  decide +kernel

def q64 : Tree 8 :=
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
                   (.either (v 1 1 0 1 0 0 2 2) (v 1 1 1 0 2 2 0 0))
                   (.color (v 0 0 0 0 1 2 1 2)))
                  (.focus (v 0 0 0 0 2 2 2 1)))
                 (.join 0 4))))
              (.perm 1 3))
             (.perm 1 3))
            (.perm 1 3))
           (.perm 1 3))
          (.perm 1 2))
         (.perm 1 2))
        (.perm 1 2))
       (.perm 1 2))
      (.perm 1 2))
     (.perm 4 7))
    (.perm 4 6))
   (.perm 4 5))

theorem pass64 : verify extra order (more (more (more Initial 0 1) 0 2) 0 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q64 = true := by
  decide +kernel

def q212 : Tree 8 :=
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
             (.either (v 1 1 0 1 0 0 2 2) (v 1 1 1 0 2 2 0 0))
             (.perm 6 7))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 1 1 0 1 0 0 2 2) (v 1 1 1 0 2 2 0 0))
             (.focus (v 0 0 0 0 2 1 2 1)))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.join 0 4))))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 5 7))
   (.perm 5 6))

theorem pass212 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q212 = true := by
  decide +kernel

def q78 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 2 3))
    (.perm 2 3))
   (.perm 2 3))

theorem pass78 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) q78 = true := by
  decide +kernel

def q30 : Tree 8 :=
  (.perm 4 6)

theorem pass30 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 1 6) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) q30 = true := by
  decide +kernel

def q43 : Tree 8 :=
  (.perm 3 4)

theorem pass43 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) q43 = true := by
  decide +kernel

def q57 : Tree 8 :=
  (.perm 6 7)

theorem pass57 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) q57 = true := by
  decide +kernel

def q71 : Tree 8 :=
  (.perm 1 2)

theorem pass71 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) q71 = true := by
  decide +kernel

def q92 : Tree 8 :=
  (.perm 5 6)

theorem pass92 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) q92 = true := by
  decide +kernel

def q115 : Tree 8 :=
  (.perm 1 2)

theorem pass115 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) q115 = true := by
  decide +kernel

def q136 : Tree 8 :=
  (.perm 6 7)

theorem pass136 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 7) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) q136 = true := by
  decide +kernel

def q149 : Tree 8 :=
  (.perm 4 7)

theorem pass149 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 0 7) (less (less (less Any 0 4) 0 5) 0 6) q149 = true := by
  decide +kernel

def q165 : Tree 8 :=
  (.perm 1 2)

theorem pass165 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) q165 = true := by
  decide +kernel

def q175 : Tree 8 :=
  (.perm 1 2)

theorem pass175 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 2 3) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) q175 = true := by
  decide +kernel

def q192 : Tree 8 :=
  (.perm 6 7)

theorem pass192 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) q192 = true := by
  decide +kernel

def q217 : Tree 8 :=
  (.big 2 3 4)

theorem pass217 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q217 = true := by
  decide +kernel

def q235 : Tree 8 :=
  (.big 2 3 4)

theorem pass235 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) q235 = true := by
  decide +kernel

def q255 : Tree 8 :=
  (.perm 3 4)

theorem pass255 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 2 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) 2 3) q255 = true := by
  decide +kernel

end Relative.Eight
