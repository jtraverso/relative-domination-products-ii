import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q232 : Tree 8 :=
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
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 1 7))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 2 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.cut 6 7
          (.color (v 0 0 1 0 1 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.join 0 5)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 3)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 1 7))
         (.focus (v 0 0 2 0 1 1 2 1)))
        (.focus (v 0 0 2 0 1 2 2 1))))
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
       (.join 0 4))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 2 1))
          (.color (v 0 1 1 2 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.focus (v 2 0 0 1 2 0 0 1))
         (.join 0 5)))
       (.join 2 7))
      (.cut 4 7
       (.focus (v 0 2 2 1 0 2 0 1))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.focus (v 0 0 1 0 2 2 1 0))
       (.join 2 7))
      (.cut 4 7
       (.focus (v 0 0 1 0 2 2 1 0))
       (.join 0 4)))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.focus (v 2 0 0 1 2 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.focus (v 0 2 2 1 0 2 1 0)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.focus (v 2 0 0 1 2 0 1 0)))
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.join 0 5)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.join 3 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 3)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 1 7))
         (.join 3 5))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 0 6))
         (.big 5 0 3))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 0 2 0 2 1))
         (.join 3 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.big 5 0 3)))
       (.join 0 4))))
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
          (.color (v 0 1 2 1 0 2 2 1))
          (.join 0 6))
         (.join 0 5)))
       (.join 2 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 2 0 1 0 2))
          (.join 1 6))
         (.cut 6 7
          (.color (v 0 0 0 0 1 2 1 2))
          (.join 0 7)))
        (.join 3 6))
       (.join 1 4)))
     (.join 3 5))))

theorem pass232 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) 3 5) q232 = true := by
  decide +kernel

def q247 : Tree 8 :=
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
             (.color (v 0 1 0 1 0 1 2 2))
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
             (.color (v 0 1 0 1 0 1 2 2))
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
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 1 3))
    (.perm 6 7))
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
             (.cut 6 7
              (.color (v 0 1 2 2 0 1 2 1))
              (.join 0 7)))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 0 1 1 2 0 1 2))
              (.join 1 7))
             (.join 2 7))
            (.focus (v 0 0 0 0 1 2 2 1))))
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
             (.color (v 0 1 0 1 0 1 2 2))
             (.join 2 5))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.join 2 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 0 2 0 2 1))
             (.join 2 5))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.join 0 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.either (v 1 1 2 0 0 1 2 0) (v 1 0 1 2 1 0 0 2))
              (.color (v 0 1 1 2 0 1 2 2)))
             (.cut 6 7
              (.color (v 0 1 1 2 0 2 1 2))
              (.join 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 2 2 0 1 1 2))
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
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 0 1 2 2 0 1))
             (.join 2 5))
            (.join 3 5))
           (.join 2 4))
          (.join 3 4))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 0 1 0 1 2 2))
             (.focus (v 2 0 1 1 2 0 1 0)))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.focus (v 0 2 1 1 0 2 1 0)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 0 2 0 2 1))
             (.focus (v 2 0 1 1 2 0 1 0)))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.join 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 0 1 0 1 2 2))
             (.join 2 5))
            (.focus (v 0 0 0 0 0 2 2 1)))
           (.join 2 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 0 2 0 2 1))
             (.join 2 5))
            (.cut 5 7
             (.cut 6 7
              (.extra 7)
              (.big 6 0 1))
             (.join 0 5)))
           (.join 0 4))))
        (.perm 2 3)))
      (.perm 2 3))
     (.perm 1 3))
    (.big 2 4 5)))

theorem pass247 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 4) 2 5) q247 = true := by
  decide +kernel

def q44 : Tree 8 :=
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
             (.cut 5 6
              (.either (v 0 1 0 0 1 0 2 2) (v 1 0 1 1 0 2 0 2))
              (.cut 5 7
               (.either (v 0 1 0 0 1 0 2 2) (v 1 0 1 1 0 2 2 0))
               (.color (v 0 1 0 1 1 2 2 2))))
             (.perm 5 7))
            (.perm 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.color (v 0 1 0 0 1 1 2 2))
              (.cut 5 7
               (.color (v 0 1 0 0 1 1 2 2))
               (.color (v 0 1 0 1 1 2 2 2))))
             (.perm 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.either (v 1 1 0 1 0 0 2 2) (v 1 1 1 0 2 2 0 0))
               (.color (v 0 1 0 0 1 2 1 2)))
              (.cut 5 7
               (.cut 6 7
                (.extra 7)
                (.perm 5 6))
               (.color (v 0 1 0 1 1 2 2 2))))
             (.join 2 4))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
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
              (.color (v 0 0 1 1 0 1 2 2))
              (.cut 5 7
               (.color (v 0 0 1 1 0 1 2 2))
               (.join 1 5)))
             (.perm 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
               (.cut 6 7
                (.either (v 1 1 0 1 0 2 0 2) (v 1 1 1 0 2 0 2 0))
                (.focus (v 0 0 2 0 0 2 1 1))))
              (.cut 5 7
               (.color (v 0 0 1 1 0 1 2 2))
               (.join 1 5)))
             (.join 2 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.color (v 0 0 1 0 1 1 2 2))
              (.cut 5 7
               (.color (v 0 0 1 0 1 1 2 2))
               (.join 1 5)))
             (.perm 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.color (v 0 0 1 0 1 1 2 2))
               (.cut 6 7
                (.either (v 1 1 0 1 0 2 0 2) (v 1 1 1 0 2 0 2 0))
                (.color (v 0 0 1 0 1 1 2 2))))
              (.cut 5 7
               (.color (v 0 0 1 1 0 1 2 2))
               (.join 1 5)))
             (.join 2 4))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.perm 6 7))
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
               (.color (v 0 0 1 1 0 2 1 2)))
              (.focus (v 0 0 2 0 0 2 2 1)))
             (.join 2 4))
            (.perm 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.color (v 0 0 1 0 1 1 2 2))
               (.focus (v 0 0 2 0 0 1 2 1)))
              (.focus (v 0 0 2 0 0 2 2 1)))
             (.join 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.color (v 0 0 1 0 1 1 2 2))
               (.color (v 0 0 1 0 1 2 1 2)))
              (.focus (v 0 0 2 0 0 2 2 1)))
             (.join 2 4))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.big 2 1 4))))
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
              (.cut 5 7
               (.cut 6 7
                (.extra 7)
                (.perm 5 6))
               (.color (v 0 0 1 1 1 2 2 2))))
             (.perm 0 4))
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.perm 1 2))
     (.perm 1 2))
    (.perm 1 2)))

theorem pass44 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) q44 = true := by
  decide +kernel

def q215 : Tree 8 :=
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
         (.join 0 5)))
       (.cut 5 6
        (.focus (v 0 0 2 0 1 0 2 1))
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 3 6))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.focus (v 0 0 2 0 1 0 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.join 0 5)))))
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
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 1 0 2 1))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.big 5 0 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 3 6))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.color (v 0 0 1 1 0 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 2 1))
          (.join 0 6))
         (.join 0 5)))
       (.join 2 7))
      (.join 3 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 2 0 0 1 2))
          (.color (v 0 0 1 1 0 1 2 2)))
         (.join 2 5))
        (.join 3 5))
       (.join 2 7))
      (.join 3 6))))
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
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
         (.cut 6 7
          (.color (v 0 0 0 1 2 0 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.perm 5 6))
         (.join 0 5))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 0 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 1)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.focus (v 0 0 0 0 2 2 1 1)))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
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
    (.perm 2 3)))

theorem pass215 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 5) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) q215 = true := by
  decide +kernel

def q139 : Tree 8 :=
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
            (.either (v 0 0 1 0 1 0 2 2) (v 1 1 0 1 0 2 0 2))
            (.cut 5 7
             (.either (v 0 0 1 0 1 0 2 2) (v 1 1 0 1 0 2 2 0))
             (.color (v 0 0 1 0 1 2 2 2))))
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
             (.color (v 0 0 1 0 1 1 2 2))
             (.color (v 0 0 1 0 1 2 1 2)))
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
            (.either (v 1 0 2 1 2 1 0 0) (v 1 1 0 1 0 0 2 2))
            (.cut 5 7
             (.either (v 1 0 2 1 2 1 0 0) (v 1 1 0 1 0 0 2 2))
             (.join 2 5)))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.either (v 1 0 1 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
             (.focus (v 0 0 0 0 2 1 2 1)))
            (.cut 5 7
             (.cut 6 7
              (.extra 7)
              (.join 0 6))
             (.join 2 5)))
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
           (.join 0 4))))
        (.perm 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 0 1 0 1 2 2))
             (.color (v 0 0 1 0 1 2 0 2)))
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
             (.color (v 0 0 0 1 1 2 1 2)))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.join 0 4))))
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
           (.big 4 0 1))))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 5 7))
   (.perm 5 6))

theorem pass139 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) q139 = true := by
  decide +kernel

def q89 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 0 1 2 1 2 0 2)))
        (.cut 5 7
         (.color (v 0 1 1 0 1 0 2 2))
         (.join 2 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 2 1 2 0 1))
         (.cut 6 7
          (.color (v 0 1 0 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.focus (v 2 0 2 0 1 0 0 1))
         (.join 2 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.focus (v 2 0 0 2 0 1 0 1)))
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
         (.cut 6 7
          (.color (v 0 1 0 0 2 2 1 2))
          (.color (v 0 1 0 0 1 1 2 2))))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.big 5 0 2)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 0 2 2 1 2))
          (.color (v 0 1 0 0 1 1 2 2)))
         (.cut 6 7
          (.color (v 0 1 0 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 0 2 1 1 2))
          (.color (v 0 1 0 1 1 1 2 2)))
         (.big 5 0 2))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 6 7
          (.color (v 0 1 0 0 1 2 1 2))
          (.color (v 0 1 0 1 1 1 2 2))))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 2)))
       (.big 4 0 3))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 1 2 1 2 0 2))
        (.focus (v 0 2 0 1 0 2 2 1)))
       (.cut 5 6
        (.focus (v 0 1 2 0 2 0 1 0))
        (.focus (v 0 2 0 1 0 2 2 1))))
      (.join 3 4))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.focus (v 0 1 2 0 2 0 1 0))
        (.focus (v 0 2 0 1 0 2 2 1)))
       (.cut 5 6
        (.focus (v 0 1 2 0 2 0 1 0))
        (.focus (v 0 2 0 1 0 2 2 1))))
      (.join 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 1 0 0 1 2 1 2))
          (.extra 20)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 2 5)))
       (.join 3 4))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 1 0 1 0 2 1 2))
          (.color (v 0 1 0 1 1 1 2 2))))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 2 6))
         (.big 5 0 2)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 1 1 2 2))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.big 5 0 2)))
       (.big 4 0 3))))
    (.join 3 4)))

theorem pass89 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) q89 = true := by
  decide +kernel

def q37 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 1 1 0 1 2 2))
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.join 1 5)))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.focus (v 2 2 0 0 1 0 1 0)))
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.join 1 5)))
       (.color (v 0 1 0 1 2 1 2 2))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 1 0 1 1 2 2))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.big 5 0 1)))
       (.perm 3 4))
      (.perm 3 4)))
    (.perm 6 7))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.cut 6 7
          (.either (v 1 1 0 0 1 2 0 2) (v 1 1 1 2 0 0 2 0))
          (.color (v 0 0 1 1 0 1 2 2))))
        (.cut 5 7
         (.color (v 0 1 0 1 1 0 2 2))
         (.join 1 5)))
       (.color (v 0 1 0 1 2 1 1 2)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 1 0 1 2 2))
         (.focus (v 2 2 0 0 1 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.cut 5 6
        (.color (v 0 1 0 1 2 1 2 2))
        (.focus (v 0 0 0 2 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.color (v 0 1 0 2 1 1 2 2))))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.big 5 0 1)))
       (.cut 5 6
        (.color (v 0 1 0 2 1 1 2 1))
        (.focus (v 0 0 0 2 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.color (v 0 1 0 1 2 1 2 2))))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 1)))
       (.perm 3 4))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 2 1 0 2 2))
        (.cut 5 7
         (.color (v 0 1 0 2 1 0 2 2))
         (.join 1 5)))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 1 2 1 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 1 0 1 2))
          (.join 0 6))
         (.join 1 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 2 1 2 2))
         (.perm 6 7))
        (.focus (v 0 0 0 2 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 2 1 1 2 2))
        (.cut 5 7
         (.color (v 0 1 0 2 1 1 2 2))
         (.big 5 0 1)))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 2 1 1 2 2))
        (.focus (v 0 0 0 1 2 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 2 1 2 2))
         (.perm 6 7))
        (.focus (v 0 0 0 2 1 2 2 1))))))))

theorem pass37 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) q37 = true := by
  decide +kernel

def q96 : Tree 8 :=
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
            (.either (v 0 1 1 0 0 1 2 2) (v 1 2 2 1 2 0 0 0))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.either (v 0 1 1 0 2 0 1 2) (v 1 2 2 1 0 2 0 0))
             (.perm 5 6))
            (.cut 6 7
             (.color (v 0 1 1 0 2 2 1 2))
             (.join 0 7)))
           (.perm 4 5)))
         (.perm 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 1 0 2 2 1 2))
             (.color (v 0 1 1 0 1 1 2 2)))
            (.cut 6 7
             (.color (v 0 1 1 0 2 2 1 2))
             (.join 0 7)))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 1 1 2 2))
            (.color (v 0 1 1 0 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 4 6))
            (.perm 4 5)))
          (.big 4 0 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.color (v 0 0 1 2 1 0 0 2))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 1 2 0 1 0 2))
            (.cut 6 7
             (.color (v 0 0 1 2 0 0 1 2))
             (.join 0 7)))
           (.perm 4 5)))
         (.perm 5 6))
        (.focus (v 0 2 1 0 2 2 1 0))))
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
            (.color (v 0 1 1 0 0 1 2 2))
            (.cut 6 7
             (.color (v 0 1 1 0 0 2 1 2))
             (.extra 25)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 5 6))
            (.join 3 5)))
          (.perm 0 4))
         (.perm 0 4))
        (.perm 0 4))
       (.cut 4 5
        (.cut 4 6
         (.focus (v 0 2 1 0 0 2 1 0))
         (.perm 0 4))
        (.perm 0 4)))
      (.perm 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 3 6))
            (.perm 0 5))
           (.perm 0 5))
          (.perm 0 4))
         (.perm 0 4))
        (.perm 0 4))
       (.join 3 6))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.perm 0 6))
            (.perm 0 5))
           (.perm 0 5))
          (.perm 0 4))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 1 3)))))
   (.perm 1 2))

theorem pass96 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) q96 = true := by
  decide +kernel

def q4 : Tree 8 :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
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
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.perm 4 5))
           (.perm 4 5))
          (.cut 5 6
           (.either (v 0 0 1 2 1 0 2 1) (v 1 1 2 0 2 2 0 0))
           (.perm 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.color (v 0 0 1 2 2 1 2 1)))
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.perm 3 5)))
          (.perm 3 4)))
        (.perm 3 4))
       (.color (v 0 0 1 2 1 1 2 2))))
     (.perm 4 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
           (.cut 5 7
            (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
            (.color (v 0 0 1 1 1 2 2 2))))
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
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.color (v 0 0 1 2 2 1 2 1)))
           (.cut 5 7
            (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
            (.color (v 0 0 1 1 1 2 2 2))))
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 1 2 0 1 2) (v 1 1 2 2 0 2 0 0))
            (.color (v 0 0 1 1 2 2 1 2)))
           (.color (v 0 0 1 2 2 1 1 2))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 0 0 1 0 1 1 2 2) (v 1 1 2 2 2 0 0 0))
            (.color (v 0 0 1 2 2 1 2 1)))
           (.cut 5 7
            (.color (v 0 0 1 1 1 1 2 2))
            (.color (v 0 0 1 1 1 2 2 2))))
          (.perm 3 4)))
        (.perm 3 4))
       (.cut 4 5
        (.color (v 0 0 1 2 2 1 2 2))
        (.perm 3 4))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.either (v 0 0 1 1 1 0 2 2) (v 1 1 2 2 0 2 0 0))
           (.perm 4 5))
          (.perm 6 7))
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
           (.color (v 0 0 1 1 1 1 2 2))
           (.perm 2 5))
          (.perm 2 4))
         (.perm 2 4)))
       (.perm 2 3))
      (.perm 2 3))))
   (.perm 6 7))

theorem pass4 : verify extra order (more (more (more (more Initial 0 1) 2 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 2) 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) 1 6) 1 7) 2 6) q4 = true := by
  decide +kernel

def q187 : Tree 8 :=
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
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 3 4)))
      (.perm 3 4))
     (.join 1 3)))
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
          (.join 3 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
        (.cut 5 6
         (.focus (v 0 0 0 2 1 0 2 1))
         (.join 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.big 5 0 4)))
        (.join 1 4)))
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
          (.focus (v 0 0 0 2 2 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass187 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) q187 = true := by
  decide +kernel

def q87 : Tree 8 :=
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
              (.color (v 0 1 0 0 1 1 2 2))
              (.perm 4 5))
             (.perm 4 5))
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 0 0 2 1 1 2))
              (.cut 6 7
               (.color (v 0 1 0 0 2 2 1 2))
               (.join 0 7)))
             (.perm 4 5)))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 0 0 1 1 2 2))
              (.perm 4 5))
             (.perm 4 5))
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 0 0 2 1 1 2))
              (.cut 6 7
               (.color (v 0 1 0 0 2 2 1 2))
               (.join 0 7)))
             (.perm 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 0 0 1 1 2 2))
              (.color (v 0 1 0 0 1 2 1 2)))
             (.cut 5 7
              (.cut 6 7
               (.extra 7)
               (.perm 4 6))
              (.perm 4 5)))
            (.join 0 4))))
         (.perm 2 3))
        (.perm 2 3))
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
             (.cut 5 7
              (.cut 6 7
               (.either (v 0 1 2 0 0 1 1 2) (v 1 2 0 1 2 2 0 0))
               (.perm 4 6))
              (.perm 4 5))
             (.perm 4 5))
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 2 0 2 1 1 2))
              (.cut 6 7
               (.color (v 0 1 2 0 1 2 1 2))
               (.join 0 7)))
             (.perm 4 5)))
           (.perm 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.either (v 0 1 2 0 0 1 1 2) (v 1 2 0 1 2 2 0 0))
               (.color (v 0 1 2 0 1 1 2 2)))
              (.perm 4 5))
             (.perm 4 5))
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 1 2 0 2 1 1 2))
              (.cut 6 7
               (.either (v 0 1 2 0 0 2 1 2) (v 1 0 0 1 2 2 0 2))
               (.join 0 7)))
             (.perm 4 5)))
           (.cut 4 7
            (.focus (v 2 0 1 2 0 0 0 1))
            (.join 0 4))))
         (.join 1 7))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 4 6))
   (.perm 4 5))

theorem pass87 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 4) q87 = true := by
  decide +kernel

def q105 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
         (.perm 6 7))
        (.cut 5 7
         (.either (v 0 1 1 0 1 0 2 2) (v 1 0 2 1 0 2 2 0))
         (.color (v 0 1 1 0 1 2 2 2))))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 0 1 1 0 0 1 2 2) (v 1 2 0 1 2 0 2 0))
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
        (.color (v 0 1 0 0 1 1 2 2))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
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
         (.either (v 1 2 0 1 2 0 1 0) (v 1 0 1 0 0 1 2 2))
         (.color (v 0 1 2 0 1 2 0 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 0 2 0 1 2 1))))
       (.focus (v 0 0 0 2 1 0 2 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 2 6))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.focus (v 0 0 0 0 2 1 2 1))))
       (.focus (v 0 0 0 2 1 0 2 1))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 0 1 1 2 2))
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
         (.cut 6 7
          (.extra 7)
          (.join 2 6))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.focus (v 0 2 1 0 2 1 0 0))))

theorem pass105 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) 3 5) q105 = true := by
  decide +kernel

def q25 : Tree 8 :=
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
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.perm 4 5)))
       (.color (v 0 0 1 1 2 1 2 2))))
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
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.perm 4 5)))
       (.big 4 0 1))))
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
          (.color (v 0 0 0 1 2 1 1 2))
          (.color (v 0 0 1 1 2 1 2 2)))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.color (v 0 0 1 1 1 2 2 2))))
        (.perm 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.perm 4 5)))
       (.cut 5 6
        (.color (v 0 0 1 1 2 1 2 2))
        (.focus (v 0 0 0 2 1 2 2 1)))))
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
          (.color (v 0 0 0 1 2 2 1 2))
          (.color (v 0 1 0 1 1 0 2 2)))
         (.focus (v 0 0 0 2 1 1 2 1)))
        (.perm 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 1 2)))
        (.focus (v 0 0 0 2 2 2 2 1)))
       (.big 4 0 1))))
    (.big 3 0 2)))

theorem pass25 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) 3 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) q25 = true := by
  decide +kernel

def q214 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 2 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
         (.cut 6 7
          (.either (v 1 2 2 0 1 0 2 0) (v 1 1 0 1 0 2 0 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.perm 5 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.perm 5 6))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 2 0 1 2 2 1))))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 2 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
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
         (.color (v 0 0 1 0 1 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 2 1))
          (.perm 5 6))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 2 1))
          (.perm 5 6))
         (.join 0 5)))
       (.join 2 7))
      (.perm 5 6))
     (.cut 4 6
      (.cut 4 7
       (.focus (v 0 0 1 0 2 2 1 0))
       (.join 2 7))
      (.cut 4 7
       (.focus (v 0 0 2 0 1 2 1 0))
       (.join 0 4)))))
   (.perm 5 6))

theorem pass214 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) 3 4) 3 5) q214 = true := by
  decide +kernel

def q185 : Tree 8 :=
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
           (.join 0 6))
          (.join 0 5)))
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
          (.color (v 0 1 2 0 0 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 0 0 1 1 2))
           (.join 0 6))
          (.join 0 5)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 2 0))
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.join 2 6))
        (.perm 3 4)))
      (.perm 3 4))
     (.join 1 3)))
   (.join 2 3))

theorem pass185 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) 2 7) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q185 = true := by
  decide +kernel

def q226 : Tree 8 :=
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
             (.either (v 1 1 0 1 0 2 0 2) (v 1 1 1 0 2 0 2 0))
             (.join 0 7)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.join 1 4)))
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
             (.either (v 1 1 0 1 0 2 0 2) (v 1 1 1 0 2 0 2 0))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.join 0 5)))
          (.join 0 4))))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 2 3))
   (.perm 6 7))

theorem pass226 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q226 = true := by
  decide +kernel

def q28 : Tree 8 :=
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
               (.either (v 0 0 0 0 1 2 1 2) (v 1 2 1 2 0 0 0 0)))
              (.cut 5 7
               (.cut 6 7
                (.extra 7)
                (.perm 4 6))
               (.perm 4 5)))
             (.color (v 0 0 1 1 2 2 2 2)))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.perm 1 2))
     (.perm 1 2))
    (.perm 1 2))
   (.perm 1 2))

theorem pass28 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 2 3) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) q28 = true := by
  decide +kernel

def q237 : Tree 8 :=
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
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 1 4))
       (.perm 1 4)))
     (.perm 2 3))
    (.perm 2 3))
   (.perm 2 3))

theorem pass237 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) q237 = true := by
  decide +kernel

def q97 : Tree 8 :=
  (.perm 1 2)

theorem pass97 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) q97 = true := by
  decide +kernel

def q116 : Tree 8 :=
  (.perm 5 7)

theorem pass116 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) q116 = true := by
  decide +kernel

def q137 : Tree 8 :=
  (.big 1 3 7)

theorem pass137 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 6) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) q137 = true := by
  decide +kernel

def q150 : Tree 8 :=
  (.perm 4 6)

theorem pass150 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 0 6) (less (less Any 0 4) 0 5) q150 = true := by
  decide +kernel

def q166 : Tree 8 :=
  (.join 0 1)

theorem pass166 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q166 = true := by
  decide +kernel

def q176 : Tree 8 :=
  (.perm 5 7)

theorem pass176 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 7) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) q176 = true := by
  decide +kernel

def q198 : Tree 8 :=
  (.perm 5 6)

theorem pass198 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 6) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) q198 = true := by
  decide +kernel

def q221 : Tree 8 :=
  (.perm 6 7)

theorem pass221 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) q221 = true := by
  decide +kernel

def q238 : Tree 8 :=
  (.perm 6 7)

theorem pass238 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 6) q238 = true := by
  decide +kernel

def q258 : Tree 8 :=
  (.perm 0 1)

theorem pass258 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) q258 = true := by
  decide +kernel

end Relative.Eight
