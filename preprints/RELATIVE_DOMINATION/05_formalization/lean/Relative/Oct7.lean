import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q160 : Tree 8 :=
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
            (.either (v 1 0 2 0 1 2 0 2) (v 1 2 1 1 0 0 2 0))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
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
            (.color (v 0 1 0 2 0 1 1 2))
            (.color (v 0 1 1 2 0 1 2 2)))
           (.cut 6 7
            (.color (v 0 1 0 2 0 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 1 2 0 0 1))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 2 2 1 0 2))
           (.cut 6 7
            (.color (v 0 1 0 0 2 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 2 1 0 0 1))
           (.join 0 5))))
        (.perm 3 4))
       (.perm 3 4)))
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
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 1 0 2 1 0 2))
           (.focus (v 2 0 0 1 2 0 1 0)))
          (.cut 5 7
           (.color (v 0 1 1 0 2 1 0 2))
           (.join 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.join 2 6))
           (.focus (v 2 0 0 2 1 0 1 0)))
          (.cut 5 7
           (.cut 6 7
            (.extra 7)
            (.big 6 0 2))
           (.join 0 5)))
         (.perm 3 4)))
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
            (.color (v 0 0 1 2 0 1 1 2))
            (.join 0 6))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 2 0 1 2 2))
           (.cut 6 7
            (.focus (v 2 0 0 1 2 0 1 0))
            (.join 0 7)))
          (.cut 5 7
           (.focus (v 2 0 0 2 1 0 0 1))
           (.join 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 0 2 0 1 1 2))
            (.join 2 6))
           (.focus (v 2 0 0 2 1 0 1 0)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 0 2 0 1 1 2))
            (.big 6 0 2))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.extra 26)
            (.join 2 6))
           (.cut 6 7
            (.focus (v 2 0 0 2 1 0 1 0))
            (.join 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.focus (v 2 0 0 2 1 0 0 1))
            (.big 6 0 2))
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
           (.cut 6 7
            (.color (v 0 1 0 2 0 2 1 2))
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
            (.color (v 0 1 0 2 0 2 1 2))
            (.join 0 7)))
          (.join 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 0 1 0 1 2 2))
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
         (.perm 2 4))
        (.perm 2 4)))
      (.perm 2 3))
     (.perm 2 3)))
   (.perm 1 3))

theorem pass160 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 2 7) q160 = true := by
  decide +kernel

def q154 : Tree 8 :=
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
             (.either (v 1 2 0 0 1 2 0 2) (v 1 1 2 1 0 0 2 0))
             (.join 0 7)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 3 4))
         (.perm 3 4))
        (.perm 2 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 1 0 1 2 0 0 1 2) (v 1 2 1 0 1 2 0 0))
            (.cut 6 7
             (.color (v 0 0 1 2 0 2 1 2))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 2 0 1 1 2))
             (.join 0 6))
            (.join 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 2 2 1 0 2))
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 1 2))
             (.join 0 7)))
           (.cut 5 7
            (.color (v 0 1 0 2 2 1 0 2))
            (.join 0 5))))
         (.perm 3 4))
        (.perm 2 4)))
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
          (.cut 5 6
           (.color (v 0 1 2 2 0 1 2 0))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 0 1 2 1 1 2))
             (.join 0 6))
            (.join 0 5))))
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
          (.perm 2 4)))
        (.perm 2 4))
       (.perm 2 3)))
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
            (.color (v 0 1 2 0 0 1 2 2))
            (.perm 6 7))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 2 0 0 1 1 2))
             (.join 0 6))
            (.join 0 5)))
          (.perm 3 4))
         (.perm 3 4))
        (.perm 2 4))
       (.perm 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 2 0 0 1 2 2))
            (.cut 6 7
             (.color (v 0 1 2 2 0 1 2 1))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 2 0 2 2 1))
             (.join 0 6))
            (.join 0 5)))
          (.cut 5 6
           (.color (v 0 1 2 2 0 1 2 0))
           (.cut 5 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.either (v 1 2 0 0 1 2 1 0) (v 1 0 2 1 0 0 1 2))
             (.join 1 6))
            (.cut 6 7
             (.color (v 0 0 0 1 1 2 1 2))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 0 1 0 2 2 2 1))
             (.big 6 0 1))
            (.join 0 5)))
          (.perm 3 4)))
        (.perm 2 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 2 0 1 2 2))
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
             (.color (v 0 1 0 2 2 1 2 0))
             (.join 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 2 2 0 1 0 2))
             (.big 6 0 1))
            (.join 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 0 2 2 1 0 2))
             (.join 1 6))
            (.perm 6 7))
           (.cut 5 7
            (.cut 6 7
             (.color (v 0 1 0 2 2 1 0 2))
             (.big 6 0 1))
            (.join 0 5)))))
        (.perm 2 4))))
     (.perm 2 3))
    (.perm 1 3)))

theorem pass154 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q154 = true := by
  decide +kernel

def q196 : Tree 8 :=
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
       (.perm 3 4))
      (.perm 3 4))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 2 0 1 1 2))
           (.perm 5 6))
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 2 0 1 1 2))
           (.perm 5 6))
          (.join 0 5)))
        (.join 1 7))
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
          (.cut 6 7
           (.color (v 0 1 2 0 0 1 1 2))
           (.color (v 0 1 2 1 0 1 2 2)))
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 1 0 2 0 0 1))
          (.join 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 2 1 2 0 1))
          (.cut 6 7
           (.color (v 0 1 2 0 2 0 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 0 2))
          (.join 0 5))))
       (.cut 4 7
        (.focus (v 0 0 0 2 1 2 1 0))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 2 0))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 1 0 2 0 0 1))
          (.join 0 5)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 2 2 2 0 1))
          (.join 1 5))
         (.join 2 5))
        (.perm 3 4))
       (.perm 3 4)))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.color (v 0 1 2 1 0 1 2 2)))
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 1 0 2 0 0 1))
          (.join 0 5)))
        (.join 1 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 0))
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 2 1))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 0 0 0 2 1 2 1 0))
          (.join 0 5)))
        (.join 1 7)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 2 0 0 1 2))
           (.color (v 0 0 0 0 1 1 2 2)))
          (.join 1 5))
         (.join 2 5))
        (.join 1 7))
       (.perm 3 4))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 0 2 2 1))
           (.perm 5 6))
          (.cut 6 7
           (.color (v 0 1 2 1 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 1 0 2 0 0 1))
          (.join 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 0 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 0 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 1 0 2 0 0 1))
          (.join 0 5))))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.focus (v 0 0 0 1 2 2 1 0))
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 1 2 2 1 0))
          (.join 1 5))
         (.join 2 5)))
       (.cut 4 7
        (.focus (v 0 0 0 2 1 2 1 0))
        (.perm 3 4))))
     (.join 0 3))))

theorem pass196 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) 2 6) 3 4) q196 = true := by
  decide +kernel

def q114 : Tree 8 :=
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
             (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
             (.cut 5 7
              (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
              (.join 0 5)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 1 2 0 1 2 2 0 0) (v 1 1 1 0 0 0 2 2))
              (.color (v 0 1 1 0 1 2 1 2)))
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
              (.join 1 5)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.either (v 0 1 1 2 1 2 0 0) (v 1 1 1 0 0 0 2 2))
              (.focus (v 0 0 0 0 2 1 2 1)))
             (.cut 5 7
              (.cut 6 7
               (.extra 7)
               (.join 0 6))
              (.join 1 5)))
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
              (.color (v 0 1 1 0 1 0 2 2))
              (.color (v 0 1 1 0 1 2 0 2)))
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
            (.big 4 0 3))))
         (.join 1 3))))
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
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 4))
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
              (.color (v 0 0 0 1 1 1 2 2))
              (.color (v 0 0 0 1 1 2 1 2)))
             (.focus (v 0 0 0 2 0 2 2 1)))
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 4))
         (.big 3 1 2)))))
     (.perm 1 2))
    (.perm 1 2))
   (.perm 1 2))

theorem pass114 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 4) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) q114 = true := by
  decide +kernel

def q182 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.focus (v 0 0 0 2 1 2 0 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 2 2))
         (.focus (v 2 0 1 0 2 0 1 0)))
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
         (.join 2 5))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.perm 3 4))
      (.perm 3 4)))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.color (v 0 1 2 1 0 1 2 2)))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 0 1 1 2))
          (.join 0 6))
         (.join 0 5)))
       (.focus (v 0 0 0 2 1 2 0 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 1 2 0 2 1))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.cut 5 7
         (.focus (v 0 0 0 1 2 0 2 1))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 1 2 0 2 1))
         (.join 2 7))
        (.cut 5 7
         (.focus (v 0 0 0 1 2 0 2 1))
         (.join 0 5)))))
     (.cut 4 6
      (.focus (v 0 0 0 1 2 2 0 1))
      (.perm 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.focus (v 0 0 0 2 1 0 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.join 0 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 2 0 1 0 2 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.join 0 5)))
       (.cut 5 6
        (.focus (v 0 0 0 2 1 0 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.big 6 0 1))
         (.join 0 5)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.big 5 0 2)))
       (.cut 5 6
        (.focus (v 0 0 0 2 1 2 0 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 0 6))
         (.big 5 0 2))))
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
       (.perm 3 4))))
    (.join 0 3)))

theorem pass182 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) q182 = true := by
  decide +kernel

def q184 : Tree 8 :=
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
           (.color (v 0 1 2 2 0 1 2 1))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 2 1))
           (.join 0 6))
          (.join 0 5)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.either (v 1 2 0 0 1 2 1 0) (v 1 0 2 1 0 0 1 2))
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.join 2 6))
        (.perm 3 4)))
      (.perm 3 4))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 2 0 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 2 0 1 1 2))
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
          (.color (v 0 1 2 1 0 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 2 1))
           (.join 0 6))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 0 0 1 2 1 2 0))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 1 0 1 0 2))
           (.join 0 6))
          (.join 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 2 1 2 2))
          (.perm 6 7))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 0 2))
           (.join 0 6))
          (.join 0 5)))))
      (.join 2 5))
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
         (.focus (v 0 0 0 2 1 0 2 1))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 0 1 2 1 1 2))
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
        (.cut 5 6
         (.focus (v 0 0 0 2 1 0 2 1))
         (.join 2 6))))
      (.join 2 5))
     (.join 0 3))))

theorem pass184 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 3 4) q184 = true := by
  decide +kernel

def q38 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 1 1 0 2 2))
         (.cut 5 7
          (.color (v 0 1 0 1 1 0 2 2))
          (.join 1 5)))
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
          (.color (v 0 1 0 1 1 0 2 2))
          (.focus (v 2 0 2 0 0 1 0 1)))
         (.cut 5 7
          (.color (v 0 1 0 1 1 0 2 2))
          (.join 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 2 0 1 2))
          (.focus (v 2 0 2 0 0 1 0 1)))
         (.cut 5 7
          (.focus (v 2 0 2 0 0 1 1 0))
          (.join 1 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 0 1 2 1 1 2 0 0) (v 1 1 0 1 0 0 2 2))
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 1 5)))
        (.perm 3 4)))
      (.perm 3 4))
     (.join 2 3)))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 2 0 2 0 0 1 0 1)))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.color (v 0 0 1 1 0 1 2 2))))
         (.cut 5 7
          (.color (v 0 1 0 1 1 0 2 2))
          (.join 1 5)))
        (.color (v 0 1 0 1 2 1 1 2)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 1 0 1 2 2))
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 1 5)))
        (.join 2 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 2 2 1 2))
           (.color (v 0 0 1 1 0 1 2 2))))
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
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 0 2))))

theorem pass38 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) q38 = true := by
  decide +kernel

def q201 : Tree 8 :=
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
           (.color (v 0 1 2 0 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.join 1 3))
    (.cut 3 7
     (.cut 4 5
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
          (.join 0 5)))
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 3 5))
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 0 5)))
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
          (.cut 6 7
           (.color (v 0 1 2 0 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 4 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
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
     (.join 1 3))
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
        (.join 1 4))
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
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass201 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 2 7) q201 = true := by
  decide +kernel

def q50 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 2 0 0 0 2 1))
          (.perm 3 5))
         (.perm 3 5))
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
           (.join 1 6))
          (.perm 4 5))
         (.perm 3 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 2 0 1 2))
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 0 1 0 2 2 1 2))
           (.join 0 7)))
         (.perm 3 5)))
       (.perm 3 4))
      (.perm 3 4)))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 2 0 0 0 2 1))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 1 2 0 1 2))
           (.join 1 6))
          (.color (v 0 1 0 1 2 2 1 2)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 2 0 0 0 2 1))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 1 6)))
         (.cut 5 7
          (.focus (v 0 0 2 0 0 0 2 1))
          (.perm 3 5)))
        (.perm 3 4)))
      (.perm 3 4))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 1 1 0 2))
           (.join 1 6))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 0 2))
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 1 0 1 2 2 1 2))
           (.join 0 7)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 1 0 1 2))
           (.join 1 6))
          (.color (v 0 1 0 2 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 0 1 1 2))
           (.big 6 0 1))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 0 2))
           (.join 1 6))
          (.cut 6 7
           (.color (v 0 1 0 1 2 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 2 1 1 2))
           (.big 6 0 1))
          (.cut 6 7
           (.color (v 0 1 0 1 2 2 1 2))
           (.big 6 0 1))))))
      (.perm 3 4))))
   (.perm 4 5))

theorem pass50 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 4) q50 = true := by
  decide +kernel

def q32 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 1 0 1 0 0 0 2 2) (v 0 1 0 1 1 2 0 2))
         (.cut 5 7
          (.either (v 1 0 1 0 0 0 2 2) (v 0 1 0 1 1 2 2 0))
          (.color (v 0 1 0 1 1 2 2 2))))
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
         (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
         (.cut 5 7
          (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 1 0 0 1 0 2 2) (v 1 1 1 2 0 2 0 0))
          (.color (v 0 1 0 2 1 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 0 1 0 1 2 2) (v 1 2 1 2 2 0 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.color (v 0 1 0 1 2 1 2 2))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 0 2 0 0))
         (.cut 5 7
          (.either (v 0 1 0 0 1 1 2 2) (v 1 2 1 2 0 2 0 0))
          (.join 0 5)))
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
          (.either (v 0 1 0 1 0 2 1 2) (v 1 2 1 2 2 0 0 0)))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 0 2 2 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.color (v 0 1 0 2 1 2 2 1)))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 1 0 1 2 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 0 0 1 1 2 2) (v 1 0 1 2 2 2 0 0))
          (.join 0 5)))
        (.cut 5 6
         (.color (v 0 1 0 1 2 2 1 2))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 1 0 1 2 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 0 5)))
        (.perm 3 4))))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.color (v 0 1 0 2 1 2 2 2))
        (.perm 5 7))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 1 2 2))
         (.cut 5 7
          (.color (v 0 1 0 2 1 1 2 2))
          (.join 0 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 2 1 1 2 2))
         (.focus (v 0 0 0 1 2 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 1 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 2 1 2 2 1)))))))))

theorem pass32 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q32 = true := by
  decide +kernel

def q195 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 2 0 1 1 2 0 0) (v 1 0 1 1 0 0 2 2))
          (.cut 6 7
           (.either (v 1 2 0 1 1 0 2 0) (v 1 0 1 1 0 2 0 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 0 5)))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.either (v 1 2 0 1 1 0 2 0) (v 1 0 1 0 1 2 0 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.join 1 4))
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
           (.join 0 6))
          (.join 0 5)))
        (.join 1 4)))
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
     (.join 1 3))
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
        (.join 1 4))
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
        (.join 1 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.join 1 5))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass195 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q195 = true := by
  decide +kernel

def q106 : Tree 8 :=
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
         (.color (v 0 0 0 1 0 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.focus (v 2 0 1 2 0 1 0 0))))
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
    (.perm 6 7))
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
        (.focus (v 0 0 0 2 1 0 2 1))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 1 1 2))
          (.join 1 6))
         (.join 1 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 2 6))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 2 0 2 2 1)))
       (.focus (v 2 0 1 2 0 1 0 0))))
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
         (.cut 6 7
          (.extra 7)
          (.join 2 6))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.join 0 4))))
    (.join 1 3)))

theorem pass106 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) q106 = true := by
  decide +kernel

def q124 : Tree 8 :=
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
       (.focus (v 0 0 0 2 1 2 0 1)))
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
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.perm 4 5))
        (.perm 4 5))
       (.join 2 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.join 2 3))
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
        (.focus (v 0 0 0 2 1 2 0 1))
        (.perm 4 5)))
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
          (.big 6 0 1))
         (.perm 4 5)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.perm 4 5))
        (.perm 4 5))
       (.join 2 4))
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
         (.perm 4 5)))
       (.big 4 0 2))))
    (.big 3 1 2)))

theorem pass124 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) 3 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q124 = true := by
  decide +kernel

def q36 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 1 1 0 2 2))
        (.cut 5 7
         (.color (v 0 1 0 1 1 0 2 2))
         (.join 1 5)))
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
         (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
         (.cut 6 7
          (.either (v 1 1 0 0 1 2 0 2) (v 1 1 1 2 0 0 2 0))
          (.color (v 0 1 0 2 1 0 2 2))))
        (.cut 5 7
         (.color (v 0 1 0 1 1 0 2 2))
         (.join 1 5)))
       (.cut 5 6
        (.color (v 0 1 0 2 1 0 2 1))
        (.cut 5 7
         (.color (v 0 1 0 1 2 0 1 2))
         (.join 1 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 1 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.focus (v 0 0 2 0 0 2 1 1))))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.perm 3 4)))
     (.perm 3 4))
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
        (.cut 5 7
         (.color (v 0 0 1 2 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 2 1))
          (.focus (v 0 2 0 1 2 0 1 1))))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 0 6))
         (.join 1 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 2 1 2 2))
         (.perm 6 7))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 1 2 0 1 2))
          (.join 0 6))
         (.join 1 5)))))
     (.perm 3 4))))

theorem pass36 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) 3 5) q36 = true := by
  decide +kernel

def q94 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.cut 6 7
           (.color (v 0 1 0 0 1 2 1 2))
           (.extra 24)))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.join 3 5)))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.cut 4 5
      (.cut 4 6
       (.focus (v 0 1 2 0 0 2 1 0))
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
           (.join 2 6))
          (.join 3 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.join 3 5)))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.join 3 5)))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass94 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 6) 2 7) q94 = true := by
  decide +kernel

def q74 : Tree 8 :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 0 0 1 1 2 2))
           (.perm 4 5))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.color (v 0 1 0 0 1 2 1 2)))
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 0 6))
            (.perm 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 2 1 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 1 2 2 1)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.color (v 0 1 0 0 1 1 2 2))
           (.perm 4 5))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 0 0 1 1 2 2))
            (.color (v 0 1 0 0 1 2 1 2)))
           (.focus (v 0 0 0 0 2 2 2 1)))
          (.join 0 4))))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 2 3))
   (.perm 6 7))

theorem pass74 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q74 = true := by
  decide +kernel

def q193 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.either (v 1 2 2 0 1 2 0 0) (v 1 0 1 1 0 0 2 2))
         (.cut 6 7
          (.either (v 1 2 2 0 1 0 2 0) (v 1 0 1 1 0 2 0 2))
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
          (.color (v 0 1 0 2 0 1 1 2))
          (.perm 5 6))
         (.cut 6 7
          (.color (v 0 1 1 2 0 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.perm 5 6))
         (.join 0 5)))
       (.join 1 7))
      (.perm 3 4))
     (.perm 3 4)))
   (.perm 5 6))

theorem pass193 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) 3 5) q193 = true := by
  decide +kernel

def q90 : Tree 8 :=
  (.cut 3 5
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
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.perm 0 4))
       (.perm 0 4))
      (.perm 0 4))
     (.perm 2 3))
    (.perm 2 3))
   (.perm 2 3))

theorem pass90 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) 2 6) 2 7) q90 = true := by
  decide +kernel

def q31 : Tree 8 :=
  (.perm 4 5)

theorem pass31 : verify extra order (more (more (more (more Initial 0 1) 0 2) 1 3) 1 5) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) q31 = true := by
  decide +kernel

def q45 : Tree 8 :=
  (.perm 5 7)

theorem pass45 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) q45 = true := by
  decide +kernel

def q58 : Tree 8 :=
  (.big 1 2 7)

theorem pass58 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) q58 = true := by
  decide +kernel

def q72 : Tree 8 :=
  (.perm 5 7)

theorem pass72 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) q72 = true := by
  decide +kernel

def q98 : Tree 8 :=
  (.big 1 2 3)

theorem pass98 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 1 7) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q98 = true := by
  decide +kernel

def q117 : Tree 8 :=
  (.perm 5 6)

theorem pass117 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) q117 = true := by
  decide +kernel

def q142 : Tree 8 :=
  (.perm 6 7)

theorem pass142 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) q142 = true := by
  decide +kernel

def q151 : Tree 8 :=
  (.perm 4 5)

theorem pass151 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 0 5) (less Any 0 4) q151 = true := by
  decide +kernel

def q167 : Tree 8 :=
  (.perm 2 4)

theorem pass167 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 4) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) q167 = true := by
  decide +kernel

def q177 : Tree 8 :=
  (.perm 5 6)

theorem pass177 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 6) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) q177 = true := by
  decide +kernel

def q207 : Tree 8 :=
  (.perm 1 2)

theorem pass207 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) q207 = true := by
  decide +kernel

def q222 : Tree 8 :=
  (.big 2 3 7)

theorem pass222 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) q222 = true := by
  decide +kernel

def q242 : Tree 8 :=
  (.big 2 3 5)

theorem pass242 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 6) 2 7) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) q242 = true := by
  decide +kernel

def q259 : Tree 8 :=
  (.perm 0 1)

theorem pass259 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 1 6) (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) q259 = true := by
  decide +kernel

end Relative.Eight
