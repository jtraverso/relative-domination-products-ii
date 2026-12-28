import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q77 : Tree 8 :=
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
          (.color (v 0 1 1 0 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 2 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.focus (v 0 0 0 0 2 1 2 1))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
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
          (.color (v 0 1 2 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 3))))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.cut 6 7
           (.either (v 1 1 0 2 1 0 2 0) (v 1 1 1 0 0 2 0 2))
           (.color (v 0 0 1 0 1 2 2 2))))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 0 1 0 1 2 2 2))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 2 0 2 1 0 2))
          (.cut 6 7
           (.color (v 0 1 0 2 0 1 2 1))
           (.join 0 7)))
         (.focus (v 0 0 0 0 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 0 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.focus (v 0 0 0 0 2 1 2 1))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 2 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 2 0 2 1 0 0 1 0)))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.join 0 5)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 1 1 0 1 2 1 2)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 3))))
     (.focus (v 0 1 2 0 2 1 0 0))))
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.color (v 0 1 0 0 1 1 2 2))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.join 2 5)))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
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
          (.big 5 0 2)))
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
          (.color (v 0 1 0 0 1 1 2 2))
          (.cut 6 7
           (.either (v 1 1 0 2 1 0 2 0) (v 1 1 1 0 0 2 0 2))
           (.extra 16)))
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.join 2 5)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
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
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.cut 6 7
           (.color (v 0 1 0 2 0 1 2 1))
           (.color (v 0 1 0 1 1 1 2 2))))
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.big 5 0 2)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 3))))
     (.join 3 4))))

theorem pass77 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) q77 = true := by
  decide +kernel

def q56 : Tree 8 :=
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
              (.color (v 0 1 0 0 1 1 2 2))
              (.perm 4 5))
             (.perm 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.color (v 0 1 0 0 1 1 2 2))
               (.color (v 0 1 0 0 1 2 1 2)))
              (.cut 5 7
               (.color (v 0 1 0 1 1 1 2 2))
               (.perm 4 5)))
             (.color (v 0 1 0 1 2 1 2 2))))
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
               (.color (v 0 1 0 1 1 1 2 2))
               (.perm 4 5)))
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
               (.focus (v 0 0 2 0 0 0 2 1))
               (.perm 4 5))
              (.perm 4 5))
             (.focus (v 0 2 0 0 1 2 0 1)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.color (v 0 1 0 0 1 2 1 2)))
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.perm 4 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.color (v 0 0 1 1 2 0 1 2))
                (.join 1 6))
               (.focus (v 0 2 0 0 2 1 0 1)))
              (.cut 5 7
               (.cut 6 7
                (.color (v 0 1 0 0 2 1 1 2))
                (.join 1 6))
               (.cut 6 7
                (.color (v 0 1 0 0 1 2 1 2))
                (.join 1 6))))))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.perm 4 5))
              (.perm 4 5))
             (.join 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.join 2 5))
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.perm 4 5)))
             (.join 2 4))))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.join 1 2)))
    (.perm 4 5))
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
              (.color (v 0 1 0 0 1 1 2 2))
              (.cut 5 7
               (.color (v 0 1 0 0 1 1 2 2))
               (.join 2 5)))
             (.perm 0 4))
            (.perm 0 4))
           (.perm 0 4))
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
               (.focus (v 0 0 2 0 0 0 2 1))
               (.join 2 5))
              (.cut 5 7
               (.focus (v 0 0 2 0 0 0 2 1))
               (.join 2 5)))
             (.perm 0 4))
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.big 2 1 5)))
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
              (.color (v 0 0 1 0 1 1 2 2))
              (.perm 0 5))
             (.perm 0 4))
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 3))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3))
      (.perm 1 2))
     (.perm 1 2))))

theorem pass56 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) q56 = true := by
  decide +kernel

def q127 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
         (.cut 5 7
          (.either (v 0 1 1 0 1 0 2 2) (v 1 2 0 1 2 2 0 0))
          (.color (v 0 1 1 0 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 2 0 2 1 2 1)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.focus (v 0 0 0 0 2 1 2 1))))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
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
          (.color (v 0 1 0 0 1 1 2 2))
          (.color (v 0 1 2 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 3))))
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
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 1 0 2 1))
           (.join 1 6))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 0 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.color (v 0 1 1 0 1 2 1 2)))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 2 0 2 1 0 2))
           (.join 1 6))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 1 2 2 1)))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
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
          (.color (v 0 1 0 0 1 1 2 2))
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
          (.big 5 0 2)))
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
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 3 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 3))))
     (.join 1 3))))

theorem pass127 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) 2 7) 3 4) q127 = true := by
  decide +kernel

def q134 : Tree 8 :=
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
            (.color (v 0 1 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 1 0 1 1 2 2))
             (.color (v 0 1 2 0 1 2 1 2)))
            (.cut 5 7
             (.cut 6 7
              (.extra 7)
              (.join 0 6))
             (.perm 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 1 0 2 1 2 2))
             (.perm 6 7))
            (.focus (v 0 0 0 0 1 2 2 1)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.color (v 0 1 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 1 1 0 1 1 2 2))
             (.color (v 0 1 2 0 1 2 1 2)))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.big 4 0 3))))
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
           (.focus (v 0 2 2 0 1 2 0 1)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 2 0 0 2 1))
             (.color (v 0 1 1 0 1 2 1 2)))
            (.cut 5 7
             (.focus (v 0 0 0 2 0 0 2 1))
             (.perm 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 1 0 2 1 0 2))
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
           (.join 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.focus (v 0 0 0 2 0 0 2 1))
             (.join 3 5))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.big 4 0 3))))
        (.join 1 3)))
      (.perm 4 5))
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
             (.join 3 5)))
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
             (.join 3 5))
            (.cut 5 7
             (.focus (v 0 0 0 2 0 0 2 1))
             (.join 3 5)))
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
            (.perm 0 5))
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
             (.perm 0 5))
            (.perm 0 5))
           (.perm 0 4))
          (.perm 0 4))
         (.perm 0 4))
        (.big 3 1 2)))))
    (.perm 1 2))
   (.perm 1 2))

theorem pass134 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) q134 = true := by
  decide +kernel

def q205 : Tree 8 :=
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
           (.either (v 0 1 1 2 0 0 1 2) (v 1 2 2 0 1 2 0 0))
           (.perm 5 6))
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 2 0 0 1 2 0 0 1))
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
          (.color (v 0 0 1 1 0 1 2 2))
          (.cut 6 7
           (.color (v 0 1 1 2 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.big 5 0 4)))
        (.focus (v 0 1 1 2 0 2 1 0)))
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
           (.color (v 0 1 1 2 0 1 1 2))
           (.join 0 6))
          (.big 5 0 4)))
        (.join 1 7))
       (.join 3 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 2 2 1 0 0 2 1))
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
          (.color (v 0 1 1 1 0 1 2 2))
          (.cut 6 7
           (.color (v 0 1 1 1 0 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.perm 5 6))
          (.big 5 0 4)))
        (.focus (v 0 2 2 1 0 2 1 0)))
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
        (.perm 3 4))))
     (.join 0 3))))

theorem pass205 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 7) 3 4) q205 = true := by
  decide +kernel

def q213 : Tree 8 :=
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
            (.either (v 1 2 2 0 1 2 0 0) (v 1 1 0 1 0 0 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.either (v 1 0 2 1 1 2 0 0) (v 1 1 0 1 0 0 2 2))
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
          (.join 0 4))))
       (.perm 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 0 1 2 2))
            (.cut 6 7
             (.color (v 0 1 2 1 0 2 1 2))
             (.join 0 7)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.focus (v 0 0 0 2 1 0 2 1)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 2 6))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.focus (v 0 0 0 2 1 0 2 1))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 1 1 0 0 1 2 2))
            (.join 3 5))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.focus (v 0 0 2 0 1 2 0 1)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.extra 7)
             (.join 2 6))
            (.join 3 5))
           (.focus (v 0 0 0 0 2 2 2 1)))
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
            (.color (v 0 0 1 1 0 1 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 0 1 2 2))
            (.focus (v 0 0 0 0 2 1 2 1)))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.cut 5 6
           (.cut 5 7
            (.color (v 0 0 0 1 2 1 2 2))
            (.perm 6 7))
           (.focus (v 0 0 0 0 1 2 2 1)))))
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
          (.join 0 4))))
       (.perm 2 3))
      (.perm 2 3)))
    (.perm 2 3))
   (.perm 6 7))

theorem pass213 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q213 = true := by
  decide +kernel

def q69 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.color (v 0 1 2 0 1 2 2 2))
         (.perm 5 7))
        (.perm 5 6))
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
            (.either (v 0 1 2 0 1 0 1 2) (v 1 0 0 1 2 2 2 0))
            (.perm 5 6))
           (.join 0 5)))
         (.join 0 4))))
      (.perm 5 7))
     (.perm 5 6))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 0 2 2))
          (.cut 5 7
           (.color (v 0 1 2 0 1 0 2 2))
           (.join 1 5)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 0 2 1 2 0 0))
          (.cut 5 7
           (.color (v 0 1 0 2 1 2 0 0))
           (.join 1 5)))
         (.focus (v 2 0 2 1 0 1 0 0))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 0 2 2))
          (.cut 5 7
           (.color (v 0 1 2 0 1 0 2 2))
           (.big 5 0 1)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 0 1 2))
            (.focus (v 0 0 1 2 0 2 1 1)))
           (.cut 6 7
            (.extra 15)
            (.focus (v 0 0 1 2 0 2 1 1))))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 0 1 2))
            (.join 0 6))
           (.big 5 0 1)))
         (.join 0 4))))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 0 2 2))
          (.focus (v 0 0 1 2 0 2 2 1)))
         (.cut 5 6
          (.color (v 0 1 0 2 1 0 2 0))
          (.focus (v 0 0 1 2 0 2 2 1))))
        (.perm 5 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 0 2 2))
          (.focus (v 0 0 1 2 0 2 2 1)))
         (.cut 5 6
          (.color (v 0 1 0 2 1 0 2 0))
          (.focus (v 0 0 1 2 0 2 2 1))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 0 0 2))
            (.perm 5 6))
           (.focus (v 0 0 1 2 0 1 2 1)))
          (.focus (v 0 0 1 2 0 2 2 1)))
         (.join 0 4))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 0 2 1 0 2 2))
           (.perm 6 7))
          (.focus (v 0 0 2 1 0 2 2 1)))
         (.perm 5 7))
        (.perm 5 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 0 2 1 0 2 2))
           (.perm 6 7))
          (.focus (v 0 0 2 1 0 2 2 1)))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 0 2 1 0 0 2))
            (.perm 5 6))
           (.focus (v 0 0 2 1 0 1 2 1)))
          (.focus (v 0 0 2 1 0 2 2 1)))
         (.join 0 4)))))))
   (.perm 2 3))

theorem pass69 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q69 = true := by
  decide +kernel

def q183 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.focus (v 2 0 1 2 2 0 1 0)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 3 4))
       (.perm 3 4))
      (.perm 3 4))
     (.focus (v 0 2 1 0 0 2 1 0)))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.focus (v 2 0 1 2 2 0 1 0)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.focus (v 2 0 1 2 2 0 1 0)))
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
          (.cut 6 7
           (.color (v 0 1 1 0 0 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 2 0 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.join 1 4)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 2 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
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
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.join 0 5)))
        (.focus (v 0 2 1 0 0 2 1 0)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.cut 6 7
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 0 5)))
        (.join 1 4)))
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
        (.join 2 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 2 5))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.big 6 0 1))
          (.big 5 0 2)))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass183 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q183 = true := by
  decide +kernel

def q24 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 0 1 0 1 1 2 2))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 2 2))))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 0 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 1 1 0 2 2))
         (.color (v 0 0 1 1 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 2 1 2 2))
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
         (.join 1 5)))
       (.perm 6 7))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.color (v 0 0 1 0 1 2 1 2)))
        (.cut 5 7
         (.color (v 0 1 0 1 1 0 2 2))
         (.join 1 5)))
       (.big 4 0 1))))
    (.perm 6 7))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.focus (v 2 0 2 0 0 1 0 1)))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 1 2 0 1 2))
          (.color (v 0 0 1 0 2 1 2 2)))
         (.focus (v 2 0 2 0 0 1 0 1)))
        (.cut 5 7
         (.color (v 0 0 1 1 1 2 2 1))
         (.color (v 0 0 1 1 1 2 2 2)))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.focus (v 0 0 0 2 2 1 2 1))))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 2 1 2 2))
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 0 2 1 1 2))
          (.join 0 6))
         (.focus (v 0 0 0 2 2 1 2 1))))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.focus (v 2 0 2 0 0 1 0 1)))
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.join 1 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.color (v 0 1 0 1 1 0 2 2)))
         (.focus (v 0 0 0 2 1 1 2 1)))
        (.cut 5 7
         (.color (v 0 0 1 1 1 2 2 1))
         (.join 1 5))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
         (.color (v 0 0 1 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 1 5)))
       (.big 4 0 1))))
    (.join 2 3)))

theorem pass24 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) 3 5) q24 = true := by
  decide +kernel

def q241 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 2 0 1 2))
           (.join 1 7))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.join 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.focus (v 0 0 2 0 0 1 2 1)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 1 4))
       (.perm 1 4)))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 2 0 1 2))
           (.color (v 0 1 0 0 0 1 2 2)))
          (.join 2 7))
         (.join 3 6))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 2 0 1 2))
           (.join 1 7))
          (.join 2 7))
         (.join 3 6)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 1 0 1 2))
           (.join 1 6))
          (.join 2 7))
         (.join 3 6))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 1 1 0 2))
           (.color (v 0 0 0 0 1 1 2 2)))
          (.join 2 7))
         (.join 3 6))
        (.perm 1 4))
       (.perm 1 4))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 0 0 0 1 2 2))
          (.focus (v 2 0 2 1 2 0 1 0)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 1 2 0 1 2))
           (.join 1 7))
          (.focus (v 2 0 2 1 2 0 1 0)))
         (.join 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 0 1 1 2 2))
          (.cut 6 7
           (.color (v 0 0 0 1 0 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 1 4))
       (.perm 1 4)))
     (.perm 2 3)))
   (.perm 2 3))

theorem pass241 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 6) 3 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 7) q241 = true := by
  decide +kernel

def q131 : Tree 8 :=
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
         (.color (v 0 1 1 0 1 0 2 2))
         (.join 1 5)))
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 2 1 0 2))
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
         (.join 1 5)))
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
          (.color (v 0 1 1 0 2 0 1 2))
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
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.join 2 5))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.join 1 5)))
       (.join 3 4)))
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
         (.big 5 0 2)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.join 2 5))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 3))))
    (.join 1 3)))

theorem pass131 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) 3 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) q131 = true := by
  decide +kernel

def q118 : Tree 8 :=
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
          (.color (v 0 1 1 0 2 1 2 2))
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
           (.either (v 1 1 0 0 2 1 0 2) (v 1 1 1 2 0 0 2 0))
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
          (.focus (v 0 0 0 2 0 0 2 1))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.join 1 3)))
   (.perm 4 5))

theorem pass118 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 4) q118 = true := by
  decide +kernel

def q52 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 4 5))
        (.perm 4 5))
       (.focus (v 0 2 0 2 1 2 0 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 4 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 1 2 1 0 2))
          (.join 1 6))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 1 2 1 1 2))
          (.join 1 6))
         (.cut 6 7
          (.color (v 0 1 0 1 1 2 1 2))
          (.join 1 6))))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 3 5))
        (.perm 3 5))
       (.perm 3 4))
      (.perm 3 4)))
    (.join 2 3))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 4 5))
        (.perm 4 5))
       (.color (v 0 1 0 1 2 1 1 2)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 4 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 1 2 1 0 2))
          (.join 1 6))
         (.color (v 0 1 0 1 1 2 1 2)))
        (.focus (v 0 0 0 2 1 2 2 1)))))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.perm 4 5))
        (.perm 4 5))
       (.join 2 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 2 0 0 0 2 1))
         (.join 2 5))
        (.focus (v 0 0 0 2 2 2 2 1)))
       (.perm 3 4))))
    (.big 3 0 2)))

theorem pass52 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 6) 3 4) 3 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q52 = true := by
  decide +kernel

def q33 : Tree 8 :=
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
         (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.perm 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 1 0 2 1 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 2 1 2 0 2 0 0))
          (.color (v 0 1 0 1 1 2 2 2))))
        (.color (v 0 1 0 1 2 1 2 2))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 2 2 0 0))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 2 2 0 0))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 1 0 1 1 2 1 2)))
         (.cut 5 7
          (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 2 2 0 0))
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
          (.either (v 0 1 0 1 1 0 2 2) (v 1 0 1 2 2 2 0 0))
          (.join 0 5)))
        (.cut 5 6
         (.color (v 0 1 0 1 2 2 1 2))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.color (v 0 1 0 1 1 2 1 2)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 0 2))))

theorem pass33 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q33 = true := by
  decide +kernel

def q202 : Tree 8 :=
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
       (.focus (v 0 2 2 0 1 2 0 1)))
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

theorem pass202 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 3 4) 3 5) q202 = true := by
  decide +kernel

def q223 : Tree 8 :=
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
             (.join 0 4))))
          (.perm 1 3))
         (.perm 1 3))
        (.perm 1 3))
       (.perm 1 3))
      (.perm 1 2))
     (.perm 1 2))
    (.perm 1 2))
   (.perm 1 2))

theorem pass223 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) q223 = true := by
  decide +kernel

def q152 : Tree 8 :=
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
                (.cut 5 6
                 (.cut 5 7
                  (.extra 5)
                  (.perm 6 7))
                 (.focus (v 0 0 0 0 0 2 2 1)))
                (.perm 1 4))
               (.perm 1 4))
              (.perm 1 4))
             (.perm 1 3))
            (.perm 1 3))
           (.perm 1 3))
          (.perm 1 3))
         (.perm 1 2))
        (.perm 1 2))
       (.perm 1 2))
      (.perm 1 2))
     (.perm 1 2))
    (.perm 5 7))
   (.perm 5 6))

theorem pass152 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) q152 = true := by
  decide +kernel

def q0 : Tree 8 :=
  (.cut 0 2
   (.cut 0 3
    (.cut 0 4
     (.cut 0 5
      (.cut 0 6
       (.cut 0 7
        (.extra 0)
        (.perm 1 7))
       (.perm 1 6))
      (.perm 1 5))
     (.perm 1 4))
    (.perm 1 3))
   (.perm 1 2))

theorem pass0 : verify extra order Initial (less Any 0 1) q0 = true := by
  decide +kernel

def q15 : Tree 8 :=
  (.perm 2 4)

theorem pass15 : verify extra order (more (more Initial 0 1) 0 4) (less (less Any 0 2) 0 3) q15 = true := by
  decide +kernel

def q22 : Tree 8 :=
  (.perm 5 6)

theorem pass22 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) q22 = true := by
  decide +kernel

def q35 : Tree 8 :=
  (.perm 5 6)

theorem pass35 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q35 = true := by
  decide +kernel

def q49 : Tree 8 :=
  (.perm 6 7)

theorem pass49 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q49 = true := by
  decide +kernel

def q61 : Tree 8 :=
  (.perm 3 6)

theorem pass61 : verify extra order (more (more (more Initial 0 1) 0 2) 0 6) (less (less (less Any 0 3) 0 4) 0 5) q61 = true := by
  decide +kernel

def q76 : Tree 8 :=
  (.perm 4 5)

theorem pass76 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) q76 = true := by
  decide +kernel

def q103 : Tree 8 :=
  (.perm 5 7)

theorem pass103 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q103 = true := by
  decide +kernel

def q126 : Tree 8 :=
  (.perm 4 5)

theorem pass126 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) q126 = true := by
  decide +kernel

def q145 : Tree 8 :=
  (.perm 0 1)

theorem pass145 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) q145 = true := by
  decide +kernel

def q157 : Tree 8 :=
  (.perm 1 2)

theorem pass157 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) 1 7) q157 = true := by
  decide +kernel

def q171 : Tree 8 :=
  (.perm 1 2)

theorem pass171 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 2 7) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q171 = true := by
  decide +kernel

def q188 : Tree 8 :=
  (.perm 1 2)

theorem pass188 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 6) q188 = true := by
  decide +kernel

def q209 : Tree 8 :=
  (.perm 1 2)

theorem pass209 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 3) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) q209 = true := by
  decide +kernel

def q225 : Tree 8 :=
  (.perm 5 6)

theorem pass225 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 6) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) q225 = true := by
  decide +kernel

def q246 : Tree 8 :=
  (.big 2 3 7)

theorem pass246 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) q246 = true := by
  decide +kernel

def q261 : Tree 8 :=
  (.perm 5 7)

theorem pass261 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 7) (less (less Any 0 5) 0 6) q261 = true := by
  decide +kernel

end Relative.Eight
