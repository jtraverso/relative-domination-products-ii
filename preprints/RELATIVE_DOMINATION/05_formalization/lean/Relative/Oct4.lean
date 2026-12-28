import Relative.Eight
namespace Relative.Eight
open ShapeTree Three
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 6000000

def q239 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 1 2 1 2))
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
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 2 0 2 1 2 1)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 1 0 1 1 2 2))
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
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 2 0 2 1 2 1)))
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
         (.cut 6 7
          (.either (v 1 1 2 0 0 1 2 0) (v 1 0 1 2 1 0 0 2))
          (.color (v 0 1 0 2 0 1 2 2)))
         (.join 2 7))
        (.cut 5 7
         (.focus (v 2 0 2 1 2 0 0 1))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 2 0 1 2))
          (.join 1 7))
         (.join 2 7))
        (.cut 5 7
         (.focus (v 2 0 2 1 2 0 0 1))
         (.join 0 5))))
      (.cut 4 7
       (.focus (v 0 2 0 1 0 2 0 1))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.focus (v 0 0 1 0 2 2 1 0))
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 1 0 2 2 1 0))
         (.join 2 7))
        (.cut 5 7
         (.focus (v 0 0 1 0 2 2 1 0))
         (.join 0 5))))
      (.join 3 4))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.focus (v 2 0 2 1 2 0 1 0)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.focus (v 0 2 0 1 0 2 1 0)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 2 0 2 1 2 0 1 0)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 1 0 1 2 2))
         (.cut 6 7
          (.color (v 0 0 1 0 1 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 0 2 2 1)))
       (.join 3 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.cut 6 7
          (.color (v 0 0 1 0 1 2 1 2))
          (.join 0 7)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.big 6 0 1))
         (.join 0 5)))
       (.big 4 1 3))))
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 2 0 1 2 2))
         (.join 2 7))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 0 1 1 2))
          (.join 0 6))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 2 2 0 1 2 0))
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
          (.color (v 0 1 2 0 2 1 2 0))
          (.join 1 6))
         (.join 2 7))
        (.join 3 6))
       (.join 1 4)))
     (.join 3 4))))

theorem pass239 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 7) 3 4) 3 5) q239 = true := by
  decide +kernel

def q93 : Tree 8 :=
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
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 2 0 2 1 1 2))
          (.cut 6 7
           (.color (v 0 1 2 0 1 2 1 2))
           (.join 0 7)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 1 2 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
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
           (.color (v 0 1 2 0 2 1 1 2))
           (.join 0 6))
          (.cut 6 7
           (.color (v 0 1 2 0 1 2 1 2))
           (.join 0 6))))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 2 0 2 1 1 2))
          (.cut 6 7
           (.color (v 0 1 0 0 2 2 1 2))
           (.join 0 7)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 1 1 2 2))
          (.color (v 0 1 2 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.big 4 0 3))))
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.color (v 0 0 1 2 1 0 0 2))
        (.cut 5 6
         (.focus (v 0 2 0 1 0 0 2 1))
         (.perm 4 5)))
       (.focus (v 0 1 2 0 1 2 1 0)))
      (.focus (v 0 1 2 0 2 2 1 0))))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.perm 4 5))
         (.perm 4 5))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 0 2 1 1 2))
           (.join 2 6))
          (.cut 6 7
           (.extra 22)
           (.join 0 7)))
         (.perm 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.color (v 0 1 1 0 1 2 1 2)))
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.big 6 0 2))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 0 2 1 0 2))
           (.join 2 6))
          (.cut 6 7
           (.color (v 0 1 1 0 1 2 1 2))
           (.join 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 0 2 1 1 2))
           (.big 6 0 2))
          (.cut 6 7
           (.color (v 0 1 1 0 1 2 1 2))
           (.big 6 0 2))))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 2 6))
          (.perm 4 5))
         (.perm 4 5))
        (.join 3 4))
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
           (.big 6 0 2))
          (.perm 4 5)))
        (.big 4 0 3))))
     (.cut 4 5
      (.cut 4 6
       (.focus (v 0 2 1 0 2 1 0 0))
       (.cut 4 7
        (.cut 5 6
         (.focus (v 0 1 2 0 2 1 0 0))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 0 2 0 1 1 2))
           (.big 6 0 2))
          (.perm 4 5)))
        (.cut 5 6
         (.focus (v 0 1 2 0 2 1 0 0))
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 0 1 2 0 1 0 2))
           (.big 6 0 2))
          (.cut 6 7
           (.extra 23)
           (.big 6 0 2))))))
      (.join 3 4))))
   (.perm 4 5))

theorem pass93 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 6) 2 7) 3 4) q93 = true := by
  decide +kernel

def q125 : Tree 8 :=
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
            (.color (v 0 1 1 0 2 2 2 1))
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
          (.color (v 0 1 2 0 1 1 2 2))
          (.perm 4 5))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.color (v 0 1 2 0 1 1 2 2))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 1 0 2 2 2 1))
            (.join 0 6))
           (.perm 4 5)))
         (.join 0 4))))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 1 0 2))
            (.join 1 6))
           (.perm 4 5))
          (.perm 4 5))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 2 2 1 2))
            (.join 0 7)))
          (.perm 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 2 0 2 1))
            (.join 1 6))
           (.focus (v 0 0 0 0 2 1 2 1)))
          (.join 2 6))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 1 6))
           (.focus (v 0 0 0 0 2 1 2 1)))
          (.join 2 6))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 1 0 2))
            (.join 1 6))
           (.perm 4 5))
          (.perm 4 5))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 0 1 2 2 1 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 2 2 1 2))
            (.join 0 7)))
          (.perm 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 1 1 0 2))
            (.join 1 6))
           (.focus (v 0 0 0 0 2 1 2 1)))
          (.join 2 6))
         (.join 0 4))))
      (.join 1 3)))
    (.perm 4 5))
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.color (v 0 0 1 2 2 0 1 1))
         (.perm 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 0 1 2 2))
           (.color (v 0 0 0 1 1 2 0 2)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.join 0 6))
           (.focus (v 0 0 0 0 2 1 2 1))))
         (.join 1 4)))
       (.join 2 4))
      (.perm 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 2 0 2 1))
            (.join 1 6))
           (.color (v 0 0 0 1 1 2 0 2)))
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 0 1 1 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 1 2 0 2))
            (.join 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 1 2 0 2 1 0 2))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 0 2 1 2))
            (.join 0 7)))
          (.focus (v 0 0 0 0 1 2 2 1))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.color (v 0 0 1 2 2 0 2 1))
            (.join 1 6))
           (.cut 6 7
            (.color (v 0 0 0 1 1 2 1 2))
            (.join 1 6)))
          (.join 2 6))
         (.join 1 4)))
       (.join 2 4))
      (.join 1 3)))
    (.join 2 3)))

theorem pass125 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) q125 = true := by
  decide +kernel

def q100 : Tree 8 :=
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
                   (.cut 6 7
                    (.extra 7)
                    (.join 0 6))
                   (.perm 4 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.color (v 0 0 0 1 2 1 2 2))
                   (.perm 6 7))
                  (.focus (v 0 0 0 0 1 2 2 1)))))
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
                  (.focus (v 0 0 0 0 2 2 2 1)))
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
                 (.cut 5 6
                  (.cut 5 7
                   (.color (v 0 0 0 1 2 1 1 2))
                   (.cut 6 7
                    (.color (v 0 0 0 1 2 2 1 2))
                    (.join 0 7)))
                  (.perm 4 5)))
                (.perm 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.color (v 0 0 0 1 1 1 2 2))
                   (.perm 4 5))
                  (.perm 4 5))
                 (.cut 5 6
                  (.cut 5 7
                   (.color (v 0 0 0 1 2 1 1 2))
                   (.focus (v 0 0 0 2 1 1 2 1)))
                  (.perm 4 5)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.color (v 0 0 0 1 1 1 2 2))
                   (.color (v 0 0 0 1 1 2 1 2)))
                  (.focus (v 0 0 0 2 2 2 2 1)))
                 (.join 0 4))))
              (.big 3 1 2)))))
          (.perm 1 2))
         (.perm 1 2))
        (.perm 1 2))
       (.perm 1 2))
      (.perm 1 2))
     (.perm 4 7))
    (.perm 4 6))
   (.perm 4 5))

theorem pass100 : verify extra order (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 4) q100 = true := by
  decide +kernel

def q84 : Tree 8 :=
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
            (.perm 4 5))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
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
            (.color (v 0 0 1 0 1 1 2 2))
            (.perm 4 5))
           (.perm 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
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
             (.color (v 0 0 1 0 1 1 2 2))
             (.perm 4 5))
            (.perm 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 0 1 2 1 0 2 1))
              (.color (v 0 0 1 2 0 1 2 2)))
             (.cut 6 7
              (.color (v 0 0 1 2 0 1 2 1))
              (.join 0 7)))
            (.perm 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
             (.color (v 0 1 1 0 1 2 1 2)))
            (.cut 5 7
             (.cut 6 7
              (.extra 7)
              (.join 0 6))
             (.perm 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.color (v 0 1 1 0 2 1 0 2))
              (.color (v 0 0 1 2 0 1 2 2)))
             (.focus (v 0 0 0 0 2 1 2 1)))
            (.focus (v 0 0 0 0 1 2 2 1)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
             (.perm 4 5))
            (.perm 4 5))
           (.join 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
             (.join 3 5))
            (.focus (v 0 0 0 0 2 2 2 1)))
           (.big 4 0 3))))
        (.focus (v 0 2 1 0 2 1 0 0))))
      (.perm 4 5))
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
             (.color (v 0 0 1 0 1 1 2 2))
             (.join 3 5))
            (.cut 5 7
             (.color (v 0 0 1 0 1 1 2 2))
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
            (.color (v 0 0 0 1 1 1 2 2))
            (.perm 0 5))
           (.perm 0 4))
          (.perm 0 4))
         (.perm 0 4))
        (.perm 1 3))
       (.perm 1 3))))
    (.perm 1 2))
   (.perm 1 2))

theorem pass84 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) q84 = true := by
  decide +kernel

def q123 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 0 0 1 1 2 0 2)))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 0 0 1 1 2 2 2))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 2 2 0 1 2))
          (.color (v 0 1 2 0 0 1 2 2)))
         (.focus (v 0 0 0 2 2 1 0 1)))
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
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 2 2 1 0 1)))
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.join 0 5)))
       (.join 2 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 0 0 1 1 1 2 2))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.cut 4 5
     (.focus (v 0 2 1 0 0 2 1 0))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 1 0 2 1 1 0 2))
          (.join 1 7))
         (.focus (v 0 0 0 2 2 1 0 1)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 1 7))
         (.join 0 5)))
       (.join 2 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 1 7))
         (.focus (v 0 0 0 0 2 1 2 1)))
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 2 1))
          (.join 0 6))
         (.join 0 5)))
       (.big 4 0 2)))))
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.color (v 0 0 0 1 1 2 0 2)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 1 6))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 1 1 2 0 1 2))
          (.join 1 6))
         (.focus (v 0 0 0 2 2 1 0 1)))
        (.focus (v 0 0 0 0 1 2 2 1))))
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
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.big 6 0 1))))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.focus (v 0 0 0 2 2 1 0 1)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.join 0 5)))
       (.join 2 4))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 2 0 1 2 0 0 1 0)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.join 1 3)))

theorem pass123 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) 3 5) q123 = true := by
  decide +kernel

def q200 : Tree 8 :=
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
         (.color (v 0 0 0 1 2 1 0 2))
         (.cut 6 7
          (.color (v 0 1 1 0 2 0 1 2))
          (.join 0 7)))
        (.join 4 5)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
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
          (.color (v 0 1 0 2 0 1 1 2))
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
          (.color (v 0 1 1 2 0 0 1 2))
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
         (.color (v 0 1 1 0 0 1 2 2))
         (.cut 6 7
          (.color (v 0 1 2 1 0 2 1 2))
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
          (.big 6 0 2))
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
    (.join 0 3)))

theorem pass200 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 3 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) q200 = true := by
  decide +kernel

def q179 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.either (v 1 2 0 1 1 2 0 0) (v 1 0 1 1 0 0 2 2))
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
           (.color (v 0 0 0 1 1 2 1 2))
           (.join 0 7)))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.focus (v 0 0 0 2 1 0 2 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.focus (v 0 0 0 2 2 1 2 1)))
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
           (.join 0 6))
          (.join 0 5)))
        (.cut 5 6
         (.focus (v 0 0 0 2 1 0 2 1))
         (.focus (v 0 0 0 2 1 2 2 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.cut 5 7
          (.focus (v 0 0 0 2 2 0 2 1))
          (.join 0 5)))
        (.join 1 4)))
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
          (.focus (v 0 0 0 2 2 0 2 1))
          (.focus (v 0 0 0 2 2 1 2 1)))
         (.focus (v 0 0 0 2 2 2 2 1)))
        (.perm 3 4))))
     (.big 3 1 2))))

theorem pass179 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) q179 = true := by
  decide +kernel

def q112 : Tree 8 :=
  (.cut 3 5
   (.cut 3 6
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 1 1 0 0 1 2 2))
          (.color (v 0 0 0 1 1 2 0 2)))
         (.cut 5 7
          (.color (v 0 0 0 1 1 0 2 2))
          (.color (v 0 0 0 1 1 2 2 2))))
        (.join 2 4))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.cut 6 7
           (.color (v 0 1 1 0 0 2 1 2))
           (.color (v 0 0 0 1 1 0 2 2))))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 0 5)))
        (.join 2 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 0 2 1 2 1)))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.big 4 0 2))))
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
          (.cut 6 7
           (.either (v 1 0 2 1 1 0 2 0) (v 1 1 0 0 1 2 0 2))
           (.color (v 0 0 0 1 1 0 2 2))))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 1 5)))
        (.join 2 4))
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
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 2 5))
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.big 5 0 1)))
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
          (.color (v 0 0 0 1 1 1 2 2))
          (.focus (v 0 0 0 2 0 1 2 1)))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 2 4))
       (.perm 5 6))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.join 2 5))
         (.focus (v 0 0 0 2 0 2 2 1)))
        (.join 2 4))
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
        (.big 4 0 2))))
     (.big 3 1 2))))

theorem pass112 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) q112 = true := by
  decide +kernel

def q91 : Tree 8 :=
  (.cut 3 4
   (.cut 3 5
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.color (v 0 1 2 0 1 2 1 2)))
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.color (v 0 1 1 0 1 2 2 2))))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 7)))
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.cut 6 7
            (.color (v 0 1 2 0 1 2 1 2))
            (.join 0 7)))))
        (.perm 5 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.color (v 0 1 2 0 1 2 1 2)))
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.join 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.cut 6 7
            (.either (v 0 1 2 0 2 0 1 2) (v 1 0 0 1 2 2 0 2))
            (.join 0 7)))
          (.cut 5 7
           (.color (v 0 1 2 0 2 1 1 2))
           (.join 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.either (v 0 1 2 0 1 0 1 2) (v 1 2 0 1 2 2 0 0))
            (.perm 5 6))
           (.color (v 0 1 2 0 1 2 1 2)))
          (.cut 5 7
           (.focus (v 2 0 1 2 0 0 0 1))
           (.join 0 5)))
         (.big 4 0 3))))
      (.join 1 7))
     (.perm 5 6))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.focus (v 0 1 0 2 0 2 1 0))
        (.focus (v 0 2 1 0 2 0 2 1)))
       (.cut 4 6
        (.focus (v 0 1 0 2 0 2 1 0))
        (.cut 4 7
         (.cut 5 6
          (.focus (v 0 2 1 0 2 0 2 1))
          (.join 2 5))
         (.big 4 0 3))))
      (.join 1 7))
     (.cut 3 7
      (.cut 4 5
       (.focus (v 0 2 0 1 0 2 1 0))
       (.cut 4 6
        (.focus (v 0 1 0 2 0 2 1 0))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.color (v 0 0 1 2 0 2 0 1))
           (.cut 6 7
            (.color (v 0 0 1 2 0 0 2 1))
            (.extra 21)))
          (.join 2 5))
         (.big 4 0 3))))
      (.join 1 7))))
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
            (.color (v 0 0 0 1 1 2 2 2))))
          (.focus (v 0 2 1 0 0 2 2 1)))
         (.perm 0 4))
        (.perm 0 4))
       (.perm 0 4))
      (.join 1 7))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass91 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) 2 6) q91 = true := by
  decide +kernel

def q119 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.color (v 0 1 0 0 1 1 2 2))
        (.cut 5 7
         (.color (v 0 1 0 0 1 1 2 2))
         (.color (v 0 0 0 1 1 2 2 2))))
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
         (.focus (v 0 0 0 0 2 1 2 1))))
       (.join 1 4)))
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
         (.color (v 0 1 0 0 1 2 1 2)))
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
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 1 6)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 1 2 1 2))
          (.join 1 6))))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.either (v 1 1 0 0 2 1 0 2) (v 1 1 1 2 0 0 2 0))
          (.join 1 6))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 0 7)))
        (.focus (v 0 0 0 0 1 2 2 1))))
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
         (.focus (v 0 0 0 2 2 1 2 1))))
       (.join 1 4)))
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 1 6)))
        (.cut 5 7
         (.focus (v 0 0 0 2 0 0 2 1))
         (.join 0 5)))
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.color (v 0 0 0 1 2 2 1 2))
          (.join 1 6))
         (.focus (v 0 0 0 2 1 1 2 1)))
        (.focus (v 0 0 0 0 1 2 2 1))))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
         (.focus (v 0 0 0 2 2 1 2 1)))
        (.focus (v 0 0 0 0 2 2 2 1)))
       (.big 4 0 2))))
    (.join 1 3)))

theorem pass119 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) 2 7) 3 5) q119 = true := by
  decide +kernel

def q244 : Tree 8 :=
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
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.color (v 0 1 1 0 2 1 0 2))
           (.join 1 7))
          (.join 3 5))
         (.join 4 5)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.extra 7)
           (.join 1 6))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 1 4))
       (.perm 1 4)))
     (.big 3 2 5)))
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
          (.focus (v 0 0 0 0 2 0 2 1))
          (.join 4 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.big 4 1 5)))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 0 1 1 1 2 2))
          (.perm 0 5))
         (.perm 0 5))
        (.perm 1 4))
       (.perm 1 4)))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass244 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 6) 2 7) q244 = true := by
  decide +kernel

def q140 : Tree 8 :=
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
          (.cut 6 7
           (.extra 7)
           (.join 0 6))
          (.perm 4 5)))
        (.cut 5 6
         (.cut 5 7
          (.color (v 0 0 1 0 2 1 2 2))
          (.perm 6 7))
         (.focus (v 0 0 0 0 1 2 2 1)))))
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
        (.focus (v 0 0 2 0 1 2 0 1)))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.color (v 0 0 1 0 1 2 1 2)))
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.perm 4 5)))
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
          (.perm 4 5))
         (.perm 4 5))
        (.join 3 4))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 2 2 2 1)))
        (.join 0 4))))
     (.join 2 3)))
   (.perm 4 5))

theorem pass140 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) 3 4) q140 = true := by
  decide +kernel

def q199 : Tree 8 :=
  (.cut 3 6
   (.cut 3 7
    (.cut 4 5
     (.cut 4 6
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.color (v 0 1 1 0 0 1 2 2))
         (.cut 6 7
          (.either (v 1 2 2 0 1 0 2 0) (v 1 0 1 1 0 2 0 2))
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
          (.color (v 0 1 1 2 0 2 1 2))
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
         (.color (v 0 1 1 0 0 1 2 2))
         (.focus (v 2 0 0 1 2 0 1 0)))
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 0 6))
         (.join 0 5)))
       (.focus (v 0 0 0 2 1 0 2 1)))
      (.cut 4 7
       (.cut 5 6
        (.cut 5 7
         (.cut 6 7
          (.extra 7)
          (.join 1 6))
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
          (.either (v 0 1 1 2 0 1 0 2) (v 1 2 0 0 1 2 2 0))
          (.join 0 6))
         (.join 0 5)))
       (.join 1 7))
      (.focus (v 0 0 0 1 2 0 2 1)))
     (.perm 3 4))))

theorem pass199 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) 3 5) q199 = true := by
  decide +kernel

def q257 : Tree 8 :=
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
              (.color (v 0 0 0 1 0 1 2 2))
              (.perm 6 7))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.perm 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.focus (v 0 0 0 0 2 0 2 1))
              (.join 4 5))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.big 4 3 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.color (v 0 0 0 0 1 1 2 2))
              (.perm 6 7))
             (.focus (v 0 0 0 0 0 2 2 1)))
            (.perm 3 4))
           (.perm 3 4)))
         (.perm 6 7))
        (.big 3 4 7)))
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
            (.perm 0 4))
           (.perm 0 4))
          (.perm 0 4))
         (.perm 0 3))
        (.perm 0 3))
       (.perm 0 3)))
     (.perm 0 2))
    (.perm 0 2))
   (.perm 0 2))

theorem pass257 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 2 3) 2 4) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) 1 6) 1 7) q257 = true := by
  decide +kernel

def q220 : Tree 8 :=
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
        (.perm 1 4))
       (.perm 1 4))
      (.perm 1 4))
     (.perm 6 7))
    (.cut 3 7
     (.cut 4 5
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.focus (v 0 0 0 2 0 0 2 1))
          (.join 3 5))
         (.focus (v 0 0 0 0 0 2 2 1)))
        (.perm 1 4))
       (.perm 1 4))
      (.perm 1 4))
     (.big 3 2 5)))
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
        (.perm 1 4))
       (.perm 1 4))
      (.perm 1 4))
     (.perm 2 3))
    (.perm 2 3)))

theorem pass220 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) 2 7) q220 = true := by
  decide +kernel

def q138 : Tree 8 :=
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
         (.perm 2 3))
        (.perm 2 3))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 4 7))
    (.perm 4 6))
   (.perm 4 5))

theorem pass138 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q138 = true := by
  decide +kernel

def q153 : Tree 8 :=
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
            (.perm 6 7))
           (.focus (v 0 0 0 0 0 2 2 1)))
          (.perm 2 4))
         (.perm 2 4))
        (.perm 2 4))
       (.perm 2 3))
      (.perm 2 3))
     (.perm 2 3))
    (.perm 1 3))
   (.perm 6 7))

theorem pass153 : verify extra order (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q153 = true := by
  decide +kernel

def q55 : Tree 8 :=
  (.perm 3 4)

theorem pass55 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) q55 = true := by
  decide +kernel

def q68 : Tree 8 :=
  (.perm 2 3)

theorem pass68 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) q68 = true := by
  decide +kernel

def q86 : Tree 8 :=
  (.perm 6 7)

theorem pass86 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) q86 = true := by
  decide +kernel

def q113 : Tree 8 :=
  (.big 2 3 4)

theorem pass113 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q113 = true := by
  decide +kernel

def q135 : Tree 8 :=
  (.perm 1 2)

theorem pass135 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) q135 = true := by
  decide +kernel

def q148 : Tree 8 :=
  (.perm 0 1)

theorem pass148 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) 1 4) (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) q148 = true := by
  decide +kernel

def q164 : Tree 8 :=
  (.perm 1 2)

theorem pass164 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 7) 2 3) q164 = true := by
  decide +kernel

def q174 : Tree 8 :=
  (.perm 1 2)

theorem pass174 : verify extra order (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 2 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) 1 6) 1 7) 2 3) q174 = true := by
  decide +kernel

def q191 : Tree 8 :=
  (.perm 1 2)

theorem pass191 : verify extra order (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) q191 = true := by
  decide +kernel

def q216 : Tree 8 :=
  (.perm 2 3)

theorem pass216 : verify extra order (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) q216 = true := by
  decide +kernel

def q234 : Tree 8 :=
  (.perm 2 3)

theorem pass234 : verify extra order (more (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) 2 6) 3 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 7) q234 = true := by
  decide +kernel

def q251 : Tree 8 :=
  (.big 1 4 7)

theorem pass251 : verify extra order (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 6) (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) q251 = true := by
  decide +kernel

end Relative.Eight
