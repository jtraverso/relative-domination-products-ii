import Relative.DuoBranch
namespace Relative.Packets.Duo
open ShapeTree
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option Elab.async false

def q0 : Node :=
  (.cut 0 2
   (.cut 0 3
    (.cut 0 4
     (.cut 0 5
      (.cut 0 6
       (.cut 0 7
        (.closed 0)
        (.swap 1 7))
       (.swap 1 6))
      (.swap 1 5))
     (.swap 1 4))
    (.swap 1 3))
   (.swap 1 2))

theorem pass0 : Duo.check Initial (less Any 0 1) q0 = true := by
  decide +kernel

def q1 : Node :=
  (.cut 0 3
   (.cut 0 4
    (.cut 0 5
     (.cut 0 6
      (.cut 0 7
       (.cut 1 2
        (.cut 1 3
         (.cut 1 4
          (.cut 1 5
           (.cut 1 6
            (.cut 1 7
             (.closed 0)
             (.swap 0 1))
            (.swap 0 1))
           (.swap 0 1))
          (.swap 0 1))
         (.swap 0 1))
        (.swap 0 1))
       (.swap 2 7))
      (.swap 2 6))
     (.swap 2 5))
    (.swap 2 4))
   (.swap 2 3))

theorem pass1 : Duo.check (more Initial 0 1) (less Any 0 2) q1 = true := by
  decide +kernel

def q2 : Node :=
  (.cut 1 4
   (.cut 1 5
    (.cut 1 6
     (.cut 1 7
      (.cut 2 3
       (.cut 2 4
        (.cut 2 5
         (.cut 2 6
          (.cut 2 7
           (.closed 0)
           (.swap 1 2))
          (.swap 1 2))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 3 7))
     (.swap 3 6))
    (.swap 3 5))
   (.swap 3 4))

theorem pass2 : Duo.check (more (more Initial 0 1) 0 2) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q2 = true := by
  decide +kernel

def q3 : Node :=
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
            (.closed 4)
            (.swap 5 7))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.closed 4)
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 4)
               (.swap 5 6))
              (.cut 6 7
               (.found 0)
               (.better (Eight.v 4 5 6 7 0 1 2 3))))
             (.cut 5 7
              (.cut 6 7
               (.closed 4)
               (.closed 6))
              (.closed 5)))
            (.closed 4))))
         (.swap 4 7))
        (.swap 4 6))
       (.swap 4 5))
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.closed 5)
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 5)
               (.closed 6))
              (.closed 5)))
            (.swap 5 7))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.cut 6 7
               (.force 6 7 5 5)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.better (Eight.v 1 0 3 2 4 5 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.force 5 7 6 6))
              (.three 1 5 2 0 5 3 0 4 7)))
            (.pair 0 4))))
         (.swap 5 7))
        (.swap 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 3 3)
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.better (Eight.v 1 0 3 2 4 5 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 6 7 4 4)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.three 1 6 2 0 6 3 0 4 5))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.three 1 6 2 0 6 3 0 5 4))))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.better (Eight.v 1 0 3 2 4 5 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 2 0 6 3 0 4 7))
              (.pair 0 5)))
            (.pair 0 4))))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 3 3)
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 6 3 3)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.three 1 7 2 0 7 3 0 3 7)))
             (.swap 4 5)))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 6 3 3)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.three 1 7 2 0 7 3 0 4 6)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.three 0 6 5 0 5 6 0 3 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 0 4))))
         (.big 3 0 2)))))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass3 : Duo.check (more (more (more Initial 0 1) 0 2) 1 3) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q3 = true := by
  decide +kernel

def q4 : Node :=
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
             (.closed 5)
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 5)
              (.closed 6))
             (.closed 5)))
           (.swap 5 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.three 1 5 2 0 5 3 1 4 7)))
           (.pair 1 4))))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 5 4 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.found 1)
              .cycle))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.three 2 5 1 1 6 2 0 6 3))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.three 3 4 0 1 6 2 0 6 3))
             (.three 3 4 0 2 5 1 0 5 4)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 3 0 5 7))
             (.pair 0 5)))
           (.pair 1 4))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.three 2 5 1 0 5 4 2 3 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.three 3 4 0 1 7 2 0 7 3)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.three 3 4 0 2 6 1 0 6 4))
             (.three 3 4 0 2 5 1 0 5 4))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 4 0 5 7))
             (.pair 0 5)))
           (.three 3 4 0 1 4 6 2 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.three 0 6 5 0 5 6 1 4 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))))
        (.pair 2 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.closed 5)
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 5)
              (.closed 6))
             (.closed 5)))
           (.swap 5 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.three 1 5 2 0 5 3 0 4 7)))
           (.big 4 0 1))))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 2 5 1 1 6 2 0 6 3))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.three 3 4 0 1 6 2 0 6 3))
             (.three 3 4 0 2 5 1 0 5 4)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 3 0 4 7))
             (.pair 0 5)))
           (.big 4 0 1))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.three 2 5 1 0 5 4 0 3 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 3 4 0 1 7 2 0 7 3)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 3 4 0 2 6 1 0 6 4))
             (.three 3 4 0 2 5 1 0 5 4))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 4 0 3 7))
             (.pair 0 5)))
           (.three 3 4 0 0 4 6 0 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 0 6 5 0 5 6 0 3 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 1))))
        (.big 3 0 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass4 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) q4 = true := by
  decide +kernel

def q5 : Node :=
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
             (.force 4 5 2 2)
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 6 2 0 6 3 1 4 5))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 6 2 0 6 3 1 5 4))))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 3 1 4 7))
             (.pair 1 5)))
           (.pair 1 4))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 4 5 2 2)
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 6 1 1 7 2 0 7 3)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 2 3 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 6 1 0 6 5 2 3 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 6 1 0 6 5 2 3 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 6 1 1 7 2 0 7 3)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.pair 0 6))
             (.three 1 5 4 1 4 5 0 6 7)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.three 3 5 0 1 5 6 2 3 7))
            (.swap 4 5))
           (.three 3 4 0 1 4 6 2 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 1 4 7))
             (.three 3 5 0 1 5 6 1 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.pair 1 4))))
        (.pair 2 3)))
      (.swap 4 5))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 5 0 1 6 2 0 6 3))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 4 1 1 6 2 0 6 3))
             (.three 3 5 0 2 4 1 1 5 4)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.pair 1 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 3 0 4 7))
             (.pair 1 5)))
           (.big 4 0 1))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 5 0 2 6 1 2 3 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 4 2 3 7))
             (.three 3 5 0 1 5 4 2 3 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 5 0 2 6 1 1 7 2)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 6 1 0 6 4 2 3 7))
             (.three 3 5 0 1 5 4 2 3 7))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 2 3 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 5 0 2 6 1 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 3 5 0 1 5 4 0 6 7)))
           (.three 2 4 1 0 4 5 2 3 7)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.three 3 5 0 1 5 6 2 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 4 1 5 7))
             (.pair 1 5)))
           (.three 3 4 0 0 4 6 2 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 0 4 7))
             (.three 3 5 0 1 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.big 4 0 1))))
        (.pair 2 3)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.three 3 5 0 2 5 1 0 5 4)))
           (.three 3 4 0 2 4 1 0 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 3 0 4 7))
             (.big 5 0 1)))
           (.big 4 0 1))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 4 0 2 6 1 0 3 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 4 0 2 6 1 1 7 2)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 0 3 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 5 0 2 6 1 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 3 5 0 2 5 1 0 5 4)))
           (.three 3 4 0 2 4 1 0 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.three 3 5 0 0 5 6 0 3 7))
            (.swap 4 5))
           (.three 3 4 0 0 4 6 0 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 0 3 7))
             (.three 3 5 0 0 5 6 0 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 1)))
           (.big 4 0 1))))
        (.big 3 0 2)))))
    (.swap 6 7))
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
             (.force 4 5 2 2)
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 7 2 0 7 3 1 2 7)))
            (.swap 4 5)))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 7 2 0 7 3 1 4 6)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 6 5 1 5 6 1 2 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5)))
           (.pair 1 4))))
        (.pair 2 3))
       (.swap 4 6))
      (.swap 4 5))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.three 3 5 0 1 5 4 1 2 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 2 4 1 1 7 2 0 7 3)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 6 0 2 4 1 1 6 4))
             (.three 3 5 0 2 4 1 1 5 4))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.better (Eight.v 0 2 1 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 1 6 4 1 2 7))
             (.pair 1 5)))
           (.three 2 4 1 0 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 1 6 5 1 5 6 0 4 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5)))
           (.big 4 0 1))))
        (.pair 2 3))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 6 0 2 4 1 1 2 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 6 0 2 4 1 1 7 2)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 1 6 5 1 2 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.three 3 6 0 2 5 1 1 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 3 5 0 2 5 1 0 5 4)))
           (.three 3 4 0 2 4 1 0 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
             (.three 2 5 1 0 5 6 1 2 7))
            (.swap 4 5))
           (.three 2 4 1 0 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 1 6 5 0 4 7))
             (.three 2 5 1 0 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 1)))
           (.big 4 0 1))))
        (.pair 2 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 2 6 1 0 3 7))
             (.three 3 5 0 2 5 1 0 3 7))
            (.swap 4 5))
           (.three 3 4 0 2 4 1 0 3 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 2 6 1 0 3 7))
             (.three 3 5 0 2 5 1 0 5 6))
            (.swap 4 5))
           (.three 3 4 0 2 4 1 0 4 6))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 0 2 6 1 0 6 5))
             (.three 3 5 0 2 5 1 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.big 5 0 1)))
           (.big 4 0 1))))
        (.big 3 0 2)))))
    (.big 2 1 3)))

theorem pass5 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) q5 = true := by
  decide +kernel

def q6 : Node :=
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
             (.closed 4)
             (.swap 5 7))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.closed 4)
               (.swap 4 5))
              (.swap 4 5))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 4)
                (.swap 5 6))
               (.cut 6 7
                (.found 2)
                (.found 3)))
              (.cut 5 7
               (.cut 6 7
                (.closed 4)
                (.closed 6))
               (.closed 5)))
             (.closed 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 1 2))
     (.swap 1 2))
    (.swap 1 2))
   (.swap 1 2))

theorem pass6 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 2 3) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) q6 = true := by
  decide +kernel

def q7 : Node :=
  (.swap 4 7)

theorem pass7 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 7) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) q7 = true := by
  decide +kernel

def q8 : Node :=
  (.swap 4 6)

theorem pass8 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 6) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) q8 = true := by
  decide +kernel

def q9 : Node :=
  (.swap 4 5)

theorem pass9 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 5) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) q9 = true := by
  decide +kernel

def q10 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 1 1)
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 5 2 0 6 3 0 5 4))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.three 1 5 2 0 6 3 0 5 4))))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.swap 3 4))
          (.swap 3 4)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 5 2 0 7 3 0 5 4)))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 4 0 5 7))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 5 7 6))
              (.three 1 7 2 0 7 3 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 6 2 0 6 4 0 5 7))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 7 2 0 6 5 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 3 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.force 5 6 3 3)
            (.cut 5 7
             (.force 5 7 3 3)
             (.cut 6 7
              (.force 6 7 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.swap 5 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.three 1 3 2 0 3 4 0 5 6))
            (.three 1 3 2 0 3 4 0 5 7))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 3 2 0 3 4 0 6 5))
             (.three 1 3 2 0 3 4 0 5 6))
            (.three 1 3 2 0 3 4 0 5 7))
           (.three 1 3 2 0 4 3 0 3 4)))))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.closed 5)
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 5)
              (.closed 6))
             (.closed 5)))
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 4 5 3 3)
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 5 2 0 6 3 0 5 4))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.three 1 6 2 0 6 3 0 4 5))
             (.three 1 5 2 0 5 4 0 4 5)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.swap 3 4))
          (.swap 3 4)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 4 5 3 3)
             (.cut 6 7
              (.force 4 6 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.force 4 5 3 3)
             (.three 1 5 2 0 5 4 0 3 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 7 2 0 7 3 0 3 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 6 2 0 6 4 0 3 7))
             (.three 1 5 2 0 5 4 0 3 7))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.force 4 6 3 3)
              (.three 1 7 2 0 5 6 0 3 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 4 0 3 7))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 5 7 6))
              (.three 1 7 2 0 7 3 0 4 6)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 6 2 0 6 4 0 4 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.three 1 7 2 0 6 5 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.big 3 0 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass10 : Duo.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q10 = true := by
  decide +kernel

def q11 : Node :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 3 4 1 1)
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.three 1 7 2 0 7 3 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 1 6 2 0 6 4 1 5 7))
            (.pair 1 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 6 1 1 7 2 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.swap 3 4)))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 1 6 2 0 6 4 1 5 7))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 6 1 2 3 4 0 6 5))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 6 1 1 7 2 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 6 1 2 4 3 2 3 4))
            (.three 2 4 3 2 3 4 0 7 6))
           (.three 2 4 3 2 3 4 0 6 7))))
        (.swap 3 4))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 4 5 0 1 7 2 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 3 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 4 5 0 2 4 3 1 5 6))
           (.three 4 5 0 2 4 3 1 5 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.big 5 0 1)))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 1 7 2 0 7 3 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 4 5 0 1 6 2 0 6 4))
            (.pair 1 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 4 5 0 2 6 1 1 7 2)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 4 5 0 2 6 1 2 4 3))
            (.three 4 5 0 2 4 3 1 5 6))
           (.three 4 5 0 2 4 3 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 3 5 0 1 7 2 0 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 0 5 7))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.three 3 5 0 1 7 2 0 7 3)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 4 5 0 1 6 2 0 6 4))
            (.big 5 0 1))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 3 5 0 2 6 1 1 7 2)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.three 4 5 0 1 4 2 0 4 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 1 3 2 0 3 4 1 5 6))
           (.three 1 3 2 0 3 4 1 5 7))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 6 1 1 3 2 0 3 4))
            (.three 4 5 0 1 3 2 0 3 4))
           (.three 1 3 2 0 3 4 0 6 7))
          (.three 4 5 0 1 3 2 2 4 3)))
        (.three 3 5 0 1 3 2 0 3 4)))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 1 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 1 5 6 2 3 7))
           (.three 4 5 0 2 4 6 1 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 1 0 6 5 2 3 7))
            (.three 3 5 0 1 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.swap 3 4))
       (.pair 2 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 4 5 0 1 5 6 2 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 3 1 5 7))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.big 5 0 1)))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 0 3 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 1 5 6 0 3 7))
           (.three 4 5 0 2 4 6 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 1 0 6 5 0 3 7))
            (.three 3 5 0 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 4 0 3 7))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.three 3 5 0 0 4 6 0 3 7))
           (.three 4 5 0 0 4 6 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 1 0 6 5 0 3 7))
            (.three 3 5 0 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 0 2)))))
   (.swap 6 7))

theorem pass11 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q11 = true := by
  decide +kernel

def q12 : Node :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 3 4 1 1)
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.three 2 3 4 1 6 5 1 2 7))
            (.three 2 3 4 1 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.three 2 7 1 2 4 3 2 3 4))
         (.swap 3 4))
        (.swap 3 4)))
      (.swap 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.three 1 7 2 1 6 5 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 4 3 1 6 5 1 2 7))
            (.three 2 4 3 1 5 6 1 2 7))
           (.three 4 5 0 2 4 3 1 2 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 1 2 7))
            (.three 4 5 0 1 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.three 4 5 0 2 4 3 1 2 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.three 2 5 1 0 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.swap 3 4))
         (.swap 3 4)))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 3 4 1 6 5 1 2 7))
            (.three 2 3 4 1 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.three 2 7 1 2 4 3 2 3 4))
         (.three 3 6 0 2 3 4 1 2 7))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.three 2 3 4 1 6 5 1 2 7))
            (.three 2 5 1 2 3 4 0 5 6))
           (.three 3 5 0 2 3 4 0 5 7))
          (.three 2 7 1 2 4 3 2 3 4))
         (.three 3 6 0 2 3 4 1 2 7))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 1 7 2 1 6 5 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 2 4 3 1 6 5 1 2 7))
            (.three 2 4 3 1 5 6 1 2 7))
           (.three 4 5 0 2 4 3 1 2 7)))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 5 1 2 7))
            (.three 3 5 0 2 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.three 4 6 0 2 4 3 1 2 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 2 6 1 0 6 5))
            (.three 3 5 0 2 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.three 4 5 0 1 4 2 0 4 3))))
       (.three 1 3 2 0 3 4 1 2 7))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 1 7 2 1 6 5 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 2 4))
         (.swap 3 4))
        (.swap 3 4))
       (.pair 2 3))
      (.swap 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 1 2 7))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.three 3 6 0 1 7 2 1 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 1 2 7))
            (.three 4 5 0 1 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 1 2 7))
            (.three 2 5 1 0 5 6 1 2 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.pair 2 4))
         (.swap 3 4)))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 0 3 7))
            (.three 3 5 0 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 2 4))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 1 6 5 0 3 7))
            (.three 3 5 0 2 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 0 2 6 1 0 6 5))
            (.three 3 5 0 2 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 0 2)))))
   (.pair 1 2))

theorem pass12 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) q12 = true := by
  decide +kernel

def q13 : Node :=
  (.swap 3 4)

theorem pass13 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) q13 = true := by
  decide +kernel

def q14 : Node :=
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
               (.closed 5)
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 5)
                (.closed 6))
               (.closed 5)))
             (.swap 5 7))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.three 3 5 0 2 5 1 1 5 2)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.swap 5 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.force 5 7 6 6))
               (.three 3 5 0 2 5 1 1 5 2)))
             (.pair 2 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 5 7))
     (.swap 5 6))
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
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 0 2 1 3 5 4 6 7)))
               (.pair 1 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 2 6 1 1 7 2 1 5 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 0 2 6 1 1 6 2))
               (.pair 1 5)))
             (.pair 2 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 0 2 1 3 5 4 6 7)))
               (.pair 1 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 2 6 1 1 7 2 1 5 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 0 2 6 1 1 6 2))
               (.pair 1 5)))
             (.pair 2 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 6 7))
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
               (.cut 6 7
                (.closed 7)
                (.swap 5 6))
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 5 4 6 7))
                (.three 1 7 2 1 6 5 1 5 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 1 5)))
             (.pair 2 4))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 0 2 1 3 5 4 6 7)))
               (.three 2 5 1 1 5 6 1 2 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 1 5)))
             (.pair 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 1 1 6 5 1 2 7))
               (.three 2 5 1 1 5 6 1 2 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 1 5)))
             (.pair 2 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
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
               (.closed 5)
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 5)
                (.closed 6))
               (.closed 5)))
             (.swap 0 4))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 1 2))
     (.swap 1 2))
    (.swap 1 2)))

theorem pass14 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) q14 = true := by
  decide +kernel

def q15 : Node :=
  (.swap 5 7)

theorem pass15 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) q15 = true := by
  decide +kernel

def q16 : Node :=
  (.swap 5 6)

theorem pass16 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) q16 = true := by
  decide +kernel

def q17 : Node :=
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
             (.force 3 4 1 1)
             (.swap 3 4))
            (.swap 3 4))
           (.swap 3 4))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 0 1 2 4 3 5 7 6))
                (.better (Eight.v 0 1 2 4 3 5 7 6))))
              (.swap 4 5)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.swap 3 5)))
             (.swap 3 4)))
           (.swap 3 4))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 3 2 0 7 4 0 6 5)))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 0 6))
               (.swap 4 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 0 6))
               (.three 1 3 2 0 7 6 0 6 7)))))
           (.swap 3 4))))
        (.swap 4 5))
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 3 5 1 1)
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.force 6 7 5 5)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))))
             (.swap 3 4))
            (.swap 3 4))
           (.swap 3 4))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.cut 6 7
                (.force 4 6 3 3)
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 0 1 2 4 3 5 7 6))
                (.better (Eight.v 0 1 2 4 3 5 7 6))))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 5 2 0 7 3 0 6 4)))))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 0 6))))
             (.swap 3 4)))
           (.swap 3 4))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.force 4 6 3 3)
              (.cut 5 7
               (.force 4 7 3 3)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 3 2 0 6 4 0 3 5))))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 7 3 3)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 3 2 0 7 4 0 3 5)))
              (.three 1 3 2 0 3 5 0 6 7))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 6 7 3 3)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.three 1 3 2 0 3 5 0 7 6))
              (.three 1 3 2 0 3 5 0 6 7))))
           (.swap 3 4))))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.swap 4 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 6 7 4 4)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 4 2 0 6 3 0 4 5))
               (.three 1 4 2 0 5 4 0 4 5)))))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 3 5))
              (.swap 3 5))
             (.swap 3 4))
            (.swap 3 4)))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 5 6 3 3)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 6 2 0 7 3 0 3 7)))
              (.swap 4 5)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 3 1)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 6 2 0 6 5 0 3 7)))
              (.cut 5 7
               (.force 4 5 3 3)
               (.three 1 5 2 0 5 4 0 3 7)))
             (.three 1 4 2 0 4 5 0 3 7)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 5 6 3 3)
                (.three 1 6 2 0 4 6 0 3 7))
               (.cut 6 7
                (.better (Eight.v 0 1 2 4 3 5 7 6))
                (.three 1 6 2 0 7 3 0 4 6)))
              (.swap 4 5)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 1 6 2 0 6 5 0 3 7))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 6 2 0 6 5 0 5 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 2)))
             (.big 4 0 2))))
          (.big 3 0 2)))))
      (.swap 6 7))
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 3 4 1 1)
             (.swap 3 4))
            (.swap 3 4))
           (.swap 3 4))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 3 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 7 1 0 7 6 1 2 7))
              (.swap 3 5)))
            (.swap 3 4))
           (.swap 3 4)))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.swap 4 5)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.three 5 6 0 1 5 2 0 6 7)))
             (.swap 3 4)))
           (.swap 3 4))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 7 1 1 3 2 0 7 6))
              (.three 4 6 0 1 3 2 1 2 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 5 6 0 1 3 2 1 2 7))
              (.three 3 6 0 1 3 2 0 6 7))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 5 6 0 2 7 1 1 3 2))
              (.three 3 6 0 1 3 2 0 6 7))))
           (.swap 3 4))))
        (.swap 4 5))
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 3 5 1 1)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))))
             (.swap 3 4))
            (.swap 3 4))
           (.swap 3 4))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.three 3 6 0 2 3 5 1 2 7))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 7 1 2 3 5 0 7 6))
              (.three 3 6 0 2 3 5 1 2 7)))
            (.swap 3 4))
           (.swap 3 4)))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.three 4 6 0 2 4 5 1 2 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.three 5 6 0 1 5 2 0 6 7)))
             (.three 1 4 2 0 4 5 1 2 7)))
           (.swap 3 4))
          (.three 1 3 2 0 3 5 1 2 7)))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 5 4 2 4 5 1 2 7))
              (.three 4 6 0 2 4 5 1 2 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 5 6 0 2 5 4 1 2 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 5 6 0 1 5 2 0 5 4)))
             (.three 1 4 2 0 4 5 1 2 7)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.swap 3 5))
             (.pair 2 4))
            (.swap 3 4)))
          (.pair 2 3))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 5 4 2 4 5 0 3 7))
              (.three 4 6 0 2 4 5 0 3 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 4 5 3 1)
               (.three 5 6 0 2 5 4 0 3 7))
              (.cut 5 7
               (.force 4 5 3 3)
               (.three 5 6 0 1 5 2 0 5 4)))
             (.three 1 4 2 0 4 5 0 3 7)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.swap 4 5))
             (.pair 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.big 5 0 2)))
             (.big 4 0 2))))
          (.big 3 0 2)))))
      (.pair 1 2)))
    (.swap 3 5))
   (.swap 3 4))

theorem pass17 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) q17 = true := by
  decide +kernel

def q18 : Node :=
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
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 0 2 6 1 1 6 2))
               (.swap 4 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 6 7 4 4)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 3 6 0 2 6 1 1 4 2))
               (.three 1 4 2 2 5 4 2 4 5)))))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 4 5))
              (.swap 4 5))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.three 1 6 2 2 5 6 2 4 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 0 2 6 1 1 6 2))
               (.pair 2 5)))
             (.pair 2 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 6 7))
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
               (.force 4 5 1 1)
               (.swap 4 5))
              (.swap 4 5))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.three 2 7 1 2 5 4 2 4 5))
              (.swap 4 5)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 1 5 2 2 5 4 1 2 7)))
             (.three 1 4 2 2 4 5 1 2 7)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.swap 4 5))
             (.pair 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5)))
             (.pair 2 4))))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.pair 1 2)))
    (.swap 4 5))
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
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 1 1 6 2 2 5 7))
               (.pair 2 5)))
             (.swap 0 4))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.swap 6 7))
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
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5)))
             (.three 2 4 5 1 4 6 1 2 7))
            (.swap 0 4))
           (.swap 0 4))
          (.three 2 3 5 1 3 6 1 2 7))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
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
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 0 5))
              (.swap 0 5))
             (.swap 0 4))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.big 2 1 6))
     (.big 2 1 7))))

theorem pass18 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) q18 = true := by
  decide +kernel

def q19 : Node :=
  (.big 1 2 6)

theorem pass19 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) q19 = true := by
  decide +kernel

def q20 : Node :=
  (.big 1 2 7)

theorem pass20 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) q20 = true := by
  decide +kernel

def q21 : Node :=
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
            (.closed 0)
            (.swap 0 2))
           (.swap 0 2))
          (.swap 0 2))
         (.swap 0 2))
        (.swap 0 2))
       (.swap 0 1))
      (.swap 0 1))
     (.swap 0 1))
    (.swap 0 1))
   (.swap 0 1))

theorem pass21 : Duo.check (more (more (more Initial 0 1) 0 2) 1 2) (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) q21 = true := by
  decide +kernel

def q22 : Node :=
  (.swap 3 7)

theorem pass22 : Duo.check (more (more (more Initial 0 1) 0 2) 0 7) (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) q22 = true := by
  decide +kernel

def q23 : Node :=
  (.swap 3 6)

theorem pass23 : Duo.check (more (more (more Initial 0 1) 0 2) 0 6) (less (less (less Any 0 3) 0 4) 0 5) q23 = true := by
  decide +kernel

def q24 : Node :=
  (.swap 3 5)

theorem pass24 : Duo.check (more (more (more Initial 0 1) 0 2) 0 5) (less (less Any 0 3) 0 4) q24 = true := by
  decide +kernel

def q25 : Node :=
  (.swap 3 4)

theorem pass25 : Duo.check (more (more (more Initial 0 1) 0 2) 0 4) (less Any 0 3) q25 = true := by
  decide +kernel

def q26 : Node :=
  (.cut 1 5
   (.cut 1 6
    (.cut 1 7
     (.cut 2 3
      (.cut 2 4
       (.cut 2 5
        (.cut 2 6
         (.cut 2 7
          (.force 1 2 0 0)
          (.swap 1 2))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass26 : Duo.check (more (more (more Initial 0 1) 0 2) 0 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q26 = true := by
  decide +kernel

def q27 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.swap 2 3))
       (.swap 2 3))
      (.swap 2 3))
     (.swap 2 3))
    (.swap 5 7))
   (.swap 5 6))

theorem pass27 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q27 = true := by
  decide +kernel

def q28 : Node :=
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
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 4))
             (.cut 6 7
              (.found 5)
              (.found 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 1 5 3 0 5 4 0 6 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 4 1 6 7 0 2 3 5)))
             (.three 2 4 3 0 4 5 0 7 6))
            (.three 2 4 3 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 4 1 5 6 0 2 3 7)))
             (.cut 6 7
              (.better (Eight.v 4 1 5 6 0 2 3 7))
              (.three 0 7 4 0 6 5 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 0 4))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 6 2 1 5 3 0 5 4))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 7)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.found 8)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 6 2 0 6 4 0 7 5))
             (.three 1 5 3 0 5 4 0 7 6))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.three 2 6 1 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 1 5 3 0 5 4 0 6 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.three 2 6 1 2 4 3 0 4 5))
             (.three 2 4 3 0 4 5 0 7 6))
            (.three 2 4 3 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 9))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 5 1 0 7 4 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 2 0 6 4 0 5 7))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 10)
              (.three 3 4 2 0 7 5 0 4 6))
             (.three 3 5 1 3 4 2 0 4 6))
            (.three 3 4 2 0 4 6 0 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 0 6 5 0 4 7))
             (.three 3 5 1 0 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 0 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.three 1 6 2 1 5 3 0 5 4))))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.three 2 6 1 1 7 2 0 7 4)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.pair 0 6))
             (.three 1 5 3 0 5 4 0 6 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 6 5 7))
              (.three 2 6 1 2 4 3 0 4 5))
             (.three 2 4 3 0 4 5 0 7 6))
            (.three 2 4 3 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.better (Eight.v 0 1 3 2 4 6 5 7)))
             (.three 3 5 1 3 4 2 0 5 6))
            (.three 3 5 1 3 4 2 0 5 7))
           (.three 3 5 1 3 4 2 0 4 6))
          (.three 3 5 1 3 4 2 0 4 7)))))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.pair 1 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 4 5 0 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.three 4 5 0 3 4 2 2 4 3)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.big 5 0 1)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.three 4 5 0 0 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 1)))
           (.pair 0 4))))
        (.swap 2 3))
       (.swap 2 3)))
     (.swap 2 3))
    (.swap 6 7))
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
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 6 3 0 6 4 0 7 5))
             (.three 1 5 3 0 5 4 0 7 6))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 0 5 7))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 2 4 3 0 7 5 0 4 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.pair 0 7)))
            (.three 2 4 3 0 4 6 0 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 0 7 4 0 6 5 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 0 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 7 2 1 5 3 0 5 4))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 2 2)
              (.three 2 7 1 2 4 3 0 7 5))
             (.three 2 7 1 2 4 3 0 7 6))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 2 7 1 1 6 3 0 6 4))
             (.three 2 7 1 1 5 3 0 5 4))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 7 2 0 7 4 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 5 1 1 6 3 0 6 4))
             (.pair 0 5)))
           (.three 2 7 1 2 4 3 0 4 6))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 4 2 0 6 5 0 4 7))
             (.three 3 4 2 0 5 6 0 4 7))
            (.three 3 5 1 3 4 2 0 4 7))
           (.pair 0 4)))))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 1 5 7))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.pair 0 7)))
            (.three 4 5 0 2 4 3 1 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 4 5 0 3 6 1 0 7 4)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.three 4 5 0 3 4 2 2 4 3)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 2 5 1 0 7 4 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 0 5 7))
             (.big 5 0 1)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 2 4 3 0 7 5 0 4 6))
             (.three 2 5 1 2 4 3 0 4 6))
            (.three 4 5 0 2 4 3 0 4 6)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 1 0 6 5 0 4 7))
             (.three 4 5 0 2 5 1 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 1)))
           (.pair 0 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.three 1 7 2 0 7 4 1 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 6 3 0 6 4 1 5 7))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.three 2 7 1 2 4 3 0 7 5))
             (.three 2 7 1 2 4 3 0 7 6))
            (.three 4 5 0 2 7 1 2 4 3)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 6 1 3 4 2 0 6 5))
             (.three 4 5 0 3 6 1 3 4 2))
            (.three 3 6 1 3 4 2 0 6 7))
           (.three 4 5 0 2 7 1 3 4 2)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.three 2 5 1 1 7 2 0 7 4)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 5 1 1 6 3 0 6 4))
             (.big 5 0 1)))
           (.three 2 7 1 2 4 3 0 4 6))
          (.three 3 6 1 3 4 2 0 4 7))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 0 7 4 1 6 5 1 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 4 2 2 4 3 0 7 5))
             (.three 3 4 2 2 4 3 0 7 6))
            (.three 4 5 0 3 4 2 2 4 3)))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 4 6 0 2 5 1 0 7 4)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 1)))
           (.three 4 6 0 3 4 2 2 4 3))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 2 6 1 0 6 5))
             (.three 4 5 0 2 5 1 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.big 5 0 1)))
           (.pair 0 4))))
        (.swap 2 3))))
     (.swap 2 3))
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.force 5 6 2 2)
            (.cut 5 7
             (.force 5 7 2 2)
             (.cut 6 7
              (.force 6 7 2 2)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))))
           (.swap 5 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 2 2)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.three 1 2 3 0 2 4 0 5 6))
            (.three 1 2 3 0 2 4 0 5 7))
           (.three 1 2 3 0 2 4 0 4 6))
          (.three 1 2 3 0 2 4 0 4 7)))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 2 2)
              (.better (Eight.v 0 2 1 3 5 4 6 7)))
             (.three 1 2 3 0 2 4 1 5 6))
            (.three 1 2 3 0 2 4 1 5 7))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 3 6 1 1 2 3 0 2 4))
             (.three 4 5 0 1 2 3 0 2 4))
            (.three 1 2 3 0 2 4 0 6 7))
           (.three 4 5 0 3 4 2 1 2 3)))
         (.three 2 5 1 1 2 3 0 2 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 5 4 6 7))
              (.three 1 2 3 0 2 4 1 6 5))
             (.three 1 2 3 0 2 4 1 5 6))
            (.three 1 2 3 0 2 4 1 5 7))
           (.three 3 7 1 3 4 2 1 2 3))
          (.three 2 6 1 1 2 3 0 2 4))
         (.three 2 5 1 1 2 3 0 2 4))
        (.three 1 3 2 1 2 3 0 2 4))))
     (.pair 2 4))))

theorem pass28 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q28 = true := by
  decide +kernel

def q29 : Node :=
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
              (.closed 5)
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 5)
               (.closed 6))
              (.closed 5)))
            (.swap 5 7))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 4 1 2 5 0 3 6 7)))
              (.pair 0 5)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 4 1 2 5 0 3 6 7))
               (.three 0 7 4 0 6 5 0 5 6)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.swap 5 7))
        (.swap 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 11))
              (.three 4 5 0 2 5 1 1 5 2)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 12))
              (.cut 6 7
               (.found 13)
               (.three 4 5 0 0 7 4 0 6 5)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.three 4 5 0 2 5 1 1 5 2)))
            (.pair 3 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 4 1 2 5 0 3 6 7)))
              (.pair 0 5)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 4 1 2 5 0 3 6 7)))
              (.three 4 5 0 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 0 3 1 2 5 4 6 7))
               (.better (Eight.v 0 3 1 2 5 4 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.force 5 7 6 6))
              (.three 4 5 0 2 5 1 1 5 2)))
            (.pair 3 4))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 0 3 1 2 5 4 6 7)))
              (.cut 6 7
               (.better (Eight.v 0 3 1 2 5 4 6 7))
               (.three 4 6 0 0 7 4 0 5 6)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 4 6 0 2 6 1 1 6 2))
              (.pair 0 5)))
            (.pair 3 4))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 4 6 0 0 6 5 0 4 7))
              (.three 4 5 0 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.pair 3 4))))
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.closed 5)
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 5)
               (.closed 6))
              (.closed 5)))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 1 3))
        (.swap 1 3))
       (.swap 1 3)))
     (.swap 1 2))
    (.swap 1 2))
   (.swap 1 2))

theorem pass29 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) q29 = true := by
  decide +kernel

def q30 : Node :=
  (.swap 1 2)

theorem pass30 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) q30 = true := by
  decide +kernel

def q31 : Node :=
  (.swap 5 7)

theorem pass31 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) q31 = true := by
  decide +kernel

def q32 : Node :=
  (.swap 5 6)

theorem pass32 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) q32 = true := by
  decide +kernel

def q33 : Node :=
  (.cut 2 5
   (.cut 2 6
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.force 2 3 0 0)
         (.swap 2 3))
        (.swap 2 3))
       (.swap 2 3))
      (.swap 2 3))
     (.swap 6 7))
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
              (.force 4 5 1 1)
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 14)
               (.found 15))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 7 6))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 16))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.three 1 6 3 0 7 4 0 6 5)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.three 0 5 4 0 4 5 0 7 6)))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 7 4 4)
               (.three 1 6 3 0 7 5 0 4 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.three 2 4 3 0 4 6 0 5 7)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 3 0 6 5 0 4 7))
              (.three 2 5 3 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 0 4))))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 1 1)
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.three 1 7 2 1 6 3 0 7 5))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 17)
               (.three 1 7 2 1 6 3 0 6 5))
              (.cut 6 7
               (.found 18)
               (.three 1 7 2 1 6 3 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.three 3 6 1 0 5 4 0 6 7)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.three 1 7 2 1 6 3 0 4 5))
              (.three 2 7 1 0 4 5 0 7 6))
             (.three 3 6 1 0 4 5 0 6 7))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.three 1 7 2 1 6 3 0 7 5))
              (.three 2 7 1 2 4 3 0 4 6))
             (.three 3 5 2 2 4 3 0 4 6)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.three 1 7 2 1 6 3 0 6 5))
              (.three 3 4 2 2 5 3 0 5 6))
             (.three 3 6 1 3 4 2 0 4 7))
            (.pair 0 4)))))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 1 1)
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 19)
               (.pair 1 6))
              (.cut 6 7
               (.found 20)
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.cut 6 7
               (.found 21)
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.three 5 6 0 0 5 4 0 6 7)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 1 6))
              (.three 5 6 0 0 4 5 0 7 6))
             (.three 4 6 0 0 4 5 0 6 7))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 3 5 2 2 5 3))
             (.swap 4 5))
            (.three 4 6 0 3 4 2 2 4 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 3 5 2 2 5 3))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.pair 0 5)))
            (.pair 0 4))))
         (.swap 2 3)))
       (.swap 2 3))
      (.swap 2 3))
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 1 1)
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 22)
               (.better (Eight.v 0 2 1 3 6 7 4 5)))
              (.cut 6 7
               (.found 23)
               (.three 1 2 3 0 7 4 0 6 5)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 0 6))
              (.three 1 2 3 0 5 4 0 6 7)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 24)
               (.better (Eight.v 0 2 1 3 6 7 4 5)))
              (.three 1 2 3 0 4 5 0 7 6))
             (.three 1 2 3 0 4 5 0 6 7))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 6 7 2 2)
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.three 1 2 3 0 6 5 0 4 7))
              (.three 1 2 3 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 0 4))))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 4 5 1 1)
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.three 3 7 1 1 2 3 0 7 6))
             (.three 4 6 0 1 2 3 1 6 7)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.three 5 6 0 1 2 3 1 6 7))
             (.three 2 6 1 1 2 3 0 6 7))
            (.three 1 2 3 0 4 5 1 6 7)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.three 5 6 0 3 5 2 1 2 3))
             (.swap 4 5))
            (.three 4 6 0 3 4 2 1 2 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.three 5 6 0 3 5 2 1 2 3))
             (.three 2 6 1 1 2 3 0 4 7))
            (.pair 0 4))))
         (.three 1 3 2 1 2 3 1 7 6)))
       (.swap 2 3))
      (.swap 2 3))))
   (.swap 4 5))

theorem pass33 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) q33 = true := by
  decide +kernel

def q34 : Node :=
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
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 2 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 1 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 0 7 4 0 6 5 0 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 25))
            (.cut 6 7
             (.found 26)
             (.found 27)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 1 1 6 2))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 6 0 2 6 1 1 6 2))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 6 0 2 6 1 1 6 2))
            (.three 4 6 0 2 5 3 0 5 4))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 1 6 2 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 2 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 1 6 2 1 4 3 0 4 5))
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 4 6 0 1 4 3 0 4 5))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 2 3 4 7))
            (.three 3 5 2 0 5 6 3 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 1 1 6 2))
            (.pair 0 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 2 0 6 5))
            (.three 3 5 2 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 3 3)
             (.better (Eight.v 3 0 6 7 1 2 4 5)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.found 28)
             (.three 4 6 0 2 6 1 1 3 2))
            (.three 1 3 2 2 5 3 0 5 4)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.three 4 7 0 1 3 2 3 4 5))
           (.three 1 3 2 3 4 5 0 6 7))
          (.three 1 3 2 1 4 3 0 4 5)))
        (.pair 3 4))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.pair 2 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.three 4 5 0 2 5 6 3 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 2 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.big 5 0 2)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.three 4 5 0 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 5 4 6 7))
             (.three 1 6 2 0 7 4 2 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 1 1 6 2))
            (.pair 2 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 2 0 6 5 3 4 7))
            (.three 4 5 0 2 5 6 3 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 2 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 2 3 4 7))
            (.three 3 5 2 0 5 6 3 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 1 1 6 2))
            (.big 5 0 2)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 2 0 6 5))
            (.three 4 5 0 3 5 2 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.pair 3 4))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.three 4 5 0 3 5 2 2 5 3)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.swap 2 3))
      (.swap 2 3))
     (.swap 2 3)))
   (.swap 6 7))

theorem pass34 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q34 = true := by
  decide +kernel

def q35 : Node :=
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
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.found 29)
             (.found 30)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.found 31)
             (.better (Eight.v 5 1 6 7 0 4 2 3)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 32)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 7 6))
             (.three 1 6 3 0 6 4 0 7 5))
            (.three 2 5 3 0 5 4 0 7 6))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 2 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 1 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 1 6 3 0 7 4 0 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.three 1 6 3 0 7 5 0 4 6))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 7)))
           (.three 2 4 3 0 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 0 4 7))
            (.three 2 5 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 33)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.found 34)
             (.three 4 7 0 2 7 1 1 7 2)))
           (.cut 5 7
            (.cut 6 7
             (.found 35)
             (.three 1 7 2 1 6 3 0 6 4))
            (.three 2 7 1 2 5 3 0 5 4)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 36)
             (.three 1 7 2 1 6 3 0 7 5))
            (.three 2 7 1 2 5 3 0 7 6))
           (.cut 5 7
            (.cut 6 7
             (.found 37)
             (.three 1 7 2 1 6 3 0 6 4))
            (.three 2 7 1 2 5 3 0 5 4))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 7 2 1 6 3 0 6 5))
            (.three 4 7 0 2 7 1 2 5 3))
           (.three 3 6 1 3 4 5 0 6 7))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 7 2 1 4 3 0 4 5))
            (.three 4 7 0 2 7 1 1 4 3))
           (.three 3 6 1 1 4 3 0 4 5))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 7 0 1 7 2 1 6 3))
            (.three 2 7 1 2 5 3 0 5 6))
           (.three 3 5 2 3 4 6 0 5 7))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 7 0 1 7 2 1 6 3))
            (.three 2 7 1 2 4 3 0 4 6))
           (.three 3 5 2 2 4 3 0 4 6)))
         (.pair 3 4))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 2 5 3 0 5 4 1 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6))
            (.three 2 5 3 3 4 5 0 7 6))
           (.three 4 6 0 3 4 5 1 6 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 2 5 3 1 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.three 5 6 0 2 5 3 0 5 4)))
          (.three 1 4 3 0 4 5 1 6 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.three 1 3 2 3 4 5 1 6 7)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 38))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 2 5 7))
            (.pair 2 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 39)
             (.three 1 6 3 0 7 5 3 4 6))
            (.pair 2 5))
           (.three 4 5 0 3 4 6 2 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 2 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 1 6 3 2 5 7))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 1 6 3 0 6 4))
            (.big 5 0 2)))
          (.three 2 4 3 0 4 6 2 5 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.three 2 3 1 3 4 6 2 5 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 2 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 2)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.pair 3 4))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 7 0 1 6 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.three 4 5 0 3 5 2 2 5 3)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 5 7 6))
             (.three 4 7 0 2 7 1 1 7 2)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.three 4 6 0 3 6 1 1 7 2))
            (.three 4 5 0 2 7 1 3 5 2)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 2 5 3 1 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 3 5 2 2 5 3)))
          (.three 2 4 5 1 4 6 1 6 7))
         (.swap 0 4))
        (.swap 0 4))
       (.three 1 3 2 0 3 5 1 6 7)))
     (.swap 2 3)))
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
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 2 3 0 6 4 0 2 5))
            (.three 1 2 3 0 5 4 0 2 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 2 3 0 7 4 0 2 5)))
           (.three 1 2 3 0 2 5 0 6 7))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 2 3 0 2 5 0 7 6))
           (.three 1 2 3 0 2 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 2 3 0 2 5 0 5 6))
           (.three 1 2 3 0 2 5 0 5 7))
          (.three 1 2 3 0 2 5 0 4 6))
         (.three 1 2 3 0 2 5 0 4 7)))
       (.three 1 2 3 0 2 5 1 7 6))
      (.three 1 2 3 0 2 5 1 6 7))
     (.pair 2 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 4 6 0 3 6 1 1 2 3))
            (.three 4 5 0 3 5 2 1 2 3)))
          (.three 1 2 3 0 2 5 1 4 6))
         (.three 1 2 3 0 2 5 1 4 7))
        (.pair 2 4))
       (.three 1 2 3 0 2 5 1 7 6))
      (.three 1 2 3 0 2 5 1 6 7))
     (.pair 2 5))))

theorem pass35 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) q35 = true := by
  decide +kernel

def q36 : Node :=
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
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 4 1 2 6 0 5 3 7)))
             (.cut 6 7
              (.found 40)
              (.better (Eight.v 4 1 2 6 0 5 3 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 1 5 3 0 5 4 0 6 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 4 0 5 2 6 3 7)))
             (.three 1 4 3 0 4 5 0 7 6))
            (.three 1 4 3 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.three 0 7 4 0 6 5 0 5 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 41))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 42)
              (.three 2 6 1 1 6 2 0 7 5))
             (.three 3 5 4 3 4 5 0 7 6))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 2 6 1 1 6 2))
             (.cut 6 7
              (.found 43)
              (.three 5 6 0 2 6 1 1 6 2)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 5 6 0 1 5 3 0 5 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.three 5 6 0 2 6 1 1 6 2))
             (.three 5 6 0 1 4 3 3 5 4))
            (.three 4 6 0 1 4 3 0 4 5))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 2 6 1 1 6 2))
             (.pair 3 5))
            (.swap 4 5))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 2 6 1 1 6 2))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.three 2 3 1 1 3 2 3 5 4)))
      (.swap 4 5))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 0 6 4 3 5 7))
             (.pair 3 5)))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 2 6 1 1 6 2 3 5 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 2 6 1 1 6 2))
             (.pair 3 5)))
           (.three 3 4 5 1 4 6 3 5 7))
          (.swap 0 4))
         (.swap 0 4))
        (.pair 3 5)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 0 5))
            (.swap 0 5))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 1 3))
       (.swap 1 3))))
    (.swap 1 2))
   (.swap 1 2))

theorem pass36 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) q36 = true := by
  decide +kernel

def q37 : Node :=
  (.swap 1 2)

theorem pass37 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) q37 = true := by
  decide +kernel

def q38 : Node :=
  (.swap 6 7)

theorem pass38 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) q38 = true := by
  decide +kernel

def q39 : Node :=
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
            (.force 2 3 0 0)
            (.swap 2 3))
           (.swap 2 3))
          (.swap 2 3))
         (.swap 2 3))
        (.cut 3 4
         (.cut 3 5
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.force 4 5 1 1)
                 (.swap 4 5))
                (.swap 4 5))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.three 1 2 3 0 7 5 0 1 7))
                 (.three 1 2 3 0 7 6 0 1 7))
                (.swap 4 5)))
              (.swap 5 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 4 6 1 1)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 2 3 0 5 6 0 1 7))
                (.swap 4 5))
               (.three 1 2 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.three 1 2 3 0 6 5 0 1 7))
                 (.three 1 2 3 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.pair 0 6))
                 (.pair 0 5)))
               (.pair 0 4))))
            (.pair 1 7))
           (.swap 2 3))
          (.swap 2 3))
         (.swap 2 3)))
       (.swap 4 6))
      (.swap 4 5))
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
                 (.cut 6 7
                  (.closed 7)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.better (Eight.v 1 0 4 5 2 3 6 7))))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.force 5 7 6 6))
                 (.three 2 5 3 0 5 4 0 1 7)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.three 1 4 3 0 7 5 0 1 7))
                 (.three 1 4 3 0 7 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 4 3 0 6 4 0 7 5))
                 (.three 1 4 3 0 5 4 0 7 6))))
              (.swap 5 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 0 7 4 0 5 6 0 1 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 2 6 3 0 6 4 0 1 7))
                 (.pair 0 5)))
               (.three 1 4 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 0 7 4 0 6 5 0 5 6)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.big 4 0 3))))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 4 7 0 2 7 1 1 3 2)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 3 2 2 6 3 0 6 4))
                 (.three 1 3 2 2 5 3 0 5 4)))
               (.three 1 3 2 1 4 3 0 1 7))
              (.three 1 3 2 3 4 5 0 1 7))
             (.three 1 3 2 3 4 6 0 1 7)))
           (.swap 5 6))
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 5 2 2 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 2 6 3 0 6 4 0 1 7))
                 (.pair 2 5)))
               (.three 1 4 3 3 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 3 6 2 0 6 5 0 1 7))
                 (.three 4 5 0 1 5 2 2 5 6))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.pair 2 5)))
               (.pair 3 4)))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 5 2 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 2 6 3 0 6 4 0 1 7))
                 (.big 5 0 2)))
               (.three 1 4 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 3 6 2 0 6 5 0 1 7))
                 (.three 4 5 0 1 5 2 0 5 6))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.big 5 0 2)))
               (.big 4 0 3))))
            (.three 1 3 2 3 4 6 0 1 7))
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 1 6 2 2 6 5 0 1 7))
                 (.three 1 5 2 2 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.pair 2 5)))
               (.pair 3 4))
              (.swap 5 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 4 6 0 1 6 2 2 6 5))
                 (.three 1 5 2 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.big 5 0 2)))
               (.pair 3 4))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 4 6 0 1 6 2 0 6 5))
                 (.three 4 5 0 1 5 2 0 5 6))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 2))
                 (.big 5 0 2)))
               (.big 4 0 3))))
            (.pair 3 4))))
         (.cut 3 5
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 4 7 0 0 7 4 0 1 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.force 5 7 6 6))
                 (.three 4 5 0 3 5 2 2 5 3)))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.swap 2 3))
           (.swap 2 3))
          (.swap 2 3)))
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
                  (.force 5 6 1 1)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 2 3 0 7 4 0 1 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 2 3 0 6 4 0 1 7))
                 (.three 1 2 3 0 5 4 0 1 7)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.three 1 2 3 0 7 5 0 1 7))
                 (.three 1 2 3 0 7 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 2 3 0 6 4 0 7 5))
                 (.three 1 2 3 0 5 4 0 7 6))))
              (.swap 5 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 2 3 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 2 3 0 6 4 0 1 7))
                 (.pair 0 5)))
               (.three 1 2 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.three 1 2 3 0 6 5 0 1 7))
                 (.three 1 2 3 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.pair 0 6))
                 (.pair 0 5)))
               (.big 4 0 3))))
            (.pair 1 7))
           (.three 1 2 3 2 6 5 0 1 7))
          (.three 1 2 3 2 5 6 0 1 7))
         (.cut 3 5
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.force 5 6 1 1)
                  (.swap 5 6))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 4 7 0 3 7 1 1 2 3)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 4 6 0 3 6 2 1 2 3))
                 (.three 4 5 0 3 5 2 1 2 3)))
               (.pair 1 4))
              (.three 1 2 3 2 4 5 0 1 7))
             (.three 1 2 3 2 4 6 0 1 7))
            (.pair 1 7))
           (.three 1 2 3 2 6 5 0 1 7))
          (.three 1 2 3 2 5 6 0 1 7))))
       (.swap 5 6))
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
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.swap 4 5))
                (.swap 4 5))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 4 3 0 7 5 0 1 7))
                 (.three 1 4 3 0 7 6 0 1 7))
                (.swap 4 5)))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 2 6 3 0 6 5 0 1 7))
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 5 3 0 7 4 0 6 5)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.three 1 5 3 0 5 4 0 1 7)))
               (.three 1 4 3 0 4 5 0 1 7)))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 5 3 0 5 6 0 1 7))
                (.swap 4 5))
               (.three 1 4 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 2 6 3 0 6 5 0 1 7))
                 (.three 1 5 3 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.big 5 0 3)))
               (.big 4 0 3))))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 2 7 1 1 3 2 2 6 3))
                 (.three 1 3 2 1 5 3 0 1 7))
                (.three 1 3 2 3 5 4 0 1 7))
               (.three 1 3 2 1 4 3 0 1 7))
              (.three 1 3 2 3 4 5 0 1 7))
             (.three 1 3 2 3 4 6 0 1 7)))
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.three 1 5 3 3 5 4 0 1 7))
                (.swap 4 5))
               (.three 1 4 3 3 4 5 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.three 5 6 0 1 5 3 3 5 4))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 2))
                 (.three 5 6 0 1 5 3 0 5 4)))
               (.three 1 4 3 0 4 5 0 1 7)))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.pair 3 5))
                (.swap 4 5))
               (.pair 3 4))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.pair 3 5))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 2))
                 (.big 5 0 3)))
               (.big 4 0 3))))
            (.three 2 3 1 1 3 2 3 5 4)))
          (.swap 4 5))
         (.cut 3 5
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 5 3 3 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 4 6 0 3 6 2 2 6 3))
                 (.pair 3 5)))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.three 1 3 2 3 5 6 0 1 7))
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.pair 3 5))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.pair 3 5)))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.pair 3 5)))
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 3 6 2 2 6 3 0 1 7))
                 (.pair 1 5))
                (.swap 0 5))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.three 1 3 2 0 3 6 0 1 7))
           (.swap 2 3))))
        (.three 1 2 3 0 2 6 0 1 7))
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
                 (.cut 6 7
                  (.closed 7)
                  (.swap 4 6))
                 (.swap 4 5))
                (.swap 4 5))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 1 0 4 5 2 3 6 7))
                  (.three 1 4 3 0 7 5 0 1 7))
                 (.three 1 4 3 0 7 6 0 1 7))
                (.swap 4 5)))
              (.swap 5 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 1 0 4 5 2 3 6 7)))
                 (.three 1 5 3 0 5 6 0 1 7))
                (.swap 4 5))
               (.three 1 4 3 0 4 6 0 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 1 6 3 0 6 5 0 1 7))
                 (.three 1 5 3 0 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 3))
                 (.big 5 0 3)))
               (.big 4 0 3))))
            (.three 2 3 1 1 3 2 0 1 7))
           (.swap 4 6))
          (.swap 4 5))
         (.cut 3 5
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.three 1 6 3 3 6 5 0 1 7))
                 (.three 1 5 3 3 5 6 0 1 7))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 3 6))
                 (.pair 3 5)))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.three 2 3 1 1 3 2 3 6 5))
           (.swap 5 6))
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 3 6))
                 (.pair 1 5))
                (.swap 0 5))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.pair 3 6))
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 1 6))
                 (.pair 1 5))
                (.swap 0 5))
               (.pair 1 4))
              (.swap 0 4))
             (.swap 0 4))
            (.big 3 1 2)))))
        (.big 2 1 3)))))
    (.swap 1 2))
   (.big 1 2 3))

theorem pass39 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q39 = true := by
  decide +kernel

def q40 : Node :=
  (.swap 2 3)

theorem pass40 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 3) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) q40 = true := by
  decide +kernel

def q41 : Node :=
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
              (.closed 0)
              (.swap 4 7))
             (.swap 4 6))
            (.swap 4 5))
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.closed 5)
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 5)
                    (.closed 6))
                   (.closed 5)))
                 (.swap 5 7))
                (.swap 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.found 44))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.swap 5 6))
                   (.cut 6 7
                    (.found 45)
                    (.three 0 7 4 0 6 5 0 5 6)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 0 4))))
              (.swap 5 7))
             (.swap 5 6))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.force 4 5 3 3)
                   (.swap 4 5))
                  (.swap 4 5))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.found 46))
                   (.cut 6 7
                    (.found 47)
                    (.found 48)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.swap 4 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 6 7 4 4)
                    (.found 49))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 50)
                    (.pair 0 6))
                   (.three 0 5 4 0 4 5 0 7 6)))))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 4 5))
                  (.swap 4 5))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.better (Eight.v 3 4 5 0 1 2 6 7)))
                   (.cut 6 7
                    (.better (Eight.v 3 4 5 0 1 2 6 7))
                    (.three 0 7 4 0 6 5 0 5 6)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 0 4))))
              (.swap 6 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.force 4 5 3 3)
                   (.swap 4 5))
                  (.swap 4 5))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 5 6 3 3)
                    (.swap 5 6))
                   (.cut 6 7
                    (.better (Eight.v 3 0 4 5 1 2 6 7))
                    (.pair 0 7)))
                  (.swap 4 5)))
                (.swap 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.better (Eight.v 3 0 4 5 1 2 6 7)))
                   (.swap 4 5))
                  (.swap 4 5))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 5 6 3 3)
                    (.three 0 7 5 0 4 6 0 3 7))
                   (.cut 6 7
                    (.better (Eight.v 3 0 4 5 1 2 6 7))
                    (.pair 0 7)))
                  (.swap 4 5)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.swap 5 6))
                   (.cut 6 7
                    (.better (Eight.v 3 0 4 5 1 2 6 7))
                    (.three 0 7 4 0 6 5 0 5 6)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 0 4))))
              (.big 3 1 2)))))
          (.swap 1 2))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass41 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 4) q41 = true := by
  decide +kernel

def q42 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 1 1)
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 6 5 7)))
             (.cut 6 7
              (.found 51)
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 0 2 4 3 6 5 7)))
             (.three 3 4 2 0 4 5 0 7 6))
            (.three 3 4 2 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 0 5 7))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 0 4))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 1 1)
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.three 3 4 2 0 7 5 1 3 7))
             (.three 3 4 2 0 7 6 1 3 7))
            (.cut 5 7
             (.cut 6 7
              (.found 52)
              (.pair 1 6))
             (.pair 1 5))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 53))
             (.cut 6 7
              (.found 54)
              (.three 1 7 3 0 7 4 1 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 0 5)))
           (.three 3 4 2 0 4 6 1 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.found 55)
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 0 4))))
        (.pair 1 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.closed 5)
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 5)
              (.closed 6))
             (.closed 5)))
           (.swap 5 7))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 0 5 7))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.swap 5 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 1 5 7))
             (.pair 1 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 6 5 7)))
             (.cut 6 7
              (.found 56)
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 0 2 4 3 6 5 7)))
             (.three 3 4 2 0 4 5 0 7 6))
            (.three 3 4 2 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 4 0 5 7))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.three 1 7 3 0 7 4 1 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.three 3 4 2 0 7 5 0 3 7))
             (.three 3 4 2 0 7 6 0 3 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.pair 1 6))
             (.pair 1 5))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 3 0 4 5 1 2 6 7)))
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.three 1 7 3 0 7 4 1 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 0 5)))
           (.three 3 4 2 0 4 6 0 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.three 1 7 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.big 3 1 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass42 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q42 = true := by
  decide +kernel

def q43 : Node :=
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
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 7 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.three 2 4 3 0 4 5 0 7 6))
           (.three 2 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 0 4 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 7 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 57))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 7 3 0 7 4 1 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 1 5 3 0 5 4 1 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 58)
             (.three 2 7 3 2 6 4 0 7 5))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 6))
            (.three 1 5 3 0 5 4 0 7 6))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.cut 6 7
             (.found 59)
             (.pair 2 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.three 2 4 3 0 4 5 2 6 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 3 5 1 1 7 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 3 4 2 2 7 3 2 6 4))
            (.three 3 5 1 3 4 2 0 4 6))
           (.three 3 4 2 0 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 3 5 1 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 3 3)
             (.found 60))
            (.three 2 3 4 1 3 5 1 7 6))
           (.three 2 3 4 1 3 5 1 6 7))
          (.three 2 3 4 1 3 5 2 7 6))
         (.three 2 3 4 1 3 5 2 6 7))
        (.three 3 5 1 3 4 2 2 3 4))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 1 5 7))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 4 5 0 1 7 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.three 4 5 0 3 4 2 2 4 3)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.big 5 0 1)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 0 4 7))
            (.three 4 5 0 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.pair 0 4))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 1 3 7))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 7 3 0 7 4 1 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 3 4 2 2 7 3 2 6 4))
            (.three 3 4 2 0 7 6 1 3 7))
           (.three 4 5 0 3 4 2 1 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 1 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.three 4 5 0 3 4 2 2 4 3)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 1 3 7))
            (.three 3 5 1 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.three 3 4 2 0 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 3 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.pair 0 4))))
       (.pair 1 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 61))
            (.three 4 5 0 3 5 1 1 5 3)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 2 4 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 4 5 0 1 7 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 4 5 0 3 5 1 1 5 3)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 0 4 7))
            (.three 4 5 0 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 2 3 7))
            (.cut 6 7
             (.found 62)
             (.three 3 5 1 1 7 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 3 5 1 1 5 3)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 63)
             (.three 2 7 3 2 6 4 0 7 5))
            (.three 3 5 1 0 7 6 2 3 7))
           (.three 4 5 0 2 4 6 1 6 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 3 5 1 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 4 5 0 3 5 1 1 5 3)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 2 3 7))
            (.three 3 5 1 0 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.three 3 4 2 0 4 6 2 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 3 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.pair 2 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 1 5 7))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 2 4 7))
            (.three 4 5 0 1 5 6 2 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.big 5 0 1)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 0 4 7))
            (.three 4 5 0 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 0 3 7))
            (.three 3 5 1 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.three 3 4 2 2 4 6 0 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 3 5 1 1 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 0 3 7))
            (.three 3 5 1 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.three 3 4 2 0 4 6 0 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.three 4 5 0 3 5 1 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass43 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q43 = true := by
  decide +kernel

def q44 : Node :=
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
            (.cut 6 7
             (.closed 7)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.force 5 7 6 6))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 6 3 0 6 4 0 7 5))
            (.three 1 5 3 0 5 4 0 7 6))))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 7 3 0 7 4 0 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 2 4 3 0 7 5 0 4 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 7)))
           (.three 2 4 3 0 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 3 0 6 5 0 4 7))
            (.three 2 5 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 6 3 0 6 4 1 7 5))
            (.three 1 5 3 0 5 4 1 7 6)))
          (.pair 2 7))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.three 2 5 3 2 3 4 0 5 6))
           (.three 3 5 1 2 3 4 0 5 7))
          (.pair 2 7))
         (.three 3 4 2 2 3 4 0 4 7))))
      (.swap 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 7 3 0 7 4 1 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.three 2 4 3 2 5 4 0 7 6))
           (.three 4 5 0 2 4 3 1 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 2 6 3 0 6 5))
            (.three 4 5 0 2 5 4 1 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.three 4 5 0 3 4 2 2 4 3)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.big 5 0 1)))
          (.three 2 4 3 0 4 6 2 5 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 2 6 3 0 6 5))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.pair 0 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 2 3 4 1 7 5 1 3 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 7)))
           (.three 2 3 4 1 3 6 1 5 7))
          (.pair 2 7))
         (.three 3 6 1 3 4 2 2 3 4))
        (.three 2 3 4 1 3 6 2 5 7)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 2 6 4 1 6 5 1 3 7))
            (.three 2 5 4 1 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.three 3 4 2 2 4 3 1 3 7))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 4 1 6 5))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.three 4 6 0 3 4 2 2 4 3))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.pair 0 4))))
       (.pair 1 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.three 1 7 3 0 7 4 2 3 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.force 5 7 6 6))
            (.three 4 5 0 3 5 1 1 5 3)))
          (.pair 2 4))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.three 2 5 3 0 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 0 5)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 2 6 3 0 6 5))
            (.three 4 5 0 2 5 3 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.pair 2 3))
      (.swap 5 6))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.three 2 5 4 1 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 1 5)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 2 6 3 0 6 5))
            (.three 4 5 0 2 5 4 1 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 2 3 7))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.big 5 0 1)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 2 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 2 6 4 1 6 5))
            (.three 3 5 1 2 5 4 1 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 2 4))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 2 6 4))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 2 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 1 2)))))
   (.big 2 3 4))

theorem pass44 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q44 = true := by
  decide +kernel

def q45 : Node :=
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
              (.closed 5)
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 5)
               (.closed 6))
              (.closed 5)))
            (.swap 5 7))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 3 0 6 4 0 5 7))
              (.pair 0 5)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.three 1 7 3 0 7 4 0 6 5)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.swap 5 7))
        (.swap 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 3 0 6 4 1 5 7))
              (.pair 1 5)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 2 4 3 5 6 7)))
              (.three 4 5 0 1 5 6 3 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 1 5)))
            (.pair 3 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 3 0 6 4 0 5 7))
              (.pair 0 5)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 2 4 3 5 6 7)))
              (.three 4 5 0 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.three 1 7 3 0 7 4 1 6 5)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 1 5)))
            (.pair 3 4))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 4 6 0 1 6 5 1 3 7))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.three 4 6 0 1 7 3 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 0 5)))
            (.pair 3 4))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 4 6 0 0 6 5 0 4 7))
              (.three 4 5 0 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.big 4 0 3))))
         (.pair 1 3))))
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.closed 5)
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 5)
               (.closed 6))
              (.closed 5)))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 5 7))
        (.swap 5 6))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 4 6 0 1 6 3 0 6 4))
              (.pair 1 5)))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.three 4 7 0 1 7 3 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 1 5)))
            (.pair 3 4))
           (.swap 0 4))
          (.swap 0 4))
         (.big 3 1 2)))))
     (.swap 1 2))
    (.swap 1 2))
   (.swap 1 2))

theorem pass45 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 4) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) q45 = true := by
  decide +kernel

def q46 : Node :=
  (.swap 1 2)

theorem pass46 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) q46 = true := by
  decide +kernel

def q47 : Node :=
  (.swap 5 7)

theorem pass47 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) q47 = true := by
  decide +kernel

def q48 : Node :=
  (.swap 5 6)

theorem pass48 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) q48 = true := by
  decide +kernel

def q49 : Node :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.force 2 3 0 0)
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 1 1)
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.three 1 4 3 0 4 5 1 3 7)))
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 1 1)
          (.three 3 4 2 0 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.pair 1 3)))
     (.swap 4 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 7 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))
            (.three 3 5 2 1 5 3 0 5 4))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.three 3 4 2 0 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 4 5))
           (.swap 4 5))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 1 4 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 4 5))
           (.swap 4 5))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 0 4 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 1 5 6 0 3 7))
           (.swap 4 5))
          (.three 3 4 2 1 4 6 0 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 0 3 7))
           (.swap 4 5))
          (.three 3 4 2 0 4 6 0 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass49 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q49 = true := by
  decide +kernel

def q50 : Node :=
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
            (.force 4 5 1 1)
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 1 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.three 1 6 3 0 7 5 0 4 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.three 2 4 3 0 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 0 4 7))
            (.three 2 5 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7)))
           (.three 3 6 1 1 3 6 0 6 7))
          (.three 1 4 3 0 4 5 1 3 6)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.three 2 5 3 2 7 4 0 5 6))
           (.three 3 5 2 1 3 6 0 5 7))
          (.three 2 4 3 2 7 5 0 4 6))
         (.three 3 4 2 1 3 6 0 4 7))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))
            (.three 2 7 3 0 7 6 1 3 7))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.three 5 6 0 1 5 3 0 5 4)))
          (.three 1 4 3 0 4 5 1 3 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.swap 4 5))
          (.three 4 6 0 3 4 2 2 4 3))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.pair 0 4))))
       (.pair 1 3)))
     (.swap 4 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 5 1 4 6))
            (.three 2 7 3 2 4 5 0 7 6))
           (.three 4 6 0 2 4 5 1 4 6)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 1 4 7))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 3 2 4 7))
            (.three 2 5 3 0 5 6 2 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 0 5)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 3 0 6 5))
            (.three 2 5 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.three 2 7 4 2 3 5 1 3 6))
           (.three 3 6 1 3 5 2 2 3 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))
           (.three 4 6 0 3 6 1 3 5 2)))
         (.three 2 3 5 1 3 6 1 4 7))
        (.three 2 3 5 1 3 6 2 4 7)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 1 5 3 0 5 4)))
          (.three 2 4 5 1 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.three 5 6 0 3 5 2 1 5 3)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.big 4 0 2))))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 1 6 3 2 3 7))
            (.three 2 5 4 1 5 6 2 3 7))
           (.swap 4 5))
          (.three 2 4 5 1 4 6 2 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.three 5 6 0 2 5 4 1 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.swap 4 5))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 2 5 4 1 5 6))
           (.swap 4 5))
          (.three 3 4 2 2 4 5 1 4 6))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 4))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 1 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.swap 4 5))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.big 3 1 2)))))
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.swap 4 5))
           (.swap 4 5))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 0 2 1 3 6 7 4 5)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 2 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 6 7 4 5))
             (.pair 0 6))
            (.three 1 2 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 0 2 1 3 6 7 4 5)))
            (.three 1 2 3 0 4 5 0 7 6))
           (.three 1 2 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.swap 4 5))
           (.swap 4 5))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 2 3 0 6 5 0 4 7))
            (.three 1 2 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.swap 4 5))
           (.three 1 2 3 2 6 4 1 3 7))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 6 7 4 5))
             (.pair 1 6))
            (.three 3 7 1 1 2 3 0 7 6))
           (.three 4 6 0 1 2 3 2 6 4)))
         (.three 1 2 3 2 6 5 1 3 7))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 6 7 4 5))
             (.pair 1 6))
            (.three 5 6 0 3 5 2 1 2 3))
           (.three 1 2 3 2 6 4 0 5 7))
          (.three 4 6 0 3 4 2 1 2 3))
         (.three 1 2 3 2 6 5 0 4 7)))
       (.pair 1 3)))
     (.swap 4 5))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 4 6 0 3 6 1 1 2 3))
            (.three 3 5 2 1 2 3 0 5 4)))
          (.three 1 2 3 2 3 5 1 4 6))
         (.three 1 2 3 2 3 5 1 4 7))
        (.pair 2 4))
       (.three 1 2 3 2 3 5 1 3 6))
      (.three 1 2 3 2 3 5 1 3 7))
     (.pair 2 3))))

theorem pass50 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) q50 = true := by
  decide +kernel

def q51 : Node :=
  (.swap 4 5)

theorem pass51 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) q51 = true := by
  decide +kernel

def q52 : Node :=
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
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 1 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.force 2 5 1 4)
            (.pair 0 5)))
          (.big 4 0 3))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 1 5 3 0 5 4 1 3 7)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 4 5 0 7 6 1 3 7))
           (.three 4 6 0 3 4 5 1 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.three 1 4 3 0 4 5 1 3 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 0 4 7))
           (.cut 5 7
            (.force 2 5 1 4)
            (.pair 0 5)))
          (.big 4 0 3))))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 1 5 7))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 3 4 7))
            (.three 4 5 0 1 5 6 3 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.big 5 0 2)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 0 4 7))
            (.three 4 5 0 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 1 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 2)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 3 5 2 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.pair 1 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 3 0 6 4))
            (.three 4 5 0 3 5 2 1 5 3)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 3 5 2 1 5 3)))
          (.three 3 4 5 1 4 6 1 3 7))
         (.swap 0 4))
        (.swap 0 4))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 1 6 3 0 6 4))
            (.pair 1 5)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 1 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 3 4))
         (.swap 0 4))
        (.swap 0 4))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass52 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q52 = true := by
  decide +kernel

def q53 : Node :=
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
            (.force 4 5 1 1)
            (.cut 6 7
             (.force 4 6 2 2)
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 6 4 0 7 5))
            (.three 1 5 3 0 5 4 0 7 6))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 6 3 0 7 4 0 6 5)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.three 1 5 3 0 5 4 0 6 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 4 3 0 4 5 0 7 6))
           (.three 1 4 3 0 4 5 0 6 7))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 4 0 5 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 0 5 7))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.three 1 6 3 0 7 5 0 4 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.three 2 4 3 0 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 0 4 7))
            (.three 2 5 3 0 5 6 0 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 7))
            (.pair 2 7))
           (.three 3 6 1 2 3 5 1 3 6))
          (.three 1 4 3 0 4 5 1 3 6)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))
           (.three 3 5 2 2 3 5 1 3 6))
          (.three 2 4 3 2 3 5 0 4 6))
         (.pair 3 4))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 1 1)
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 1 5 3 0 5 4 1 3 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6))
            (.three 2 5 3 3 4 5 0 7 6))
           (.three 4 6 0 3 4 5 1 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 2 5 3 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.three 5 6 0 1 5 3 0 5 4)))
          (.three 1 4 3 0 4 5 1 3 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 0 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 3))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.big 4 0 3))))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 4 1 5 7))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 1 6 3 0 7 5 3 4 6))
            (.pair 2 5))
           (.three 4 5 0 3 4 6 1 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 1 6 3 2 3 7))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 1 6 3 0 6 4))
            (.big 5 0 2)))
          (.three 2 4 3 0 4 6 2 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 1 5)))
          (.pair 3 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 2)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 2)))
          (.big 4 0 3))))
       (.pair 1 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.three 4 7 0 1 6 3 0 7 4)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.three 4 5 0 3 5 2 1 5 3)))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7))
           (.three 3 6 1 3 5 2 2 3 5))
          (.swap 0 4))
         (.three 2 3 5 1 3 6 1 4 7))
        (.three 2 3 5 1 3 6 2 4 7)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 2 5 3 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 0 3 5 2 1 5 3)))
          (.three 2 4 5 1 4 6 1 3 7))
         (.swap 0 4))
        (.swap 0 4))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 1 6 3 2 3 7))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 4 6 0 3 6 1 1 6 3))
            (.pair 1 5)))
          (.three 2 4 5 1 4 6 2 3 7))
         (.swap 0 4))
        (.swap 0 4))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.pair 3 4))
         (.swap 0 4))
        (.swap 0 4))
       (.big 3 1 2)))))
   (.big 2 3 5))

theorem pass53 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) q53 = true := by
  decide +kernel

def q54 : Node :=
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
             (.force 4 5 1 1)
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.three 1 6 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 1 5 3 0 5 4 0 6 7)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
             (.three 1 4 3 0 4 5 0 7 6))
            (.three 1 4 3 0 4 5 0 6 7))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 3 0 6 5 0 4 7))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.three 1 6 3 0 7 4 0 6 5)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 4 5 1 1)
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.pair 1 6))
             (.three 3 5 4 3 4 5 0 7 6))
            (.three 4 6 0 3 4 5 1 3 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 3 5 4 1 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.three 5 6 0 1 5 3 0 5 4)))
           (.three 1 4 3 0 4 5 1 3 7)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.swap 4 5))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.pair 1 3)))
      (.swap 4 5))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 0 1 6 3 0 6 4))
             (.pair 3 5)))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5)))
           (.three 3 4 5 1 4 6 1 3 7))
          (.swap 0 4))
         (.swap 0 4))
        (.pair 1 3)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 0 5))
            (.swap 0 5))
           (.swap 0 4))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.swap 0 5))
           (.pair 3 4))
          (.swap 0 4))
         (.swap 0 4))
        (.big 3 1 2)))))
    (.big 2 3 6))
   (.big 2 3 7))

theorem pass54 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) q54 = true := by
  decide +kernel

def q55 : Node :=
  (.swap 1 2)

theorem pass55 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) q55 = true := by
  decide +kernel

def q56 : Node :=
  (.big 1 3 6)

theorem pass56 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 7) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) q56 = true := by
  decide +kernel

def q57 : Node :=
  (.big 1 3 7)

theorem pass57 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 6) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) q57 = true := by
  decide +kernel

def q58 : Node :=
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
               (.closed 0)
               (.swap 2 3))
              (.swap 2 3))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 4 7))
          (.swap 4 6))
         (.swap 4 5))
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
                    (.closed 5)
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 5)
                     (.closed 6))
                    (.closed 5)))
                  (.swap 5 7))
                 (.swap 5 6))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 4 0 5 7))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.swap 5 6))
                    (.cut 6 7
                     (.found 64)
                     (.three 2 7 3 0 7 4 0 6 5)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.pair 0 4))))
               (.swap 5 7))
              (.swap 5 6))
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 4 2 5 7))
                    (.pair 2 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 0 6 5 3 4 7))
                    (.cut 6 7
                     (.found 65)
                     (.three 3 6 2 2 7 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 2 5)))
                  (.pair 3 4)))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 4 0 5 7))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 0 6 5 0 4 7))
                    (.cut 6 7
                     (.found 66)
                     (.three 3 6 2 2 7 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.pair 0 4))))
               (.swap 6 7))
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.swap 5 6))
                    (.cut 6 7
                     (.better (Eight.v 0 1 3 2 5 4 6 7))
                     (.three 2 7 3 0 7 4 2 6 5)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 2 5)))
                  (.pair 3 4))
                 (.swap 5 6))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.better (Eight.v 0 1 3 2 5 4 6 7)))
                    (.three 3 5 2 0 5 6 2 3 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 0 5)))
                  (.pair 3 4))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 0 6 5 0 4 7))
                    (.three 3 5 2 0 5 6 0 4 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.pair 0 4))))
               (.big 3 2 4))))
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.closed 5)
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 5)
                     (.closed 6))
                    (.closed 5)))
                  (.swap 5 7))
                 (.swap 5 6))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 2 6 3 0 6 4))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.swap 5 6))
                    (.cut 6 7
                     (.better (Eight.v 4 2 3 5 0 1 6 7))
                     (.three 3 7 2 2 7 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.big 4 0 1))))
               (.swap 2 3))
              (.swap 2 3))
             (.swap 2 3)))
           (.swap 5 7))
          (.swap 5 6))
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
                    (.force 4 5 2 2)
                    (.swap 4 5))
                   (.swap 4 5))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 2 6 3 0 7 4 0 6 5)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.three 2 5 3 0 5 4 0 6 7)))
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.force 6 7 4 4)
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.three 2 4 3 0 4 5 0 7 6))
                   (.three 2 4 3 0 4 5 0 6 7))))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 4 5))
                   (.swap 4 5))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 5 0 4 7))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 2 6 3 0 7 4 0 6 5)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.pair 0 4))))
               (.swap 6 7))
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.force 4 5 2 2)
                    (.swap 4 5))
                   (.swap 4 5))
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 2 6))
                    (.three 3 7 2 3 5 4 3 4 5))
                   (.swap 4 5)))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 2 6)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.three 2 5 3 0 5 4 0 6 7)))
                  (.three 2 4 3 0 4 5 2 3 7)))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.swap 4 5))
                  (.pair 3 4))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.pair 0 4))))
               (.pair 2 3)))
             (.swap 4 5))
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 2 6 3 0 6 4))
                    (.pair 3 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 5 2 4 7))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 3 7 2 2 6 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 3 5)))
                  (.pair 2 4)))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 2 6 3 0 6 4))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 2 6 3 0 6 5 0 4 7))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 3 7 2 2 6 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.big 4 0 1))))
               (.swap 6 7))
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5)))
                  (.three 3 4 5 2 4 6 2 3 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 3 5)))
                  (.pair 2 4)))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 0 5)))
                  (.pair 3 4))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 0 5)))
                  (.big 4 0 1))))
               (.big 3 2 5)))
             (.cut 3 6
              (.cut 3 7
               (.cut 4 5
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 4 5))
                   (.swap 4 5))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 2 6 3 0 6 5))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 3 6 2 2 6 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.pair 2 5)))
                  (.pair 2 4)))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.swap 4 5))
                   (.swap 4 5))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.three 3 6 2 2 6 3 0 6 5))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.three 3 6 2 2 6 3 0 7 4)))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.big 5 0 1)))
                  (.big 4 0 1))))
               (.big 3 2 6))
              (.big 3 2 7))))
           (.big 2 3 6))
          (.big 2 3 7))))
       (.cut 2 4
        (.cut 2 5
         (.cut 2 6
          (.cut 2 7
           (.cut 3 4
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.closed 0)
               (.swap 0 3))
              (.swap 0 3))
             (.swap 0 3))
            (.swap 0 3))
           (.swap 0 2))
          (.swap 0 2))
         (.swap 0 2))
        (.swap 0 2)))
      (.swap 0 1))
     (.swap 0 1))
    (.swap 0 1))
   (.swap 0 1))

theorem pass58 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) q58 = true := by
  decide +kernel

def q59 : Node :=
  (.swap 4 7)

theorem pass59 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 7) (less (less (less Any 0 4) 0 5) 0 6) q59 = true := by
  decide +kernel

def q60 : Node :=
  (.swap 4 6)

theorem pass60 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 6) (less (less Any 0 4) 0 5) q60 = true := by
  decide +kernel

def q61 : Node :=
  (.swap 4 5)

theorem pass61 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 5) (less Any 0 4) q61 = true := by
  decide +kernel

def q62 : Node :=
  (.cut 1 5
   (.cut 1 6
    (.cut 1 7
     (.cut 2 3
      (.cut 2 4
       (.cut 2 5
        (.cut 2 6
         (.cut 2 7
          (.force 1 2 0 0)
          (.swap 1 2))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 5 7))
    (.swap 5 6))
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
              (.force 2 3 0 0)
              (.swap 2 3))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 1 3))
          (.swap 6 7))
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 2 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 67)
                    (.better (Eight.v 0 2 1 3 4 6 5 7)))
                   (.cut 6 7
                    (.better (Eight.v 0 1 3 2 4 5 7 6))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 68)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 1 3 2 4 5 7 6))
                    (.better (Eight.v 0 1 3 2 4 5 7 6)))
                   (.cut 6 7
                    (.better (Eight.v 0 1 3 2 4 5 7 6))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 1 3 2 4 5 7 6))
                    (.pair 0 6))
                   (.pair 0 5))))
                (.swap 3 4))
               (.swap 2 4)))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.better (Eight.v 0 2 1 3 4 6 5 7)))
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.better (Eight.v 0 2 1 3 4 6 5 7)))
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 6))
                   (.pair 0 5))))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 1 6))
                   (.three 5 6 0 0 5 6 1 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 1))
                   (.pair 0 5)))
                 (.swap 2 4)))
               (.swap 2 4))
              (.swap 2 3)))
            (.swap 2 3))
           (.swap 1 3))
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 2 4))
              (.swap 6 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.better (Eight.v 0 2 1 3 4 6 5 7)))
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.three 1 7 3 1 6 4 0 2 5))
                   (.three 3 7 1 0 2 5 0 5 6))
                  (.three 4 6 1 0 2 5 0 5 7)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 1 6))
                   (.three 5 6 0 0 2 5 0 5 6))
                  (.three 2 6 1 0 2 5 0 5 7))
                 (.swap 3 4)))
               (.swap 2 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.better (Eight.v 0 2 1 3 4 6 5 7)))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 2 1 3 4 6 5 7))
                    (.pair 1 6))
                   (.three 5 6 0 4 7 1 0 2 5))
                  (.three 2 6 1 0 2 5 0 5 7))
                 (.three 0 2 5 1 7 6 1 6 7)))
               (.three 3 5 2 2 5 3 0 2 5))))
            (.swap 2 3))
           (.swap 1 3))))
        (.cut 2 6
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.swap 6 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.found 69))
                   (.cut 6 7
                    (.found 70)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 71)
                    (.found 72))
                   (.cut 6 7
                    (.better (Eight.v 0 1 2 4 3 5 7 6))
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 73)
                    (.pair 0 6))
                   (.pair 0 5))))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 5 6 0 2 6 1 1 6 2))
                   (.three 5 6 0 4 5 3 3 5 4))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 3 4)))
               (.swap 3 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 6 7 3 3)
                    (.better (Eight.v 0 3 1 2 4 6 5 7)))
                   (.three 3 5 4 0 3 5 0 5 6))
                  (.three 3 5 4 0 3 5 0 5 7))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.better (Eight.v 0 3 1 2 4 6 5 7))
                    (.three 5 6 0 2 6 1 1 6 2))
                   (.three 5 6 0 4 5 3 3 5 4))
                  (.three 3 5 4 0 3 5 0 5 7))
                 (.three 4 5 3 3 5 4 0 3 5)))
               (.pair 3 5))))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 4)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 5 6 0 0 6 5 4 5 7))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 4)))
                 (.pair 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.swap 1 4))
                (.swap 1 4)))
              (.swap 1 3))
             (.swap 1 3)))
           (.swap 1 3))
          (.swap 1 2))
         (.swap 1 2)))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 6 7))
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
              (.force 2 3 0 0)
              (.swap 2 3))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 1 3))
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 2 4))
               (.swap 2 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 5 6 1 1)
                    (.three 1 7 4 0 6 5 0 1 7))
                   (.three 1 7 4 0 5 6 0 1 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 74)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 1 7))
                (.swap 2 4))
               (.swap 2 4)))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 1 3)))
         (.swap 5 6))
        (.cut 2 6
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 75)
                    (.found 76))
                   (.cut 6 7
                    (.found 77)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 78)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 79)
                    (.three 5 7 0 2 7 1 1 7 2))
                   (.three 1 7 2 0 5 6 0 1 7))
                  (.three 5 7 0 1 7 2 4 5 3)))
                (.swap 3 4))
               (.swap 3 4)))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 2 6 4 0 6 5 0 1 7))
                   (.three 3 5 4 0 5 6 0 1 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 80)
                    (.three 2 6 4 0 6 5 0 1 7))
                   (.three 3 5 4 0 5 6 0 1 7))
                  (.three 4 6 2 4 5 3 0 1 7)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.three 5 6 0 4 5 3 3 5 4))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 2))
                   (.pair 0 5)))
                 (.three 4 5 3 0 4 5 0 1 7)))
               (.swap 3 4))
              (.three 3 5 4 0 3 5 0 1 7)))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.found 81))
                   (.three 1 5 4 0 5 6 0 1 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 4)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 82)
                    (.three 5 7 0 0 6 5 4 5 6))
                   (.three 1 5 4 0 5 6 0 1 7))
                  (.pair 4 5)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 5 6 0 3 6 2 2 6 3))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 4)))
                 (.pair 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 5 6 0 0 6 5 0 1 7))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.swap 2 4))
                (.swap 2 4)))
              (.swap 2 3))
             (.swap 2 3)))
           (.swap 1 3))
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.three 1 7 3 0 2 6 0 1 7))
                (.three 2 6 3 0 2 6 0 1 7))
               (.swap 3 4))
              (.three 1 7 4 0 2 6 0 1 7))
             (.three 2 6 4 0 2 6 0 1 7))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 83)
                    (.three 0 6 5 0 2 6 0 1 7))
                   (.three 1 5 4 0 2 6 0 1 7))
                  (.three 2 5 4 0 2 6 0 1 7))
                 (.three 1 7 3 0 2 6 0 1 7))
                (.three 2 6 3 0 2 6 0 1 7))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 84)
                    (.three 5 6 0 0 6 5 0 2 6))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.three 1 7 3 0 2 6 0 1 7))
                (.three 2 6 3 0 2 6 0 1 7)))
              (.three 1 7 4 0 2 6 0 1 7))
             (.three 2 6 4 0 2 6 0 1 7)))
           (.swap 1 3)))
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 85)
                    (.swap 5 6))
                   (.cut 6 7
                    (.found 86)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 87)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.three 2 7 1 1 7 2 0 1 7))
                (.swap 3 4))
               (.swap 3 4)))
             (.swap 5 6))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 3 6 4 0 6 5 0 1 7))
                   (.three 1 5 4 0 5 6 0 1 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 4)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 88)
                    (.three 5 7 0 3 6 4 0 6 5))
                   (.three 1 5 4 0 5 6 0 1 7))
                  (.pair 4 5)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 3 6))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 3))
                   (.big 5 0 4)))
                 (.pair 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 5 6 0 4 6 3 3 6 4))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.three 4 6 3 0 4 6 0 1 7))
                (.swap 3 4)))
              (.three 3 6 4 0 3 6 0 1 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 1 6 4 0 6 5 0 1 7))
                   (.three 1 5 4 0 5 6 0 1 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 4))
                   (.big 5 0 4)))
                 (.three 4 6 5 4 5 6 0 1 7))
                (.swap 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 4 6))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.pair 4 6))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 5))
                   (.big 5 0 6))
                  (.big 5 0 7))
                 (.pair 0 4))))
              (.pair 0 3))))
           (.swap 1 3))
          (.pair 0 2))))
       (.swap 1 2))
      (.swap 1 2))
     (.pair 0 1))))

theorem pass62 : Duo.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q62 = true := by
  decide +kernel

def q63 : Node :=
  (.swap 2 4)

theorem pass63 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 4) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) q63 = true := by
  decide +kernel

def q64 : Node :=
  (.swap 2 3)

theorem pass64 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 3) (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) q64 = true := by
  decide +kernel

def q65 : Node :=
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
             (.force 1 3 0 0)
             (.swap 5 7))
            (.swap 5 6))
           (.cut 3 6
            (.cut 3 7
             (.cut 4 5
              (.cut 4 6
               (.cut 4 7
                (.force 1 4 0 0)
                (.swap 6 7))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.better (Eight.v 0 1 2 4 3 6 5 7)))
                  (.cut 6 7
                   (.found 89)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.force 6 7 4 4)
                   (.better (Eight.v 0 1 2 4 3 6 5 7)))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 6 5 7))
                   (.pair 0 6))
                  (.pair 0 5)))))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 6)
                   (.closed 6))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.swap 3 4))
               (.swap 3 4)))
             (.swap 6 7))
            (.cut 3 7
             (.cut 4 5
              (.cut 4 6
               (.cut 4 7
                (.force 1 4 0 0)
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.force 5 6 3 3)
                   (.swap 5 6))
                  (.cut 6 7
                   (.found 90)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.found 91)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.swap 5 6))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.found 92))
                  (.cut 6 7
                   (.found 93)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.found 94)
                   (.three 0 6 5 0 4 6 0 3 7))
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 5 7 6))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.found 95)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.swap 5 6))
                  (.cut 6 7
                   (.found 96)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.pair 0 4))))
             (.pair 0 3))))
          (.cut 3 5
           (.cut 3 6
            (.cut 3 7
             (.force 1 3 0 0)
             (.swap 5 7))
            (.swap 5 6))
           (.cut 3 6
            (.cut 3 7
             (.cut 4 5
              (.cut 4 6
               (.cut 4 7
                (.force 1 4 0 0)
                (.swap 6 7))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.better (Eight.v 0 1 2 4 3 6 5 7)))
                  (.cut 6 7
                   (.better (Eight.v 0 3 4 1 2 5 6 7))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.force 6 7 4 4)
                   (.better (Eight.v 0 1 2 4 3 6 5 7)))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 6 5 7))
                   (.pair 0 6))
                  (.pair 0 5)))))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 6)
                   (.closed 6))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.swap 3 4))
               (.swap 3 4)))
             (.swap 6 7))
            (.cut 3 7
             (.cut 4 5
              (.cut 4 6
               (.cut 4 7
                (.force 1 4 0 0)
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.force 5 6 3 3)
                   (.swap 5 6))
                  (.cut 6 7
                   (.better (Eight.v 0 3 4 1 2 5 6 7))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 3 4 1 2 5 6 7))
                   (.pair 0 6))
                  (.pair 0 5))))
               (.swap 5 6))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.better (Eight.v 0 3 4 1 2 5 6 7)))
                  (.cut 6 7
                   (.force 4 6 3 3)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.force 5 6 3 3)
                   (.three 0 6 5 0 4 6 0 3 7))
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 5 7 6))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 3 4 1 2 5 6 7))
                   (.pair 0 6))
                  (.pair 0 5))))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.swap 5 6))
                  (.cut 6 7
                   (.better (Eight.v 0 3 4 1 2 5 6 7))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.big 4 1 2))))
             (.big 3 1 2)))))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 1 2))
    (.swap 5 7))
   (.swap 5 6))

theorem pass65 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) q65 = true := by
  decide +kernel

def q66 : Node :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.force 2 3 0 0)
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 97)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.found 98)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 1 4 3 0 4 5 1 6 7)))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.three 1 3 4 0 3 5 1 7 6))
         (.three 1 3 4 0 3 5 1 6 7))
        (.three 3 5 2 1 3 4 0 3 5))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 99))
            (.cut 6 7
             (.found 100)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 4 5 2 1 4 3 0 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 101)
             (.three 1 7 3 1 6 4 0 6 5))
            (.cut 6 7
             (.found 102)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 103)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 4 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 4 5 2 1 4 3 0 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 4 0 6 5 0 3 7))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 104)
             (.three 1 7 3 1 6 4 0 6 5))
            (.three 3 5 2 0 4 6 0 3 7))
           (.three 4 5 2 0 4 6 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.pair 0 4))))
       (.pair 0 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.force 2 3 0 0)
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 1 3 7))
           (.three 4 5 2 1 4 6 0 5 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.three 3 5 2 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 1 4)))
        (.swap 3 4))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 3 0 6 5 1 4 7))
            (.three 4 5 2 0 5 6 1 4 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 6)
             (.closed 6))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 2 4 0 0)
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
             (.three 1 7 3 1 6 4 0 6 5))
            (.three 3 5 2 0 5 6 0 3 7))
           (.three 4 5 2 1 4 6 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 4 0 6 5 0 3 7))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
             (.three 1 7 3 1 6 4 0 6 5))
            (.three 3 5 2 0 4 6 0 3 7))
           (.three 4 5 2 0 4 6 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 3 5 2 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 1 2))))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass66 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q66 = true := by
  decide +kernel

def q67 : Node :=
  (.cut 2 7
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 3 4 0 0)
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 105)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.found 106)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 107)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 108)
             (.pair 1 7))
            (.pair 2 7))
           (.three 2 7 5 1 7 6 0 5 7)))
         (.swap 3 4))
        (.swap 3 4)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 7 3 1 6 4 0 6 5))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 0 5 6 1 6 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.three 1 4 3 0 4 5 1 6 7)))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 3 4 0 3 5 0 5 6))
           (.three 1 3 4 0 3 5 0 5 7))
          (.three 1 3 4 0 3 5 1 7 6))
         (.three 1 3 4 0 3 5 1 6 7))
        (.three 3 5 2 1 3 4 0 3 5))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 109))
            (.cut 6 7
             (.found 110)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 111)
             (.found 112))
            (.three 2 7 3 2 5 4 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.found 113)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.three 5 6 0 4 5 2 2 5 4))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 4 5 2 1 4 3 0 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 0 6 5 2 5 7))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.three 2 4 3 0 4 6 2 5 7))
         (.swap 3 4)))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 114)
             (.three 1 7 4 0 6 5 0 3 6))
            (.cut 6 7
             (.found 115)
             (.pair 0 7)))
           (.three 2 3 4 0 3 6 0 5 7))
          (.three 2 3 4 2 7 5 0 3 6))
         (.three 3 6 1 2 3 4 0 3 6))
        (.three 2 3 4 0 3 6 2 5 7)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 4 0 6 5 0 3 7))
            (.three 2 5 4 0 5 6 0 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 116)
             (.three 1 7 3 1 6 4 0 6 5))
            (.three 2 7 3 2 5 4 0 5 6))
           (.three 4 6 1 4 5 2 0 3 7)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 4 5 2 2 5 4))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.three 4 5 2 1 4 3 0 4 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 4 6 1 1 6 4))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.three 4 6 1 2 4 3 0 4 6))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 2)))
          (.pair 0 4))))
       (.pair 0 3))))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.found 117)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 4 7 3 3)
             (.three 1 7 4 0 6 5 1 3 6))
            (.three 2 7 4 2 3 5 0 5 6))
           (.three 3 6 1 3 5 2 2 3 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 7 5 6))
             (.pair 1 7))
            (.pair 2 7))
           (.three 3 6 1 3 5 2 2 3 5)))
         (.three 2 3 5 1 3 6 1 4 7))
        (.three 2 3 5 1 3 6 2 4 7)))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 1 6 4 0 6 5 1 3 7))
            (.three 3 5 2 0 5 6 1 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 2 4 5 1 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.pair 1 4)))
        (.swap 3 4))
       (.pair 1 3)))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 0 6 5 2 3 7))
            (.three 2 5 4 0 5 6 2 3 7))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 2 4 5 1 4 6 2 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 3))
            (.three 5 6 0 4 5 2 2 5 4))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 0 6 5))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.pair 2 4))
         (.swap 3 4)))
       (.pair 2 3))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 3 6 1 1 6 4 0 6 5))
            (.three 3 5 2 2 5 4 0 5 6))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.three 2 4 5 1 4 6 0 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.three 5 6 0 3 5 2 2 5 4))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.three 5 6 0 3 6 1 1 6 4))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.pair 2 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 2)))
          (.big 4 1 2))))
       (.big 3 1 2)))))
   (.cut 3 4
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.force 3 4 0 0)
          (.swap 3 4))
         (.swap 3 4))
        (.swap 3 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 7)))
           (.three 2 6 4 0 2 5 0 5 7))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 7 3 1 6 4 0 2 5))
            (.three 3 7 1 2 7 3 0 2 5))
           (.three 4 6 1 2 6 4 0 2 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6))
            (.three 5 6 0 0 2 5 0 5 6))
           (.pair 2 6))
          (.three 1 4 3 0 2 5 1 6 7)))
        (.swap 3 4))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 1 3 4 0 2 5 0 5 6))
           (.three 1 3 4 0 2 5 0 5 7))
          (.three 1 3 4 0 2 5 1 7 6))
         (.three 1 3 4 0 2 5 1 6 7))
        (.three 3 5 2 2 4 3 1 3 4))))
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.three 2 3 4 0 2 5 0 5 6))
           (.three 2 3 4 0 2 5 0 5 7))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 5 6 0 3 6 1 1 6 3))
            (.three 5 6 0 4 5 2 2 3 4))
           (.three 2 6 3 2 3 4 0 2 5))
          (.three 4 5 2 1 4 3 2 3 4)))
        (.pair 2 5))
       (.three 2 3 4 0 2 5 0 3 6))
      (.three 2 3 4 0 2 5 0 3 7)))
    (.cut 3 5
     (.cut 3 6
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 2 2)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 6))
            (.pair 0 5)))
          (.swap 3 4))
         (.swap 3 4))
        (.pair 2 4))
       (.swap 6 7))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.three 1 6 4 0 2 5 1 3 7))
            (.three 3 7 1 3 5 2 0 2 5))
           (.three 2 6 4 0 2 5 0 5 7))
          (.three 0 2 5 1 4 6 1 3 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 6))
            (.three 5 6 0 3 7 1 3 5 2))
           (.pair 2 6))
          (.pair 1 4)))
        (.pair 2 4))
       (.pair 1 3)))
     (.pair 2 3))))

theorem pass67 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q67 = true := by
  decide +kernel

def q68 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 118))
             (.cut 6 7
              (.found 119)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 120)
              (.three 1 7 3 1 6 4 0 6 5))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.found 121)
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 4 5 3 3 5 4))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 1 4 3 0 4 5 1 6 7)))
         (.swap 3 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.found 122))
             (.three 1 3 4 0 3 5 0 5 6))
            (.three 1 3 4 0 3 5 0 5 7))
           (.three 1 3 4 0 3 5 1 7 6))
          (.three 1 3 4 0 3 5 1 6 7))
         (.pair 3 5))))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 1 6 3 0 6 5))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.swap 3 4))
          (.swap 3 4)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 3 7))
             (.three 3 5 4 0 5 6 0 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 123)
              (.three 5 7 0 1 7 3 1 6 4))
             (.three 3 5 4 0 5 6 0 3 7))
            (.pair 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 1 6 4 0 6 5))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 124)
              (.three 5 6 0 1 7 3 1 6 4))
             (.big 5 0 6))
            (.big 5 0 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 0 4))))
        (.pair 0 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 3 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 125)
              (.three 1 7 3 1 6 4 0 6 5))
             (.pair 3 5))
            (.pair 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.swap 3 4))
        (.pair 1 3)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 1 6 3 0 6 5))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.swap 3 4))
          (.swap 3 4)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 3 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 3 4 1 2 5 6 7))
              (.three 5 7 0 1 7 3 1 6 4))
             (.pair 3 5))
            (.pair 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 1 6 4 0 6 5))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 3 4 1 2 5 6 7))
              (.three 5 6 0 1 7 3 1 6 4))
             (.big 5 0 6))
            (.big 5 0 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.big 4 1 2))))
        (.big 3 1 2)))))
    (.swap 1 2))
   (.swap 1 2))

theorem pass68 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) q68 = true := by
  decide +kernel

def q69 : Node :=
  (.swap 1 2)

theorem pass69 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) q69 = true := by
  decide +kernel

def q70 : Node :=
  (.swap 1 2)

theorem pass70 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) q70 = true := by
  decide +kernel

def q71 : Node :=
  (.swap 6 7)

theorem pass71 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) q71 = true := by
  decide +kernel

def q72 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.pair 1 7))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.three 1 4 3 0 6 5 0 1 7))
             (.three 1 4 3 1 5 4 0 5 6))
            (.three 4 5 2 1 4 3 0 1 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 1 6 3 0 6 5))
             (.three 4 5 2 1 5 4 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 4 5 2 1 4 3 0 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.three 1 4 3 0 4 6 0 1 7))
          (.swap 3 4)))
        (.three 1 3 4 0 3 6 0 1 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 126)
              (.three 1 4 3 1 6 4 0 6 5))
             (.three 1 4 3 1 5 4 0 5 6))
            (.three 4 5 2 1 4 3 0 1 7)))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 2 1 6 4 0 6 5))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.three 4 6 2 1 4 3 0 4 6))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.big 5 0 2)))
           (.pair 0 4))))
        (.pair 0 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.pair 1 3))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 1 6 3 0 6 5))
             (.three 4 5 2 1 5 4 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 0 6 5 0 1 7))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.pair 1 4))
          (.swap 3 4)))
        (.pair 1 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.pair 1 4))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 1 6 4 0 6 5))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.big 5 0 2)))
           (.big 4 1 2))))
        (.big 3 1 2)))))
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.three 1 3 4 0 6 5 0 1 7))
             (.three 1 3 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7))
          (.swap 3 4))
         (.swap 3 4)))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 127)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 128)
              (.three 5 7 0 3 7 1 1 4 3))
             (.three 1 4 3 1 5 4 0 5 6))
            (.three 5 7 0 4 5 2 1 4 3)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 129)
              (.three 3 6 2 1 6 3 0 6 5))
             (.three 4 5 2 1 5 4 0 5 6))
            (.three 2 6 3 2 5 4 0 1 7))
           (.three 4 5 2 1 4 3 0 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 5 7 0 0 6 5 2 5 6))
             (.pair 1 5))
            (.pair 2 5))
           (.three 1 4 3 0 4 6 0 1 7))
          (.three 2 4 3 2 5 6 0 1 7)))
        (.three 1 3 4 0 3 6 0 1 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 130)
              (.three 1 6 4 0 6 5 0 1 7))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.three 3 7 1 1 4 3 2 3 4))
          (.three 2 3 4 2 6 5 0 1 7))
         (.three 2 3 4 2 5 6 0 1 7))
        (.pair 0 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (.found 131)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.found 132)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.swap 3 4))
         (.swap 3 4))
        (.pair 1 3))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 133)
              (.three 3 7 1 3 6 2 0 6 5))
             (.three 1 5 4 0 5 6 0 1 7))
            (.three 2 5 4 2 3 6 0 1 7))
           (.pair 1 4))
          (.three 2 4 5 2 3 6 0 1 7))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 134)
              (.three 5 7 0 3 7 1 3 6 2))
             (.pair 1 5))
            (.pair 2 5))
           (.pair 1 4))
          (.pair 2 4)))
        (.pair 1 3))
       (.pair 2 3)))))
   (.swap 5 6))

theorem pass72 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) q72 = true := by
  decide +kernel

def q73 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.three 1 3 4 0 6 5 0 1 7))
             (.three 1 3 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7))
          (.swap 3 4))
         (.three 1 3 4 3 5 6 0 1 7)))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 1 7))
             (.three 3 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 1 4 3 1 6 4 0 6 5))
             (.three 1 4 3 3 5 4 0 5 6))
            (.three 4 6 2 1 4 3 0 1 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 4 5 3 3 5 4))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.pair 0 5)))
           (.three 1 4 3 0 4 5 0 1 7)))
         (.swap 3 4))
        (.three 1 3 4 0 3 5 0 1 7)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.three 1 4 3 4 5 6 0 1 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 3 6 2 1 6 3))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 0 6 5 0 1 7))
             (.big 5 0 6))
            (.big 5 0 7))
           (.three 1 4 3 0 4 6 0 1 7))
          (.swap 3 4)))
        (.three 1 3 4 0 3 6 0 1 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 1 7))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.three 1 4 3 4 5 6 0 1 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.big 5 0 4)))
           (.pair 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 4 6 2 1 6 4))
             (.big 5 0 6))
            (.big 5 0 7))
           (.three 4 6 2 1 4 3 0 4 6))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 0 4))))
        (.pair 0 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.cut 6 7
              (.force 2 6 1 1)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.swap 3 4))
         (.swap 3 4))
        (.pair 1 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 1 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.pair 0 5)))
           (.pair 1 4)))
         (.swap 3 4))
        (.pair 1 3)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 0 6 5 0 1 7))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 3 6 2 1 6 3))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 3 6 2 0 6 5))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 1 4))
          (.swap 3 4)))
        (.pair 1 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 2 1 6 4 0 6 5))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 3 6 2 1 6 4))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.big 4 1 2))))
        (.big 3 1 2)))))
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.three 1 4 3 0 2 6 0 1 7))
          (.three 2 4 3 0 2 6 0 1 7))
         (.swap 3 4))
        (.three 1 3 4 0 2 6 0 1 7))
       (.three 2 3 4 0 2 6 0 1 7))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 0 6 5 0 2 6 0 1 7))
             (.three 1 5 4 0 2 6 0 1 7))
            (.three 2 5 4 0 2 6 0 1 7))
           (.three 1 4 3 0 2 6 0 1 7))
          (.three 2 4 3 0 2 6 0 1 7))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 5 6 0 0 6 5 0 2 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.three 1 4 3 0 2 6 0 1 7))
          (.three 2 4 3 0 2 6 0 1 7)))
        (.three 1 3 4 0 2 6 0 1 7))
       (.three 2 3 4 0 2 6 0 1 7)))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.three 0 6 5 0 2 6 0 1 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.pair 2 4))
         (.swap 3 4))
        (.pair 1 3))
       (.pair 2 3))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 3 7 1 3 6 2 0 6 5))
             (.three 1 5 4 0 2 6 0 1 7))
            (.three 2 5 4 0 2 6 0 1 7))
           (.pair 1 4))
          (.pair 2 4))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.three 5 6 0 3 7 1 3 6 2))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 1 4))
          (.pair 2 4)))
        (.pair 1 3))
       (.pair 2 3)))))
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.swap 3 4))
          (.swap 3 4))
         (.swap 3 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.three 1 3 4 0 6 5 0 1 7))
             (.three 1 3 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7))
          (.three 1 3 4 3 6 5 0 1 7))
         (.three 1 3 4 3 5 6 0 1 7)))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 3 6 4 0 6 5 0 1 7))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.three 1 4 3 4 5 6 0 1 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 3))
             (.big 5 0 4)))
           (.pair 4 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 4 6 3 3 6 4))
             (.big 5 0 6))
            (.big 5 0 7))
           (.three 1 4 3 0 4 6 0 1 7))
          (.swap 3 4)))
        (.three 1 3 4 0 3 6 0 1 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 1 7))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 4))
             (.big 5 0 4)))
           (.three 1 4 3 4 6 5 4 5 6))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 4 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 4 6))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 5))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 0 4))))
        (.pair 0 3))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.swap 3 4))
         (.swap 3 4))
        (.pair 1 3))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.three 1 5 4 0 5 6 0 1 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 3))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 1 4))
          (.swap 3 4)))
        (.pair 1 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 4))
             (.big 5 0 4)))
           (.pair 1 4))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 5))
             (.big 5 0 6))
            (.big 5 0 7))
           (.big 4 1 2))))
        (.big 3 1 2)))))
    (.big 2 3 4)))

theorem pass73 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) q73 = true := by
  decide +kernel

def q74 : Node :=
  (.swap 1 2)

theorem pass74 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) q74 = true := by
  decide +kernel

def q75 : Node :=
  (.swap 1 2)

theorem pass75 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 3) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) q75 = true := by
  decide +kernel

def q76 : Node :=
  (.big 1 3 4)

theorem pass76 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) q76 = true := by
  decide +kernel

def q77 : Node :=
  (.swap 3 4)

theorem pass77 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 4) (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) q77 = true := by
  decide +kernel

def q78 : Node :=
  (.cut 2 4
   (.cut 2 5
    (.cut 2 6
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.force 2 3 0 0)
          (.swap 2 3))
         (.swap 2 3))
        (.swap 2 3))
       (.swap 2 3))
      (.swap 5 7))
     (.swap 5 6))
    (.cut 2 6
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.found 135))
               (.cut 6 7
                (.found 136)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 6 7 4 4)
                (.found 137))
               (.three 2 4 3 0 4 5 0 5 6))
              (.three 2 4 3 0 4 5 0 5 7))))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 3 0 6 5 0 4 7))
               (.cut 6 7
                (.found 138)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.found 139)
                (.three 2 7 3 2 6 4 0 6 5))
               (.three 3 7 2 3 5 4 0 5 6))
              (.cut 5 7
               (.cut 6 7
                (.found 140)
                (.pair 0 6))
               (.pair 0 5))))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.three 3 5 4 0 5 6 2 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 2 4 3 0 4 5 2 6 7)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 4 0 6 5 3 5 7))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 3 4 2 0 4 6 3 5 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.three 2 3 4 0 3 5 2 7 6))
            (.three 2 3 4 0 3 5 2 6 7))
           (.pair 3 5))))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 2 6 3 0 6 5))
               (.cut 6 7
                (.found 141)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 4 5 1 3 4 2 2 4 3)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 2 6 3 0 6 5))
               (.three 4 5 1 0 5 6 0 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.pair 0 4))))
          (.swap 2 3))
         (.swap 2 3)))
       (.swap 2 3))
      (.swap 6 7))
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 5 6 2 2)
                (.three 2 4 3 0 6 5 0 2 7))
               (.three 2 4 3 0 5 6 0 2 7))
              (.cut 5 7
               (.cut 6 7
                (.found 142)
                (.pair 0 6))
               (.pair 0 5))))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.found 143))
               (.three 2 5 3 0 5 6 0 2 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 2 4 3 0 4 6 0 2 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 3 0 6 5 0 2 7))
               (.three 2 5 3 0 5 6 0 2 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.pair 2 7))
            (.three 2 3 4 3 6 5 0 2 7))
           (.three 2 3 4 3 5 6 0 2 7)))
         (.swap 5 6))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.found 144)
                (.three 3 7 2 2 4 3 3 6 4))
               (.three 2 4 3 2 5 4 0 5 6))
              (.three 4 5 1 2 4 3 0 2 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 3 6))
               (.three 4 5 1 2 5 4 0 5 6))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 4 5 1 3 4 2 2 4 3)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 4 0 6 5 0 2 7))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.three 2 4 3 0 4 6 0 2 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 3 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.pair 0 4))))
          (.three 2 3 4 0 3 6 0 2 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.three 3 4 2 2 4 3 0 2 7))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 4 6 1 2 6 4 0 6 5))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.three 4 6 1 3 4 2 2 4 3))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.big 5 0 1)))
             (.pair 0 4))))
          (.big 3 2 4))))
       (.swap 2 3))
      (.big 2 3 4))))
   (.cut 2 5
    (.cut 2 6
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.force 2 3 0 0)
          (.swap 5 7))
         (.swap 5 6))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 0 6 5 3 4 7))
               (.three 4 5 1 0 5 6 3 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 3 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 0 6 5 0 4 7))
               (.three 4 5 1 0 5 6 0 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.big 4 1 3))))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.pair 3 4))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 4 6 1 0 6 5 0 3 7))
               (.three 3 5 2 0 5 6 0 3 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 3 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 4 6 1 3 6 2 0 6 5))
               (.three 4 5 1 3 5 2 0 5 6))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.big 4 1 3))))
          (.big 3 2 4))))
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.force 2 3 0 0)
          (.swap 2 3))
         (.swap 2 3))
        (.swap 2 3)))
      (.swap 5 7))
     (.swap 5 6))
    (.cut 2 6
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 0 2 1 4 3 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 0 2 1 4 3 5 6 7))
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.force 6 7 4 4)
                (.better (Eight.v 0 2 1 4 3 5 6 7)))
               (.three 2 4 3 0 4 5 0 5 6))
              (.three 2 4 3 0 4 5 0 5 7))))
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 2)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 2 6 3 0 6 5 0 4 7))
               (.cut 6 7
                (.better (Eight.v 0 2 1 4 3 5 6 7))
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.big 4 1 3))))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 2 1 4 3 5 6 7))
                (.pair 2 6))
               (.three 3 7 2 3 5 4 3 4 5))
              (.three 4 6 1 3 4 5 0 5 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.three 3 5 4 0 5 6 2 3 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.three 2 4 3 0 4 5 2 3 7)))
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 2)
             (.pair 3 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.big 4 1 3))))
          (.pair 2 3)))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 2 6 3 0 6 5))
               (.three 4 5 1 0 5 6 3 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 3 4)))
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 2)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 3 6 2 2 6 3 0 6 5))
               (.three 4 5 1 0 5 6 0 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.big 4 1 3))))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.pair 3 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.three 4 5 1 3 5 4 0 5 6))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 3 4)))
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 2)
             (.pair 3 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 2 6))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 1)))
             (.big 4 1 3))))
          (.big 3 2 4))))
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 1 4))
            (.swap 1 4))
           (.swap 1 4))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.three 3 4 5 2 4 6 2 3 7))
            (.swap 1 4))
           (.swap 1 4))
          (.big 3 2 5)))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 1 4 0 0)
             (.swap 1 4))
            (.swap 1 4))
           (.swap 1 4))
          (.big 3 2 6))
         (.big 3 2 7))))
      (.big 2 3 6))
     (.big 2 3 7))))

theorem pass78 : Duo.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) q78 = true := by
  decide +kernel

def q79 : Node :=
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
             (.closed 0)
             (.swap 5 7))
            (.swap 5 6))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.swap 5 6))
               (.cut 6 7
                (.found 145)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.swap 1 3))
         (.swap 1 3))
        (.swap 1 3))
       (.swap 1 3))
      (.swap 1 2))
     (.swap 1 2))
    (.swap 1 2))
   (.swap 1 2))

theorem pass79 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) q79 = true := by
  decide +kernel

def q80 : Node :=
  (.swap 5 7)

theorem pass80 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) q80 = true := by
  decide +kernel

def q81 : Node :=
  (.swap 5 6)

theorem pass81 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 6) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) q81 = true := by
  decide +kernel

def q82 : Node :=
  (.cut 2 5
   (.cut 2 6
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.force 2 3 0 0)
         (.swap 2 3))
        (.swap 2 3))
       (.swap 2 3))
      (.swap 2 3))
     (.swap 6 7))
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.force 3 4 0 0)
            (.cut 5 6
             (.cut 5 7
              (.force 3 5 1 1)
              (.cut 6 7
               (.found 146)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 6))
              (.pair 0 5))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 3 5 1 1)
              (.cut 6 7
               (.found 147)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 148))
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 149)
               (.pair 1 7))
              (.cut 6 7
               (.found 150)
               (.pair 0 7)))
             (.three 2 4 3 0 4 6 0 5 7)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 2 5 3 0 5 6 0 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 0 4))))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 151)
               (.found 152))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 1 7))
              (.pair 2 7))
             (.three 3 6 4 2 7 5 1 4 6)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 153)
               (.pair 1 6))
              (.three 2 7 4 3 6 5 0 5 6))
             (.pair 3 6))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 154)
               (.found 155))
              (.three 2 5 3 2 7 4 0 5 6))
             (.three 3 5 2 3 6 4 0 5 7))
            (.three 2 4 3 2 7 5 0 4 6))
           (.three 3 4 2 3 6 5 0 4 7))))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 156))
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 157)
               (.pair 1 7))
              (.three 3 7 2 2 7 3 0 5 6))
             (.three 4 6 1 1 4 6 0 5 7)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 0 5 6 1 4 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.pair 0 5)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 5 6 0 4 6 1 1 6 4))
              (.three 5 6 0 3 5 2 2 5 3))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.three 4 6 1 3 4 2 2 4 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 3 5 2 2 5 3))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.pair 0 5)))
            (.pair 0 4))))
         (.swap 2 3)))
       (.swap 2 3))
      (.swap 2 3))
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.force 3 4 0 0)
            (.three 1 2 4 0 2 5 1 4 6))
           (.three 1 2 4 0 2 5 1 4 7))
          (.three 2 4 3 1 2 4 0 2 5))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 158)
               (.found 159))
              (.three 1 2 4 0 2 5 0 5 6))
             (.three 1 2 4 0 2 5 0 5 7))
            (.three 1 2 4 0 2 5 1 4 6))
           (.three 1 2 4 0 2 5 1 4 7))
          (.three 2 4 3 1 2 4 0 2 5))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 160)
               (.found 161))
              (.three 1 2 4 0 2 5 0 5 6))
             (.three 1 2 4 0 2 5 0 5 7))
            (.three 1 2 4 0 2 5 1 4 6))
           (.three 1 2 4 0 2 5 1 4 7))
          (.three 3 4 2 2 4 3 1 2 4))))
       (.swap 2 3))
      (.swap 2 3))))
   (.cut 2 6
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.force 2 3 1 0)
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 1 0 2 3 5 4 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 1 7))
              (.three 3 7 2 3 5 4 0 5 6))
             (.three 4 5 3 1 4 6 0 5 7)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 4 5 3 3 5 4))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 5 6 0 1 6 4 0 6 5))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 3)))
            (.three 3 4 2 0 4 6 3 5 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 3)))
            (.pair 0 4))))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 6 7 3 3)
               (.better (Eight.v 1 0 2 3 5 4 6 7)))
              (.three 1 3 4 0 3 5 0 5 6))
             (.three 1 3 4 0 3 5 0 5 7))
            (.three 1 3 4 0 3 5 1 4 6))
           (.three 1 3 4 0 3 5 1 4 7))
          (.pair 3 5))))
       (.cut 3 6
        (.cut 3 7
         (.force 2 3 1 1)
         (.swap 2 3))
        (.swap 2 3)))
      (.swap 2 3))
     (.swap 6 7))
    (.cut 2 7
     (.cut 3 4
      (.cut 3 5
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.force 3 4 0 0)
            (.three 2 4 3 1 4 6 0 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.force 3 5 1 1)
              (.three 4 5 3 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 4 0 6 5 0 2 7))
              (.three 2 5 3 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 3)))
            (.three 2 4 3 0 4 6 0 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 2 5 3 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 3)))
            (.pair 0 4))))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 6 2 2)
               (.three 1 6 4 0 6 5 0 2 7))
              (.three 2 3 4 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 2 3 5 4 6 7))
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 2 7))
           (.three 2 3 4 3 6 5 0 2 7))
          (.three 2 3 4 3 5 6 0 2 7)))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 4 0 6 5 0 2 7))
              (.three 3 5 4 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.three 2 4 3 1 4 6 0 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.three 5 6 0 4 5 3 3 5 4))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.pair 0 5)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 5 6 0 4 6 1 1 6 4))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 3)))
            (.three 4 6 1 3 4 2 2 4 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.big 5 0 3)))
            (.pair 0 4))))
         (.three 1 3 4 0 3 5 0 2 7)))
       (.cut 3 6
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 4 0 6 5 0 2 7))
              (.three 2 5 4 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 4)))
            (.three 2 4 3 1 4 6 0 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 4 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 4)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 5 6 0 1 6 4 0 6 5))
              (.big 5 0 6))
             (.big 5 0 7))
            (.three 2 4 3 0 4 6 0 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.big 5 0 6))
             (.big 5 0 7))
            (.pair 0 4))))
         (.three 2 3 4 0 3 6 0 2 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 1 6 4 0 6 5 0 2 7))
              (.three 2 5 4 0 5 6 0 2 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 4)))
            (.three 3 4 2 2 4 3 1 4 6))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.pair 4 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.big 5 0 4)))
            (.pair 1 4)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.three 5 6 0 4 6 1 1 6 4))
              (.big 5 0 6))
             (.big 5 0 7))
            (.three 4 6 1 3 4 2 2 4 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.big 5 0 6))
             (.big 5 0 7))
            (.pair 0 4))))
         (.big 3 2 4))))
      (.swap 2 3))
     (.big 2 3 4))))

theorem pass82 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) q82 = true := by
  decide +kernel

def q83 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 162))
             (.cut 6 7
              (.found 163)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 164)
              (.pair 1 7))
             (.three 3 7 2 3 4 5 0 5 6))
            (.three 4 6 1 4 5 3 3 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 4 5 3 0 5 6 1 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 1 1 6 4 0 6 5))
             (.three 3 5 2 0 5 6 3 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 3 5 2 4 5 3 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 3))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.found 165))
             (.three 1 3 4 0 3 5 0 5 6))
            (.three 1 3 4 0 3 5 0 5 7))
           (.three 1 3 4 0 3 5 1 4 6))
          (.three 1 3 4 0 3 5 1 4 7))
         (.pair 3 4))))
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 1)
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 3 7))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 1 1 6 4 0 6 5))
             (.three 3 5 2 0 5 6 0 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.big 4 1 3))))
        (.big 3 2 4))))
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.force 2 3 0 0)
        (.swap 2 3))
       (.swap 2 3))
      (.swap 2 3)))
    (.swap 6 7))
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.cut 5 6
            (.cut 5 7
             (.force 3 5 1 1)
             (.three 2 5 3 0 5 6 1 2 7))
            (.three 4 5 3 1 4 6 0 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 3 5 1 1)
             (.three 2 5 3 0 5 6 1 2 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 2 7))
             (.three 2 5 3 0 5 6 1 2 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 2 4 3 0 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 2 5 3 0 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 3))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 4 6 2 2)
              (.three 1 6 4 0 6 5 1 2 7))
             (.pair 2 7))
            (.three 3 6 4 2 3 5 0 5 7))
           (.three 2 3 5 1 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.pair 1 6))
             (.pair 2 7))
            (.pair 3 6))
           (.pair 1 4)))
         (.three 2 3 5 3 4 6 1 2 7)))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 2 7))
             (.three 2 5 3 0 5 6 1 2 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 3 4 5 1 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 2 5 3 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 4 6 1 1 6 4))
             (.three 5 6 0 3 5 2 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 3 5 2 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.pair 0 5)))
           (.big 4 1 3))))
        (.three 1 3 4 0 3 5 1 2 7)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 2 7))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 166)
              (.pair 1 7))
             (.pair 2 5))
            (.pair 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 1 6 4 0 6 5))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.three 2 4 3 0 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.big 4 1 3))))
        (.pair 2 3))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 0 3 7))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 4 6 1 1 6 4))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 2 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.big 5 0 2)))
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
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 2 7))
             (.three 2 5 3 0 5 6 1 2 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 2 4 5 1 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 4 6 1 1 6 4 0 6 5))
             (.three 2 5 3 0 5 6 1 2 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 6))
          (.big 4 1 7)))
        (.three 2 3 5 1 3 6 1 2 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 1 6 4 0 6 5 1 2 7))
             (.three 3 5 2 2 5 3 0 5 6))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 2 4 5 1 4 6 1 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 1))
             (.pair 0 5)))
           (.big 4 1 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.three 5 6 0 4 6 1 1 6 4))
             (.three 5 6 0 3 5 2 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 6))
          (.big 4 1 7)))
        (.big 3 2 5)))
      (.swap 2 3)))
    (.big 2 3 5)))

theorem pass83 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) q83 = true := by
  decide +kernel

def q84 : Node :=
  (.cut 2 6
   (.cut 2 7
    (.cut 3 4
     (.cut 3 5
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 3 4 0 0)
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 3 5 1 1)
             (.three 4 5 3 0 5 6 1 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 4 5 3 0 5 6 0 4 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 1 3))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 4 5 2 2)
             (.three 3 5 4 0 5 6 2 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 3 4 5 1 4 6 2 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.three 5 6 0 4 5 3 3 5 4))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 1 3))))
        (.pair 2 3)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.big 4 1 3))))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.three 3 5 4 0 5 6 0 3 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.big 5 0 6))
            (.big 5 0 7))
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
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 1 6))
          (.big 4 1 7)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.three 3 4 5 1 4 6 1 3 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 1 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 1 6))
          (.big 4 1 7)))
        (.big 3 2 5)))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 4 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.big 4 1 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 6))
            (.big 5 0 7))
           (.big 4 1 6))
          (.big 4 1 7)))
        (.big 3 2 6))
       (.big 3 2 7))))
    (.big 2 3 6))
   (.big 2 3 7))

theorem pass84 : Duo.check (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) q84 = true := by
  decide +kernel

def q85 : Node :=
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
             (.force 2 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 2 5 1 1)
               (.cut 6 7
                (.found 167)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.found 168)
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.swap 2 3))
         (.swap 2 3))
        (.swap 2 3))
       (.swap 1 3))
      (.swap 6 7))
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 3 4 0 0)
             (.cut 5 6
              (.cut 5 7
               (.force 3 5 1 1)
               (.pair 2 7))
              (.three 2 4 5 1 4 6 0 5 7)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 3 5 1 1)
               (.three 2 5 4 0 5 6 1 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 1 6 4 0 6 5 2 4 7))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 0 4))))
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.found 169)
                (.better (Eight.v 0 2 1 3 4 6 5 7)))
               (.cut 6 7
                (.better (Eight.v 0 1 3 2 4 5 7 6))
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
                (.pair 0 6))
               (.pair 0 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 1 3 2 4 5 7 6))
                (.pair 1 7))
               (.pair 2 7))
              (.three 3 5 4 2 4 5 1 4 6)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 1 6))
               (.three 2 5 4 3 4 5 0 5 6))
              (.pair 3 6))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.found 170)
                (.three 1 6 4 0 6 5 3 4 6))
               (.pair 2 5))
              (.pair 3 5))
             (.pair 2 4))
            (.pair 3 4))))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 0 2 1 3 4 6 5 7)))
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 1 7))
               (.pair 2 7))
              (.three 4 6 1 2 4 5 1 4 6)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 5 6 0 2 5 4 0 5 6))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.pair 0 5)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 5 6 0 4 6 1 1 6 4))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 2 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 2 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.big 6 0 1))
               (.pair 0 5)))
             (.pair 0 4))))
          (.big 3 4 5)))
        (.swap 2 3))
       (.swap 1 3))
      (.big 2 4 5)))
    (.cut 2 6
     (.cut 2 7
      (.cut 3 4
       (.cut 3 5
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.force 3 4 0 0)
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.force 3 5 1 1)
               (.three 4 5 3 0 5 6 1 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 3)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 4 5 3 0 5 6 0 4 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 3)))
             (.pair 0 4))))
          (.swap 6 7))
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 2 3 5 4 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
                (.pair 0 7)))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
                (.pair 1 7))
               (.pair 3 7))
              (.three 4 5 3 3 4 5 1 4 6)))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.three 5 6 0 4 5 3 3 5 4))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.pair 0 5)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.three 5 6 0 1 6 4 0 6 5))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 3)))
             (.pair 3 4))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 3 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 3)))
             (.pair 0 4))))
          (.big 3 4 5)))
        (.cut 3 6
         (.cut 3 7
          (.cut 4 5
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.swap 6 7))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 4)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.pair 4 5))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 0 6))
               (.big 5 0 4)))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.big 5 0 6))
              (.big 5 0 7))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.big 5 0 6))
              (.big 5 0 7))
             (.pair 0 4))))
          (.big 3 4 6))
         (.big 3 4 7)))
       (.swap 1 3))
      (.big 2 4 6))
     (.big 2 4 7)))
   (.swap 1 2))

theorem pass85 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 3) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) q85 = true := by
  decide +kernel

def q86 : Node :=
  (.big 1 4 6)

theorem pass86 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) q86 = true := by
  decide +kernel

def q87 : Node :=
  (.big 1 4 7)

theorem pass87 : Duo.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 6) (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) q87 = true := by
  decide +kernel

def q88 : Node :=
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
              (.force 2 3 0 0)
              (.swap 2 3))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 2 3))
          (.swap 5 7))
         (.swap 5 6))
        (.cut 2 6
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.swap 6 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.better (Eight.v 0 1 3 2 4 6 5 7)))
                   (.cut 6 7
                    (.found 171)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 172)
                    (.three 2 7 3 2 6 4 0 6 5))
                   (.three 3 7 2 3 5 4 0 5 6))
                  (.three 4 6 2 4 5 3 0 5 7)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.three 4 5 3 3 5 4 0 5 6))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.three 2 4 3 0 4 5 2 6 7)))
               (.swap 3 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 6 7 3 3)
                    (.better (Eight.v 0 1 3 2 4 6 5 7)))
                   (.three 2 3 4 0 3 5 0 5 6))
                  (.three 2 3 4 0 3 5 0 5 7))
                 (.three 2 3 4 0 3 5 2 7 6))
                (.three 2 3 4 0 3 5 2 6 7))
               (.pair 3 5))))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 3 6 2 2 6 3 0 6 5))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 1)))
                 (.swap 2 4))
                (.swap 2 4)))
              (.swap 2 3))
             (.swap 2 3)))
           (.swap 2 3))
          (.swap 6 7))
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 5 6 2 2)
                    (.three 2 3 4 0 6 5 0 2 7))
                   (.three 2 3 4 0 5 6 0 2 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.found 173)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 2 7))
                (.three 2 3 4 3 6 5 0 2 7))
               (.three 2 3 4 3 5 6 0 2 7)))
             (.swap 5 6))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 3 6 4 0 6 5 0 2 7))
                   (.three 2 5 4 0 5 6 0 2 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.three 2 4 3 4 5 6 0 2 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 3 6))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 4 6 3 3 6 4 0 6 5))
                   (.pair 2 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 1)))
                 (.three 2 4 3 0 4 6 0 2 7))
                (.swap 3 4)))
              (.three 2 3 4 0 3 6 0 2 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 2 6 4 0 6 5 0 2 7))
                   (.three 2 5 4 0 5 6 0 2 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.three 3 4 2 2 4 3 4 6 5))
                (.swap 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 4 6))
                   (.pair 2 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 1)))
                 (.pair 4 6))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.pair 2 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.big 6 0 1))
                   (.big 5 0 1)))
                 (.big 4 2 3))))
              (.big 3 2 4))))
           (.swap 2 3))
          (.big 2 3 4))))
       (.swap 3 4))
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
                 (.closed 0)
                 (.swap 5 7))
                (.swap 5 6))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.swap 5 6))
                   (.cut 6 7
                    (.found 174)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.big 4 2 3))))
              (.swap 2 3))
             (.swap 2 3))
            (.swap 2 3))
           (.swap 2 3))
          (.swap 5 7))
         (.swap 5 6))
        (.cut 2 6
         (.cut 2 7
          (.cut 3 4
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.force 3 4 0 0)
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.force 3 5 2 2)
                   (.three 4 5 3 0 5 6 2 4 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 2 4)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.three 4 5 3 0 5 6 0 4 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.big 4 2 3))))
              (.swap 6 7))
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.better (Eight.v 0 1 3 2 4 6 5 7)))
                   (.cut 6 7
                    (.found 175)
                    (.pair 0 7)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.found 176)
                    (.pair 2 7))
                   (.pair 3 7))
                  (.three 4 6 2 4 5 3 3 4 5)))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.three 4 5 3 3 5 4 0 5 6))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 2 4)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.three 4 6 2 2 6 4 0 6 5))
                   (.pair 3 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 3 4))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.pair 3 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.big 4 2 3))))
              (.big 3 4 5)))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.pair 2 4)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 1)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 2 6))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.big 5 0 1)))
                 (.big 4 2 3))))
              (.big 3 4 6))
             (.big 3 4 7)))
           (.swap 2 3))
          (.big 2 4 6))
         (.big 2 4 7)))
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
                 (.closed 0)
                 (.swap 3 4))
                (.swap 3 4))
               (.swap 3 4))
              (.swap 5 7))
             (.swap 5 6))
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 3 6))
                   (.pair 4 5))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.big 4 3 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.pair 0 5)))
                 (.big 4 3 6))
                (.big 4 3 7)))
              (.big 3 4 6))
             (.big 3 4 7)))
           (.cut 3 5
            (.cut 3 6
             (.cut 3 7
              (.cut 4 5
               (.cut 4 6
                (.cut 4 7
                 (.closed 0)
                 (.big 4 5 6))
                (.big 4 5 7))
               (.big 4 6 7))
              (.big 3 5 6))
             (.big 3 5 7))
            (.big 3 6 7)))
          (.big 2 5 6))
         (.big 2 5 7))
        (.big 2 6 7))))
     (.big 1 5 6))
    (.big 1 5 7))
   (.big 1 6 7))

theorem pass88 : Duo.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) (less (less (less Any 0 5) 0 6) 0 7) q88 = true := by
  decide +kernel

def q89 : Node :=
  (.big 0 5 6)

theorem pass89 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 7) (less (less Any 0 5) 0 6) q89 = true := by
  decide +kernel

def q90 : Node :=
  (.big 0 5 7)

theorem pass90 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 6) (less Any 0 5) q90 = true := by
  decide +kernel

def q91 : Node :=
  (.big 0 6 7)

theorem pass91 : Duo.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 5) Any q91 = true := by
  decide +kernel

theorem glue {L H : M 8} {i j : I} {a b : Node}
    (l : Duo.check L (less H i j) a = true)
    (r : Duo.check (more L i j) H b = true) :
    Duo.check L H (.cut i j a b) = true := by
  rw [Duo.check,l,r];rfl

def fullTree : Node :=
  (.cut 0 1 q0 (.cut 0 2 q1 (.cut 0 3 (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 q2 (.cut 1 4 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q3 (.cut 2 5 q4 q5)) q6) q7) q8) q9) (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q10 (.cut 2 6 q11 q12)) q13) q14) q15) q16) (.cut 1 6 (.cut 1 7 (.cut 2 3 q17 q18) q19) q20)))) q21) q22) q23) q24) q25) (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 (.cut 1 4 q26 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q27 q28) q29) q30) q31) q32) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q33 (.cut 2 5 (.cut 2 6 q34 q35) q36)) q37) q38) q39))) q40) (.cut 1 3 (.cut 1 4 q41 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q42 (.cut 2 6 q43 q44)) q45) q46) q47) q48) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 (.cut 2 6 q49 q50) q51) (.cut 2 5 (.cut 2 6 q52 q53) q54)) q55) q56) q57))) q58)) q59) q60) q61) (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 (.cut 1 4 q62 q63) q64) (.cut 1 3 (.cut 1 4 (.cut 1 5 q65 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 (.cut 2 6 q66 q67) q68) q69) q70) q71) (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q72 q73) q74) q75) q76))) q77) (.cut 1 4 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 q78 q79) q80) q81) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q82 (.cut 2 5 q83 q84)) q85) q86) q87)) q88))) q89) q90) q91)))))

theorem passed : Duo.check Initial Any fullTree = true :=
  (glue pass0 (glue pass1 (glue (glue (glue (glue (glue (glue (glue pass2 (glue (glue (glue (glue (glue (glue pass3 (glue pass4 pass5)) pass6) pass7) pass8) pass9) (glue (glue (glue (glue (glue (glue pass10 (glue pass11 pass12)) pass13) pass14) pass15) pass16) (glue (glue (glue pass17 pass18) pass19) pass20)))) pass21) pass22) pass23) pass24) pass25) (glue (glue (glue (glue (glue (glue (glue pass26 (glue (glue (glue (glue (glue (glue pass27 pass28) pass29) pass30) pass31) pass32) (glue (glue (glue (glue pass33 (glue (glue pass34 pass35) pass36)) pass37) pass38) pass39))) pass40) (glue (glue pass41 (glue (glue (glue (glue (glue (glue pass42 (glue pass43 pass44)) pass45) pass46) pass47) pass48) (glue (glue (glue (glue (glue (glue pass49 pass50) pass51) (glue (glue pass52 pass53) pass54)) pass55) pass56) pass57))) pass58)) pass59) pass60) pass61) (glue (glue (glue (glue (glue (glue pass62 pass63) pass64) (glue (glue (glue pass65 (glue (glue (glue (glue (glue (glue pass66 pass67) pass68) pass69) pass70) pass71) (glue (glue (glue (glue pass72 pass73) pass74) pass75) pass76))) pass77) (glue (glue (glue (glue (glue pass78 pass79) pass80) pass81) (glue (glue (glue (glue pass82 (glue pass83 pass84)) pass85) pass86) pass87)) pass88))) pass89) pass90) pass91)))))
end Relative.Packets.Duo
