import Relative.MidReady0
import Relative.MidReady1
import Relative.MidReady2
import Relative.MidReady3
import Relative.MidBranch
namespace Relative.Packets.Middle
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

theorem pass0 : Middle.check Initial (less Any 0 1) q0 = true := by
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

theorem pass1 : Middle.check (more Initial 0 1) (less Any 0 2) q1 = true := by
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

theorem pass2 : Middle.check (more (more Initial 0 1) 0 2) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q2 = true := by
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
              (.cut 6 7
               (.force 6 7 5 5)
               (.better (Eight.v 1 0 3 2 4 5 6 7)))))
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
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 3 2 4 5 6 7))
               (.better (Eight.v 1 0 3 2 4 5 6 7)))))))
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
               (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
               (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
               (.better (Eight.v 1 0 3 2 4 5 6 7))))
             (.swap 4 5)))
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
               (.pair 0 6))
              (.pair 0 5)))
            (.pair 0 4))))
         (.big 3 0 2)))))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass3 : Middle.check (more (more (more Initial 0 1) 0 2) 1 3) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q3 = true := by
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
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))))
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
              (ready1)
              .cycle))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.better (Eight.v 0 2 1 4 3 6 5 7)))))))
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
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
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
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 3 2 5 4 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7))))))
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
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 7 6))
              (.better (Eight.v 0 2 1 4 3 5 7 6))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 5 4 6 7))
              (.better (Eight.v 1 0 3 2 5 4 6 7)))
             (.pair 0 5))))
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
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 0 2 1 4 3 5 6 7)))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.better (Eight.v 0 2 1 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 6 5 7))
              (.better (Eight.v 0 2 1 4 3 6 5 7)))))))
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
              (.better (Eight.v 0 2 1 4 3 5 6 7)))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7))))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 7 6))
              (.better (Eight.v 0 2 1 4 3 5 7 6))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5))))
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
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 1))))
        (.big 3 0 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass4 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 5) q4 = true := by
  decide +kernel

def q5 : Node :=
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.pair 0 6))
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))))))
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
             (.force 5 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))))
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
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.pair 1 5))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.pair 0 6))
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 0 6))))))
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
             (.force 5 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.pair 0 6))
            (.big 5 0 1)))
          (.big 4 0 1))))
       (.big 3 0 2)))))
   (.swap 6 7))

theorem pass5 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 6) q5 = true := by
  decide +kernel

def q6 : Node :=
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
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.pair 1 5))))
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
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.pair 1 6))
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.pair 1 6))))))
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
             (.force 5 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.swap 4 6))
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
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
             (.force 5 7 4 4)
             (.better (Eight.v 0 2 1 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 5 6 7))
             (.better (Eight.v 0 2 1 4 3 5 6 7))))
           (.swap 4 5)))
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
             (.big 6 0 1))
            (.big 5 0 1)))
          (.big 4 0 1))))
       (.big 3 0 2)))))
   (.big 2 1 3))

theorem pass6 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) q6 = true := by
  decide +kernel

def q7 : Node :=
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
                (.found 1)
                (.found 2)))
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

theorem pass7 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 2 3) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) q7 = true := by
  decide +kernel

def q8 : Node :=
  (.swap 4 7)

theorem pass8 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 7) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) q8 = true := by
  decide +kernel

def q9 : Node :=
  (.swap 4 6)

theorem pass9 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 6) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) q9 = true := by
  decide +kernel

def q10 : Node :=
  (.swap 4 5)

theorem pass10 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 5) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) q10 = true := by
  decide +kernel

def q11 : Node :=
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
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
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
              (.better (Eight.v 0 1 2 4 3 6 5 7)))))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7))))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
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
             (.pair 0 5))))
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
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.swap 5 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 0 6))
             (.pair 0 5)))))))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7)))))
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
              (.better (Eight.v 0 1 2 4 3 6 5 7)))))))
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
             (.cut 6 7
              (.force 4 6 3 3)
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
              (.better (Eight.v 1 0 3 2 4 5 6 7))))))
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
              (.better (Eight.v 1 0 3 2 4 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 5 7 6))
              (.better (Eight.v 0 1 2 4 3 5 7 6))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5))))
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
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.big 3 0 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass11 : Middle.check (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q11 = true := by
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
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
            (.pair 1 5))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.pair 1 5)))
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
            (.pair 1 5)))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5))))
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
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.pair 1 5)))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.big 5 0 1)))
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
            (.big 5 0 1))))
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
            (.big 5 0 1)))
          (.swap 3 4))))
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
             (.force 6 7 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.pair 1 5)))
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
            (.pair 1 5)))))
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
             (.force 6 7 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.big 5 0 1)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.big 5 0 1)))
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
            (.big 5 0 1)))))))))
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
            (.cut 6 7
             (.force 4 6 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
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
            (.pair 1 5))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
            (.cut 6 7
             (.force 4 6 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.pair 1 5))))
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
            (.pair 1 5)))
          (.pair 2 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.force 4 6 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.big 5 0 1)))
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
            (.big 5 0 1))))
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
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 0 2)))))
   (.swap 6 7))

theorem pass12 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q12 = true := by
  decide +kernel

def q13 : Node :=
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
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 2 2)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5))))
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
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 2 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 6 5 7))
             (.better (Eight.v 0 1 2 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 6 5 7))
             (.better (Eight.v 0 1 2 4 3 6 5 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 6 5 7))
             (.pair 1 6))
            (.pair 1 5)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 1 2 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.big 5 0 1))))
         (.swap 3 4))))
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
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5))))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.big 5 0 1))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.swap 3 4))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.pair 1 5))))
         (.swap 5 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.pair 1 6))
            (.big 5 0 1))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 0 2 1 5 6 3 4 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.big 6 0 1))
            (.big 5 0 1)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 5 6 3 4 7))
             (.big 6 0 1))
            (.big 5 0 1)))))))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.better (Eight.v 0 1 2 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.big 5 0 1)))
          (.big 4 0 2))))
       (.big 3 0 2)))))
   (.pair 1 2))

theorem pass13 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) q13 = true := by
  decide +kernel

def q14 : Node :=
  (.swap 3 4)

theorem pass14 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) q14 = true := by
  decide +kernel

def q15 : Node :=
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
               (.cut 6 7
                (.force 6 7 5 5)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))))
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
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
                (.better (Eight.v 1 0 3 2 4 5 6 7))))
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
                (.better (Eight.v 0 2 1 3 5 4 6 7))))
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
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 5 4 6 7))
                (.better (Eight.v 0 2 1 3 5 4 6 7))))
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
                (.swap 5 6))
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 5 4 6 7))
                (.better (Eight.v 0 2 1 3 5 4 6 7))))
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

theorem pass15 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) q15 = true := by
  decide +kernel

def q16 : Node :=
  (.swap 5 7)

theorem pass16 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) q16 = true := by
  decide +kernel

def q17 : Node :=
  (.swap 5 6)

theorem pass17 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) q17 = true := by
  decide +kernel

def q18 : Node :=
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
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7))))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 7 3 3)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.force 4 7 3 3)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7)))))))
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
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 3 1)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.force 4 5 3 3)
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 6 3 3)
             (.better (Eight.v 1 0 3 2 4 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.better (Eight.v 1 0 3 2 4 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 6))))))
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
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.big 3 0 2)))))
   (.swap 6 7))

theorem pass18 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q18 = true := by
  decide +kernel

def q19 : Node :=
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
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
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
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))))))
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
           (.cut 5 7
            (.cut 6 7
             (.force 4 7 3 3)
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
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))))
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
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))))
          (.swap 3 4)))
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
           (.cut 5 7
            (.force 4 7 3 3)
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
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 7 3 3)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.force 4 7 3 3)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))))))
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
             (.pair 1 6))
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.swap 4 5)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 4 5 3 1)
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.force 4 5 3 3)
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 4 5 6 7))
             (.big 6 0 1))))))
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
   (.pair 1 2))

theorem pass19 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) 2 5) q19 = true := by
  decide +kernel

def q20 : Node :=
  (.swap 3 5)

theorem pass20 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) 2 4) q20 = true := by
  decide +kernel

def q21 : Node :=
  (.swap 3 4)

theorem pass21 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) 2 3) q21 = true := by
  decide +kernel

def q22 : Node :=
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
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.better (Eight.v 1 0 3 2 4 5 6 7)))))))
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
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
                (.pair 1 6))
               (.swap 4 5)))
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6)))
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 3 2 4 5 6 7))
                (.pair 1 6))))))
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
                (.better (Eight.v 1 0 3 2 4 5 6 7)))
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
             (.swap 0 4))
            (.swap 0 4))
           (.swap 0 4))
          (.swap 0 3))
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

theorem pass22 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) 1 7) q22 = true := by
  decide +kernel

def q23 : Node :=
  (.big 1 2 6)

theorem pass23 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 6) q23 = true := by
  decide +kernel

def q24 : Node :=
  (.big 1 2 7)

theorem pass24 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) q24 = true := by
  decide +kernel

def q25 : Node :=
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

theorem pass25 : Middle.check (more (more (more Initial 0 1) 0 2) 1 2) (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) q25 = true := by
  decide +kernel

def q26 : Node :=
  (.swap 3 7)

theorem pass26 : Middle.check (more (more (more Initial 0 1) 0 2) 0 7) (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) q26 = true := by
  decide +kernel

def q27 : Node :=
  (.swap 3 6)

theorem pass27 : Middle.check (more (more (more Initial 0 1) 0 2) 0 6) (less (less (less Any 0 3) 0 4) 0 5) q27 = true := by
  decide +kernel

def q28 : Node :=
  (.swap 3 5)

theorem pass28 : Middle.check (more (more (more Initial 0 1) 0 2) 0 5) (less (less Any 0 3) 0 4) q28 = true := by
  decide +kernel

def q29 : Node :=
  (.swap 3 4)

theorem pass29 : Middle.check (more (more (more Initial 0 1) 0 2) 0 4) (less Any 0 3) q29 = true := by
  decide +kernel

def q30 : Node :=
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

theorem pass30 : Middle.check (more (more (more Initial 0 1) 0 2) 0 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q30 = true := by
  decide +kernel

def q31 : Node :=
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

theorem pass31 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q31 = true := by
  decide +kernel

def q32 : Node :=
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
             (ready4))
            (.cut 6 7
             (ready5)
             (ready6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 4 1 6 7 0 2 3 5)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (ready7)
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 4 1 6 7 0 5 2 3))
             (.pair 0 6))))))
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
             (.better (Eight.v 4 1 5 6 0 2 3 7))))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7)))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready8)
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (ready9)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 7)))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (ready10))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready11)
             (ready12))
            (.cut 6 7
             (.better (Eight.v 4 1 5 7 0 2 3 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 4 1 5 6 0 2 3 7))
             (.better (Eight.v 4 1 5 6 0 2 3 7))))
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
             (.better (Eight.v 0 1 3 2 4 6 5 7)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))))))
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
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.better (Eight.v 0 1 3 2 4 6 5 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 6 5 7))
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 0 4))))))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 6))
            (.pair 1 5)))))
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
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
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

theorem pass32 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q32 = true := by
  decide +kernel

def q33 : Node :=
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
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 0 5))))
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
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 0 5)))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 1 5))))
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
            (.pair 0 6))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 1 5)))))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.big 5 0 1)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.big 5 0 1))))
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
            (.better (Eight.v 0 1 3 2 4 5 7 6))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 1 5)))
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
            (.better (Eight.v 0 1 3 2 4 5 7 6)))
           (.pair 1 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 1 3 2 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 1 5)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 1 3 2 4 5 7 6))
            (.better (Eight.v 0 1 3 2 4 5 7 6))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.big 5 0 1)))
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
            (.better (Eight.v 0 1 3 2 4 5 7 6)))
           (.big 5 0 1))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.big 5 0 1)))
         (.pair 0 4)))))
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
            (.pair 1 6))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.pair 1 5))))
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
            (.pair 1 6))
           (.big 5 0 1)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.big 5 0 1))))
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
            (.big 6 0 1))
           (.big 5 0 1)))
         (.pair 0 4))))
      (.swap 2 3))))
   (.swap 2 3))

theorem pass33 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 7) q33 = true := by
  decide +kernel

def q34 : Node :=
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
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 0 5)))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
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
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.pair 1 5)))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 6))
           (.pair 1 5)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.big 5 0 1)))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.pair 1 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.pair 1 5))))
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
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.big 5 0 1)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.big 5 0 1))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.big 6 0 1))
           (.big 5 0 1)))
         (.pair 0 4))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.pair 1 5)))
         (.swap 5 7))
        (.swap 5 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.better (Eight.v 0 2 1 3 5 4 6 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 6))
           (.big 5 0 1)))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.swap 5 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.pair 1 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 5 4 6 7))
            (.big 6 0 1))
           (.big 5 0 1)))
         (.pair 0 4)))))))
   (.pair 2 4))

theorem pass34 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q34 = true := by
  decide +kernel

def q35 : Node :=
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
               (.better (Eight.v 4 1 2 5 0 3 6 7))))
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
               (ready13))
              (.cut 6 7
               (.force 6 7 5 5)
               (.better (Eight.v 5 3 6 7 0 1 2 4)))))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 3))
              (.cut 6 7
               (ready15)
               (.found 4)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.cut 6 7
               (.found 5)
               (.pair 0 6))))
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
              (.cut 6 7
               (.better (Eight.v 4 1 2 5 0 3 6 7))
               (.better (Eight.v 4 1 2 5 0 3 6 7))))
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
              (.cut 6 7
               (.force 6 7 5 5)
               (.better (Eight.v 0 3 1 2 5 4 6 7)))))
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
               (.better (Eight.v 0 3 1 2 5 4 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 0 3 1 2 5 4 6 7)))
              (.pair 0 5)))
            (.pair 3 4))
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

theorem pass35 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) q35 = true := by
  decide +kernel

def q36 : Node :=
  (.swap 1 2)

theorem pass36 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) q36 = true := by
  decide +kernel

def q37 : Node :=
  (.swap 5 7)

theorem pass37 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) q37 = true := by
  decide +kernel

def q38 : Node :=
  (.swap 5 6)

theorem pass38 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) q38 = true := by
  decide +kernel

def q39 : Node :=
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
               (.found 6)
               (ready19))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 7 6))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready20))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))))))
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
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.swap 4 5)))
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
               (.better (Eight.v 0 1 3 2 4 5 7 6)))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready21)
               (ready22))
              (.cut 6 7
               (ready23)
               (.found 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))))))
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
               (.better (Eight.v 0 1 3 2 4 5 7 6)))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 5 7 6))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.pair 0 5)))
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
               (ready25)
               (.pair 1 6))
              (.cut 6 7
               (.found 8)
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.cut 6 7
               (ready27)
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.big 6 0 1))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.big 6 0 1))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.big 6 0 1))))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 7 4 4)
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 1 6)))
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
               (ready28)
               (.better (Eight.v 0 2 1 3 6 7 4 5)))
              (.cut 6 7
               (ready29)
               (.better (Eight.v 0 2 1 3 6 7 4 5))))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 0 6))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 9)
               (.better (Eight.v 0 2 1 3 6 7 4 5)))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6))))))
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
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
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
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
              (.swap 4 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.swap 4 5))
             (.swap 4 5))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.pair 1 6)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 6 7 4 5))
               (.big 6 0 1))
              (.pair 0 5)))
            (.pair 0 4))))))
       (.swap 2 3))
      (.swap 2 3))))
   (.swap 4 5))

theorem pass39 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) q39 = true := by
  decide +kernel

def q40 : Node :=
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
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 6 7 4 4)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))))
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
             (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
             (ready31))
            (.cut 6 7
             (ready32)
             (.found 10)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.found 11))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7)))))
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
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 7)))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))))
        (.cut 4 6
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
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.pair 0 5)))
          (.pair 3 4))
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
             (ready35)
             (.better (Eight.v 3 0 6 7 1 2 4 5)))
            (.cut 6 7
             (.found 12)
             (.better (Eight.v 3 0 6 7 1 2 4 5)))))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7)))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.pair 0 6))))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 4 5 2 3 6 7))
             (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
             (.better (Eight.v 0 1 3 2 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.pair 2 5)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 5 4 6 7))
             (.better (Eight.v 0 1 3 2 5 4 6 7))))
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
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 5 4 6 7))
             (.better (Eight.v 0 1 3 2 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.big 5 0 2)))
          (.pair 3 4))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 1 3 2 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 5 4 6 7))
             (.better (Eight.v 0 1 3 2 5 4 6 7))))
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
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 1 0 4 5 2 3 6 7)))))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 0 4))
       (.swap 2 3))
      (.swap 2 3))
     (.swap 2 3)))
   (.swap 6 7))

theorem pass40 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q40 = true := by
  decide +kernel

def q41 : Node :=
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
            (ready37)
            (ready38)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (ready39)
            (.better (Eight.v 5 1 6 7 0 4 2 3)))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.found 13)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.pair 0 7)))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7))))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 4 4)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))))
       (.cut 4 6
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
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 5 7 4 4)
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
            (ready41)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (ready42)
            (.found 14)))
          (.cut 5 7
           (.cut 6 7
            (ready44)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.found 15)
            (.better (Eight.v 5 1 6 7 0 4 2 3)))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready46)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready47)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.pair 0 7)))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 0 5)))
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
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 0 5))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))))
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
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))))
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
           (.pair 0 5)))
         (.pair 3 4))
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
            (.big 6 0 1))
           (.pair 0 5)))
         (.big 4 0 3))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))))
       (.pair 3 4))))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (ready48))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (ready49))
           (.pair 2 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready50)
            (.found 16))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 7 6))
            (.better (Eight.v 1 0 4 5 2 3 7 6)))
           (.pair 2 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 2 0 4 6 1 3 5 7)))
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
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.big 5 0 2)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.big 5 0 2))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.big 5 0 2)))
         (.big 4 0 3))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready52)
            (.found 17))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 1 3 2 5 4 7 6))
            (.better (Eight.v 0 1 3 2 5 4 7 6)))
           (.pair 2 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready54)
            (.found 18))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.found 19)
            (.found 20))
           (.pair 2 5))))
        (.pair 3 4))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 1 3 2 5 4 7 6))
            (.better (Eight.v 0 1 3 2 5 4 7 6)))
           (.big 5 0 2)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))
           (.big 5 0 2))))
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
            (.better (Eight.v 1 0 4 5 2 3 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))))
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
            (.better (Eight.v 0 1 3 2 4 5 7 6))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 4 5 2 3 6 7))
            (.better (Eight.v 1 0 4 5 2 3 6 7)))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.swap 0 4))
        (.swap 0 4))
       (.swap 0 4))
      (.swap 2 3)))
    (.swap 2 3)))

theorem pass41 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) 2 7) q41 = true := by
  decide +kernel

def q42 : Node :=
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 6 7 2 2)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))))))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.pair 0 5)))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 5 6 4 4)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.pair 0 5)))
         (.pair 3 4))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.pair 0 5)))
         (.big 4 0 3))))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))))))
       (.pair 3 4))))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))))
         (.swap 0 4))
        (.swap 0 4))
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
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.swap 0 4))
        (.swap 0 4))
       (.pair 2 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))))
         (.swap 0 4))
        (.swap 0 4))
       (.pair 2 4))))
    (.pair 2 5)))

theorem pass42 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) q42 = true := by
  decide +kernel

def q43 : Node :=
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
              (ready58)
              (.better (Eight.v 4 1 2 6 0 5 3 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 4 0 5 2 6 3 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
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
              (.found 21))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready60)
              (.found 22))
             (.cut 6 7
              (.better (Eight.v 1 4 5 0 2 7 3 6))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 4 1 2 6 0 5 3 7)))
             (.cut 6 7
              (ready62)
              (.better (Eight.v 4 1 2 6 0 5 3 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.better (Eight.v 1 4 0 5 2 6 3 7)))
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 3 5))
            (.swap 4 5))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 3 5))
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
              (.force 6 7 3 3)
              (.better (Eight.v 3 0 6 7 1 2 4 5)))
             (.swap 4 5))
            (.swap 4 5))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 23)
              (.better (Eight.v 3 0 6 7 1 2 4 5)))
             (.cut 6 7
              (.found 24)
              (.better (Eight.v 3 0 6 7 1 2 4 5))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 5 0 2 6 3 7))
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.better (Eight.v 1 4 0 5 2 6 3 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))
             (.cut 6 7
              (.better (Eight.v 1 4 0 5 2 6 3 7))
              (.pair 0 6))))))
         (.pair 3 4))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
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
              (.found 25))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.found 26))
             (.pair 3 5)))
           (.swap 0 4))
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

theorem pass43 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) q43 = true := by
  decide +kernel

def q44 : Node :=
  (.swap 1 2)

theorem pass44 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) q44 = true := by
  decide +kernel

def q45 : Node :=
  (.swap 6 7)

theorem pass45 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) q45 = true := by
  decide +kernel

def q46 : Node :=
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
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.swap 4 5)))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 4 6 1 1)
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.swap 4 5))
             (.swap 4 5))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 6 1 1)
               (.better (Eight.v 1 0 4 5 2 3 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 7)))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.force 5 6 1 1)
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.better (Eight.v 1 0 4 5 2 3 6 7))))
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

theorem pass46 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 4) q46 = true := by
  decide +kernel

def q47 : Node :=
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
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5))))
          (.pair 3 4))))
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
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.pair 2 5)))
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
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.pair 2 5))))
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
             (.pair 2 5)))
           (.pair 3 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.big 5 0 2)))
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
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.big 5 0 2))))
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
             (.big 5 0 2)))
           (.big 4 0 3))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.pair 2 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.pair 2 5))))
          (.pair 3 4))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.big 5 0 2)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.big 5 0 2))))
          (.pair 3 4))))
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
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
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
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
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
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.force 5 7 6 6))
             (.cut 6 7
              (.force 6 7 5 5)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 3))))
        (.pair 1 7))
       (.swap 5 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 2 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.pair 2 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 2 5))
           (.pair 3 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 2 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.pair 2 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 2 5))
           (.big 4 0 3))))
        (.pair 1 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.pair 2 5))
           (.pair 3 4))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.pair 2 5))
           (.pair 3 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 5 4 6 7))
              (.better (Eight.v 0 1 3 2 5 4 6 7))))
            (.pair 2 5))
           (.big 4 0 3))))
        (.pair 1 7))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))))
           (.pair 1 4))
          (.swap 0 4))
         (.swap 0 4))
        (.pair 1 7))
       (.swap 2 3))
      (.swap 2 3))))
   (.swap 5 6))

theorem pass47 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) 2 5) q47 = true := by
  decide +kernel

def q48 : Node :=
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
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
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
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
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
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.cut 4 5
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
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
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.swap 4 5))
            (.pair 3 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.pair 3 5)))
          (.pair 3 4))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.big 6 0 2))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.big 6 0 2))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.big 6 0 2))))))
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
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.big 6 0 2))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 2 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.big 6 0 2))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.big 6 0 2))))))
         (.pair 3 4))))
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
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 3 5)))
           (.pair 1 4))
          (.swap 0 4))
         (.swap 0 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 3 5))
           (.pair 1 4))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 1 5))
            (.swap 0 5))
           (.pair 1 4))
          (.swap 0 4))
         (.swap 0 4))
        (.swap 2 3))
       (.swap 2 3))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.better (Eight.v 0 2 1 3 4 5 7 6)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))))))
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
              (.force 5 7 4 2)
              (.better (Eight.v 0 2 1 3 4 5 7 6)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.pair 0 7)))
            (.swap 4 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 4 1)
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.pair 1 7))
       (.pair 2 6))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 2 1 3 4 5 7 6))
              (.better (Eight.v 0 2 1 3 4 5 7 6))))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 3 5)))
           (.pair 1 4))
          (.pair 2 4))
         (.swap 0 4))
        (.pair 1 7))
       (.pair 2 6))
      (.cut 3 6
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.pair 1 5))
            (.pair 2 5))
           (.pair 1 4))
          (.pair 2 4))
         (.swap 0 4))
        (.pair 1 7))
       (.pair 2 6)))))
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
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
          (.swap 5 6))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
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
              (.big 6 0 3))
             (.big 5 0 3)))
           (.big 4 0 3))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 4 6))
             (.swap 4 5))
            (.swap 4 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.swap 4 5)))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.swap 4 5))
            (.pair 3 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 7)))
            (.pair 3 5)))
          (.pair 3 4))))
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
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 3 6))
             (.pair 3 5)))
           (.pair 1 4))
          (.swap 0 4))
         (.swap 0 4))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.better (Eight.v 1 0 4 5 2 3 6 7))))
            (.pair 3 5))
           (.pair 1 4))
          (.swap 0 4))
         (.swap 0 4)))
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
    (.big 2 1 3)))

theorem pass48 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 4) 2 5) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) 2 3) q48 = true := by
  decide +kernel

def q49 : Node :=
  (.swap 1 2)

theorem pass49 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 2 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 7) q49 = true := by
  decide +kernel

def q50 : Node :=
  (.big 1 2 3)

theorem pass50 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) 1 7) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q50 = true := by
  decide +kernel

def q51 : Node :=
  (.swap 2 3)

theorem pass51 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 3) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) q51 = true := by
  decide +kernel

def q52 : Node :=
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
                    (ready67))
                   (.pair 0 5)))
                 (.swap 6 7))
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.swap 5 6))
                   (.cut 6 7
                    (ready68)
                    (.found 27)))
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
                    (ready70))
                   (.cut 6 7
                    (ready71)
                    (ready72)))
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 7)
                    (.pair 0 6))
                   (.swap 4 5)))
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.force 6 7 4 4)
                    (ready73))
                   (.swap 6 7))
                  (.cut 5 7
                   (.cut 6 7
                    (ready74)
                    (.pair 0 6))
                   (.cut 6 7
                    (.found 28)
                    (.pair 0 6))))))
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
                    (.better (Eight.v 3 4 5 0 1 2 6 7))))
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
                    (.better (Eight.v 3 0 4 5 1 2 6 7)))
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
                    (.better (Eight.v 3 0 4 5 1 2 6 7))))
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

theorem pass52 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 4) q52 = true := by
  decide +kernel

def q53 : Node :=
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
              (ready76)
              (.found 29)))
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
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 6 5 7))
              (.pair 0 6))
             (.pair 1 5)))))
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
              (.found 30))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
              (.swap 5 6))
             (.cut 6 7
              (ready79)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready80)
              (.pair 1 6))
             (.pair 1 5))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (ready81))
             (.cut 6 7
              (ready82)
              (.found 31)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready84)
              (ready85))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready86)
              (.pair 1 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (ready87)
              (.found 32)))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
              (.found 33))
             (.pair 1 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 4 3 6 5 7)))
             (.cut 6 7
              (ready90)
              (.found 34)))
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
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 6 5 7))
              (.pair 0 6))
             (.pair 1 5)))))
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
              (.better (Eight.v 3 4 5 0 1 2 6 7)))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
              (.better (Eight.v 3 0 4 5 1 2 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 1 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.pair 0 7)))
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
              (.better (Eight.v 3 0 4 5 1 2 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.better (Eight.v 3 0 4 5 1 2 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.pair 1 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 3 0 4 5 1 2 6 7))
              (.better (Eight.v 3 0 4 5 1 2 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.big 4 0 2))))
        (.big 3 1 2)))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass53 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q53 = true := by
  decide +kernel

def q54 : Node :=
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
           (.better (Eight.v 1 0 2 4 3 5 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 6))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.force 6 7 4 4)
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.swap 6 7))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))))))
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
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
           (ready92))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (ready93)
           (ready94))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 7 6))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 7)))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (ready95)
           (.pair 2 6)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 6))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.pair 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.pair 0 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 2 6)))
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
           (ready96))
          (.swap 6 7))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))))
        (.swap 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (ready97)
           (.pair 2 6))
          (.cut 6 7
           (ready98)
           (.pair 1 7)))
         (.cut 5 7
          (.cut 6 7
           (.found 35)
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 6))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.found 36)
           (.pair 2 6))
          (.swap 6 7))
         (.cut 5 7
          (.cut 6 7
           (.found 37)
           (.pair 0 6))
          (.cut 6 7
           (.found 38)
           (.pair 0 6))))))
      (.cut 4 6
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.force 6 7 3 3)
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.swap 6 7))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.pair 0 5)))
        (.swap 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 1 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))
          (.pair 0 5)))
        (.pair 0 4))))))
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
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.pair 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.force 6 7 4 4)
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.swap 6 7))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 6))
          (.pair 1 5)))))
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
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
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
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.pair 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.pair 1 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 2 6)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.pair 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 6))
          (.pair 1 5)))))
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
           (.pair 1 6))
          (.big 5 0 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.big 5 0 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 2 6)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.big 5 0 1)))
        (.pair 0 4))))
     (.pair 1 3))))

theorem pass54 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) 3 4) q54 = true := by
  decide +kernel

def q55 : Node :=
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
           (ready103))
          (.cut 6 7
           (.force 6 7 5 5)
           (ready104))))
        (.swap 6 7))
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
           (.pair 0 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 6))))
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
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
           (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
           (ready105))
          (.cut 6 7
           (ready106)
           (.found 39)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.cut 6 7
           (.found 40)
           (.pair 1 6))))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (ready109)
           (.found 41))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 7 6))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (ready111)
           (.pair 1 6))
          (.cut 6 7
           (.found 42)
           (.pair 0 7)))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (ready113)
           (.pair 2 6)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.cut 6 7
           (ready114)
           (.pair 0 6))))
        (.pair 2 4)))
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
           (.pair 1 6))
          (.pair 0 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.better (Eight.v 1 0 2 4 3 5 6 7)))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 1 6))
          (.pair 0 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 6 7))
           (.pair 2 6)))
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
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.pair 1 5)))
        (.swap 6 7))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (ready115))
          (.cut 6 7
           (ready116)
           (.found 43)))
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
           (.better (Eight.v 0 2 1 3 5 4 6 7)))
          (.big 5 0 1)))
        (.swap 6 7))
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
           (.better (Eight.v 3 0 4 5 1 2 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.pair 1 5)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 3 0 4 5 1 2 6 7))
           (.better (Eight.v 3 0 4 5 1 2 6 7)))
          (.cut 6 7
           (.better (Eight.v 3 0 4 5 1 2 6 7))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.pair 1 5))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 3 0 4 5 1 2 6 7))
           (.pair 2 6)))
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
           (.better (Eight.v 3 0 4 5 1 2 6 7)))
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.better (Eight.v 0 2 1 3 5 4 6 7))))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 1 6))
          (.big 5 0 1)))
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 3 0 4 5 1 2 6 7))
           (.better (Eight.v 3 0 4 5 1 2 6 7)))
          (.cut 6 7
           (.better (Eight.v 1 0 2 4 3 5 7 6))
           (.pair 0 7)))
         (.cut 5 7
          (.cut 6 7
           (.better (Eight.v 0 2 1 3 5 4 6 7))
           (.pair 1 6))
          (.big 5 0 1))))
       (.cut 4 7
        (.cut 5 6
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 2 6))
          (.cut 6 7
           (.better (Eight.v 3 0 4 5 1 2 6 7))
           (.pair 2 6)))
         (.cut 5 7
          (.cut 6 7
           (.closed 7)
           (.pair 0 6))
          (.big 5 0 1)))
        (.big 4 0 2))))
     (.big 3 1 2))))

theorem pass55 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 3 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) 2 7) q55 = true := by
  decide +kernel

def q56 : Node :=
  (.swap 6 7)

theorem pass56 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 7) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) 2 6) q56 = true := by
  decide +kernel

end Relative.Packets.Middle
