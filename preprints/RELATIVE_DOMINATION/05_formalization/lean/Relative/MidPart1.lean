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

def q57 : Node :=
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
             (.pair 1 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 7))))
          (.pair 2 7))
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
             (.pair 1 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 0 5)))
          (.pair 2 7))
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
            (.pair 2 5))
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
            (.pair 2 5))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 1 5)))
          (.pair 2 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 1 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 2 7)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.big 5 0 1)))
          (.pair 2 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 2 5))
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
            (.pair 2 5))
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
            (.pair 2 5))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.force 5 7 6 6))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 0 5)))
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
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 5 4 6 7))
             (.better (Eight.v 0 2 1 3 5 4 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.pair 1 5)))
          (.pair 2 4))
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
          (.pair 2 4)))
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
             (.better (Eight.v 0 2 1 3 5 4 6 7)))
            (.big 5 0 1)))
          (.pair 2 4))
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

theorem pass57 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 5) 2 6) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q57 = true := by
  decide +kernel

def q58 : Node :=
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
               (.better (Eight.v 1 0 2 4 3 5 6 7)))
              (.pair 1 5)))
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
               (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
               (.better (Eight.v 1 0 2 4 3 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
               (.swap 5 6))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
               (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
               (.better (Eight.v 1 0 2 4 3 5 6 7))))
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

theorem pass58 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 4) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) q58 = true := by
  decide +kernel

def q59 : Node :=
  (.swap 1 2)

theorem pass59 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) q59 = true := by
  decide +kernel

def q60 : Node :=
  (.swap 5 7)

theorem pass60 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) q60 = true := by
  decide +kernel

def q61 : Node :=
  (.swap 5 6)

theorem pass61 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) q61 = true := by
  decide +kernel

def q62 : Node :=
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
            (.swap 4 5)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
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
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 6))))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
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
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 6))))
          (.pair 1 4)))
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
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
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
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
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
            (.swap 4 5))
           (.swap 4 5))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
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
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 0 2))))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass62 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q62 = true := by
  decide +kernel

def q63 : Node :=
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.swap 4 5)))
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
           (.swap 4 5))
          (.swap 4 5))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 5 7 4 4)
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))
           (.swap 4 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))
           (.pair 2 7)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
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
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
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
           (.swap 4 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.big 6 0 1))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7)))))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))))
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
         (.pair 1 4)))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.pair 0 5)))
         (.pair 2 4))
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
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))))
         (.pair 1 4)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.pair 0 5)))
         (.pair 2 4))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))
           (.pair 0 5)))
         (.big 4 0 2)))))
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
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))))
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
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.big 6 0 1))))
         (.pair 1 4)))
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
           (.pair 0 5)))
         (.pair 2 4))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.pair 2 5))
          (.swap 4 5))
         (.pair 2 4))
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
           (.swap 4 5))
          (.swap 4 5))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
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

theorem pass63 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q63 = true := by
  decide +kernel

def q64 : Node :=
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
            (.better (Eight.v 0 2 1 3 6 7 4 5))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 6 7 4 5))
            (.pair 0 6))
           (.swap 4 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 0 2 1 3 6 7 4 5)))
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
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
          (.pair 2 6))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 6 7 4 5))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 6 7 4 5))
            (.pair 0 7)))
          (.pair 2 6))))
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
          (.pair 2 6))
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
            (.force 6 7 2 2)
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7)))))
         (.swap 6 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.better (Eight.v 1 0 2 4 3 5 6 7))))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 6))))
         (.pair 1 4)))
       (.pair 2 4))
      (.swap 6 7))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 6 7 4 5))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 6 7 4 5))
            (.pair 1 6))))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 0 7)))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 4 3 5 6 7))
            (.pair 1 6)))
          (.pair 2 6))
         (.pair 1 4)))
       (.pair 2 4))
      (.pair 1 3)))
    (.pair 2 3)))

theorem pass64 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) 2 5) q64 = true := by
  decide +kernel

def q65 : Node :=
  (.swap 4 5)

theorem pass65 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 4) q65 = true := by
  decide +kernel

def q66 : Node :=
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
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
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
            (.force 2 5 1 1)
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
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 6))))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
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
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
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
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 1 5)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.big 5 0 2)))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.force 6 7 5 5)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6))))
          (.swap 0 4))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 6)))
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

theorem pass66 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) 2 6) q66 = true := by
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
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.force 5 7 4 4)
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 6))
            (.pair 2 7)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 1 7))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 3 4 6 5 7))
             (.pair 0 6))
            (.pair 2 7)))))
        (.cut 4 6
         (.cut 4 7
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
            (.pair 0 5)))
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
            (.pair 0 5))))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 1 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 1 5))))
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
             (.pair 0 6))
            (.pair 1 5)))
          (.pair 3 4)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.big 5 0 2))))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7))))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 3 4 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.better (Eight.v 1 0 2 4 3 5 6 7)))))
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
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 4 3 5 6 7))
             (.pair 1 7))
            (.pair 2 7)))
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
             (.better (Eight.v 1 0 2 4 3 5 6 7)))
            (.pair 1 5)))
          (.swap 0 4))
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

theorem pass67 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) 2 5) q67 = true := by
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
              (.better (Eight.v 1 0 2 4 3 5 6 7))))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.swap 4 5)))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7))))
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
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.pair 0 7)))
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
              (.pair 0 6))
             (.swap 4 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 4 3 5 6 7))
              (.pair 1 6))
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
              (.better (Eight.v 1 0 2 4 3 5 6 7)))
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
           (.swap 0 4))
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

theorem pass68 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) 2 3) q68 = true := by
  decide +kernel

def q69 : Node :=
  (.swap 1 2)

theorem pass69 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) 1 7) q69 = true := by
  decide +kernel

def q70 : Node :=
  (.big 1 3 6)

theorem pass70 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 7) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 6) q70 = true := by
  decide +kernel

def q71 : Node :=
  (.big 1 3 7)

theorem pass71 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) 1 6) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) q71 = true := by
  decide +kernel

def q72 : Node :=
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
                     (ready118))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.swap 5 6))
                    (.cut 6 7
                     (ready119)
                     (.found 44)))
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
                     (.better (Eight.v 0 1 3 2 5 4 6 7)))
                    (.pair 2 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (ready121))
                    (.cut 6 7
                     (ready122)
                     (.found 45)))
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
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (ready124))
                    (.cut 6 7
                     (ready125)
                     (.found 46)))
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
                    (.pair 0 5)))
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
                     (.found 47))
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
                     (.better (Eight.v 4 2 3 5 0 1 6 7))))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.pair 0 6))
                    (.swap 4 5)))
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.force 6 7 4 4)
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.swap 6 7))
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 0 6))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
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
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 0 7)))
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
                    (.swap 4 5)))
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 2 6))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 0 7)))
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 0 6))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 0 6))))))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.pair 3 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.pair 0 5)))
                  (.swap 6 7))
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 7)
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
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
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 2 6))
                    (.pair 3 5))
                   (.cut 5 7
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.pair 2 6))
                    (.pair 3 5))))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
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
                     (.better (Eight.v 2 0 1 4 3 5 6 7)))
                    (.cut 6 7
                     (.better (Eight.v 2 0 1 4 3 5 6 7))
                     (.better (Eight.v 2 0 1 4 3 5 6 7))))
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

theorem pass72 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) q72 = true := by
  decide +kernel

def q73 : Node :=
  (.swap 4 7)

theorem pass73 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 7) (less (less (less Any 0 4) 0 5) 0 6) q73 = true := by
  decide +kernel

def q74 : Node :=
  (.swap 4 6)

theorem pass74 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 6) (less (less Any 0 4) 0 5) q74 = true := by
  decide +kernel

def q75 : Node :=
  (.swap 4 5)

theorem pass75 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 5) (less Any 0 4) q75 = true := by
  decide +kernel

def q76 : Node :=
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

theorem pass76 : Middle.check (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 5) q76 = true := by
  decide +kernel

def q77 : Node :=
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
                  (.found 48)
                  (.better (Eight.v 0 2 1 3 4 6 5 7)))
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready129)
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
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.pair 0 7)))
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
                  (.better (Eight.v 0 2 1 3 4 6 5 7)))
                 (.cut 6 7
                  (.better (Eight.v 0 1 2 4 3 5 7 6))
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
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.pair 1 6))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.big 6 0 1))
                 (.pair 0 5)))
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
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 6 5 7))
                  (.big 6 0 1))
                 (.pair 0 5)))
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
                 (.pair 0 5)))))
             (.swap 2 4))))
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
                  (ready130))
                 (.cut 6 7
                  (ready131)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready132)
                  (ready133))
                 (.cut 6 7
                  (.better (Eight.v 0 1 2 4 3 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.found 49)
                  (.pair 0 6))
                 (.pair 0 5))))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.better (Eight.v 0 3 4 1 2 6 5 7)))
                 (.cut 6 7
                  (.found 50)
                  (.pair 0 7)))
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
                 (.swap 6 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.pair 0 6))
                 (.pair 0 5)))
               (.swap 6 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.better (Eight.v 0 3 1 2 4 6 5 7)))
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.better (Eight.v 0 3 1 2 4 6 5 7)))
                 (.swap 6 7))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 3 1 2 4 6 5 7))
                  (.pair 0 6))
                 (.pair 0 5)))))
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
                  (.found 51))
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

theorem pass77 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) 1 6) q77 = true := by
  decide +kernel

def q78 : Node :=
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
                  (.swap 5 6))
                 (.cut 6 7
                  (ready137)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready138)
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
                  (ready139)
                  (ready140))
                 (.cut 6 7
                  (ready141)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready142)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready143)
                  (.found 52))
                 (.cut 6 7
                  (.found 53)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.found 54)
                  (.pair 0 6))
                 (.pair 0 5))))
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
                  (.better (Eight.v 0 1 3 2 4 6 5 7)))
                 (.cut 6 7
                  (ready147)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready148)
                  (.better (Eight.v 0 1 3 2 4 6 5 7)))
                 (.cut 6 7
                  (ready149)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.found 55)
                  (.pair 0 6))
                 (.pair 0 5))))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 2 6))
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 2))
                 (.pair 0 5)))
               (.swap 3 4)))
             (.swap 3 4))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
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
                 (.pair 0 5)))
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
                 (.pair 0 5))))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.pair 2 6))
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.big 6 0 2))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.pair 2 6))
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 1 3 2 4 6 5 7))
                  (.big 6 0 2))
                 (.pair 0 5)))))
             (.pair 3 5))))
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (ready151))
                 (.cut 6 7
                  (ready152)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 56)
                  (.found 57))
                 (.cut 6 7
                  (.found 58)
                  (.pair 0 7)))
                (.pair 4 5)))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.found 59))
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
                  (.found 60))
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
               (.swap 3 4))
              (.swap 3 4))
             (.swap 3 4))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.better (Eight.v 0 2 1 3 4 5 7 6)))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 6))
                 (.pair 0 5)))
               (.pair 1 7))
              (.swap 3 4))
             (.swap 3 4)))
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready158)
                  (.found 61))
                 (.cut 6 7
                  (ready160)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready161)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 62)
                  (.found 63))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 4 3 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.found 64)
                  (.pair 0 6))
                 (.pair 0 5))))
              (.pair 2 6))
             (.swap 3 4))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 65)
                  (.better (Eight.v 0 1 3 2 4 6 5 7)))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready166)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.pair 1 7))
              (.pair 2 6))
             (.pair 3 5))))
          (.cut 3 6
           (.cut 3 7
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready167)
                  (ready168))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 5 1 2 3 6 0 4 7))
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.better (Eight.v 0 2 1 3 4 5 7 6)))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 7)))
                (.pair 4 5)))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready169)
                  (.found 66))
                 (.pair 4 5))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 5 1 2 3 6 0 4 7))
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.pair 4 5)))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 67)
                  (.found 68))
                 (.big 5 0 6))
                (.big 5 0 7))
               (.swap 3 4))
              (.swap 2 4)))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.better (Eight.v 0 2 1 3 4 5 7 6)))
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.pair 1 7))
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.better (Eight.v 0 2 1 3 4 5 7 6)))
                 (.pair 4 5))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.pair 1 7)))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 0 2 1 3 4 5 7 6))
                  (.better (Eight.v 0 2 1 3 4 5 7 6)))
                 (.big 5 0 6))
                (.big 5 0 7))
               (.pair 1 7))
              (.swap 2 4))))
           (.swap 2 3)))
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
                  (.found 69)
                  (.swap 5 6))
                 (.cut 6 7
                  (ready174)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (ready175)
                  (.pair 0 6))
                 (.pair 0 5)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 70)
                  (.swap 5 6))
                 (.cut 6 7
                  (.found 71)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.found 72)
                  (.pair 0 6))
                 (.pair 0 5))))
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
                  (ready179))
                 (.cut 6 7
                  (ready180)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready181)
                  (.found 73))
                 (.cut 6 7
                  (ready183)
                  (.pair 0 7)))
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
                  (.found 74))
                 (.big 5 0 6))
                (.big 5 0 7))
               (.swap 3 4))
              (.swap 3 4)))
            (.cut 4 5
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready185)
                  (ready186))
                 (.cut 6 7
                  (.better (Eight.v 5 1 2 3 7 0 6 4))
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.better (Eight.v 5 1 2 3 6 0 4 7))
                  (.pair 0 6))
                 (.big 5 0 4)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 75)
                  (.found 76))
                 (.cut 6 7
                  (.better (Eight.v 5 1 2 3 7 0 6 4))
                  (.pair 0 7)))
                (.pair 4 5)))
              (.pair 3 6))
             (.cut 4 6
              (.cut 4 7
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (ready189)
                  (.found 77))
                 (.big 5 0 6))
                (.big 5 0 7))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 78)
                  (.found 79))
                 (.big 5 0 6))
                (.big 5 0 7)))
              (.pair 3 6))))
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
                  (ready193)
                  (.pair 0 7)))
                (.cut 5 7
                 (.cut 6 7
                  (.closed 7)
                  (.big 6 0 4))
                 (.big 5 0 4)))
               (.cut 5 6
                (.cut 5 7
                 (.cut 6 7
                  (.found 80)
                  (.swap 5 6))
                 (.cut 6 7
                  (.found 81)
                  (.pair 0 7)))
                (.pair 4 5)))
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
   (.pair 0 1))

theorem pass78 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q78 = true := by
  decide +kernel

def q79 : Node :=
  (.swap 2 4)

theorem pass79 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 4) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) 1 3) q79 = true := by
  decide +kernel

def q80 : Node :=
  (.swap 2 3)

theorem pass80 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 3) (less (less (less (less Any 0 5) 0 6) 0 7) 1 2) q80 = true := by
  decide +kernel

def q81 : Node :=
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
                   (ready196)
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
                   (ready197)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (ready198)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.swap 5 6))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (ready199))
                  (.cut 6 7
                   (ready200)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready201)
                   (ready202))
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 5 7 6))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (ready203)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.swap 5 6))
                  (.cut 6 7
                   (ready204)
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
                   (.better (Eight.v 0 3 4 1 2 5 6 7)))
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

theorem pass81 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 5) q81 = true := by
  decide +kernel

def q82 : Node :=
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
             (ready205)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (ready206)
             (.pair 0 7)))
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
          (.force 2 4 0 0)
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (ready207)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 82)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.found 83)
             (.pair 0 6))
            (.pair 0 5)))))
        (.swap 3 4))))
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
             (ready210))
            (.cut 6 7
             (ready211)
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
             (ready212))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (.found 84)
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
             (ready214)
             (.found 85))
            (.cut 6 7
             (ready216)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (ready217)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (ready218)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 86)
             (.pair 1 6))
            (.cut 6 7
             (.found 87)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (ready221)
             (.pair 0 6))
            (.pair 0 5)))))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (ready222))
            (.cut 6 7
             (ready223)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready224)
             (.found 88))
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (ready226)
             (.pair 0 6))
            (.big 5 0 2))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (ready227)
             (.pair 0 7)))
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
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 6 5 7))
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 2 5 1 1)
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 6 5 7))
             (.pair 0 7)))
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
             (.better (Eight.v 0 3 4 1 2 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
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
             (.better (Eight.v 0 3 4 1 2 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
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
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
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
             (.better (Eight.v 0 3 4 1 2 5 6 7)))
            (.cut 6 7
             (.force 4 6 3 3)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
             (.better (Eight.v 0 3 4 1 2 5 6 7)))
            (.cut 6 7
             (.better (Eight.v 0 1 2 4 3 5 7 6))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
             (.pair 0 6))
            (.big 5 0 2))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 3 4 1 2 5 6 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.big 4 1 2))))
       (.big 3 1 2)))))
   (.swap 6 7))

theorem pass82 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 6) q82 = true := by
  decide +kernel

def q83 : Node :=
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
            (.found 89)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (ready229)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready230)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready231)
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (ready232)
            (.pair 0 6))
           (.pair 0 5))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.big 6 0 1))
           (.pair 0 5)))
         (.swap 3 4)))
       (.swap 3 4))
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
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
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
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.big 6 0 1))
           (.pair 0 5)))))
       (.swap 3 4))))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (ready233))
           (.cut 6 7
            (ready234)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready235)
            (ready236))
           (.cut 6 7
            (ready237)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready238)
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 4 3 6 5 7)))
           (.cut 6 7
            (ready239)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 4 3 6 5 7))
            (.better (Eight.v 0 2 1 4 3 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 4 3 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 4 3 6 5 7))
            (.pair 0 6))
           (.pair 0 5)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.found 90))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.big 5 0 2)))
         (.swap 3 4))
        (.swap 3 4)))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready241)
            (ready242))
           (.cut 6 7
            (ready243)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready244)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready245)
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.found 91)
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready247)
            (.found 92))
           (.cut 6 7
            (ready249)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready250)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.found 93)
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.found 94)
            (.pair 0 6))
           (.pair 0 5)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready253)
            (.found 95))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.found 96)
            (.pair 0 6))
           (.big 5 0 2)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.found 97)
            (.pair 1 7))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.found 98)
            (.pair 0 6))
           (.big 5 0 2))))
        (.swap 3 4))))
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
            (ready258)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready259)
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (ready260)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (ready261)
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.big 6 0 1))
           (.pair 0 5)))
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
           (.pair 0 5)))))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.found 99))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.big 5 0 2)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready263)
            (.found 100))
           (.pair 2 5))
          (.cut 5 7
           (.cut 6 7
            (ready265)
            (.pair 0 6))
           (.big 5 0 2))))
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
            (ready266)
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (ready267)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.force 4 7 3 3)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 3 4 1 2 7 5 6))
            (.pair 1 7))
           (.pair 2 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 3 4 1 2 7 5 6))
            (.pair 0 6))
           (.pair 0 5))))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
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
            (ready268))
           (.cut 6 7
            (ready269)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (ready270)
            (.found 101))
           (.cut 6 7
            (.better (Eight.v 0 3 4 1 2 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.found 102)
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 0 2 1 4 3 6 5 7)))
           (.cut 6 7
            (.found 103)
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
            (.better (Eight.v 0 3 4 1 2 5 6 7)))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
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
            (.better (Eight.v 0 3 4 1 2 5 6 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 3 4 1 2 5 6 7))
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
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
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
            (.better (Eight.v 0 3 4 1 2 5 6 7)))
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

theorem pass83 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) (less (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) 2 7) q83 = true := by
  decide +kernel

def q84 : Node :=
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
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 1 2 4 3 5 7 6))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.pair 2 6))
         (.swap 3 4)))
       (.swap 3 4))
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
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.pair 2 6))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.pair 2 7))
          (.pair 2 6))))
       (.swap 3 4))))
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
         (.swap 6 7))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.swap 6 7))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 6))
           (.pair 0 5)))))
       (.pair 2 5))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.pair 2 6))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.pair 2 6))))
       (.pair 2 5))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7)))
           (.cut 6 7
            (.better (Eight.v 0 1 2 4 3 5 7 6))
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
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 6 5 7))
            (.pair 0 7)))
          (.pair 2 6))
         (.pair 1 4)))
       (.pair 2 4))
      (.pair 1 3)))
    (.pair 2 3)))

theorem pass84 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 6) 2 7) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q84 = true := by
  decide +kernel

def q85 : Node :=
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
              (ready274))
             (.cut 6 7
              (ready275)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready276)
              (ready277))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready278)
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.found 104)
              (.pair 0 7)))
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
              (ready280))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (ready281)
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready282)
              (.pair 1 6))
             (.cut 6 7
              (.found 105)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready284)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 106)
              (.pair 1 6))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.found 107)
              (.pair 0 6))
             (.pair 0 5)))))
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
              (.found 108))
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
              (ready288))
             (.cut 6 7
              (ready289)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready290)
              (.found 109))
             (.cut 6 7
              (ready292)
              (.pair 0 7)))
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
              (.found 110))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready294)
              (.found 111))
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
              (ready296))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready297)
              (ready298))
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
              (ready299))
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
              (.better (Eight.v 0 3 4 1 2 5 6 7)))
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
              (.better (Eight.v 0 3 4 1 2 5 6 7)))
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
              (.better (Eight.v 0 3 4 1 2 5 6 7)))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 3 4 1 2 5 6 7))
              (.better (Eight.v 0 3 4 1 2 5 6 7)))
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

theorem pass85 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 5) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) 2 4) q85 = true := by
  decide +kernel

def q86 : Node :=
  (.swap 1 2)

theorem pass86 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) 2 3) q86 = true := by
  decide +kernel

def q87 : Node :=
  (.swap 1 2)

theorem pass87 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) 1 7) q87 = true := by
  decide +kernel

def q88 : Node :=
  (.swap 6 7)

theorem pass88 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 6) q88 = true := by
  decide +kernel

def q89 : Node :=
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
              (ready300))
             (.cut 6 7
              (.force 2 6 1 1)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.pair 0 7)))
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
              (.closed 7)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 2)))
           (.swap 3 4))
          (.swap 3 4)))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.pair 1 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready301)
              (.found 112))
             (.cut 6 7
              (ready303)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.force 2 6 1 1)
              (.pair 0 6))
             (.big 5 0 2)))
           (.pair 1 7))
          (.swap 3 4))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.force 2 4 0 0)
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready304)
              (.swap 5 6))
             (.cut 6 7
              (ready305)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.swap 5 6))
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
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready306)
              (.found 113))
             (.pair 1 5))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.big 5 0 2))))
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
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (ready308)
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
              (ready309))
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
              (.better (Eight.v 0 3 4 1 2 5 6 7)))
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
              (.swap 5 6))
             (.cut 6 7
              (ready310)
              (.pair 0 7)))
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
              (ready311)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready312)
              (.found 114))
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready314)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.pair 0 7)))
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
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.pair 2 5))
           (.swap 3 4))
          (.swap 3 4)))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready315)
              (.found 115))
             (.cut 6 7
              (ready317)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 116)
              (.found 117))
             (.cut 6 7
              (ready320)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 7)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.pair 2 5))
           (.pair 1 7))
          (.swap 3 4))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 118)
              (.swap 5 6))
             (.cut 6 7
              (ready322)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 119)
              (.swap 5 6))
             (.cut 6 7
              (.found 120)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 5 6 3 4 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready325)
              (.better (Eight.v 1 0 2 5 6 3 4 7)))
             (.pair 1 5))
            (.pair 2 5))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 121)
              (.found 122))
             (.pair 1 5))
            (.pair 2 5)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 123)
              (.pair 1 6))
             (.pair 1 5))
            (.pair 2 5))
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
              (.force 5 6 1 1)
              (.swap 5 6))
             (.cut 6 7
              (ready329)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready330)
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
              (ready331)
              (.found 124))
             (.cut 6 7
              (ready333)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready334)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 125)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.found 126)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready337)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready338)
              (ready339))
             (.pair 1 5))
            (.pair 2 5))
           (.pair 1 4))
          (.pair 2 4)))
        (.pair 1 3))
       (.pair 2 3)))))
   (.swap 5 6))

theorem pass89 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 5) q89 = true := by
  decide +kernel

def q90 : Node :=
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 6))
           (.pair 0 5)))
         (.pair 1 7))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.pair 0 5))))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.big 6 0 2))
           (.pair 0 5)))
         (.swap 3 4)))
       (.swap 3 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.pair 0 5)))
         (.pair 1 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 1 6))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.big 6 0 2))
           (.pair 0 5)))
         (.pair 1 7)))
       (.pair 3 5))))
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
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 2 6 1 1)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 7)))
          (.pair 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.swap 3 4))
        (.swap 3 4)))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 2 6 1 1)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 1 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.pair 4 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 1 7)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 2 6 1 1)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.pair 1 7))
        (.swap 3 4))))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.pair 0 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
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
            (.big 6 0 2))
           (.big 5 0 4)))
         (.pair 4 5)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.closed 7)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.force 2 6 1 1)
            (.pair 0 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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

theorem pass90 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) (less (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) 2 7) q90 = true := by
  decide +kernel

def q91 : Node :=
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
            (.better (Eight.v 0 2 1 3 4 5 7 6)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 6))
           (.pair 0 5)))
         (.pair 1 7))
        (.swap 3 4))
       (.swap 3 4)))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.force 5 7 2 2)
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.pair 0 5)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 4 3 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.pair 0 5))))
        (.pair 2 6))
       (.swap 3 4))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.pair 0 5)))
         (.pair 1 7))
        (.pair 2 6))
       (.pair 3 5))))
    (.cut 3 6
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.better (Eight.v 0 2 1 3 4 5 7 6)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.pair 4 5)))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.pair 4 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 4 5)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.swap 3 4))
        (.swap 3 4)))
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.better (Eight.v 0 2 1 3 4 5 7 6)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 1 7))
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.better (Eight.v 0 2 1 3 4 5 7 6)))
           (.pair 4 5))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 1 7)))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.better (Eight.v 0 2 1 3 4 5 7 6)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.pair 1 7))
        (.swap 3 4))))
     (.cut 3 7
      (.cut 4 5
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.big 5 0 4)))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 7)))
          (.pair 4 5)))
        (.pair 2 6))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7)))
        (.pair 2 6)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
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
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.cut 6 7
            (.better (Eight.v 0 2 1 3 4 5 7 6))
            (.pair 0 7)))
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.pair 0 6))
           (.big 5 0 4)))
         (.pair 1 4))
        (.pair 2 4))
       (.cut 4 6
        (.cut 4 7
         (.cut 5 6
          (.cut 5 7
           (.cut 6 7
            (.better (Eight.v 1 0 2 5 6 3 4 7))
            (.better (Eight.v 1 0 2 5 6 3 4 7)))
           (.big 5 0 6))
          (.big 5 0 7))
         (.pair 1 4))
        (.pair 2 4)))
      (.pair 1 3))
     (.pair 2 3))))

theorem pass91 : Middle.check (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 7) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) 2 6) q91 = true := by
  decide +kernel

def q92 : Node :=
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
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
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
             (.closed 7)
             (.better (Eight.v 1 0 2 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 4)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.better (Eight.v 1 0 2 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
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
             (.better (Eight.v 1 0 2 5 6 3 4 7)))
            (.big 5 0 6))
           (.big 5 0 7))
          (.swap 3 4))
         (.swap 3 4)))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.better (Eight.v 1 0 2 5 6 3 4 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 6))
            (.big 5 0 4)))
          (.pair 1 7))
         (.pair 3 6))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.better (Eight.v 1 0 2 5 6 3 4 7)))
            (.big 5 0 6))
           (.big 5 0 7))
          (.pair 1 7))
         (.pair 3 6))))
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
             (.big 6 0 4))
            (.big 5 0 4)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.swap 5 6))
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
           (.pair 4 5)))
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
            (.cut 6 7
             (.better (Eight.v 1 0 2 5 6 3 4 7))
             (.pair 0 7)))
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
   (.big 2 3 4))

theorem pass92 : Middle.check (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 5) 2 6) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) 2 4) q92 = true := by
  decide +kernel

def q93 : Node :=
  (.swap 1 2)

theorem pass93 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 4) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) 2 3) q93 = true := by
  decide +kernel

def q94 : Node :=
  (.swap 1 2)

theorem pass94 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 2 3) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) 1 7) q94 = true := by
  decide +kernel

def q95 : Node :=
  (.big 1 3 4)

theorem pass95 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 5) 1 6) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) 1 4) q95 = true := by
  decide +kernel

def q96 : Node :=
  (.swap 3 4)

theorem pass96 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 4) (less (less (less (less Any 0 5) 0 6) 0 7) 1 3) q96 = true := by
  decide +kernel

def q97 : Node :=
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
               (ready340))
              (.cut 6 7
               (ready341)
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
               (ready342))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (ready343)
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
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready344))
              (.cut 6 7
               (ready345)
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
               (ready346)
               (.better (Eight.v 0 1 3 2 4 6 5 7)))
              (.cut 6 7
               (ready347)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready348)
               (.pair 0 6))
              (.pair 0 5))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 2 6))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 2 6))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6))
              (.pair 0 5)))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready349))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready350)
               (.found 127))
              (.pair 3 5))
             (.cut 5 7
              (.cut 6 7
               (ready352)
               (.pair 0 6))
              (.pair 0 5))))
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
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 2 6))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 2 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6))
              (.pair 0 5)))))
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
               (ready353))
              (.cut 6 7
               (ready354)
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
               (ready355))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.found 128)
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
              (.big 5 0 1)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 129))
              (.cut 6 7
               (ready358)
               (.pair 0 7)))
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
               (.swap 5 6))
              (.cut 6 7
               (ready359)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready360)
               (.pair 0 6))
              (.pair 0 5))))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready361))
              (.cut 6 7
               (ready362)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready363)
               (ready364))
              (.cut 6 7
               (ready365)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready366)
               (.pair 0 6))
              (.pair 0 5))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.swap 5 6))
              (.cut 6 7
               (ready367)
               (.pair 0 7)))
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
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready368)
               (ready369))
              (.cut 6 7
               (.found 130)
               (.pair 0 7)))
             (.pair 3 5))
            (.pair 2 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 131)
               (.swap 5 6))
              (.cut 6 7
               (.found 132)
               (.pair 0 7)))
             (.pair 3 5))
            (.pair 0 4)))))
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
               (ready373)
               (.found 133))
              (.cut 6 7
               (ready375)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready376)
               (.pair 0 6))
              (.pair 0 5))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 3 6))
              (.cut 6 7
               (ready377)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.pair 0 5)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 134)
               (.pair 3 6))
              (.cut 6 7
               (.found 135)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready380)
               (.pair 0 6))
              (.pair 0 5)))))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready381))
              (.pair 2 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 1)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready382)
               (.found 136))
              (.pair 2 5))
             (.cut 5 7
              (.cut 6 7
               (ready384)
               (.pair 0 6))
              (.big 5 0 1))))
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
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.force 1 4 0 0)
            (.pair 2 7))
           (.pair 3 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (ready385)
               (ready386))
              (.pair 2 5))
             (.pair 3 5))
            (.pair 2 7))
           (.pair 3 6))))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.force 1 4 0 0)
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 137)
               (.swap 5 6))
              (.cut 6 7
               (.found 138)
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (ready389)
               (.pair 0 6))
              (.pair 0 5))))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready390))
              (.pair 2 5))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6))
              (.big 5 0 1)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 139)
               (.found 140))
              (.pair 2 5))
             (.cut 5 7
              (.cut 6 7
               (ready393)
               (.pair 0 6))
              (.big 5 0 1))))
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

theorem pass97 : Middle.check (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q97 = true := by
  decide +kernel

def q98 : Node :=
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
               (.better (Eight.v 0 2 1 4 3 6 5 7)))
              (.cut 6 7
               (ready394)
               (.pair 0 7)))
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
               (.better (Eight.v 0 2 1 4 3 5 6 7)))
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
            (.pair 3 4))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (ready395))
              (.cut 6 7
               (ready396)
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
               (.swap 5 6))
              (.cut 6 7
               (ready397)
               (.pair 0 7)))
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
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 6))
              (.pair 0 5)))))
          (.cut 4 6
           (.cut 4 7
            (.force 1 4 0 2)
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
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 6))
              (.pair 0 5))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 2 6))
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
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 2 6))
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 7)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 6))
              (.pair 0 5)))))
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
               (.better (Eight.v 0 2 1 4 3 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 7)))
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
               (.better (Eight.v 0 2 1 4 3 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 7)))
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
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.pair 0 7)))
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
            (.swap 1 4))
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
    (.big 2 3 7)))

theorem pass98 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 4) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) 2 3) q98 = true := by
  decide +kernel

def q99 : Node :=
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
                (ready398)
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

theorem pass99 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 2 3) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) 1 7) q99 = true := by
  decide +kernel

def q100 : Node :=
  (.swap 5 7)

theorem pass100 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 7) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) 1 6) q100 = true := by
  decide +kernel

def q101 : Node :=
  (.swap 5 6)

theorem pass101 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 6) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 5) q101 = true := by
  decide +kernel

def q102 : Node :=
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
              (ready399)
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
              (ready400)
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
              (ready401))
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
              (ready402)
              (.pair 1 7))
             (.cut 6 7
              (ready403)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (ready404)
              (.pair 0 7)))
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
              (.found 141)
              (ready406))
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
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready407)
              (.pair 1 6))
             (.cut 6 7
              (.found 142)
              (.pair 0 7)))
            (.pair 3 6))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready409)
              (ready410))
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
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready411)
              (.pair 1 6))
             (.cut 6 7
              (.found 143)
              (.pair 0 7)))
            (.pair 3 6))
           (.pair 0 4)))))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (ready413))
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
              (ready414)
              (.pair 1 7))
             (.cut 6 7
              (ready415)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.found 144)
              (.pair 0 7)))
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
              (ready417))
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
              (ready418)
              (.pair 1 7))
             (.cut 6 7
              (ready419)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.found 145)
              (.pair 0 7)))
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
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.force 3 5 1 1)
             (.cut 6 7
              (ready421)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.found 146)
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 2 2)
              (ready423))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 147)
              (.pair 1 6))
             (.cut 6 7
              (.found 148)
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (ready426)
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
              (ready427)
              (ready428))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready429)
              (.pair 1 7))
             (.pair 3 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready430)
              (.pair 1 6))
             (.cut 6 7
              (.found 149)
              (.pair 0 7)))
            (.pair 2 6))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready432)
              (ready433))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 150)
              (.pair 1 7))
             (.pair 3 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready435)
              (.pair 1 6))
             (.cut 6 7
              (.found 151)
              (.pair 0 7)))
            (.pair 2 6))
           (.pair 0 4))))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 152)
              (ready438))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready439)
              (.pair 1 6))
             (.cut 6 7
              (.found 153)
              (.pair 0 7)))
            (.pair 2 6))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 154)
              (ready442))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 155)
              (.pair 1 6))
             (.cut 6 7
              (.found 156)
              (.pair 0 7)))
            (.pair 2 6))
           (.pair 0 4))))))
      (.swap 2 3))
     (.swap 2 3))))

theorem pass102 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) 2 5) q102 = true := by
  decide +kernel

def q103 : Node :=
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
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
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
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.big 5 0 3))))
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
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 1 4)))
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
           (.cut 5 6
            (.cut 5 7
             (.force 3 5 1 1)
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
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
              (.better (Eight.v 1 0 2 3 5 4 6 7))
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
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.big 5 0 3))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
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
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.pair 3 6))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.pair 3 5))
           (.pair 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.pair 3 5))
           (.pair 0 4)))))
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
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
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
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6))
             (.big 5 0 3)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
             (.pair 3 5))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.big 5 0 3))))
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
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5)))
           (.pair 2 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
            (.pair 3 6))
           (.pair 1 4)))
         (.pair 3 5))))
      (.cut 3 6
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
             (.big 5 0 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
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
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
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
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.cut 6 7
              (.better (Eight.v 0 1 3 2 4 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.big 5 0 4)))
           (.pair 2 7))
          (.pair 3 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.big 5 0 6))
            (.big 5 0 7))
           (.pair 2 7))
          (.pair 3 6))))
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
             (.big 5 0 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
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
              (.big 6 0 1))
             (.big 5 0 4)))
           (.pair 1 4)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 2 3 5 4 6 7)))
             (.big 5 0 6))
            (.big 5 0 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 1 7))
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
        (.big 3 2 4))))
     (.swap 2 3))
    (.big 2 3 4)))

theorem pass103 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 5) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 4) q103 = true := by
  decide +kernel

def q104 : Node :=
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
             (ready445))
            (.cut 6 7
             (ready446)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready447)
             (.pair 1 7))
            (.cut 6 7
             (ready448)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 157)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (ready450)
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
             (.found 158))
            (.cut 6 7
             (ready452)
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
            (.cut 6 7
             (ready453)
             (.pair 0 7)))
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
             (ready454))
            (.swap 6 7))
           (.cut 5 7
            (.cut 6 7
             (ready455)
             (.pair 0 6))
            (.pair 0 5)))
          (.swap 6 7))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready456)
             (.pair 1 6))
            (.cut 6 7
             (.found 159)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (ready458)
             (.pair 0 6))
            (.pair 0 5)))
          (.pair 1 4)))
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
             (.better (Eight.v 1 0 3 2 5 4 6 7)))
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
             (.better (Eight.v 1 0 3 2 5 4 6 7)))
            (.cut 6 7
             (.better (Eight.v 1 0 3 2 5 4 6 7))
             (.pair 0 7)))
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

theorem pass104 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) (less (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) 2 6) q104 = true := by
  decide +kernel

def q105 : Node :=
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
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.force 3 5 1 1)
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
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
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 7))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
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
             (ready459))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (ready460)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready461)
             (.pair 1 7))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.found 160)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 6))
            (.pair 2 7))
           (.pair 3 6))
          (.pair 1 4)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 7))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 6))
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
             (ready463))
            (.cut 6 7
             (ready464)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready465)
             (.pair 1 7))
            (.cut 6 7
             (.found 161)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.found 162)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 1 6))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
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
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.cut 6 7
             (.found 163)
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
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.big 6 0 1))
            (.pair 0 5)))
          (.big 4 1 3))))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready469)
             (ready470))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (ready471)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.found 164)
             (.pair 1 7))
            (.pair 2 7))
           (.cut 5 7
            (.cut 6 7
             (.found 165)
             (.pair 0 6))
            (.pair 0 5))))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 6))
            (.pair 2 7))
           (.pair 3 6))
          (.pair 1 4)))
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
             (ready474))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready475)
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
             (ready476))
            (.pair 2 5))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.big 5 0 2)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready477)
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
             (ready478))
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
             (ready479))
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
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.cut 6 7
             (ready480)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 7))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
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
            (.pair 0 5)))
          (.big 4 1 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 1 6))
         (.big 4 1 7)))
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready481)
             (ready482))
            (.pair 2 7))
           (.pair 3 6))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 1 3 2 4 5 7 6))
             (.pair 1 7))
            (.pair 2 7))
           (.pair 3 6)))
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.pair 1 6))
            (.pair 2 7))
           (.pair 3 6))
          (.big 4 1 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.better (Eight.v 0 2 1 4 3 6 5 7))
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.pair 2 7))
           (.pair 3 6))
          (.big 4 1 6))
         (.big 4 1 7))))
      (.cut 3 7
       (.cut 4 5
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (ready483))
            (.cut 6 7
             (.found 166)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (ready485)
             (.pair 1 7))
            (.cut 6 7
             (.found 167)
             (.pair 0 7)))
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
             (.big 6 0 1))
            (.pair 0 5)))
          (.big 4 1 5)))
        (.cut 4 6
         (.cut 4 7
          (.cut 5 6
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.better (Eight.v 0 2 1 4 3 6 5 7)))
            (.cut 6 7
             (.found 168)
             (.pair 0 7)))
           (.cut 5 7
            (.cut 6 7
             (.closed 7)
             (.pair 0 6))
            (.pair 0 5)))
          (.big 4 1 6))
         (.big 4 1 7)))
       (.big 3 2 5)))
     (.swap 2 3)))
   (.big 2 3 5))

theorem pass105 : Middle.check (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 6) (less (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) 2 5) q105 = true := by
  decide +kernel

def q106 : Node :=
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
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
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
             (.big 5 0 3)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 6 7))
              (.pair 0 7)))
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
              (ready488)
              (.pair 1 7))
             (.cut 6 7
              (.better (Eight.v 0 2 1 4 3 5 7 6))
              (.pair 0 7)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 6))
             (.pair 0 5))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6))
             (.cut 6 7
              (.found 169)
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
             (.cut 6 7
              (.better (Eight.v 1 0 2 3 5 4 6 7))
              (.pair 0 7)))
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
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (ready490)
              (.pair 1 7))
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

theorem pass106 : Middle.check (more (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) 2 3) q106 = true := by
  decide +kernel

def q107 : Node :=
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
                (ready491)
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
                (ready492)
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
                (.better (Eight.v 0 2 1 3 4 6 5 7))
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
                (ready493))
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
                (.found 170)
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
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 1 3 2 4 5 7 6))
                (.pair 0 6))
               (.pair 0 5))))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 0 7)))
              (.pair 3 6))
             (.pair 1 4)))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (ready495)
                (ready496))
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
               (.cut 6 7
                (.better (Eight.v 0 2 1 3 4 6 5 7))
                (.pair 0 7)))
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
                (.better (Eight.v 0 2 1 3 4 6 5 7)))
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
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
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
               (.big 5 0 3)))
             (.swap 6 7))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
                (.pair 0 7)))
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
              (.cut 5 7
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
                (.pair 0 6))
               (.pair 0 5))))
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 7)
                (.pair 1 6))
               (.cut 6 7
                (.better (Eight.v 1 0 2 3 5 4 6 7))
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
                (.better (Eight.v 1 0 2 3 5 4 6 7)))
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

theorem pass107 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 2 3) (less (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) 1 7) q107 = true := by
  decide +kernel

def q108 : Node :=
  (.big 1 4 6)

theorem pass108 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 7) (less (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) 1 6) q108 = true := by
  decide +kernel

def q109 : Node :=
  (.big 1 4 7)

theorem pass109 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 5) 1 6) (less (less (less (less Any 0 5) 0 6) 0 7) 1 4) q109 = true := by
  decide +kernel

def q110 : Node :=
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
                   (ready497)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready498)
                   (.better (Eight.v 0 1 3 2 4 6 5 7)))
                  (.cut 6 7
                   (.better (Eight.v 0 1 2 4 3 5 7 6))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (ready499)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 2 6))
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 7)))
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
                   (.better (Eight.v 0 1 3 2 4 6 5 7)))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 6))
                  (.pair 0 5)))
                (.swap 6 7))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 2 6))
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 2 6))
                  (.swap 6 7))
                 (.cut 5 7
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 6))
                  (.pair 0 5)))))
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
                   (.found 171))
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
                   (.swap 5 6))
                  (.cut 6 7
                   (ready501)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (ready502)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.pair 2 7))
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
                   (ready503))
                  (.cut 6 7
                   (ready504)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready505)
                   (.found 172))
                  (.cut 6 7
                   (ready507)
                   (.pair 0 7)))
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
                   (.pair 0 6))
                  (.pair 0 5)))
                (.pair 4 5)))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.found 173))
                  (.pair 2 5))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.big 5 0 1)))
                (.swap 3 4))
               (.swap 3 4)))
             (.cut 4 5
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready509)
                   (ready510))
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 5 7 6))
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (ready511)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.pair 2 7))
               (.pair 3 6))
              (.cut 4 6
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready512)
                   (.found 174))
                  (.pair 2 5))
                 (.pair 3 5))
                (.pair 2 7))
               (.pair 3 6))))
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
                   (ready514)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.found 175)
                   (.swap 5 6))
                  (.cut 6 7
                   (.found 176)
                   (.pair 0 7)))
                 (.pair 4 5)))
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
                   (ready517)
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
                  (.cut 6 7
                   (ready518)
                   (.pair 0 7)))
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
                  (.cut 6 7
                   (ready519)
                   (.pair 0 7)))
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
                   (ready520)
                   (.pair 0 7)))
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 0 6))
                  (.pair 0 5)))
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (ready521)
                   (.pair 2 7))
                  (.pair 3 7))
                 (.cut 5 7
                  (.cut 6 7
                   (ready522)
                   (.pair 0 6))
                  (.pair 0 5))))
               (.cut 4 7
                (.cut 5 6
                 (.cut 5 7
                  (.cut 6 7
                   (.closed 7)
                   (.pair 2 6))
                  (.cut 6 7
                   (.better (Eight.v 0 1 3 2 4 6 5 7))
                   (.pair 0 7)))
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
                   (ready523))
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

theorem pass110 : Middle.check (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) (less (less (less (less Any 0 5) 0 6) 0 7) 1 5) q110 = true := by
  decide +kernel

def q111 : Node :=
  (.big 1 6 7)

theorem pass111 : Middle.check (more (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 1 2) 1 3) 1 4) 1 5) (less (less (less Any 0 5) 0 6) 0 7) q111 = true := by
  decide +kernel

def q112 : Node :=
  (.big 0 5 6)

theorem pass112 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 7) (less (less Any 0 5) 0 6) q112 = true := by
  decide +kernel

def q113 : Node :=
  (.big 0 5 7)

theorem pass113 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 6) (less Any 0 5) q113 = true := by
  decide +kernel

def q114 : Node :=
  (.big 0 6 7)

theorem pass114 : Middle.check (more (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) 0 5) Any q114 = true := by
  decide +kernel

end Relative.Packets.Middle
