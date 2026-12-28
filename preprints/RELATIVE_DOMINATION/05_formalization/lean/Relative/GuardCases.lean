import Relative.GuardTree
namespace Relative.Packets
open ShapeTree
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option Elab.async false

def q0 : Branch :=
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

theorem pass0 : Packets.verify Initial (less Any 0 1) q0 = true := by
  decide +kernel

def q1 : Branch :=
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

theorem pass1 : Packets.verify (more Initial 0 1) (less Any 0 2) q1 = true := by
  decide +kernel

def q2 : Branch :=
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

theorem pass2 : Packets.verify (more (more Initial 0 1) 0 2) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q2 = true := by
  decide +kernel

def q3 : Branch :=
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
              (.pair 0 5 3)))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 6 3))
              (.pair 0 5 4)))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.big 3 0 2 6))
        (.big 3 0 2 7))))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass3 : Packets.verify (more (more (more Initial 0 1) 0 2) 1 3) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) 2 4) q3 = true := by
  decide +kernel

def q4 : Branch :=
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
               (.better (Eight.v 0 2 1 4 3 5 6 7)))
              (.pair 0 5 3)))
            (.pair 1 4 6))
           (.pair 1 4 7)))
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
              (.pair 0 5 4)))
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
               (.pair 0 6 3))
              (.pair 0 5 4)))
            (.pair 1 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 1 4 6))
           (.pair 1 4 7)))
         (.pair 2 3 6))
        (.pair 2 3 7)))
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
              (.pair 0 5 3)))
            (.big 4 0 1 6))
           (.big 4 0 1 7)))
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
              (.pair 0 5 4)))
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
               (.pair 0 6 3))
              (.pair 0 5 4)))
            (.big 4 0 1 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 1 6))
           (.big 4 0 1 7)))
         (.big 3 0 2 6))
        (.big 3 0 2 7))))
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
               (.better (Eight.v 0 2 1 4 3 5 6 7)))
              (.cut 6 7
               (.better (Eight.v 0 2 1 4 3 5 6 7))
               (.better (Eight.v 0 2 1 4 3 5 6 7))))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 3))
              (.pair 1 5 4)))
            (.pair 1 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 1 4 6))
           (.pair 1 4 7)))
         (.pair 2 3 6))
        (.pair 2 3 7))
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
              (.pair 1 5 4)))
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
               (.pair 0 6 3))
              (.pair 1 5 4)))
            (.big 4 0 1 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.big 4 0 1 6))
           (.big 4 0 1 7)))
         (.pair 2 3 6))
        (.pair 2 3 7))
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
               (.pair 0 6 3))
              (.big 5 0 1 4)))
            (.big 4 0 1 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.big 4 0 1 6))
           (.big 4 0 1 7)))
         (.big 3 0 2 6))
        (.big 3 0 2 7))))
     (.big 2 1 3 6))
    (.big 2 1 3 7)))

theorem pass4 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 2 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) 2 3) q4 = true := by
  decide +kernel

def q5 : Branch :=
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

theorem pass5 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 2 3) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) 1 7) q5 = true := by
  decide +kernel

def q6 : Branch :=
  (.swap 4 7)

theorem pass6 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 1 7) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) 1 6) q6 = true := by
  decide +kernel

def q7 : Branch :=
  (.swap 4 6)

theorem pass7 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 1 6) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) 1 5) q7 = true := by
  decide +kernel

def q8 : Branch :=
  (.swap 4 5)

theorem pass8 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 1 5) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 4) q8 = true := by
  decide +kernel

def q9 : Branch :=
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
              (.pair 1 6 2))
             (.pair 0 5 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 1 7 2)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 3))
             (.pair 0 5 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 6 7 4 4)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.swap 6 7))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 0 1 2 4 3 6 5 7))
              (.pair 0 6 3))
             (.pair 0 5 4)))))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.pair 0 5 6))
            (.pair 0 5 7))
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
              (.pair 1 7 2)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.force 5 6 3 3)
              (.swap 5 6))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 0 7 3)))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 0 6 4))
             (.pair 0 5 4))))
          (.swap 5 6))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5 6))
            (.pair 0 5 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 0 5 6))
            (.pair 0 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.pair 0 5 6))
            (.pair 0 5 7))
           (.big 4 0 2 3))))
        (.big 3 0 2 4))))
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
              (.pair 1 6 2))
             (.pair 0 5 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 0 1 2 4 3 6 5 7)))
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.pair 1 7 2)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 3))
             (.pair 0 5 4)))
           (.big 4 0 2 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.pair 0 5 6))
            (.pair 0 5 7))
           (.big 4 0 2 6))
          (.big 4 0 2 7)))
        (.big 3 0 2 6))
       (.big 3 0 2 7))))
    (.swap 5 7))
   (.swap 5 6))

theorem pass9 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) 2 5) q9 = true := by
  decide +kernel

def q10 : Branch :=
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
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 1 5 6))
            (.pair 1 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.pair 1 5 6))
            (.pair 0 6 7))
           (.pair 2 4 3)))
         (.swap 3 4))
        (.pair 2 3 4)))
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
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.pair 2 4 3)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 1 6))
            (.big 5 0 1 7))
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
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.pair 1 5 6))
            (.pair 1 5 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.pair 1 5 6))
            (.pair 0 6 7))
           (.pair 2 4 3)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.big 5 0 1 6))
            (.big 5 0 1 7))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 3 2 4 5 6 7))
              (.better (Eight.v 1 0 3 2 4 5 6 7)))
             (.big 5 0 1 6))
            (.big 5 0 1 7)))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.big 5 0 1 6))
            (.big 5 0 1 7))
           (.big 4 0 2 3))))
        (.big 3 0 2 4))))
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
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.pair 2 4 6))
          (.pair 2 4 7))
         (.swap 3 4))
        (.pair 2 3 6))
       (.pair 2 3 7))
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
             (.pair 1 5 6))
            (.pair 1 5 7))
           (.pair 2 4 6))
          (.pair 2 4 7))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 1 6))
            (.big 5 0 1 7))
           (.big 4 0 2 6))
          (.big 4 0 2 7)))
        (.big 3 0 2 6))
       (.big 3 0 2 7))))
    (.pair 1 2 6))
   (.pair 1 2 7))

theorem pass10 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 5) (less (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) 2 4) q10 = true := by
  decide +kernel

def q11 : Branch :=
  (.swap 3 4)

theorem pass11 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) 2 3) q11 = true := by
  decide +kernel

def q12 : Branch :=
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
                (.pair 1 6 2))
               (.pair 0 5 3)))
             (.pair 2 4 6))
            (.pair 2 4 7)))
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
               (.pair 1 5 6))
              (.pair 1 5 7))
             (.pair 2 4 6))
            (.pair 2 4 7))
           (.cut 4 6
            (.cut 4 7
             (.cut 5 6
              (.cut 5 7
               (.cut 6 7
                (.closed 6)
                (.closed 6))
               (.pair 1 5 6))
              (.pair 1 5 7))
             (.pair 2 4 6))
            (.pair 2 4 7)))
          (.swap 0 3))
         (.swap 0 3))
        (.swap 0 3))
       (.swap 0 3))
      (.big 2 1 4 6))
     (.big 2 1 4 7)))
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
      (.big 2 1 5 6))
     (.big 2 1 5 7))
    (.big 2 1 6 7)))

theorem pass12 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) 1 7) q12 = true := by
  decide +kernel

def q13 : Branch :=
  (.big 1 2 5 6)

theorem pass13 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) 1 6) q13 = true := by
  decide +kernel

def q14 : Branch :=
  (.big 1 2 5 7)

theorem pass14 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) 1 5) q14 = true := by
  decide +kernel

def q15 : Branch :=
  (.big 1 2 6 7)

theorem pass15 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 1 3) 1 4) 1 5) (less (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) 1 2) q15 = true := by
  decide +kernel

def q16 : Branch :=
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

theorem pass16 : Packets.verify (more (more (more Initial 0 1) 0 2) 1 2) (less (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) 0 7) q16 = true := by
  decide +kernel

def q17 : Branch :=
  (.swap 3 7)

theorem pass17 : Packets.verify (more (more (more Initial 0 1) 0 2) 0 7) (less (less (less (less Any 0 3) 0 4) 0 5) 0 6) q17 = true := by
  decide +kernel

def q18 : Branch :=
  (.swap 3 6)

theorem pass18 : Packets.verify (more (more (more Initial 0 1) 0 2) 0 6) (less (less (less Any 0 3) 0 4) 0 5) q18 = true := by
  decide +kernel

def q19 : Branch :=
  (.swap 3 5)

theorem pass19 : Packets.verify (more (more (more Initial 0 1) 0 2) 0 5) (less (less Any 0 3) 0 4) q19 = true := by
  decide +kernel

def q20 : Branch :=
  (.swap 3 4)

theorem pass20 : Packets.verify (more (more (more Initial 0 1) 0 2) 0 4) (less Any 0 3) q20 = true := by
  decide +kernel

def q21 : Branch :=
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

theorem pass21 : Packets.verify (more (more (more Initial 0 1) 0 2) 0 3) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 4) q21 = true := by
  decide +kernel

def q22 : Branch :=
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
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.swap 6 7))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.cut 6 7
               (.found 4)
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 5)
               (.pair 0 7 5))
              (.pair 0 7 6))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.pair 0 6 4))
              (.pair 0 5 4))))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.found 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6 5))
              (.cut 6 7
               (.better (Eight.v 0 1 3 2 4 6 5 7))
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.pair 3 4 2))))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.pair 1 5 6))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.pair 2 4 3))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 0 2 1 3 5 4 6 7)))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 7 4)))
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.pair 2 4 3))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.better (Eight.v 0 2 1 3 5 4 6 7)))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7))))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 2 4 3))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.pair 1 5 6))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.better (Eight.v 0 2 1 3 5 4 6 7)))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.better (Eight.v 0 2 1 3 5 4 6 7)))
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 2 4 3))
           (.pair 3 4 2))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.better (Eight.v 0 2 1 3 5 4 6 7)))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.pair 0 4 6))
           (.pair 0 4 7))))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6 5))
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 2 4 3))
           (.swap 5 6))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6 5))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.big 3 1 2 4))))
      (.pair 2 4 7))
     (.big 2 1 3 4))))

theorem pass22 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) (less (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q22 = true := by
  decide +kernel

def q23 : Branch :=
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
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 3 6))
           (.big 4 0 3 7)))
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
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.pair 3 4 6))
           (.pair 3 4 7))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 3 6))
           (.big 4 0 3 7)))
         (.pair 3 4 6))
        (.pair 3 4 7)))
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
            (.big 4 0 5 6))
           (.big 4 0 5 7))
          (.big 4 0 6 7))
         (.swap 1 3))
        (.swap 1 3))
       (.swap 1 3)))
     (.swap 1 2))
    (.swap 1 2))
   (.swap 1 2))

theorem pass23 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) 2 3) q23 = true := by
  decide +kernel

def q24 : Branch :=
  (.swap 1 2)

theorem pass24 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 2 3) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) 1 7) q24 = true := by
  decide +kernel

def q25 : Branch :=
  (.swap 5 7)

theorem pass25 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 7) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) 1 6) q25 = true := by
  decide +kernel

def q26 : Branch :=
  (.swap 5 6)

theorem pass26 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 6) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 5) q26 = true := by
  decide +kernel

def q27 : Branch :=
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
               (.found 7)
               (.pair 0 7 5))
              (.pair 0 7 6))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6 3))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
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
               (.pair 0 7 5))
              (.pair 0 7 6))
             (.swap 4 5)))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 8)
               (.pair 0 6 5))
              (.cut 6 7
               (.found 9)
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.better (Eight.v 1 0 4 5 2 3 6 7))
               (.pair 1 6 3))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7))))
        (.pair 1 6 7))
       (.swap 2 3))
      (.swap 2 3))
     (.pair 1 2 3)))
   (.swap 4 5))

theorem pass27 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 4) q27 = true := by
  decide +kernel

def q28 : Branch :=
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
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.swap 6 7))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6 5)))
            (.pair 0 6 7))
           (.big 4 0 3 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.pair 0 5 6))
            (.pair 0 5 7))
           (.big 4 0 3 6))
          (.big 4 0 3 7)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6 2))
             (.cut 6 7
              (.found 10)
              (.pair 0 7 4)))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.pair 3 4 5))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 0 6 5)))
            (.pair 0 6 7))
           (.big 4 0 3 5)))
         (.pair 3 4 7))
        (.pair 1 3 2)))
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
             (.pair 2 5 6))
            (.pair 2 5 7))
           (.pair 3 4 6))
          (.pair 3 4 7))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 2 6))
            (.big 5 0 2 7))
           (.big 4 0 3 6))
          (.big 4 0 3 7)))
        (.pair 3 4 6))
       (.pair 3 4 7)))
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
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.big 4 0 5 6))
          (.big 4 0 5 7))
         (.big 4 0 6 7))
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
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6 3))
             (.pair 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 11)
              (.pair 0 7 5))
             (.pair 0 7 6))
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 7 6))
              (.pair 0 6 4))
             (.pair 0 5 4))))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.pair 2 5 3))
            (.pair 0 6 7))
           (.big 4 0 3 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6 3))
             (.pair 0 5 6))
            (.pair 0 5 7))
           (.big 4 0 3 6))
          (.big 4 0 3 7)))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 12)
              (.pair 1 6 3))
             (.pair 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.found 13)
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.found 14)
              (.pair 0 7 5))
             (.pair 0 7 6))
            (.cut 5 7
             (.cut 6 7
              (.found 15)
              (.pair 0 6 4))
             (.pair 0 5 4))))
          (.pair 3 4 5))
         (.pair 3 4 6)))
       (.pair 1 6 7))
      (.pair 2 5 7))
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
              (.pair 1 6 3))
             (.pair 2 5 3))
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 4))
             (.pair 0 5 4)))
           (.big 4 0 5 6))
          (.big 4 0 5 7))
         (.big 4 0 6 7))
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.better (Eight.v 1 0 4 5 2 3 6 7))
              (.pair 1 6 3))
             (.pair 2 5 3))
            (.pair 3 5 2))
           (.big 4 0 5 6))
          (.big 4 0 5 7))
         (.big 4 0 6 7)))
       (.pair 1 6 7))
      (.pair 2 5 7)))
    (.big 2 1 3 5)))

theorem pass28 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) 2 5) q28 = true := by
  decide +kernel

def q29 : Branch :=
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
              (.pair 0 6 5))
             (.cut 6 7
              (.found 16)
              (.pair 0 6 5)))
            (.pair 0 6 7))
           (.big 4 0 3 5)))
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 6)
              (.closed 6))
             (.big 5 0 3 6))
            (.big 5 0 3 7))
           (.big 4 0 3 6))
          (.big 4 0 3 7)))
        (.swap 6 7))
       (.cut 3 7
        (.cut 4 5
         (.cut 4 6
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 1 6 2))
             (.pair 3 5 4))
            (.swap 4 5))
           (.pair 3 4 5))
          (.cut 4 7
           (.cut 5 6
            (.cut 5 7
             (.cut 6 7
              (.closed 7)
              (.pair 0 6 5))
             (.pair 3 5 4))
            (.pair 0 6 7))
           (.big 4 0 3 5)))
         (.pair 3 4 7))
        (.pair 1 3 2)))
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
             (.pair 3 5 6))
            (.pair 3 5 7))
           (.big 4 0 5 6))
          (.big 4 0 5 7))
         (.big 4 0 6 7))
        (.pair 3 5 6))
       (.pair 3 5 7))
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
             (.big 5 0 4 6))
            (.big 5 0 4 7))
           (.big 4 0 5 6))
          (.big 4 0 5 7))
         (.big 4 0 6 7))
        (.big 3 1 2 6))
       (.big 3 1 2 7))))
    (.big 2 1 3 6))
   (.big 2 1 3 7))

theorem pass29 : Packets.verify (more (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 4) 2 5) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) 2 3) q29 = true := by
  decide +kernel

def q30 : Branch :=
  (.swap 1 2)

theorem pass30 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) 1 7) q30 = true := by
  decide +kernel

def q31 : Branch :=
  (.big 1 2 3 6)

theorem pass31 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) 1 6) q31 = true := by
  decide +kernel

def q32 : Branch :=
  (.big 1 2 3 7)

theorem pass32 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 4) 1 5) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) 1 3) q32 = true := by
  decide +kernel

def q33 : Branch :=
  (.swap 2 3)

theorem pass33 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 1 3) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 2) q33 = true := by
  decide +kernel

def q34 : Branch :=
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
                   (.pair 0 5 6))
                  (.pair 0 5 7))
                 (.pair 0 4 6))
                (.pair 0 4 7)))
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
                    (.pair 0 6 5))
                   (.cut 6 7
                    (.found 17)
                    (.pair 0 6 5)))
                  (.pair 0 6 7))
                 (.pair 0 4 5)))
               (.cut 4 6
                (.cut 4 7
                 (.cut 5 6
                  (.cut 5 7
                   (.cut 6 7
                    (.closed 6)
                    (.closed 6))
                   (.pair 0 5 6))
                  (.pair 0 5 7))
                 (.pair 0 4 6))
                (.pair 0 4 7)))
              (.big 3 1 2 6))
             (.big 3 1 2 7))))
          (.swap 1 2))
         (.swap 1 2))
        (.swap 1 2))
       (.swap 1 2))
      (.swap 1 2))
     (.swap 4 7))
    (.swap 4 6))
   (.swap 4 5))

theorem pass34 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 4) q34 = true := by
  decide +kernel

def q35 : Branch :=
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
            (.force 2 4 1 1)
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.pair 1 5 6))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.pair 1 3 6))
        (.pair 1 3 7)))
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
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 2 6))
           (.big 4 0 2 7)))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.pair 1 5 6))
             (.pair 0 6 7))
            (.big 4 0 2 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 2 6))
           (.big 4 0 2 7)))
         (.big 3 1 2 6))
        (.big 3 1 2 7))))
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
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.cut 6 7
               (.better (Eight.v 1 0 2 4 3 5 6 7))
               (.pair 0 6 5)))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.swap 6 7))
        (.cut 3 7
         (.cut 4 5
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6 5))
              (.cut 6 7
               (.better (Eight.v 0 2 1 3 5 4 6 7))
               (.pair 0 7 4)))
             (.pair 1 6 7))
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.found 18)
               (.pair 0 7 5))
              (.pair 0 7 6))
             (.pair 1 6 7)))
           (.pair 2 6 7))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 1 6 5))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.pair 1 3 5)))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.swap 6 7))
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 7)
               (.pair 0 6 5))
              (.pair 1 5 6))
             (.pair 0 6 7))
            (.pair 0 4 5)))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.pair 0 4 6))
           (.pair 0 4 7)))
         (.pair 1 3 6))
        (.pair 1 3 7)))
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
               (.pair 0 6 4))
              (.pair 0 5 4)))
            (.pair 2 4 6))
           (.pair 2 4 7))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 2 6))
           (.big 4 0 2 7)))
         (.pair 2 3 6))
        (.pair 2 3 7))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 2 4 6))
           (.pair 2 4 7))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.big 5 0 1 6))
             (.big 5 0 1 7))
            (.big 4 0 2 6))
           (.big 4 0 2 7)))
         (.big 3 1 2 6))
        (.big 3 1 2 7))))
     (.big 2 3 4 6))
    (.big 2 3 4 7)))

theorem pass35 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) (less (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) 2 4) q35 = true := by
  decide +kernel

def q36 : Branch :=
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
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 3 6))
           (.big 4 0 3 7)))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.pair 3 4 6))
           (.pair 3 4 7))
          (.cut 4 6
           (.cut 4 7
            (.cut 5 6
             (.cut 5 7
              (.cut 6 7
               (.closed 6)
               (.closed 6))
              (.pair 0 5 6))
             (.pair 0 5 7))
            (.big 4 0 3 6))
           (.big 4 0 3 7)))
         (.pair 1 3 6))
        (.pair 1 3 7)))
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
            (.big 4 0 5 6))
           (.big 4 0 5 7))
          (.big 4 0 6 7))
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
              (.pair 1 5 6))
             (.pair 1 5 7))
            (.big 4 0 5 6))
           (.big 4 0 5 7))
          (.big 4 0 6 7))
         (.big 3 1 2 6))
        (.big 3 1 2 7))))
     (.big 2 3 5 6))
    (.big 2 3 5 7))
   (.big 2 3 6 7))

theorem pass36 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 4) (less (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) 2 3) q36 = true := by
  decide +kernel

def q37 : Branch :=
  (.swap 1 2)

theorem pass37 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 2 3) (less (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) 1 7) q37 = true := by
  decide +kernel

def q38 : Branch :=
  (.big 1 3 5 6)

theorem pass38 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 7) (less (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) 1 6) q38 = true := by
  decide +kernel

def q39 : Branch :=
  (.big 1 3 5 7)

theorem pass39 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 6) (less (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) 1 5) q39 = true := by
  decide +kernel

def q40 : Branch :=
  (.big 1 3 6 7)

theorem pass40 : Packets.verify (more (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 4) 1 5) (less (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) 1 3) q40 = true := by
  decide +kernel

def q41 : Branch :=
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
                    (.pair 0 5 6))
                   (.pair 0 5 7))
                  (.pair 0 4 6))
                 (.pair 0 4 7)))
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
                    (.pair 2 5 6))
                   (.pair 2 5 7))
                  (.pair 3 4 6))
                 (.pair 3 4 7))
                (.cut 4 6
                 (.cut 4 7
                  (.cut 5 6
                   (.cut 5 7
                    (.cut 6 7
                     (.closed 6)
                     (.closed 6))
                    (.pair 0 5 6))
                   (.pair 0 5 7))
                  (.pair 0 4 6))
                 (.pair 0 4 7)))
               (.big 3 2 4 6))
              (.big 3 2 4 7)))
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
                    (.pair 0 5 6))
                   (.pair 0 5 7))
                  (.big 4 0 1 6))
                 (.big 4 0 1 7)))
               (.big 3 2 5 6))
              (.big 3 2 5 7))
             (.big 3 2 6 7)))
           (.big 2 3 5 6))
          (.big 2 3 5 7))
         (.big 2 3 6 7)))
       (.cut 2 4
        (.cut 2 5
         (.cut 2 6
          (.cut 2 7
           (.cut 3 4
            (.cut 3 5
             (.cut 3 6
              (.cut 3 7
               (.closed 0)
               (.big 3 4 5 6))
              (.big 3 4 5 7))
             (.big 3 4 6 7))
            (.big 3 5 6 7))
           (.big 2 4 5 6))
          (.big 2 4 5 7))
         (.big 2 4 6 7))
        (.big 2 5 6 7)))
      (.big 1 4 5 6))
     (.big 1 4 5 7))
    (.big 1 4 6 7))
   (.big 1 5 6 7))

theorem pass41 : Packets.verify (more (more (more (more (more Initial 0 1) 0 2) 0 3) 1 2) 1 3) (less (less (less (less Any 0 4) 0 5) 0 6) 0 7) q41 = true := by
  decide +kernel

def q42 : Branch :=
  (.big 0 4 5 6)

theorem pass42 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 0 7) (less (less (less Any 0 4) 0 5) 0 6) q42 = true := by
  decide +kernel

def q43 : Branch :=
  (.big 0 4 5 7)

theorem pass43 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 0 6) (less (less Any 0 4) 0 5) q43 = true := by
  decide +kernel

def q44 : Branch :=
  (.big 0 4 6 7)

theorem pass44 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 0 5) (less Any 0 4) q44 = true := by
  decide +kernel

def q45 : Branch :=
  (.big 0 5 6 7)

theorem pass45 : Packets.verify (more (more (more (more Initial 0 1) 0 2) 0 3) 0 4) Any q45 = true := by
  decide +kernel

def fullTree : Branch :=
  (.cut 0 1 q0 (.cut 0 2 q1 (.cut 0 3 (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 q2 (.cut 1 4 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q3 q4) q5) q6) q7) q8) (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q9 q10) q11) q12) q13) q14) q15))) q16) q17) q18) q19) q20) (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 (.cut 1 4 q21 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q22 q23) q24) q25) q26) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q27 (.cut 2 5 q28 q29)) q30) q31) q32))) q33) (.cut 1 3 (.cut 1 4 q34 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q35 q36) q37) q38) q39) q40)) q41)) q42) q43) q44) q45))))

theorem glue {L H : M 8} {i j : I} {a b : Branch}
    (l : Packets.verify L (less H i j) a = true)
    (r : Packets.verify (more L i j) H b = true) :
    Packets.verify L H (.cut i j a b) = true := by
  rw [Packets.verify,l,r];rfl

theorem passed : Packets.verify Initial Any fullTree = true :=
  (glue pass0 (glue pass1 (glue (glue (glue (glue (glue (glue (glue pass2 (glue (glue (glue (glue (glue (glue pass3 pass4) pass5) pass6) pass7) pass8) (glue (glue (glue (glue (glue (glue pass9 pass10) pass11) pass12) pass13) pass14) pass15))) pass16) pass17) pass18) pass19) pass20) (glue (glue (glue (glue (glue (glue (glue pass21 (glue (glue (glue (glue (glue pass22 pass23) pass24) pass25) pass26) (glue (glue (glue (glue pass27 (glue pass28 pass29)) pass30) pass31) pass32))) pass33) (glue (glue pass34 (glue (glue (glue (glue (glue pass35 pass36) pass37) pass38) pass39) pass40)) pass41)) pass42) pass43) pass44) pass45))))
end Relative.Packets
