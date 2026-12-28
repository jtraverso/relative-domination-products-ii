import Relative.ShapeTree
namespace Relative.SevenTree
open ShapeTree Three

def v (a b c d e f g : C) : Labels 7 := fun x => match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

def order : Order 7 := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

def certificate : Tree 7 :=
  (.cut 0 1
   (.cut 0 2
    (.cut 0 3
     (.cut 0 4
      (.cut 0 5
       (.cut 0 6
        (.cut 1 2
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.either (v 1 1 2 2 0 0 0) (v 0 0 0 1 1 2 2))
                       (.perm 0 5))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.perm 0 2))
                (.perm 0 2))
               (.perm 0 2))
              (.perm 0 2))
             (.perm 0 1))
            (.perm 0 1))
           (.perm 0 1))
          (.perm 0 1))
         (.perm 0 1))
        (.perm 1 6))
       (.perm 1 5))
      (.perm 1 4))
     (.perm 1 3))
    (.perm 1 2))
   (.cut 0 2
    (.cut 0 3
     (.cut 0 4
      (.cut 0 5
       (.cut 0 6
        (.cut 1 2
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.either (v 1 1 2 2 0 0 0) (v 0 0 0 1 1 2 2))
                       (.perm 2 5))
                      (.perm 2 4))
                     (.perm 2 4))
                    (.perm 2 3))
                   (.perm 2 3))
                  (.perm 2 3))
                 (.perm 3 6))
                (.perm 3 5))
               (.perm 3 4))
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.either (v 1 1 2 2 0 0 0) (v 0 0 0 1 1 2 2))
                       (.perm 4 5))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.either (v 1 1 2 2 0 0 0) (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.color (v 1 1 2 2 0 0 0))))
                    (.perm 2 3))
                   (.perm 2 3))
                  (.perm 2 3))
                 (.perm 4 6))
                (.perm 4 5))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 1 0 0 0 2 2))
                     (.perm 3 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.color (v 1 1 0 0 2 0 2)))
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.perm 3 4)))
                    (.color (v 1 1 2 0 2 0 0))))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 1 0 0 0 2 2))
                     (.perm 2 4))
                    (.perm 2 3))
                   (.perm 2 3)))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.perm 3 4))
                     (.perm 3 4))
                    (.color (v 1 1 0 2 0 0 2)))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.perm 3 4))
                     (.perm 3 4))
                    (.cut 4 5
                     (.color (v 1 1 2 0 0 2 0))
                     (.perm 3 4)))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.color (v 1 1 0 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 1 1 1 2))
                       (.perm 2 5))
                      (.perm 2 4)))
                    (.perm 2 3))))
                 (.big 2 0 1)))))
             (.perm 0 1))
            (.perm 0 1))
           (.perm 0 1))
          (.perm 0 1))
         (.perm 0 1))
        (.perm 2 6))
       (.perm 2 5))
      (.perm 2 4))
     (.perm 2 3))
    (.cut 0 3
     (.cut 0 4
      (.cut 0 5
       (.cut 0 6
        (.cut 1 2
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 0 0 0 1 1 2 2))
                     (.perm 3 4))
                    (.perm 4 6))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 0 0 0 1 1 2 2))
                     (.perm 3 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.color (v 0 0 0 1 2 1 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 1 2 0 0 0 2))
                       (.perm 3 5))
                      (.perm 3 4)))
                    (.join 0 3))))
                 (.perm 1 2))
                (.perm 1 2))
               (.perm 1 2))
              (.perm 1 2))
             (.perm 3 6))
            (.perm 3 5))
           (.perm 3 4))
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.color (v 1 2 1 2 0 0 0))))
                    (.perm 4 6))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 0 1 0 0 2 2))
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.join 0 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.color (v 1 0 1 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 2 1 0 0 0 2))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.big 3 0 2))))
                 (.perm 4 6))
                (.perm 4 5))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 0 1 0 1 0 2 2))
                     (.cut 4 6
                      (.color (v 0 1 0 1 0 2 2))
                      (.join 1 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 0 1 2 2))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.focus (v 1 1 2 0 2 0 0))))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.join 1 4)))
                    (.join 2 3)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 1 0 0 0 2 2))
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.big 4 0 1)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.color (v 1 1 0 0 0 2 2))))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.big 4 0 1)))
                    (.big 3 0 2))))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 0 1 2 2))
                      (.color (v 0 1 0 1 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 2 0 2 0 0 1))
                       (.perm 4 5))
                      (.join 1 4)))
                    (.join 2 3))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.cut 5 6
                       (.color (v 0 0 1 0 2 1 2))
                       (.color (v 1 1 0 0 0 2 2))))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 1 5))
                      (.big 4 0 1)))
                    (.join 2 3))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.color (v 1 1 0 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.perm 4 5))
                      (.big 4 0 1)))
                    (.big 3 0 2))))
                 (.big 2 1 3))))
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.color (v 1 1 2 2 0 0 0))))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.perm 1 2))
                (.perm 1 2))
               (.perm 1 2)))
             (.perm 4 6))
            (.perm 4 5))
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 0 1 0 0 2 2))
                     (.perm 3 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.color (v 1 0 1 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.join 0 5))
                      (.perm 3 4)))
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 2 1 0 2 0 0))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 2 0 0 2))
                       (.join 0 5))
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.join 0 5))))))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 0 1 0 0 2 2))
                     (.perm 3 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.color (v 1 0 1 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 2 1 0 0 0 2))
                       (.join 0 5))
                      (.perm 3 4)))
                    (.big 3 0 2))))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 0 2 1 2))
                       (.join 1 5))
                      (.perm 3 4))
                     (.perm 3 4))
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 2 0 1 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 1 0 2 1 2))
                       (.join 0 6)))
                     (.perm 3 4)))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.join 1 5))
                      (.color (v 1 0 1 0 2 0 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.big 5 0 1))
                      (.perm 3 4)))
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 2 1 0 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 2 0 0 2))
                       (.big 5 0 1))
                      (.cut 5 6
                       (.color (v 1 0 1 0 2 0 2))
                       (.big 5 0 1))))))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 0 0 2 1))
                       (.join 1 5))
                      (.perm 3 4))
                     (.perm 3 4))
                    (.join 2 3))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 1 5))
                      (.join 2 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.big 5 0 1))
                      (.perm 3 4)))
                    (.big 3 0 2))))
                 (.join 1 2)))
               (.perm 3 4))
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 0 1 0 0 2 2))
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.join 2 4)))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 2 0 1 2))
                       (.join 1 5))
                      (.join 2 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 1 5))
                      (.join 2 4)))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.big 2 1 4)))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 1 1 0 0 0 2 2))
                     (.perm 0 4))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.perm 1 2))
                (.perm 1 2))))
             (.perm 5 6))
            (.big 1 2 6))))
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 0 0 0 1 1 2 2))
                     (.perm 3 4))
                    (.perm 4 6))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.color (v 0 0 0 1 1 2 2))
                     (.perm 3 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.color (v 0 0 0 1 2 1 2)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.perm 3 5))
                      (.perm 3 4)))
                    (.join 0 3))))
                 (.perm 0 2))
                (.perm 0 2))
               (.perm 0 2))
              (.perm 0 2))
             (.perm 0 1))
            (.perm 0 1))
           (.perm 0 1))
          (.perm 0 1)))
        (.perm 3 6))
       (.perm 3 5))
      (.perm 3 4))
     (.cut 0 4
      (.cut 0 5
       (.cut 0 6
        (.cut 1 2
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.perm 1 3))
                   (.perm 1 3))
                  (.perm 1 3))
                 (.perm 1 2))
                (.perm 1 2))
               (.perm 1 2))
              (.perm 1 2))
             (.perm 4 6))
            (.perm 4 5))
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 1 0 0 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 2 0 0 2))
                       (.join 0 5))
                      (.join 0 4)))
                    (.perm 2 3))
                   (.perm 2 3))
                  (.perm 2 3))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 1 0 0 1 2 2))
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 2 0))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.join 0 4)))
                    (.cut 4 5
                     (.color (v 0 1 2 0 1 2 0))
                     (.cut 4 6
                      (.color (v 0 1 0 2 1 0 2))
                      (.join 0 4))))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 2 1 0 2))
                       (.big 5 0 1))
                      (.join 0 4)))
                    (.perm 2 3)))
                  (.perm 2 3))
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 2 0 1 2 0 0))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.join 0 5))
                      (.join 0 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 2 0 1 0 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 2 0 1 0 2))
                       (.big 5 0 1))
                      (.join 0 4)))
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 2 1 0 2))
                       (.join 1 5))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 2 1 0 2))
                       (.big 5 0 1))
                      (.join 0 4)))))
                  (.perm 2 3))))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 0 1 2 2))
                      (.join 3 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 2 0 2 1))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.join 3 4)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 1 0 0 0 2 2))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.perm 1 3))
                   (.perm 1 3)))
                 (.perm 1 2))
                (.perm 1 2)))
              (.perm 1 2))
             (.perm 5 6))
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 1 0 0 1 2 2))
                      (.cut 5 6
                       (.color (v 0 1 0 0 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 1 2 0 0 2))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.perm 2 3))
                   (.perm 2 3))
                  (.perm 2 3))
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.perm 4 5))
                      (.cut 5 6
                       (.color (v 1 2 0 1 0 2 0))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.join 1 6))
                   (.perm 2 3))
                  (.perm 2 3)))
                (.perm 4 5))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.cut 5 6
                       (.color (v 1 2 0 1 0 2 0))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 2 1 0 2))
                      (.cut 5 6
                       (.color (v 0 1 0 2 0 1 2))
                       (.join 0 6)))
                     (.join 3 4)))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 0 1 1 2))
                       (.join 2 5))
                      (.join 3 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.big 5 0 2))
                      (.big 4 0 3)))
                    (.join 3 4)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 1 0 0 2 2))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.perm 2 3))
                   (.perm 2 3)))
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 2 0 1 0 2 0))
                       (.color (v 1 0 0 1 0 2 2)))
                      (.cut 5 6
                       (.color (v 1 2 0 1 0 2 0))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.join 1 6))
                   (.join 2 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 2 0 0 1 2))
                       (.color (v 0 0 0 1 1 2 2)))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.join 1 6))
                   (.perm 2 3))))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.cut 5 6
                       (.color (v 1 0 0 1 2 0 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 0 1 1 2))
                       (.perm 4 5))
                      (.big 4 0 3)))
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 2 1 0 2))
                      (.cut 5 6
                       (.color (v 0 0 1 2 0 1 2))
                       (.join 0 6)))
                     (.join 3 4)))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 0 1 1 2))
                       (.join 3 5))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.join 3 5))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.perm 0 5))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.perm 1 3))))
                 (.perm 1 2))))
              (.perm 1 2))
             (.big 1 2 3))))
          (.perm 2 3))
         (.cut 1 3
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.perm 4 6))
                   (.perm 4 5))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.join 0 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.big 3 1 2))))
                 (.perm 1 2))
                (.perm 1 2))
               (.perm 1 2))
              (.perm 1 2))
             (.perm 4 6))
            (.perm 4 5))
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.join 0 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.join 0 4)))
                    (.join 1 3)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.big 4 0 2)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.big 4 0 2)))
                    (.big 3 1 2))))
                 (.perm 5 6))
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.cut 5 6
                       (.color (v 1 0 0 1 2 0 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.join 0 4)))
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 2 0 1 2))
                       (.join 1 6))
                      (.join 2 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.join 0 5))
                      (.join 0 4))))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 1 5))
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 1 2))
                       (.join 0 6)))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.big 5 0 1))
                      (.join 0 4)))
                    (.join 1 3)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.join 2 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.big 4 0 2)))
                    (.join 2 3))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 1 5))
                      (.join 2 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.big 5 0 1))
                      (.big 4 0 2)))
                    (.big 3 1 2))))
                 (.big 2 3 4)))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 1 0 0 1 0 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 2 1 0 0 2))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 1 0 0 2 0 2 1))
                       (.join 1 5))
                      (.join 3 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.big 4 0 3)))
                    (.join 1 3)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 1 5))
                      (.perm 0 4))
                     (.perm 0 4))
                    (.big 3 1 2))))
                 (.perm 1 2))
                (.perm 1 2)))
              (.perm 1 2))
             (.perm 5 6))
            (.big 1 3 6)))
          (.cut 1 4
           (.cut 1 5
            (.cut 1 6
             (.cut 2 3
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 2 2 1))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.perm 2 3))
                   (.perm 2 3))
                  (.perm 2 3))
                 (.perm 4 6))
                (.perm 4 5))
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 1 0 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 1 0 2 2 1))
                       (.join 0 5))
                      (.join 0 4)))
                    (.perm 5 6))
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 1 0 2 0 2 1))
                       (.join 2 5))
                      (.join 3 4))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.join 0 4)))
                    (.big 3 2 4)))
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 1 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 1 1 1 2))
                       (.join 0 5))
                      (.big 4 0 1)))
                    (.perm 2 3))
                   (.perm 2 3)))
                 (.perm 5 6))
                (.big 2 3 6)))
              (.cut 2 4
               (.cut 2 5
                (.cut 2 6
                 (.cut 3 4
                  (.cut 3 5
                   (.cut 3 6
                    (.cut 4 5
                     (.cut 4 6
                      (.color (v 0 0 0 0 1 2 2))
                      (.perm 5 6))
                     (.cut 4 6
                      (.cut 5 6
                       (.color (v 0 0 0 0 1 1 2))
                       (.perm 4 5))
                      (.join 0 4)))
                    (.perm 0 3))
                   (.perm 0 3))
                  (.perm 0 3))
                 (.perm 0 2))
                (.perm 0 2))
               (.perm 0 2)))
             (.perm 0 1))
            (.perm 0 1))
           (.perm 0 1))))
        (.perm 4 6))
       (.perm 4 5))
      (.big 0 5 6)))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem complete : run order Initial Any certificate = true := by
  decide +kernel

end Relative.SevenTree
