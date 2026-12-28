import Relative.Pack0
import Relative.Pack1
import Relative.Pack2
import Relative.Pack3
import Relative.Pack4
import Relative.Pack5
import Relative.Pack6
import Relative.Pack7
import Relative.Pack8
import Relative.Pack9
import Relative.Pack10
import Relative.Pack11
import Relative.Pack12
import Relative.Pack13
import Relative.Pack14
import Relative.Alphabet
namespace Relative.Bags
open Input Chip

theorem allAux : ∀ xs ∈ aux, (system xs).Bound 5 := by
  simp only [aux,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨bound100, bound101, bound102, bound103, bound104, bound105,
    bound106, bound107, bound108, bound109, bound110, bound111,
    bound112, bound113, bound114, bound115, bound116, bound117,
    bound118, bound119, bound120, bound121, bound122, bound123,
    bound124, bound125, bound126, bound127, bound128, bound129,
    bound130, bound131, bound132, bound133, bound134, bound135,
    bound136, bound137, bound138, bound139, bound140, bound141,
    bound142, bound143, bound144, bound145, bound146, bound147,
    bound148, bound149, bound150, bound151, bound152, bound153,
    bound154, bound155, bound156, bound157⟩

theorem allPacked : ∀ xs ∈ coverList, (system xs).Bound 5 := by
  intro xs h
  exact (List.mem_append.mp h).elim (tops xs) (allAux xs)
end Relative.Bags
