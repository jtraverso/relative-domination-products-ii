import Relative.MidPart0
import Relative.MidPart1
namespace Relative.Packets.Middle
open ShapeTree
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem glue {L H : M 8} {i j : I} {a b : Node}
    (l : Middle.check L (less H i j) a = true)
    (r : Middle.check (more L i j) H b = true) :
    Middle.check L H (.cut i j a b) = true := by
  rw [Middle.check,l,r];rfl

def fullTree : Node :=
  (.cut 0 1 q0 (.cut 0 2 q1 (.cut 0 3 (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 q2 (.cut 1 4 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q3 (.cut 2 5 q4 (.cut 2 6 q5 q6))) q7) q8) q9) q10) (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q11 (.cut 2 6 q12 q13)) q14) q15) q16) q17) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 (.cut 2 6 q18 q19) q20) q21) q22) q23) q24)))) q25) q26) q27) q28) q29) (.cut 0 4 (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 (.cut 1 4 q30 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q31 (.cut 2 6 q32 (.cut 2 7 q33 q34))) q35) q36) q37) q38) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q39 (.cut 2 5 (.cut 2 6 q40 (.cut 2 7 q41 q42)) q43)) q44) q45) (.cut 1 7 (.cut 2 3 (.cut 2 4 q46 (.cut 2 5 q47 q48)) q49) q50)))) q51) (.cut 1 3 (.cut 1 4 q52 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q53 (.cut 2 6 (.cut 2 7 (.cut 3 4 q54 q55) q56) q57)) q58) q59) q60) q61) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 (.cut 2 6 q62 (.cut 2 7 q63 q64)) q65) (.cut 2 5 (.cut 2 6 q66 q67) q68)) q69) q70) q71))) q72)) q73) q74) q75) (.cut 0 5 (.cut 0 6 (.cut 0 7 (.cut 1 2 (.cut 1 3 (.cut 1 4 (.cut 1 5 q76 (.cut 1 6 q77 q78)) q79) q80) (.cut 1 3 (.cut 1 4 (.cut 1 5 q81 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 (.cut 2 6 q82 (.cut 2 7 q83 q84)) q85) q86) q87) q88) (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q89 (.cut 2 6 (.cut 2 7 q90 q91) q92)) q93) q94) q95))) q96) (.cut 1 4 (.cut 1 5 (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 q97 q98) q99) q100) q101) (.cut 1 6 (.cut 1 7 (.cut 2 3 (.cut 2 4 (.cut 2 5 q102 q103) (.cut 2 5 (.cut 2 6 q104 q105) q106)) q107) q108) q109)) (.cut 1 5 q110 q111)))) q112) q113) q114)))))

theorem passed : Middle.check Initial Any fullTree = true :=
  (glue pass0 (glue pass1 (glue (glue (glue (glue (glue (glue (glue pass2 (glue (glue (glue (glue (glue (glue pass3 (glue pass4 (glue pass5 pass6))) pass7) pass8) pass9) pass10) (glue (glue (glue (glue (glue (glue pass11 (glue pass12 pass13)) pass14) pass15) pass16) pass17) (glue (glue (glue (glue (glue (glue pass18 pass19) pass20) pass21) pass22) pass23) pass24)))) pass25) pass26) pass27) pass28) pass29) (glue (glue (glue (glue (glue (glue (glue pass30 (glue (glue (glue (glue (glue (glue pass31 (glue pass32 (glue pass33 pass34))) pass35) pass36) pass37) pass38) (glue (glue (glue (glue pass39 (glue (glue pass40 (glue pass41 pass42)) pass43)) pass44) pass45) (glue (glue (glue pass46 (glue pass47 pass48)) pass49) pass50)))) pass51) (glue (glue pass52 (glue (glue (glue (glue (glue (glue pass53 (glue (glue (glue pass54 pass55) pass56) pass57)) pass58) pass59) pass60) pass61) (glue (glue (glue (glue (glue (glue pass62 (glue pass63 pass64)) pass65) (glue (glue pass66 pass67) pass68)) pass69) pass70) pass71))) pass72)) pass73) pass74) pass75) (glue (glue (glue (glue (glue (glue (glue pass76 (glue pass77 pass78)) pass79) pass80) (glue (glue (glue pass81 (glue (glue (glue (glue (glue (glue pass82 (glue pass83 pass84)) pass85) pass86) pass87) pass88) (glue (glue (glue (glue pass89 (glue (glue pass90 pass91) pass92)) pass93) pass94) pass95))) pass96) (glue (glue (glue (glue (glue (glue pass97 pass98) pass99) pass100) pass101) (glue (glue (glue (glue (glue pass102 pass103) (glue (glue pass104 pass105) pass106)) pass107) pass108) pass109)) (glue pass110 pass111)))) pass112) pass113) pass114)))))
end Relative.Packets.Middle
