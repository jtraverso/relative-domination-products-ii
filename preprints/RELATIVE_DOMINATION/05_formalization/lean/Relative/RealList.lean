import Relative.RealData
namespace Relative.NineCheck
set_option maxRecDepth 12000
set_option Elab.async false
set_option maxHeartbeats 16000000
theorem page0 : ∀ i : Fin 10, passed ⟨0+i.val,by omega⟩ := by decide +kernel
theorem page1 : ∀ i : Fin 10, passed ⟨10+i.val,by omega⟩ := by decide +kernel
theorem page2 : ∀ i : Fin 10, passed ⟨20+i.val,by omega⟩ := by decide +kernel
theorem page3 : ∀ i : Fin 10, passed ⟨30+i.val,by omega⟩ := by decide +kernel
theorem page4 : ∀ i : Fin 10, passed ⟨40+i.val,by omega⟩ := by decide +kernel
theorem page5 : ∀ i : Fin 10, passed ⟨50+i.val,by omega⟩ := by decide +kernel
theorem page6 : ∀ i : Fin 10, passed ⟨60+i.val,by omega⟩ := by decide +kernel
theorem page7 : ∀ i : Fin 10, passed ⟨70+i.val,by omega⟩ := by decide +kernel
theorem page8 : ∀ i : Fin 10, passed ⟨80+i.val,by omega⟩ := by decide +kernel
theorem page9 : ∀ i : Fin 10, passed ⟨90+i.val,by omega⟩ := by decide +kernel
theorem page10 : ∀ i : Fin 10, passed ⟨100+i.val,by omega⟩ := by decide +kernel
theorem page11 : ∀ i : Fin 10, passed ⟨110+i.val,by omega⟩ := by decide +kernel
theorem page12 : ∀ i : Fin 10, passed ⟨120+i.val,by omega⟩ := by decide +kernel
theorem page13 : ∀ i : Fin 10, passed ⟨130+i.val,by omega⟩ := by decide +kernel
theorem page14 : ∀ i : Fin 9, passed ⟨140+i.val,by omega⟩ := by decide +kernel

theorem catalog (i : Index) : passed i := by
  by_cases h0 : i.val < 10
  · have e : i = ⟨0 + (i.val - 0),by omega⟩ := Fin.ext (by change i.val = 0 + (i.val - 0);omega)
    rw [e];exact page0 ⟨i.val - 0,by omega⟩
  by_cases h1 : i.val < 20
  · have e : i = ⟨10 + (i.val - 10),by omega⟩ := Fin.ext (by change i.val = 10 + (i.val - 10);omega)
    rw [e];exact page1 ⟨i.val - 10,by omega⟩
  by_cases h2 : i.val < 30
  · have e : i = ⟨20 + (i.val - 20),by omega⟩ := Fin.ext (by change i.val = 20 + (i.val - 20);omega)
    rw [e];exact page2 ⟨i.val - 20,by omega⟩
  by_cases h3 : i.val < 40
  · have e : i = ⟨30 + (i.val - 30),by omega⟩ := Fin.ext (by change i.val = 30 + (i.val - 30);omega)
    rw [e];exact page3 ⟨i.val - 30,by omega⟩
  by_cases h4 : i.val < 50
  · have e : i = ⟨40 + (i.val - 40),by omega⟩ := Fin.ext (by change i.val = 40 + (i.val - 40);omega)
    rw [e];exact page4 ⟨i.val - 40,by omega⟩
  by_cases h5 : i.val < 60
  · have e : i = ⟨50 + (i.val - 50),by omega⟩ := Fin.ext (by change i.val = 50 + (i.val - 50);omega)
    rw [e];exact page5 ⟨i.val - 50,by omega⟩
  by_cases h6 : i.val < 70
  · have e : i = ⟨60 + (i.val - 60),by omega⟩ := Fin.ext (by change i.val = 60 + (i.val - 60);omega)
    rw [e];exact page6 ⟨i.val - 60,by omega⟩
  by_cases h7 : i.val < 80
  · have e : i = ⟨70 + (i.val - 70),by omega⟩ := Fin.ext (by change i.val = 70 + (i.val - 70);omega)
    rw [e];exact page7 ⟨i.val - 70,by omega⟩
  by_cases h8 : i.val < 90
  · have e : i = ⟨80 + (i.val - 80),by omega⟩ := Fin.ext (by change i.val = 80 + (i.val - 80);omega)
    rw [e];exact page8 ⟨i.val - 80,by omega⟩
  by_cases h9 : i.val < 100
  · have e : i = ⟨90 + (i.val - 90),by omega⟩ := Fin.ext (by change i.val = 90 + (i.val - 90);omega)
    rw [e];exact page9 ⟨i.val - 90,by omega⟩
  by_cases h10 : i.val < 110
  · have e : i = ⟨100 + (i.val - 100),by omega⟩ := Fin.ext (by change i.val = 100 + (i.val - 100);omega)
    rw [e];exact page10 ⟨i.val - 100,by omega⟩
  by_cases h11 : i.val < 120
  · have e : i = ⟨110 + (i.val - 110),by omega⟩ := Fin.ext (by change i.val = 110 + (i.val - 110);omega)
    rw [e];exact page11 ⟨i.val - 110,by omega⟩
  by_cases h12 : i.val < 130
  · have e : i = ⟨120 + (i.val - 120),by omega⟩ := Fin.ext (by change i.val = 120 + (i.val - 120);omega)
    rw [e];exact page12 ⟨i.val - 120,by omega⟩
  by_cases h13 : i.val < 140
  · have e : i = ⟨130 + (i.val - 130),by omega⟩ := Fin.ext (by change i.val = 130 + (i.val - 130);omega)
    rw [e];exact page13 ⟨i.val - 130,by omega⟩
  by_cases h14 : i.val < 150
  · have e : i = ⟨140 + (i.val - 140),by omega⟩ := Fin.ext (by change i.val = 140 + (i.val - 140);omega)
    rw [e];exact page14 ⟨i.val - 140,by omega⟩
  omega
end Relative.NineCheck
