import AdS4CFT3.VectorAngular
/-! # Nearest-neighbor expression of the already diagonalized spin-one matrix -/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular.Vector
theorem sparse (l : ℕ) (a b : Fin 3) (z r : Fin (l+1)) :
    curlMatrix l (a,z) (b,r)=
      if a=b then if z=r then 2+2*((r.val:ℂ)-(l:ℂ)/2)*((a.val:ℂ)-1) else 0
      else if a.val+1=b.val then if z.val=r.val+1 then (b.val:ℂ)*((l:ℂ)-r.val) else 0
      else if a.val=b.val+1 then if z.val+1=r.val then (2-(b.val:ℂ))*r.val else 0 else 0 := by
  have hh : wt (a,z)=wt (b,r) ↔ a.val+z.val=b.val+r.val := Fin.ext_iff
  simp only [curlMatrix,Matrix.of_apply]
  simp only [hh]
  simp only [curlEntry,wt]
  by_cases he : a=b
  · subst b;simp only [true_and,↓reduceIte,Nat.add_left_cancel_iff]
    by_cases hz : z=r
    · subst r;simp
    · have hn : z.val≠r.val:=fun h => hz (Fin.ext h)
      simp [hn,hz]
  · have hv : a.val≠b.val := fun h => he (Fin.ext h)
    simp only [if_neg he,if_neg hv]
    by_cases h1 : a.val+1=b.val
    · have hw : a.val+z.val=b.val+r.val ↔ z.val=r.val+1 := by omega
      rw [if_pos h1,if_pos h1]
      by_cases hz : z.val=r.val+1
      · rw [if_pos hz,if_pos (hw.mpr hz)]
        have hw' : a.val+z.val=b.val+r.val:=hw.mpr hz
        rw [hw'];push_cast;ring
      · rw [if_neg hz,if_neg (mt hw.mp hz)]
    · rw [if_neg h1,if_neg h1]
      by_cases h2 : a.val=b.val+1
      · have hw : a.val+z.val=b.val+r.val ↔ z.val+1=r.val := by omega
        rw [if_pos h2,if_pos h2]
        by_cases hz : z.val+1=r.val
        · rw [if_pos hz,if_pos (hw.mpr hz)]
          have hw' : a.val+z.val=b.val+r.val:=hw.mpr hz
          rw [hw'];push_cast;ring
        · rw [if_neg hz,if_neg (mt hw.mp hz)]
      · simp [h2]
#print axioms sparse
end AdS4CFT3.OneLoop.Angular.Vector
