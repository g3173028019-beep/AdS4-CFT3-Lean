import AdS4CFT3.LensHarmonicModes

/-! Explicit stereographic inverse away from the south pole, and coverage
of the actual ABJM lens by round stereographic lifts. -/
noncomputable section
namespace AdS4CFT3.SphereAtlas
open FluxForms SphereChartGeneral LensHarmonicModes

theorem inverse_chart {n : ℕ} (x : Coord (n+1)) (hx : ∑ a, x a^2 = 1) (h0 : 1+x 0≠0) :
    let y := fun i : Fin n => x i.succ/(1+x 0)
    position y = x := by
  let y := fun i : Fin n => x i.succ/(1+x 0)
  change position y = x
  have htail : x 0^2 + ∑ i : Fin n, x i.succ^2 = 1 := by simpa only [Fin.sum_univ_succ] using hx
  have hq : q y = (∑ i : Fin n, x i.succ^2)/(1+x 0)^2 := by simp only [q,y,div_pow,Finset.sum_div]
  have hs : B y = 1+x 0 := by
    apply (div_eq_iff (pos y).ne').2
    rw [hq]; field_simp [h0]; nlinarith only [htail]
  funext a;cases a using Fin.cases with
  | zero => rw [position_zero,hs];ring
  | succ j => rw [position_succ,hs]; dsimp only [y];field_simp

def coords (s : Gravity.SevenSphere) (i : ABJM.RealEight) : ℝ :=
  if i.1 then (s.val i.2).im else (s.val i.2).re

theorem coords_unit (s : Gravity.SevenSphere) (e : Frame) :
    ∑ i : Fin 8, coords s (e.symm i)^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq s.val
  rw [mem_sphere_zero_iff_norm.mp s.property,one_pow] at h
  rw [←e.sum_comp (fun i : Fin 8 => coords s (e.symm i)^2)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,Fintype.sum_bool,coords,ite_true,ite_false,
    Bool.false_eq_true]
  simp only [Complex.sq_norm,Complex.normSq_apply,←pow_two,Finset.sum_add_distrib] at h
  linarith only [h]

theorem point_of_coefficients (s : Gravity.SevenSphere) (e : Frame) (h0 : 1+coords s (e.symm 0)≠0) :
    ∃ y : Coord 7, sphereChart e y = s := by
  let x : Coord 8 := fun a => coords s (e.symm a)
  let y : Coord 7 := fun i => x i.succ/(1+x 0)
  have he : position y = x := inverse_chart x (coords_unit s e) h0
  refine ⟨y,Subtype.ext (PiLp.ext (fun i => ?_))⟩
  change (⟨position y (e (false,i)),position y (e (true,i))⟩:ℂ) = s.val i
  rw [he];apply Complex.ext <;> simp [x,coords]

/-- Two possible coordinate orders suffice; every sphere point has an actual
stereographic preimage. Passing to the quotient therefore loses no pole. -/
theorem sphere_covered (s : Gravity.SevenSphere) (e : Frame) :
    ∃ (e' : Frame) (y : Coord 7), sphereChart e' y = s := by
  by_cases hh : 1+coords s (e.symm 0) ≠ 0
  · obtain ⟨y,hy⟩ := point_of_coefficients s e hh; exact ⟨e,y,hy⟩
  · let x : Coord 8 := fun a => coords s (e.symm a)
    have h : ∑ i : Fin 8, x i^2 = 1 := coords_unit s e
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    have h0 : 1+x 0=0 := not_ne_iff.mp hh
    have h1 : 1+x 1≠0 := by
      intro he
      have hn : 0 ≤ ∑ j : Fin 6, x j.succ.succ^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      change x 0^2+(x 1^2+∑ j : Fin 6, x j.succ.succ^2)=1 at h
      nlinarith only [h,h0,he,hn]
    let e' := e.trans (Equiv.swap (0 : Fin 8) 1)
    have he' : 1+coords s (e'.symm 0)≠0 := by simpa only [e',Equiv.symm_trans_apply,Equiv.symm_swap,
      Equiv.swap_apply_left] using h1
    obtain ⟨y,hy⟩ := point_of_coefficients s e' he';exact ⟨e',y,hy⟩

theorem lens_covered (k : ℕ) (z : Gravity.Lens k) : ∃ (e : Frame) (y : Coord 7), lensChart k e y=z := by
  induction z using Quotient.inductionOn with
  | _ s => obtain ⟨e,y,h⟩ := sphere_covered s standardFrame;exact ⟨e,y,congrArg (LensCover.projection k) h⟩

end AdS4CFT3.SphereAtlas
