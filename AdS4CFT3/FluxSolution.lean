import AdS4CFT3.FluxHodge
import AdS4CFT3.FluxForms
import AdS4CFT3.Stereographic
import Mathlib.Data.Finset.Sort

/-! # Linking actual differential forms, star, and the local equations
The star is tested on the increasing coordinate-basis components of the
very continuous alternating maps being differentiated. Not a separate
hypothesis saying one of two separately-closed forms is the other's dual.
-/
noncomputable section
namespace AdS4CFT3.FluxSolution
open FluxForms FluxHodge

def coordVector (i : Ix) : X :=
  (fun j : Fin 4 => if i.val=j.val then 1 else 0, fun j : Fin 7 => if i.val=4+j.val then 1 else 0)

private theorem indCard {n} (I : Ind n) : I.val.card = n := I.property

def enumerate {n} (I : Ind n) : Fin n ↪o Ix := I.val.orderEmbOfFin (indCard I)

def components {n} (ω : BulkForm n) (I : Ind n) : ℝ :=
  ω (fun j => coordVector (enumerate I j))

private theorem inExt (i : Ix) : i ∈ extIndices.val ↔ i.val<4 := by fin_cases i <;> decide
private theorem inInt (i : Ix) : i ∈ intIndices.val ↔ ((4 : ℕ) ≤ (i : ℕ)) := by
  change i ∈ extIndices.valᶜ ↔ _
  rw [Finset.mem_compl,inExt]; omega

private theorem enum_ext (i : Fin 4) : (enumerate extIndices i).val = i.val := by
  let f (j : Fin 4) : Ix := ⟨j.val,by omega⟩
  have he := Finset.orderEmbOfFin_unique (indCard extIndices) (f := f)
    (fun j => (inExt _).mpr j.isLt) (by intro a b h; exact h)
  exact congrArg Fin.val (congrFun he i).symm

private theorem enum_int (i : Fin 7) : (enumerate intIndices i).val = 4+i.val := by
  let f (j : Fin 7) : Ix := ⟨4+j.val,by omega⟩
  have he := Finset.orderEmbOfFin_unique (indCard intIndices) (f := f)
    (fun j => (inInt _).mpr (by dsimp [f]; omega)) (by intro a b h; change 4+a.val<4+b.val; omega)
  exact congrArg Fin.val (congrFun he i).symm

private theorem missesExt (I : Ind 4) (h : I ≠ extIndices) : ∃ j, 4≤(enumerate I j).val := by
  by_contra! hh
  apply h; apply Set.powersetCard.eq_iff_subset.mpr
  intro v hv
  have hr : v ∈ Set.range (I.val.orderEmbOfFin (indCard I)) := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j,rfl⟩ := hr
  exact (inExt _).mpr (hh j)

private theorem missesInt (I : Ind 7) (h : I ≠ intIndices) : ∃ j, (enumerate I j).val<4 := by
  by_contra! hh
  apply h; apply Set.powersetCard.eq_iff_subset.mpr
  intro v hv
  have hr : v ∈ Set.range (I.val.orderEmbOfFin (indCard I)) := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j,rfl⟩ := hr
  exact (inInt _).mpr (hh j)

def externalMinor (I : Ind 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (coordVector (enumerate I i)).1 j

def internalMinor (I : Ind 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => (coordVector (enumerate I i)).2 j

theorem externalMinor_det (I : Ind 4) : (externalMinor I).det = if I=extIndices then 1 else 0 := by
  by_cases hh : I=extIndices
  · subst I
    have hm : externalMinor extIndices = 1 := by
      ext i j
      simp [externalMinor,coordVector,enum_ext,Matrix.one_apply,Fin.ext_iff]
    simp [hm]
  · rw [ite_eq_right hh]
    obtain ⟨j,hj⟩ := missesExt I hh
    exact Matrix.det_eq_zero_of_row_eq_zero j fun l => by
      change (if (enumerate I j).val = l.val then (1:ℝ) else 0) = 0
      rw [ite_eq_right (by omega)]

theorem internalMinor_det (I : Ind 7) : (internalMinor I).det = if I=intIndices then 1 else 0 := by
  by_cases hh : I=intIndices
  · subst I
    have hm : internalMinor intIndices = 1 := by
      ext i j
      simp [internalMinor,coordVector,enum_int,Matrix.one_apply,Fin.ext_iff]
    simp [hm]
  · rw [ite_eq_right hh]
    obtain ⟨j,hj⟩ := missesInt I hh
    exact Matrix.det_eq_zero_of_row_eq_zero j fun l => by
      change (if (enumerate I j).val = 4+l.val then (1:ℝ) else 0) = 0
      rw [ite_eq_right (by omega)]

theorem electric_components (L f : ℝ) (x : X) :
    components (electric L f x) = electricCoeff f (externalScale L x.1) := by
  funext I
  change f*externalScale L x.1^4*(externalMinor I).det=_
  rw [externalMinor_det]
  by_cases hh : I=extIndices <;> simp [electricCoeff,hh]

/-- Hold the dimension abstract until the determinant evaluation is established.
This also avoids kernel normalization of 7! permutation terms. -/
private theorem eval_pull_volume {n : ℕ} (P : X →L[ℝ] Coord n) (c : ℝ) (v : Fin n → X)
    (m : Matrix (Fin n) (Fin n) ℝ) (hm : (fun j => P (v j))=m) :
    ((c • coordinateVolume n).compContinuousLinearMap P) v = c*m.det := by
  subst m; rfl

theorem magnetic_components (R f : ℝ) (x : X) :
    components (magnetic R f x) = magneticCoeff f (internalScale R x.2) := by
  funext I
  calc
    _ = (f*internalScale R x.2^7)*(internalMinor I).det := by
      unfold components magnetic rightPull sevenVolume
      exact eval_pull_volume sndCL _ _ _ rfl
    _ = _ := by
      rw [internalMinor_det]
      by_cases hh : I=intIndices <;> simp [magneticCoeff,hh]

/-- Pointwise Hodge dual tested in every increasing basis component. -/
theorem physical_star (L R f : ℝ) (x : X) (hL : L ≠ 0) (hz : x.1 0 ≠ 0) :
    star (externalScale L x.1) (internalScale R x.2) (components (electric L f x)) =
      components (magnetic R (-f) x) := by
  rw [electric_components,magnetic_components,star_electric]
  exact div_ne_zero hL hz

/-- Source-free eleven-dimensional Bianchi and Maxwell–Chern–Simons equations
on the product chart. The dual in the differential equation is the same
form whose Hodge identity is checked in every ordered component. -/
theorem form_equations (L R f : ℝ) (x : X) (hL : L ≠ 0) (hz : x.1 0 ≠ 0) :
    star (externalScale L x.1) (internalScale R x.2) (components (electric L f x)) =
      components (magnetic R (-f) x) ∧
    extDeriv (electric L f) x = 0 ∧
    (extDeriv (magnetic R (-f)) x).toAlternatingMap +
      (1/2 : ℝ) • wedge44 (electric L f x) (electric L f x) = 0 :=
  ⟨physical_star L R f x hL hz,bianchi L f x hz,maxwell_cs L R f x⟩

end AdS4CFT3.FluxSolution
