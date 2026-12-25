import AdS4CFT3.VaidyaShellAction

/-!
# Finite-amplitude HRT refraction at a timelike-parameterized shell crossing

The shell itself is null (v=0); the parameter v merely labels the
spacelike HRT meridian. A corner may move independently in ρ and z
while remaining on the shell. The two corresponding tangential
momenta are continuous. In v gauge this is exactly continuity of ρ_v
and the jump z_v⁺−z_v⁻=(m₊−m₋)z_c³/2. The incoming crossing uniquely
specifies the outgoing derivatives and preserves spacelikeness. The
normal canonical momentum need not be continuous.
-/
noncomputable section
open Real
namespace AdS4CFT3.VaidyaShell

def cornerForm (a b r z u w U W dr dz : ℝ) :=
  (pRad a r z u w-pRad b r z U W)*dr+(pDepth a r z u w-pDepth b r z U W)*dz
def StationaryCorner (a b r z u w U W : ℝ) := ∀ξ ζ,cornerForm a b r z u w U W ξ ζ=0
def refractedDepth (a b z w : ℝ) := w+(b-a)*z^3/2

theorem independent_corner_tests (a b r z u w U W : ℝ) :
    StationaryCorner a b r z u w U W ↔
      pRad a r z u w=pRad b r z U W ∧ pDepth a r z u w=pDepth b r z U W := by
  constructor
  · intro C
    exact ⟨sub_eq_zero.mp (by simpa [cornerForm] using C 1 0),sub_eq_zero.mp (by simpa [cornerForm] using C 0 1)⟩
  · rintro ⟨A,B⟩ ξ ζ; simp [cornerForm,A,B]

theorem shell_preserves_speed (a b z u w : ℝ) : q b z u (refractedDepth a b z w)=q a z u w := by
  unfold q refractedDepth; ring

theorem matching_prefactor_forces_speed {a b r z u w U W : ℝ} (R : 0<r) (Z : 0<z)
    (Q : 0<q a z u w) (P : 0<q b z U W) (H : pref a r z u w=pref b r z U W) :
    q a z u w=q b z U W := by
  have s := sqrt_pos.mpr Q; have t := sqrt_pos.mpr P; have zz := sq_pos_of_pos Z
  have J := (div_eq_div_iff (mul_pos zz s).ne' (mul_pos zz t).ne').mp H
  have K : (r*z^2)*(sqrt (q a z u w)-sqrt (q b z U W))=0 := by linear_combination (norm:=ring_nf) -J
  have S := sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left (mul_pos R zz).ne')
  calc q a z u w = (sqrt (q a z u w))^2 := (sq_sqrt Q.le).symm
       _ = (sqrt (q b z U W))^2 := congrArg (fun n:ℝ=>n^2) S
       _ = _ := sq_sqrt P.le

theorem corner_refraction_iff {a b r z u w U W : ℝ} (R : 0<r) (Z : 0<z)
    (Q : 0<q a z u w) (P : 0<q b z U W) :
    StationaryCorner a b r z u w U W ↔ U=u ∧ W=refractedDepth a b z w := by
  rw [independent_corner_tests]
  constructor
  · rintro ⟨A,B⟩
    have eq : pref a r z u w=pref b r z U W := neg_inj.mp B
    have vel : U=u := by
      unfold pRad at A; rw [eq] at A
      exact (mul_left_cancel₀ (source_density_positive R Z P).2.ne' A).symm
    have hj := matching_prefactor_forces_speed R Z Q P eq
    refine ⟨vel,?_⟩; rw [vel] at hj
    unfold q at hj; unfold refractedDepth
    linarith only [hj]
  · rintro ⟨rfl,rfl⟩
    constructor <;> simp [pDepth,pRad,pref,shell_preserves_speed]

theorem construct_stationary_exit {a r z u w : ℝ} (R : 0<r) (Z : 0<z)
    (Q : 0<q a z u w) (b : ℝ) :
    0<q b z u (refractedDepth a b z w) ∧ StationaryCorner a b r z u w u (refractedDepth a b z w) := by
  have P : 0<q b z u (refractedDepth a b z w) := (shell_preserves_speed a b z u w).symm ▸ Q
  exact ⟨P,(corner_refraction_iff R Z Q P).mpr ⟨rfl,rfl⟩⟩

theorem shell_momentum_jump {a b r z u w U W : ℝ} (R : 0<r) (Z : 0<z)
    (Q : 0<q a z u w) (P : 0<q b z U W) (C : StationaryCorner a b r z u w U W) :
    pTime b r z U W-pTime a r z u w=forceMass a r z u w*(b-a) := by
  obtain ⟨rfl,rfl⟩ := (corner_refraction_iff R Z Q P).mp C
  simp only [pTime,pref,forceMass,shell_preserves_speed]
  unfold refractedDepth
  field_simp [Z.ne',(sqrt_pos.mpr Q).ne']; ring

theorem hemisphere_incident_speed {r z R : ℝ} (p : 0<r) (H : r^2+z^2=R^2) :
    q 0 z (z/r) (-1)=(R/r)^2 := by
  unfold q; field_simp [p.ne']; linarith only [H]

theorem vacuum_shell_transmission {r z R : ℝ} (p : 0<r) (z0 : 0<z) (R0 : 0<R)
    (h : r^2+z^2=R^2) (m : ℝ) :
    let W := -1+m*z^3/2
    StationaryCorner 0 m r z (z/r) (-1) (z/r) W ∧ pTime m r z (z/r) W=m*z*r^2/(2*R) := by
  have Q : 0<q 0 z (z/r) (-1) := by rw [hemisphere_incident_speed p h]; positivity
  have ⟨B,C⟩ := construct_stationary_exit p z0 Q m
  have W : refractedDepth 0 m z (-1)= -1+m*z^3/2 := by simp [refractedDepth]
  rw [W] at C; refine ⟨C,?_⟩
  have N : sqrt (q 0 z (z/r) (-1))=R/r := by rw [hemisphere_incident_speed p h,sqrt_sq (div_pos R0 p).le]
  change pTime m r z (z/r) (-1+m*z^3/2)=_
  have v0 : pTime 0 r z (z/r) (-1)=0 := by simp [pTime]
  have J := shell_momentum_jump p z0 Q B (construct_stationary_exit p z0 Q m).2
  rw [W,v0,sub_zero,forceMass,N] at J; rw [J]; field_simp [p.ne',R0.ne']; ring

#print axioms corner_refraction_iff
#print axioms vacuum_shell_transmission
end AdS4CFT3.VaidyaShell
