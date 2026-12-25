import AdS4CFT3.BulkDiskMaxwellFGCurvature

/-!
# Matching every homogeneous current-sourced Einstein equation

The Poincaré Maxwell field has purely radial-tangent field strength,
but nonzero boost momentum and magnetic energy for a general boundary
three-current. We raise one index of the *actual* four-dimensional
stress tensor and compare the whole radial and tangential Ricci
response, including off-diagonal entries, without assuming a rest
frame. z⁴ is the local scaling of the stress with one index raised.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.BulkDiskModular.Maxwell.FGSlice

def mixedStress (L g2 z : ℝ) (j : Mode) (i k : Fin 4) :=
  z^2/L^2*sign i*tensor L g2 j (v4 0 0 0 z) (frame i) (frame k)

theorem frame_lower (j : Mode) (i : Fin 3) : cov j (frame i.castSucc)=currentDown j i := by
  fin_cases i <;> simp [cov,frame,currentDown]
theorem raised_current (j : Mode) (i : Fin 3) : sign i.castSucc*currentDown j i=currentUp j i := by
  fin_cases i <;> simp [currentDown,currentUp,sign]

theorem boundary_metric (i k : Fin 3) : mink (frame i.castSucc) (frame k.castSucc)=sign i.castSucc*identity i k := by
  fin_cases i <;> fin_cases k <;> norm_num [mink,frame,identity,sign]

theorem tangent_fiber (j : Mode) (i : Fin 3) : fiber j (frame i.castSucc)=v4 0 0 0 (-currentDown j i) := by
  have H : (3:Fin 4)≠i.castSucc:= (Fin.castSucc_ne_last i).symm
  funext a; fin_cases a <;> simp [fiber,field,frame_lower,frame,v4,H]

theorem transverse_stress {L z g2 : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (j : Mode) (i k : Fin 3) :
    mixedStress L g2 z j i.castSucc k.castSucc=z^4/(g2*L^4)*
      (projector j i k-fluxSquare j/2*identity i k) := by
  have S : (sign i.castSucc)^2=1 := by unfold sign; split <;> norm_num
  unfold mixedStress tensor metric; rw [norm_contracted,tangent_fiber,tangent_fiber,boundary_metric]
  calc _ = z^4/(g2*L^4)*((sign i.castSucc*currentDown j i)*currentDown j k-
        (sign i.castSucc)^2*fluxSquare j/2*identity i k) := by
          simp [mink,v4]; field_simp [g.ne',Z.ne',LP.ne'] <;> ring
       _ = _ := by rw [raised_current,S]; unfold projector; ring

theorem radial_stress {L z g2 : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (j : Mode) :
    mixedStress L g2 z j 3 3=z^4/(g2*L^4)*fluxSquare j/2 := by
  unfold mixedStress tensor metric; rw [norm_contracted]
  simp [fiber,field,cov,mink,frame,v4,sign,fluxSquare]
  field_simp [g.ne',Z.ne',LP.ne'] <;> ring

theorem radial_momentum (L z g2 : ℝ) (j : Mode) (i : Fin 3) :
    mixedStress L g2 z j 3 i.castSucc=0 := by
  unfold mixedStress tensor metric; rw [tangent_fiber]
  fin_cases i <;> simp [fiber,field,cov,mink,frame,v4,sign]

theorem full_current_equation {L z g2 : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2) (G : ℝ)
    (j : Mode) (i k : Fin 3) :
    let s:=fluxSquare j; let c:=coupling L G g2; let a:=c*s; let b:= -4*c
    z^4*deriv (radialRic L 4 s a b) 0=8*π*G*mixedStress L g2 z j 3 3 ∧
    z^4*matrix j (deriv (tangI L 4 s a b) 0) (deriv (tangP L 4 s a b) 0) i k=
      8*π*G*mixedStress L g2 z j i.castSucc k.castSucc := by
  obtain ⟨A,B,D⟩:=charge_curvature LP g G (fluxSquare j)
  dsimp only; rw [A.deriv,B.deriv,D.deriv,transverse_stress LP Z g,radial_stress LP Z g]
  unfold matrix; constructor <;> field_simp [LP.ne',g.ne'] <;> ring

#print axioms transverse_stress
#print axioms radial_stress
#print axioms full_current_equation
end AdS4CFT3.BulkDiskModular.Maxwell.FGSlice
