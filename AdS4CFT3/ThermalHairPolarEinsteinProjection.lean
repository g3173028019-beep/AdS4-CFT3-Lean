import AdS4CFT3.ThermalHairPolarPalatiniBlocks
import AdS4CFT3.ThermalHairPolarNonexceptional

/-!
# Einstein constraints with a real minimally coupled scalar

Projecting the actual δRic blocks removes the exceptional-mode ambiguity.
For a nonconstant scalar harmonic on K=−1 the trace-free angular equation
forces tr A=0. Its mixed equations are D_b A_a{}^b−2 D_a C=4γu D_aφ.
The scalar-gradient source is not discarded. The remaining angular trace
equation is D_a K^a+(λ−2r²L)C=2γr² V′u, with L the actual background
Ricci multiplier. These are distinct from the homogeneous Jacobi branch.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry HorizonVector

def traceFree (M : V2) (i j : I) := M i j-(M 0 0+M 1 1)/2*delta i j

def angularEinstein (r : ℝ) (dr : V1) (e : EvenJet) (lam divK mult coupling vp u : ℝ)
    (HY : V2) (i j : I) :=
  ricciFiber r dr e lam divK HY i j-
    (2*r^2*mult*e.C0+2*coupling*r^2*vp*u)*delta i j*e.Y

def mixedEinstein (r : ℝ) (dr dp : V1) (e : EvenJet) (coupling u : ℝ) (a i : I) :=
  ricciMixed r dr e a i-2*coupling*dp a*u*e.dY i

theorem traceFree_angular {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet)
    (lam divK mult coupling vp u : ℝ) (HY : V2) (i j : I)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j)
    (ev : HY 0 0+HY 1 1= -lam*e.Y) :
    traceFree (angularEinstein r dr e lam divK mult coupling vp u HY) i j=
      -traceA e/2*(HY i j+lam/2*delta i j*e.Y) := by
  simp only [traceFree,angularEinstein,ricci_fiber_component hr dr e lam divK HY _ _ sy ds]
  have H:HY 1 1= -lam*e.Y-HY 0 0:=by linarith
  rw [H]
  simp [delta]; split_ifs <;> ring

theorem compact_trace_constraint {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential}
    {lam tr : ℝ} (H : ScalarHarmonic T P lam)
    (tf : ∀ y x,(-tr/2)*(hessianTF P lam y x).yy=0 ∧
      (-tr/2)*(hessianTF P lam y x).yx=0 ∧ (-tr/2)*(hessianTF P lam y x).xx=0) : tr=0 := by
  have h:=tensor_extract H tf
  linarith

theorem mixed_constraint {r : ℝ} (hr : r≠0) (dr dp : V1) (e : EvenJet) (coupling u : ℝ) (a i : I)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j)
    (t : traceA e=0) (j : traceDerivative e a=0) :
    mixedEinstein r dr dp e coupling u a i =
      (divA e a-2*e.dC a-4*coupling*dp a*u)*e.dY i/2 := by
  rw [mixedEinstein,ricci_mixed_component hr dr e a i sy ds,t,j]; ring

theorem compact_mixed_constraint {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential}
    {lam div sizeD coupling φp u : ℝ} (H : ScalarHarmonic T P lam)
    (eq : ∀ y x,mulPair ((div-2*sizeD-4*coupling*φp*u)/2) (P.grad y x)=(0,0)) :
    div=2*sizeD+4*coupling*φp*u := by
  have h:=vector_extract H eq; linarith

theorem trace_reduced_angular {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet)
    (lam divK mult coupling vp u : ℝ) (HY : V2) (i j : I)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j)
    (t : traceA e=0) (j0 : ∀ a,traceDerivative e a=0) :
    angularEinstein r dr e lam divK mult coupling vp u HY i j=
      (divK+(lam-2*r^2*mult)*e.C0-2*coupling*r^2*vp*u)*delta i j*e.Y := by
  rw [angularEinstein,ricci_fiber_component hr dr e lam divK HY i j sy ds,t]
  simp [traceVolumeD,innerO,Fin.sum_univ_two,j0]
  ring

def baseEinstein (r : ℝ) (dr dp du : V1) (e : EvenJet) (lam mult coupling vp u : ℝ)
    (orbitRic Hsize : V2) (a b : I) :=
  ricciBase r dr e lam orbitRic Hsize a b-
    (mult*e.A a b+2*coupling*(vp*u*signO a*delta a b+dp a*du b+dp b*du a))*e.Y

theorem remaining_base_equations {r : ℝ} (hr : r≠0) (dr dp du : V1) (e : EvenJet)
    (lam mult coupling vp u : ℝ) (orbitRic Hsize : V2) (a b : I)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j) :
    baseEinstein r dr dp du e lam mult coupling vp u orbitRic Hsize a b=
    (orbitRic a b+lam*e.A a b/(2*r^2)-2*Hsize a b+
      2/r*((∑ c:I,dr c*orbitL e c a b)-dr a*e.dC b-dr b*e.dC a)-
      mult*e.A a b-2*coupling*(vp*u*signO a*delta a b+dp a*du b+dp b*du a))*e.Y := by
  rw [baseEinstein,ricci_base_component hr dr e lam orbitRic Hsize a b sy ds]; ring

#print axioms compact_trace_constraint
#print axioms trace_reduced_angular
#print axioms remaining_base_equations
end AdS4CFT3.Scalar.Thermal.Polar
