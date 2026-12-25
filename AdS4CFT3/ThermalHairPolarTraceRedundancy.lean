import AdS4CFT3.ThermalHairPolarEinsteinProjection

/-!
# The remaining orbit trace is a consequence, not an omitted equation

The trace of the intrinsic 2D linearized Ricci is computed from the
covariant derivative of its genuine connection variation. In trace-free
gauge it equals DᵃDᵇA_ab. Differentiating the two mixed constraints then
leaves precisely the background scalar equation; hence the orbit Einstein
trace adds no third wave to the two longitudinal degrees of freedom.
No frequency, eigenvalue or coupling is divided out in this identity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry

abbrev FourJet := I→I→I→I→ℝ

/-- Q i j a b=D_i D_j A_ab. No symmetry between derivative
indices is assumed in this computation. -/
def palatini2 (Q : FourJet) (a b : I) :=
  (∑ c:I,signO c/2*(Q c a b c+Q c b a c-Q c c a b-Q b a c c))

def orbitTrace (T : V2) := ∑ a:I,signO a*T a a

def differentiatedDivergence (Q : FourJet) (a : I) := ∑ b:I,signO b*Q a b a b
def boxTrace (Q : FourJet) := ∑ a:I,∑ b:I,signO a*signO b*Q a a b b

theorem palatini2_trace (Q : FourJet) (sym : ∀ a b c d,Q a b c d=Q a b d c) :
    orbitTrace (palatini2 Q)=(∑ a:I,signO a*differentiatedDivergence Q a)-boxTrace Q := by
  simp only [orbitTrace,palatini2,differentiatedDivergence,boxTrace,Fin.sum_univ_two]
  rw [sym 1 0 0 1,sym 0 1 1 0]; ring

theorem trace_christoffel (e : EvenJet) (b : I) (s : ∀ a c d,e.DA a c d=e.DA a d c) :
    (∑ a:I,signO a*orbitL e b a a)=signO b*(divA e b-traceDerivative e b/2) := by
  simp only [Fin.sum_univ_two,orbitL,divA,traceDerivative]
  rw [s 0 0 b,s 1 1 b]
  ring

def reducedBaseTrace (r coupling vp u : ℝ) (dr dp du : V1) (e : EvenJet)
    (Q : FourJet) (Hsize : V2) :=
  orbitTrace (palatini2 Q)-2*orbitTrace Hsize+
    2/r*((∑ b:I,dr b*(∑ a:I,signO a*orbitL e b a a))-2*innerO dr e.dC)-
    4*coupling*(vp*u+innerO dp du)

/-- Covariantly differentiated equation DᵇA_ab=2 C_a+4γ φ_a u,
including the Hessian of φ and its contraction with du. -/
def differentiatedMixed (coupling u : ℝ) (dp du : V1) (Q : FourJet) (Hsize Hphi : V2) :=
  ∀ a,differentiatedDivergence Q a=
    2*Hsize a a+4*coupling*(Hphi a a*u+dp a*du a)

theorem trace_is_background_KG {r : ℝ} (rn : r≠0) (coupling vp u : ℝ) (dr dp du : V1)
    (e : EvenJet) (Q : FourJet) (Hsize Hphi : V2) (s : ∀ a b c,e.DA a b c=e.DA a c b)
    (qs : ∀ a b c d,Q a b c d=Q a b d c) (t : ∀ a,traceDerivative e a=0) (tt : boxTrace Q=0)
    (mix : ∀ a,divA e a=2*e.dC a+4*coupling*dp a*u)
    (dMix : differentiatedMixed coupling u dp du Q Hsize Hphi) :
    reducedBaseTrace r coupling vp u dr dp du e Q Hsize=
      4*coupling*u*(orbitTrace Hphi+2/r*innerO dr dp-vp) := by
  unfold reducedBaseTrace
  rw [palatini2_trace Q qs,tt,sub_zero]
  simp only [trace_christoffel e _ s,t,mix,dMix,zero_div,sub_zero,orbitTrace,innerO,Fin.sum_univ_two]
  rw [dMix 0,dMix 1]; ring

theorem trace_equation_closes {r : ℝ} (rn : r≠0) (coupling vp u : ℝ) (dr dp du : V1)
    (e : EvenJet) (Q : FourJet) (Hsize Hphi : V2) (s : ∀ a b c,e.DA a b c=e.DA a c b)
    (qs : ∀ a b c d,Q a b c d=Q a b d c) (t : ∀ a,traceDerivative e a=0) (tt : boxTrace Q=0)
    (mix : ∀ a,divA e a=2*e.dC a+4*coupling*dp a*u)
    (dMix : differentiatedMixed coupling u dp du Q Hsize Hphi)
    (kg : orbitTrace Hphi+2/r*innerO dr dp=vp) :
    reducedBaseTrace r coupling vp u dr dp du e Q Hsize=0 := by
  rw [trace_is_background_KG rn coupling vp u dr dp du e Q Hsize Hphi s qs t tt mix dMix,kg]
  ring

/-- Decomposing the symmetric orbit Einstein tensor into its trace,
its diagonal trace-free part and its time–radial part loses no rows. -/
theorem polar_orbit_complete (T : V2) (sym : ∀ i j,T i j=T j i) :
    (∀ i j,T i j=0) ↔ orbitTrace T=0 ∧ T 0 0+T 1 1=0 ∧ T 0 1=0 := by
  constructor
  · intro h; simp [orbitTrace,h]
  · rintro ⟨tr,diag,cross⟩
    simp [orbitTrace,Fin.sum_univ_two,signO] at tr
    have a:T 0 0=0:=by linarith
    have b:T 1 1=0:=by linarith
    intro i j; fin_cases i <;> fin_cases j
    · exact a
    · exact cross
    · exact (sym 1 0).trans cross
    · exact b

#print axioms trace_equation_closes
end AdS4CFT3.Scalar.Thermal.Polar
