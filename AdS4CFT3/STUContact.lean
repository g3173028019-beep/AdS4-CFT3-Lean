import AdS4CFT3.QuarticDoubleTrace
import AdS4CFT3.StressDictionary
import AdS4CFT3.Dictionary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A contact contribution in the actual S⁷ gauged-STU truncation
Input action of Azizi–Godazgar–Godazgar–Pope (arXiv:1606.06954), §2,
(2.1–2.8), §6.1 (2+2). Work in dimensionless global AdS units, set
vectors/axions to zero, and keep a single Cartesian Cartan dilaton.
The results are specifically potential-contact matrix elements and
four-leg vertices, NOT the full exchanged-graviton/R-symmetry amplitude. -/
namespace AdS4CFT3.STUContact
open QuarticGround Real Set MeasureTheory Filter Dictionary
open scoped BigOperators Topology
noncomputable section

/-- Radius times the gauged-STU scalar potential in dimensionless units:
L² V=−Σ(exp φ + exp(-φ) + χ² exp φ), following 2g_gauge L=1. -/
def raw (φ χ : Fin 3→ℝ) := -∑ j, (exp (φ j)+exp (-φ j)+(χ j)^2*exp (φ j))
def direction (x : ℝ) (j : Fin 3) := if j=0 then x else 0

theorem raw_cartan (x : ℝ) : raw (direction x) 0= -2*(2+cosh x) := by
  simp [raw,direction,Fin.sum_univ_three,Real.cosh_eq];ring

/-- After lengths are measured in L, φ=κ ψ yields a canonically normalized
dimensionless scalar ψ when κ²=16πG₄/L². The constant is subtracted. -/
def actionPotential (κ x : ℝ) :=
  (raw (direction (κ*x)) 0-raw (direction 0) 0)/κ^2

theorem canonical (κ x : ℝ) : actionPotential κ x=(-2/κ^2)*(cosh (κ*x)-1) := by
  simp only [actionPotential,raw_cartan,cosh_zero];ring

theorem dcos (a k : ℝ) : deriv (fun x:ℝ=>a*cosh (k*x))=(fun x=>a*k*sinh (k*x)) := by
  funext x
  have hh : HasDerivAt (fun x:ℝ=>k*x) k x := by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k)
  have h := (((Real.hasDerivAt_cosh (k*x)).comp (h:=fun z:ℝ=>k*z) x hh).const_mul a).deriv
  simpa only [Function.comp_apply,mul_left_comm,mul_assoc,mul_comm] using h

theorem dsin (a k : ℝ) : deriv (fun x:ℝ=>a*sinh (k*x))=(fun x=>a*k*cosh (k*x)) := by
  funext x
  have hh : HasDerivAt (fun x:ℝ=>k*x) k x := by simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k)
  have h := (((Real.hasDerivAt_sinh (k*x)).comp (h:=fun z:ℝ=>k*z) x hh).const_mul a).deriv
  simpa only [Function.comp_apply,mul_left_comm,mul_assoc,mul_comm] using h

theorem first (κ : ℝ) : deriv (actionPotential κ)=(fun x=>(-2/κ^2)*κ*sinh (κ*x)) := by
  have h : actionPotential κ=(fun x=>(-2/κ^2)*cosh (κ*x)-(-2/κ^2)) := by funext x;rw [canonical];ring
  rw [h];funext x;rw [deriv_sub_const,congrFun (dcos _ _) x]

/-- The mass, vanishing cubic self-vertex, and quartic coupling are actual
derivatives of the source potential, not separate physical assumptions. -/
theorem local_jet {κ : ℝ} (hκ : κ≠0) :
    iteratedDeriv 2 (actionPotential κ) 0= -2 ∧
    iteratedDeriv 3 (actionPotential κ) 0=0 ∧
    iteratedDeriv 4 (actionPotential κ) 0= -2*κ^2 := by
  simp only [iteratedDeriv_succ',first,dsin,dcos,iteratedDeriv_zero,mul_zero,sinh_zero,cosh_zero,mul_one]
  constructor
  · field_simp [hκ]
  · constructor
    · trivial
    · field_simp [hκ] <;> ring

def planck (L G : ℝ) := sqrt (16*π*G/L^2)
def quartic (L G : ℝ) := iteratedDeriv 4 (actionPotential (planck L G)) 0

theorem vertex {L G : ℝ} (hL : 0<L) (hG : 0<G) : quartic L G= -32*π*G/L^2 := by
  have hp : 0<16*π*G/L^2 := by positivity
  rw [quartic,planck,(local_jet (sqrt_pos.mpr hp).ne').2.2,sq_sqrt hp.le];ring

/-- For the physical Δ=1 scalar this is a diagonal contact *entry*.
The Δ=2 entry is a different choice of boundary condition, not asserted
to be the same supersymmetric ABJM operator. -/
theorem diagonal {L G : ℝ} (hL : 0<L) (hG : 0<G) :
    matrix 1 (quartic L G)= -4*G/(π*L^2) ∧ matrix 2 (quartic L G)= -2*G/(π*L^2) := by
  rw [(quantizations _).1,(quantizations _).2,vertex hL hG];constructor <;> field_simp [pi_pos.ne',hL.ne'] <;>ring

def bootstrapCT (L G : ℝ) := (32*π^2/3)*CFT.Stress.central L G

theorem stress_normalized {L G : ℝ} (hL : 0<L) (hG : 0<G) :
    matrix 1 (quartic L G)= -128/(π^2*bootstrapCT L G) := by
  rw [(diagonal hL hG).1,bootstrapCT,CFT.Stress.central]
  field_simp [pi_pos.ne',hL.ne',hG.ne'] <;>ring

/-- Canonical flux dictionary for the same contact entry; this is only its
leading classical contribution, not a finite-N eigenvalue. -/
theorem m2_contact {k N : ℕ} {R ell : ℝ} (hk : 0<k) (hR : 0<R) (he : 0<ell) (hN : 0<N)
    (hf : (6/R)*(R^7*Gravity.unitLensVolume k)=(2*π*ell)^6*N) :
    matrix 1 (quartic (R/2) (Gravity.reducedNewton ell R k))= -6/(π*sqrt (2*(k:ℝ)*(N:ℝ)^3)) := by
  have pp : 0<sqrt (2*(k:ℝ)*(N:ℝ)^3) := by positivity
  rw [stress_normalized (by positivity) (Gravity.reducedNewton_pos he hR hk),bootstrapCT,
    CFT.Stress.m2_stress_coefficient hk hR he hf]
  field_simp [pi_pos.ne',pp.ne'] <;>ring

/-- Single canonically normalized alternate leg, with outward flux convention.
A change in the sign assigned to all external legs cancels for this vertex. -/
def neumann (q z : ℝ) := Scalar.profile q z/q
theorem neumann_flux {q : ℝ} (hq : 0<q) : -deriv (neumann q) 0=1 := by
  have h:=(Scalar.profile_hasDerivAt q 0).div_const q
  have h' : HasDerivAt (neumann q) (-q*Scalar.profile q 0/q) 0:=h
  rw [h'.deriv,Scalar.profile];simp [hq.ne']

def alternateDensity (q : Fin 4→ℝ) (z : ℝ) := (∏ i,z*neumann (q i) z)/z^4

/-- Stripped Euclidean four-source *action* vertex at Δ=1; no momentum
delta or exchange is included, and W=−S changes its overall sign. -/
theorem four_source {L G : ℝ} (hL : 0<L) (hG : 0<G) (q : Fin 4→ℝ) (hq : ∀ i,0<q i) :
    quartic L G*(∫ z in Ioi (0:ℝ),alternateDensity q z)= -32*π*G/(L^2*totalEnergy q*(∏ i,q i)) := by
  have hE : 0<totalEnergy q := Finset.sum_pos (fun i _=>hq i) Finset.univ_nonempty
  have hP : 0<(∏ i,q i) := Finset.prod_pos fun i _=>hq i
  have he z : alternateDensity q z=contactDensity q z/(∏ i,q i) := by
    unfold alternateDensity contactDensity neumann
    simp_rw [←mul_div_assoc,Finset.prod_div_distrib];ring
  simp_rw [he];rw [integral_div,quartic_contact q hE,vertex hL hG]
  field_simp [hL.ne',hE.ne',hP.ne'] <;>ring

#print axioms local_jet
#print axioms m2_contact
#print axioms four_source
end
end AdS4CFT3.STUContact
