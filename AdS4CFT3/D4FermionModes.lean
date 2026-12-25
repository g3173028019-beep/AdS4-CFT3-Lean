import AdS4CFT3.D4FermionRR
import AdS4CFT3.CP2ChargedChart
import AdS4CFT3.CP2ChargedPairs
/-! Signed D4 fermionic normal modes, obtained by applying the charged
Chern--Dirac differential and the grade-dependent RR term to actual
harmonic biforms, not by filling a presumed supersymmetric multiplet.
We work in the conjugate differentiated charts, and fix the phase of
the top exterior frame so the adjoints are −T and −S. -/
noncomputable section
namespace AdS4CFT3.D4FermionModes
open CP2OneForm CP2ChargedBand MvPolynomial D4FermionRR
open CP2FormBand (Bi H)
abbrev Field:=P × V × P
def n (o:Bool):ℕ:=if o then 1 else 2
def ns (o:Bool):ℕ:=if o then 2 else 1
def h0 (o:Bool):ℂ:=(gradeMass false false o:ℂ)/2
def h1 (o:Bool):ℂ:=(gradeMass false true o:ℂ)/2
def h2 (o:Bool):ℂ:=(gradeMass true true o:ℂ)/2
/-- Degree-independent horizontal Chern derivative on biforms. -/
def Grad (f:P):V:=fun i=>rho*dz i f-w i*∑j,z j*dz j f
theorem homogeneous {a b:ℕ} {f:P} (h:f∈Bi a b):Grad f=grad a f:=by
 funext i;simp only [Grad,grad,euZ h];ring
theorem linear_G (z:ℂ) (f:P):Grad (z • f)=z • Grad f:=by
 funext i;simp [Grad,MvPolynomial.smul_eq_C_mul,pderiv_C_mul,Fin.sum_univ_three];ring
theorem linear_C (z:ℂ) (f:P):curl (z • f)=z • curl f:=by
 funext i;fin_cases i <;> simp [curl,MvPolynomial.smul_eq_C_mul,pderiv_C_mul] <;> ring
/-- Global-AdS-clock quadratic Hamiltonian, on the polynomial chart core.
In the middle degree there is one horizontal covector, not two independent
sets chosen by an O(2) mass ansatz. -/
def K (o:Bool) (x:Field):Field:=(h0 o • x.1 - T x.2.1,Grad x.1+h1 o • x.2.1+curl x.2.2,h2 o • x.2.2-S x.2.1)
def lower (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b):Field:=((e-h1 o) • f.val.val,grad a f.val.val,0)
def upper (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b):Field:=(0,curl f.val.val,(e-h1 o) • f.val.val)
private theorem roots {A B E s:ℂ} (hr:(E-A)*(E-B)=s) (f:P) :
  A • ((E-B) • f)+s • f=E • ((E-B) • f):=by
  rw [smul_smul,←add_smul,smul_smul,←hr];congr 1;ring
private theorem mid (B E:ℂ) (v:V):(E-B) • v+B • v=E • v:=by
  rw [←add_smul,sub_add_cancel]
theorem low_eigen (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b) (he:(e-h0 o)*(e-h1 o)=a*(b+2)):
   K o (lower o e f)=e • lower o e f:=by
 apply Prod.ext
 · change h0 o • ((e-h1 o) • f.val.val)-T (grad a f.val.val)=_
   have S: -T (grad a f.val.val)=(a*(b+2):ℂ) • f.val.val:=by
    rw [gsing];simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat];ring
   rw [sub_eq_add_neg,S];exact roots he _
 · apply Prod.ext
   · change Grad ((e-h1 o) • f.val.val)+h1 o • grad a f.val.val+curl 0=e • grad a f.val.val
     rw [linear_G,homogeneous f.val.property,mid];have Z:curl 0=0:=by funext i;fin_cases i <;> simp [curl]
     rw [Z,add_zero]
   · change h2 o • (0:P)-S (grad a f.val.val)=e • 0
     rw [Sgrad];simp
theorem up_eigen (o:Bool) (e:ℂ) {a b:ℕ} (f:H a b) (he:(e-h2 o)*(e-h1 o)=(a+2)*b):
   K o (upper o e f)=e • upper o e f:=by
 apply Prod.ext
 · change h0 o • (0:P)-T (curl f.val.val)=e • 0;rw [Tcurl];simp
 · apply Prod.ext
   · change Grad 0+h1 o • curl f.val.val+curl ((e-h1 o) • f.val.val)=e • curl f.val.val
     rw [linear_C];have Z:Grad 0=0:=by funext i;simp [Grad]
     rw [Z,zero_add,add_comm,mid]
   · change (h2 o • ((e-h1 o) • f.val.val) - S (curl f.val.val))=_
     have S': -S (curl f.val.val)=((a+2)*b:ℂ) • f.val.val:=by
       rw [csing];simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat];ring
     rw [sub_eq_add_neg,S'];exact roots he _
def E0 (o positive:Bool) (j:ℕ):ℂ:=
 if o then (if positive then j+5/2 else -j-1/2) else (if positive then j+3/2 else -j-5/2)
def E2 (o positive:Bool) (j:ℕ):ℂ:=
 if o then (if positive then j+5/2 else -j-3/2) else (if positive then j+1/2 else -j-5/2)
theorem roots0 (o:Bool) (j:ℕ) (e:ℂ) :
   (e-h0 o)*(e-h1 o)=(j+n o:ℕ)*((j:ℂ)+2) ↔ e=E0 o true j ∨ e=E0 o false j := by
 have F:(e-h0 o)*(e-h1 o)-(j+n o:ℕ)*((j:ℂ)+2)=(e-E0 o true j)*(e-E0 o false j):=by
  cases o <;> norm_num [h0,h1,gradeMass,n,E0] <;> ring
 rw [←sub_eq_zero,F,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem roots2 (o:Bool) (j:ℕ) (e:ℂ) :
   (e-h2 o)*(e-h1 o)=((j:ℂ)+2)*(j+ns o:ℕ) ↔ e=E2 o true j ∨ e=E2 o false j := by
 have F:(e-h2 o)*(e-h1 o)-((j:ℂ)+2)*(j+ns o:ℕ)=(e-E2 o true j)*(e-E2 o false j):=by
  cases o <;> norm_num [h2,h1,gradeMass,ns,E2] <;> ring
 rw [←sub_eq_zero,F,mul_eq_zero,sub_eq_zero,sub_eq_zero]
theorem fermi_modes (o positive:Bool) (j:ℕ) :
 (∀f:H (j+n o) j,K o (lower o (E0 o positive j) f)=E0 o positive j • lower o (E0 o positive j) f) ∧
 (∀g:H j (j+ns o),K o (upper o (E2 o positive j) g)=E2 o positive j • upper o (E2 o positive j) g):=by
 constructor
 · intro f;apply low_eigen;apply (roots0 o j _).2;cases positive <;> simp
 · intro g;apply up_eigen;apply (roots2 o j _).2;cases positive <;> simp
theorem real_pairs (j:ℕ) :
 E0 false true j= -E2 true false j ∧ E2 false true j= -E0 true false j ∧
 E0 true true j= -E2 false false j ∧ E2 true true j= -E0 false false j:=by
 norm_num [E0,E2,add_comm]
end AdS4CFT3.D4FermionModes
#print axioms AdS4CFT3.D4FermionModes.fermi_modes
#print axioms AdS4CFT3.D4FermionModes.real_pairs
