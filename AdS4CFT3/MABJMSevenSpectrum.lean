import AdS4CFT3.MABJMCanonicalSpectrum
/-! Explicit complete canonical eigenvalue classification for the
seven physical real scalar directions of the truncation. The
canonical coordinate change is inverted algebraically; no modes
are lost by projection onto the singlets. The hypermultiplet
phase is separately the rank-one Higgs/Goldstone direction. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Matrix
open scoped Matrix

def recSum (u:ℝ):ℝ:=3*(1-warner^2)*u/sqrt 6
def recC (u v:ℝ):ℝ:=(recSum u-sqrt 3*(1-warner^2)*v)/3
def recA (u p v:ℝ):ℝ:=(recSum u-recC u v+(1-warner^2)*p)/2
def recB (u p v:ℝ):ℝ:=(recSum u-recC u v-(1-warner^2)*p)/2

theorem inverse_vector (a b c:ℝ):
    recA (singCoord a b c) (cartan1 a b) (cartan2 a b c)=a ∧
    recB (singCoord a b c) (cartan1 a b) (cartan2 a b c)=b ∧
    recC (singCoord a b c) (cartan2 a b c)=c:=by
  have h:0<1-warner^2:=disk_pos warner_abs
  have p:sqrt (3:ℝ)≠0:=by positivity
  have q:sqrt (6:ℝ)≠0:=by positivity
  unfold recA recB recC recSum singCoord cartan1 cartan2
  constructor
  · field_simp [h.ne',p,q];ring
  constructor <;> field_simp [h.ne',p,q] <;>ring

theorem inverse_hyper (d:ℝ):4*hyperCoord d/(3*sqrt 6)=d:=by
  unfold hyperCoord
  field_simp [show sqrt (6:ℝ)≠0 by positivity]

def spectrumMatrix : Matrix (Fin 7) (Fin 7) ℝ:=fun i j=>
  if i=j then if i.val<4 then -2 else if i.val<6 then 2 else 4
  else if (i.val=5 ∧ j.val=6) ∨ (i.val=6 ∧ j.val=5) then -4 else 0

theorem full_eigenvalue {v:Fin 7→ℝ}{lam:ℝ}(hv:v≠0)
    (h:spectrumMatrix *ᵥ v=lam • v):
    lam= -2 ∨ lam=2 ∨ lam=3+sqrt 17 ∨ lam=3-sqrt 17:=by
  by_contra! hh
  have hn:(v 5=0 ∧ v 6=0):=by
    have e5:=congrFun h 5
    have e6:=congrFun h 6
    simp [spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at e5 e6
    have e:lam^2-6*lam-8≠0:=by
      intro c
      have q:lam^2-6*lam-8=(lam-(3+sqrt 17))*(lam-(3-sqrt 17)):=by nlinarith [sq_sqrt (by norm_num:(0:ℝ)≤17)]
      rw [q,mul_eq_zero,sub_eq_zero,sub_eq_zero] at c
      exact c.elim hh.2.2.1 hh.2.2.2
    have k:(lam^2-6*lam-8)*v 5=0:=by
      nlinarith [congrArg (fun x:ℝ=>lam*x) e5,congrArg (fun x:ℝ=>lam*x) e6]
    have z: v 5=0:=(mul_eq_zero.mp k).resolve_left e
    exact ⟨z,by rw [z] at e5;simp at e5;linarith⟩
  apply hv
  funext i
  have e:=congrFun h i
  fin_cases i <;> simp [spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hn.1,hn.2] at e ⊢
  · have k:(lam+2)*v 0=0:=by linarith
    exact (mul_eq_zero.mp k).resolve_left (by intro x;apply hh.1;linarith)
  · have k:(lam+2)*v 1=0:=by linarith
    exact (mul_eq_zero.mp k).resolve_left (by intro x;apply hh.1;linarith)
  · have k:(lam+2)*v 2=0:=by linarith
    exact (mul_eq_zero.mp k).resolve_left (by intro x;apply hh.1;linarith)
  · have k:(lam+2)*v 3=0:=by linarith
    exact (mul_eq_zero.mp k).resolve_left (by intro x;apply hh.1;linarith)
  · exact e.resolve_left (Ne.symm hh.2.1)

def canonicalVector (A B C a b c d:ℝ):Fin 7→ℝ:=
  ![cartan1 A B,cartan2 A B C,cartan1 a b,cartan2 a b c,
    singCoord a b c,singCoord A B C,hyperCoord d]

theorem matrix_is_actual (A B C a b c d:ℝ):
    dotProduct (canonicalVector A B C a b c d)
      (spectrumMatrix *ᵥ canonicalVector A B C a b c d)=fullMassForm A B C a b c d:=by
  rw [complete_canonical_mass]
  simp [canonicalVector,spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,canonicalMassForm]
  ring

def axis7 (i:Fin 7):Fin 7→ℝ:=fun j=>if j=i then 1 else 0

theorem cartan_eigenvectors (i:Fin 7)(hi:i.val<4):
    axis7 i≠0 ∧ spectrumMatrix *ᵥ axis7 i=(-2:ℝ) • axis7 i:=by
  constructor
  · intro h;have e:=congrFun h i;simp [axis7] at e
  · fin_cases i <;> norm_num at hi
    all_goals ext j;fin_cases j <;> norm_num [spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,axis7]

theorem axion_eigenvector:
    axis7 4≠0 ∧ spectrumMatrix *ᵥ axis7 4=(2:ℝ) • axis7 4:=by
  constructor
  · intro h;have e:=congrFun h 4;simp [axis7] at e
  · ext j;fin_cases j <;> norm_num [spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,axis7]

def singRay (lam:ℝ):Fin 7→ℝ:=![0,0,0,0,0,4,2-lam]

theorem massive_singlet_eigenvector (lam:ℝ)(h:lam^2-6*lam-8=0):
    singRay lam≠0 ∧ spectrumMatrix *ᵥ singRay lam=lam • singRay lam:=by
  constructor
  · intro h;have e:=congrFun h 5;norm_num [singRay] at e
  · ext j;fin_cases j <;> norm_num [spectrumMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,singRay]
    all_goals nlinarith

#print axioms matrix_is_actual
#print axioms cartan_eigenvectors
#print axioms massive_singlet_eigenvector
#print axioms inverse_vector
#print axioms full_eigenvalue
end AdS4CFT3.MABJM
