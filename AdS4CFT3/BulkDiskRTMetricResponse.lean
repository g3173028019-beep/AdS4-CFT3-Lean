import AdS4CFT3.DiskQESArea
import AdS4CFT3.BulkDiskScalarStress

/-!
# Linear RT response to the Einstein-slice perturbation

A genuine spatial FG metric perturbation multiplies dx²+dy² by f(z).
Use the same anchored normal-graph chart as for QES, including
arbitrary radial and angular shape velocities. The metric-corrected
Gram is evaluated at the graph itself. At the vacuum hemisphere
all first-order shape terms cancel locally, while the coefficient
of δf is (1+t²)/(2t²). This cancellation does not assume a radial
shape for the first-order perturbed extremal surface.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular
open AnnularRT

def fgInner (t f z r a Z R A : ℝ) := (z*Z+f*(r*R+a*A))/t^2
def fgGram (t f p q : ℝ) :=
  let a:=sqrt (ang t)
  let u:=1+t*p; let v:= -t/a+p*a
  let w:=t*q; let x:=q*a
  fgInner t f u v 0 u v 0*fgInner t f w x a w x a-(fgInner t f u v 0 w x a)^2
def fgRootArg (t f p q : ℝ) :=
  f*q^2/ang t+f*ang t*(1+t*p)^2+f^2*(ang t*p-t)^2
def fgDensity (t f p q : ℝ) := sqrt (fgRootArg t f p q)/t^2

theorem physical_FG_gram {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (f p q : ℝ) :
    fgGram t f p q=fgRootArg t f p q/(t^2)^2 := by
  let a:=sqrt (ang t)
  have ap : 0<a := sqrt_pos.mpr (ang_pos I)
  have aa : a^2=ang t := sq_sqrt (ang_pos I).le
  have U : a^2+t^2=1 := by rw [aa]; unfold ang; ring
  unfold fgGram fgInner fgRootArg
  change ((1+t*p)*(1+t*p)+f*((-t/a+p*a)*(-t/a+p*a)+0*0))/t^2*
    ((t*q*(t*q)+f*(q*a*(q*a)+a*a))/t^2)-
    (((1+t*p)*(t*q)+f*((-t/a+p*a)*(q*a)+0*a))/t^2)^2=_
  rw [←aa]; field_simp [ap.ne',I.1.ne']
  linear_combination (f*q^2)*(a^2+t^2+1)*U

theorem positive_arg {t f : ℝ} (I : t∈Ioo (0:ℝ) 1) (F : 0≤f) (p q : ℝ) :
    0≤fgRootArg t f p q := by have A:=ang_pos I; unfold fgRootArg; positivity

theorem physical_FG_area {t f : ℝ} (I : t∈Ioo (0:ℝ) 1) (F : 0≤f) (p q : ℝ) :
    sqrt (fgGram t f p q)=fgDensity t f p q := by
  rw [physical_FG_gram I,sqrt_div (positive_arg I F p q),sqrt_sq (sq_nonneg _)]; rfl

theorem vacuum_graph {t : ℝ} (I : t∈Ioo (0:ℝ) 1) (p q : ℝ) :
    fgDensity t 1 p q=DiskQES.density t p q := by
  unfold fgDensity fgRootArg DiskQES.density DiskQES.gramRoot DiskQES.K
  congr 2; unfold ang; ring

theorem arbitrary_shape_first_jet {t x : ℝ} (I : t∈Ioo (0:ℝ) 1) {f p q : ℝ→ℝ} {F P Q : ℝ}
    (hm : HasDerivAt f F x) (hp : HasDerivAt p P x) (hq : HasDerivAt q Q x)
    (m0 : f x=1) (p0 : p x=0) (q0 : q x=0) :
    HasDerivAt (fun η=>fgDensity t (f η) (p η) (q η)) ((1+t^2)*F/(2*t^2)) x := by
  have K : HasDerivAt (fun η=>fgRootArg t (f η) (p η) (q η)) ((1+t^2)*F) x := by
    apply ((((hm.fun_mul (hq.fun_pow 2)).div_const (ang t)).fun_add
      ((hm.mul_const (ang t)).fun_mul (((hp.const_mul t).const_add 1).fun_pow 2))).fun_add
      ((hm.fun_pow 2).fun_mul (((hp.const_mul (ang t)).sub_const t).fun_pow 2))).congr_deriv
    simp [m0,p0,q0,ang]; ring
  have J : fgRootArg t (f x) (p x) (q x)=1 := by rw [m0,p0,q0]; unfold fgRootArg ang; ring
  apply ((K.sqrt (by rw [J]; norm_num)).div_const (t^2)).congr_deriv
  rw [J,sqrt_one]; ring

theorem surface_sensitivity {R t : ℝ} (I : t∈Ioo (0:ℝ) 1) (h h' k' : ℝ) {F : ℝ→ℝ}
    (reg : DifferentiableAt ℝ F (R*t)) :
    HasDerivAt (fun η:ℝ=>fgDensity t (1+η*F (R*t*exp (η*h))) (η*h') (η*k')) ((1+t^2)*F (R*t)/(2*t^2)) 0 := by
  have D:=hasDerivAt_id' (0:ℝ)
  have X : HasDerivAt (fun η:ℝ=>R*t*exp (η*h)) (R*t*h) 0 := by
    apply (((D.mul_const h).exp).const_mul (R*t)).congr_deriv; simp <;> ring
  have Y := reg.hasDerivAt
  have Z : HasDerivAt (fun η:ℝ=>F (R*t*exp (η*h))) (deriv F (R*t)*(R*t*h)) 0 := by
    have U : R*t*exp ((0:ℝ)*h)=R*t := by simp
    apply HasDerivAt.comp_of_eq 0 Y X U.symm
  apply arbitrary_shape_first_jet I (P:=h') (Q:=k')
  · apply ((D.fun_mul Z).const_add 1).congr_deriv; simp
  · simpa using D.mul_const h'
  · simpa using D.mul_const k'
  · simp
  · simp
  · simp

#print axioms physical_FG_area
#print axioms arbitrary_shape_first_jet
end AdS4CFT3.BulkDiskModular
