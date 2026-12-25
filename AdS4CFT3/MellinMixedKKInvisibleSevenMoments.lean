import AdS4CFT3.MellinMixedKKAngularMomentPrimitive
import AdS4CFT3.MellinMixedKKSeventhAngularMode
/-!
# Seven identical angular moments with distinct smooth responses

The shifted Legendre perturbation has *exactly* zero overlap with the
bulk polar weights 1,u,…,u^6. A smooth positive response can thus mimic
even the projected sixth CFT scalar while altering the seventh-order
moment; it is not necessary to use singular or finitely atomic laws.
Here the seventh overlap and a directly calibrated test are computed
under real Lebesgue integration.
-/
namespace AdS4CFT3.MellinMixedKKInvisibleSevenMoments
open MeasureTheory
open scoped Interval
open MellinMixedKKAngularMomentPrimitive (Row eval product power scale primitive)
open MellinMixedKKSeventhAngularMode (leg mode density density_continuous)
def source : Row := scale (1/2048)
  [-429,0,45045,0,-765765,0,4849845,0,-14549535,0,22309287,0,-16900975,0,5014575]
def angle : Row := [1/2,0,1/2]
noncomputable def u (t:ℝ) : ℝ := (1+t^2)/2
noncomputable def coordMoment (s:ℝ) (n:ℕ) : ℝ := ∫t in (0:ℝ)..1, density s t * (u t)^n
noncomputable def contrast (s:ℝ) : ℝ := ∫t in (0:ℝ)..1, density s t * mode t

theorem source_eval (t:ℝ) : eval source t = mode t := by
  simp [source,MellinMixedKKAngularMomentPrimitive.eval_scale,eval,mode,leg]
  ring
theorem angle_eval (t:ℝ) : eval angle t=u t := by norm_num [angle,u,eval];ring

def m (n:ℕ) : ℚ := primitive (power angle n) 0
def delta (n:ℕ) : ℚ := primitive (product source (power angle n)) 0
theorem coefficient (s:ℝ) (n:ℕ) : coordMoment s n = (m n:ℝ) + s*(delta n:ℝ) := by
  have A:Continuous (fun t=>(u t)^n):=by unfold u;fun_prop
  have M:Continuous mode:=leg.continuous
  have E:(fun t:ℝ=>density s t*(u t)^n) =
      (fun t=>(u t)^n+s*(mode t*(u t)^n)):=by funext t;unfold density;ring
  have U:(fun t=>(u t)^n)=eval (power angle n):=by
    funext t;rw [MellinMixedKKAngularMomentPrimitive.eval_power,angle_eval]
  have V:(fun t=>mode t*(u t)^n)=eval (product source (power angle n)):=by
    funext t;rw [MellinMixedKKAngularMomentPrimitive.eval_product,
      MellinMixedKKAngularMomentPrimitive.eval_power,angle_eval,source_eval]
  have I : IntervalIntegrable (fun t:ℝ=>(u t)^n) volume 0 1 := A.intervalIntegrable _ _
  have K : IntervalIntegrable (fun t:ℝ=>s*(mode t*(u t)^n)) volume 0 1 :=
    ((continuous_const (y:=s)).mul (M.mul A)).intervalIntegrable _ _
  unfold coordMoment
  rw [E,intervalIntegral.integral_add I K,intervalIntegral.integral_const_mul,
    U,V,MellinMixedKKAngularMomentPrimitive.zeroth,MellinMixedKKAngularMomentPrimitive.zeroth]
  rfl

theorem silent_table : ∀n:Fin 7, delta n=0 := by decide +kernel
theorem seventh_projection : delta 7=16/145422675 := by decide +kernel
theorem seventh_bulk : m 7=952/6435 := by decide +kernel
theorem squared_norm : primitive (product source source) 0=1/29 := by decide +kernel
theorem silent {n:ℕ} (h:n≤6) (s:ℝ) : coordMoment s n=coordMoment 0 n := by
  rw [coefficient,coefficient,silent_table ⟨n,by omega⟩]
  simp
theorem seventh (s:ℝ) : coordMoment s 7=952/6435+s*(16/145422675) := by
  rw [coefficient,seventh_bulk,seventh_projection];norm_num
theorem distinguished {s t:ℝ} (h:s≠t) : coordMoment s 7≠coordMoment t 7 := by
  rw [seventh,seventh];intro E;apply h;linarith
theorem mass (s:ℝ) : (∫ t in (0:ℝ)..1,density s t)=1 := by
  have E:=silent (n:=0) (by decide) s
  simpa [coordMoment,density] using E

theorem test (s:ℝ) : contrast s=s/29 := by
  have M:Continuous mode:=leg.continuous
  have E:(fun t:ℝ=>density s t*mode t)=(fun t=>mode t+s*(mode t*mode t)):=by
    funext t;unfold density;ring
  have N:(fun t=>mode t*mode t)=eval (product source source):=by
    funext t;rw [MellinMixedKKAngularMomentPrimitive.eval_product,source_eval]
  have S:mode=eval source:=funext (fun t=>(source_eval t).symm)
  have I : IntervalIntegrable mode volume 0 1 := M.intervalIntegrable _ _
  have K : IntervalIntegrable (fun t:ℝ=>s*(mode t*mode t)) volume 0 1 :=
    ((continuous_const (y:=s)).mul (M.mul M)).intervalIntegrable _ _
  unfold contrast
  rw [E,intervalIntegral.integral_add I K,intervalIntegral.integral_const_mul,
    N,S,MellinMixedKKAngularMomentPrimitive.zeroth,MellinMixedKKAngularMomentPrimitive.zeroth,squared_norm]
  have Z:primitive source 0=0:=by decide +kernel
  rw [Z];push_cast;ring

#print axioms silent
#print axioms distinguished
end AdS4CFT3.MellinMixedKKInvisibleSevenMoments
