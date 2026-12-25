import AdS4CFT3.TwistedFlavorHandleJet
import AdS4CFT3.TwistedFlavorHandlePath
/-! # Exact finite-rank second flavor response of a physical twisted index residue
Input: one arbitrary nonsingular active *actual* Bethe vacuum at the
equal-fugacity point, and one of the two independent SU(2) splittings.
Output needs no derivative or unknown continuation: solve the ordinary
Bethe linear response J e = -splitForce, seed z' = z e, and evaluate the
displayed four-chiral handle once in complex dual numbers. The epsilon
coefficient is the true second derivative of the original complex weight.
This is a single-orbit susceptibility, not automatically a claim about
the complete sum, its analyticity at infinity or a large-rank derivative.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter
open scoped Topology Matrix
def logVelocity {N:ℕ}(k:ℕ)(num:Bool)(z:Point N):Point N:=((ordinaryAt k z)⁻¹).mulVec (fun u=> -splitForce num z u)
def velocity {N:ℕ}(k:ℕ)(num:Bool)(z:Point N)(u:Cartan N):ℂ:=z u*logVelocity k num z u
def coordSeed {N:ℕ}(k:ℕ)(num:Bool)(z:Point N)(u:Cartan N):Jt:=⟨z u,velocity k num z u⟩
def sourceSeed (h:ℂ):Jt:=⟨0,h⟩
def handleSeed {N:ℕ}(k:ℕ)(num:Bool)(z:Point N):Jt:=
  algebraicHandle k (algebraMap ℂ Jt I) (sourceSeed (av num)) (sourceSeed (bv num)) (coordSeed k num z)
theorem reduced_velocity {N k:ℕ}{z:Point N}{c:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(C:ReducedGerm k z c)(num:Bool):
    fderiv ℂ c 0 (axis num)=velocity k num z:=by
  have eq:=invariant_susceptibility hk s C num
  have Q:=congrArg (fun v:Point N=>((ordinaryAt k z)⁻¹).mulVec v) eq
  simp only [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (weight_nonsingular w)),Matrix.one_mulVec] at Q
  funext u;unfold velocity logVelocity;rw [←congrFun Q u];field_simp [(solution_domain hk s).1.1 u]
theorem reduced_seed_tracks {N k:ℕ}{z:Point N}{c:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(C:ReducedGerm k z c)(num:Bool):
    Tracks (reducedObs k num c) (handleSeed k num z):=by
  obtain ⟨nz,sc⟩:=solution_domain hk s
  let f:=fun t=>c (line (axis num) t)
  have f0:f 0=z:=by simp [f,line,C.1]
  have t(a:ℂ):Tracks (fun x:ℂ=>a*x) (sourceSeed a):=by
    refine ⟨by simp [sourceSeed],?_⟩;simpa [sourceSeed] using (hasDerivAt_id' (0:ℂ)).const_mul a
  have D:HasDerivAt f (velocity k num z) 0:=by
    rw [←reduced_velocity hk s w C num]
    exact C.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv _) (by simp [line])
  have T(u:Cartan N):Tracks (fun t=>f t u) (coordSeed k num z u):=⟨congrFun f0 u,hasDerivAt_pi.mp D u⟩
  exact tracks_handle k _ _ f _ _ _ (t (av num)) (t (bv num)) T
    (by simpa only [f0] using nz.1) (by simpa only [mul_zero,f0] using initially_n sc)
    (by simpa only [mul_zero,f0] using initially_d sc) (by simpa only [f0] using nonzero_shape_divisor w)
theorem true_handle_response {N k:ℕ}{z:Point N}{b:Mass→Point N}(hk:0<k)(s:z∈solutionSet N k)(w:handleAt k z≠0)(B:Germ k z b)(num:Bool):
    HasDerivAt (realObs k num b) 0 0 ∧ iteratedDeriv 2 (realObs k num b) 0=(handleSeed k num z).snd ∧
    (handleSeed k num z).fst=handleAt k z:=by
  obtain ⟨c,C⟩:=reduced_germ hk s w
  obtain ⟨ev,an⟩:=shape_tracking hk s w B C num
  have T:=reduced_seed_tracks hk s w C num
  have gap0:gap 0=0:=by simp [gap]
  have gd:HasDerivAt gap 0 0:=by
    change HasDerivAt (fun t:ℂ=>Complex.cosh t-1) 0 0
    simpa only [Complex.sinh_zero] using (Complex.hasDerivAt_cosh 0).sub_const 1
  have q:HasDerivAt (fun t=>reducedObs k num c (gap t)) 0 0:=by simpa only [Function.comp_def,mul_zero] using T.2.comp_of_eq 0 gd gap0.symm
  have h:realObs k num b 0=handleAt k z:=by
    unfold realObs;rw [physicalPath_zero,B.1,handle_zero k (solution_domain hk s).2]
  refine ⟨q.congr_of_eventuallyEq ev,(shape_reduction hk s w B C num).trans T.2.deriv,?_⟩
  rw [←T.1,←h,ev.eq_of_nhds,gap0]
#print axioms true_handle_response
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
