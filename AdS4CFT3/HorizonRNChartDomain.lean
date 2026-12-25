import AdS4CFT3.HorizonRNEJLDynamics
import AdS4CFT3.HorizonRNBoundarySkipping
/-! # The EJL coordinates do not encounter a radial singularity on the physical rays
All distinct denominators in the published Einstein-Maxwell potential and master
change of variables are nonzero, all the way to the horizon, on our selected sheets. -/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hor.RN.Sch
open Cover Skipping EJLPotential
lemma momentum_parts{a:ℝ}(r:ℝ):Cover.K a (T r)=((-(chi a)-r^2/(4*a):ℝ):ℂ)+(((3-5*a)*r/(4*a):ℝ):ℂ)*I:=by
 unfold Cover.K;rw[t_sq];unfold T chi;push_cast;ring
lemma eigen_parts(a r:ℝ):Cover.coef a (T r)=(chi a:ℂ)+(r:ℂ)*I:=by unfold Cover.coef T chi;push_cast;rfl
theorem clear_chart{a r u:ℝ}(h0:0<a)(ha:a<3)(hr:r≠0)(h:u∈Icc (0:ℝ) 1):
 EJLPotential.H (1+(a:ℂ)) a (Cover.K a (T r)) u≠0 ∧
 Cover.coef a (T r)-4*(a:ℂ)*(u:ℂ)≠0 ∧ 2*Cover.coef a (T r)-3*(1+(a:ℂ))≠0 ∧
 d (Cover.K a (T r)) (Cover.coef a (T r)) u≠0:=by
 refine ⟨?_,?_,?_,no_radial_pole h0 ha hr h⟩
 · intro z
   have ev:EJLPotential.H (1+(a:ℂ)) a (Cover.K a (T r)) u=
      ((-(chi a)-r^2/(4*a)-(u*(4*a*u-3*(1+a))):ℝ):ℂ)+(((3-5*a)*r/(4*a):ℝ):ℂ)*I:=by
     unfold EJLPotential.H EJLPotential.j;rw[momentum_parts];push_cast;ring
   rw[ev] at z
   have im:=congrArg Complex.im z; simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one,Complex.zero_im] at im
   have nz : (4:ℝ)*a≠0:=by positivity
   have ar:3-5*a=0:=by simpa [hr,nz] using im
   have re:=congrArg Complex.re z; simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,Complex.zero_re] at re
   have aa:a=3/5:=by linarith
   subst a;unfold chi at re;norm_num at re
   nlinarith [sq_nonneg (1-u),sq_pos_of_ne_zero hr]
 · intro z;have q:=congrArg Complex.im z;rw[eigen_parts] at q;simp [Complex.mul_im] at q;exact hr q
 · intro z;have q:=congrArg Complex.im z;rw[eigen_parts] at q;simp [Complex.mul_im] at q;exact hr (by linarith)
theorem physical_wave_on_ray{a r:ℝ}(h0:0<a)(ha:a<3)(hr:r≠0){b s:ℂ}{Y P Z:ℝ→ℂ}
 (w:Radial.Wave a (Cover.K a (T r)) (Cover.coef a (T r)) b s Y P Z)
 (sc:Sector a (Cover.K a (T r)) (Cover.coef a (T r)) b){u:ℝ}(h:u∈Ioo (0:ℝ) 1):
 let K:=Cover.K a (T r);let c:=Cover.coef a (T r)
 HasDerivAt (phi a K c s Y) (pi a K c s Y P u/RN.f a u) u ∧
 HasDerivAt (pi a K c s Y P) ((s^2/RN.f a u+e36 (1+(a:ℂ)) a K c u)*phi a K c s Y u) u:=by
 obtain ⟨q₀,q₁,q₂,q₃⟩:=clear_chart h0 ha hr (show u∈Icc (0:ℝ) 1 from ⟨h.1.le,h.2.le⟩)
 exact physical_schrodinger ha w sc h q₀ q₁ q₂ q₃
end AdS4CFT3.Planar.Hor.RN.Sch

