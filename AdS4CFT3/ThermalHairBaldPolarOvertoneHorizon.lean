import AdS4CFT3.ThermalHairBaldPolarOvertoneMaster

/-!
# Smooth advanced metrics for the entire even tower

Regular polynomial master data do not automatically certify a regular
metric in a stationary gauge: J−H is divided by f a second time in
the advanced shift. The Gegenbauer row cancels that second apparent
singularity exactly, leaving only denominators 1+x and λ+2. The horizon
master amplitude is explicitly nonzero, including for subthreshold
compact harmonics, so these are not formal local-zero solutions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
open Set Filter Complex
open scoped Topology

def sizeShape (lam z x F V : ℂ) := (2*z+lam)*x*F-2*(1-x^2)*V
def sizeSlope (lam z x F V W : ℂ) := (2*z+lam)*(F+x*V)+4*x*V-2*(1-x^2)*W

def regular (r lam z F V W T : ℂ) : Advanced :=
  let x:=r⁻¹
  let Z:=T/(lam+2)
  ⟨Z*sizeShape lam z x F V,0,
   Z*x^3*(2*z*(1-z)*F/(1+x)^2-4*z*V/(1+x)-2*W),0,
   Z*((4*r*z^2+2*lam*f r/r)*F-4*normalShape z x F V),
   Z*(-z*x^2/(1+x)*sizeShape lam z x F V-x^2*sizeSlope lam z x F V W)⟩

def ingoing (n : ℕ) (lam z : ℂ) (r : ℝ) :=
  regular r lam z (radial n z (x r)) (radialD n z (x r)) (radialDD n z (x r)) (smooth z r)

theorem optical_lift {r lam z : ℂ} (rn : r≠0) (fr : f r≠0) (pn : 1+r⁻¹≠0) (ln : lam+2≠0)
    (F V W h T : ℂ) (E : (1-r⁻¹^2)*W-2*(z+1)*r⁻¹*V-(lam+z*(z+1))*F=0) :
    stationary r (f r) z h (regular r lam z F V W T)=decode r lam z (h*T*F) (h*T*normalShape z r⁻¹ F V) := by
  have n : 1-r⁻¹^2≠0:=by
    rw [show 1-r⁻¹^2=f r/r^2 by dsimp [f];field_simp [rn] <;> ring]
    exact div_ne_zero fr (pow_ne_zero _ rn)
  have w:W=(2*(z+1)*r⁻¹*V+(lam+z*(z+1))*F)/(1-r⁻¹^2):=by
    apply (eq_div_iff n).mpr;linear_combination (norm:=ring) E
  subst W
  have rp:r+1≠0:=by
    intro e;apply pn;rw [show 1+r⁻¹=(r+1)/r by field_simp [rn],e,zero_div]
  have s₁:1+r⁻¹=(r+1)/r:=by field_simp [rn]
  have s₂:1-r⁻¹^2=f r/r^2:=by dsimp [f];field_simp [rn] <;> ring
  funext i;fin_cases i <;> dsimp [regular,decode,stationary,hCoeff,normalShape,sizeShape,pack] <;>
    (try simp only [s₁,s₂]) <;> field_simp [rn,fr,rp,ln] <;> (try dsimp [f]) <;> ring

theorem optical_mixed {r lam z : ℂ} (rn : r≠0) (fr : f r≠0) (pn : 1+r⁻¹≠0) (ln : lam+2≠0) (zn : z≠0)
    (F V W h T γ : ℂ) (E : (1-r⁻¹^2)*W-2*(z+1)*r⁻¹*V-(lam+z*(z+1))*F=0) :
    offSlope r 1 (f r) (2*r) 0 γ lam z (decode r lam z (h*T*F) (h*T*normalShape z r⁻¹ F V))=
       sizeNormal (f r) z h (regular r lam z F V W T) := by
  have n : 1-r⁻¹^2≠0:=by
    rw [show 1-r⁻¹^2=f r/r^2 by dsimp [f];field_simp [rn] <;> ring]
    exact div_ne_zero fr (pow_ne_zero _ rn)
  have w:W=(2*(z+1)*r⁻¹*V+(lam+z*(z+1))*F)/(1-r⁻¹^2):=by
    apply (eq_div_iff n).mpr;linear_combination (norm:=ring) E
  subst W
  have rp:r+1≠0:=by
    intro e;apply pn;rw [show 1+r⁻¹=(r+1)/r by field_simp [rn],e,zero_div]
  have s₁:1+r⁻¹=(r+1)/r:=by field_simp [rn]
  have s₂:1-r⁻¹^2=f r/r^2:=by dsimp [f];field_simp [rn] <;> ring
  dsimp [offSlope,sizeNormal,regular,decode,hCoeff,normalShape,sizeShape,sizeSlope,pack]
  simp only [s₁,s₂];field_simp [rn,fr,rp,ln,zn] <;> (try dsimp [f]) <;> ring

theorem frame_continuity {A B C T : ℝ→ℂ} (lam z : ℂ) (a : ContinuousAt A 1) (b : ContinuousAt B 1)
    (c : ContinuousAt C 1) (t : ContinuousAt T 1) :
    ContinuousAt (fun r : ℝ=>asFields (regular r lam z (A r) (B r) (C r) (T r))) 1 :=by
  let X:=fun r : ℝ=>(r:ℂ)⁻¹;let Z:=fun r=>T r/(lam+2)
  have xx:ContinuousAt X 1:=by unfold X;fun_prop (disch:=norm_num)
  have zz:ContinuousAt Z 1:=t.div_const _
  have pn:1+X 1≠0:=by norm_num [X]
  have rn:(1:ℂ)≠0:=one_ne_zero
  have rx:ContinuousAt (fun r : ℝ=>(r:ℂ)) 1:=Complex.continuous_ofReal.continuousAt
  have ox:ContinuousAt (fun r=>1-(X r)^2) 1:=continuousAt_const.sub (xx.pow 2)
  have ax:ContinuousAt (fun r=>1+X r) 1:=xx.const_add 1
  have ss:ContinuousAt (fun r=>sizeShape lam z (X r) (A r) (B r)) 1:=
    (((xx.const_mul (2*z+lam)).mul a).sub ((ox.const_mul 2).mul b))
  have ds:ContinuousAt (fun r=>sizeSlope lam z (X r) (A r) (B r) (C r)) 1:=
    ((((a.add (xx.mul b)).const_mul (2*z+lam)).add ((xx.const_mul 4).mul b)).sub ((ox.const_mul 2).mul c))
  have ns:ContinuousAt (fun r=>normalShape z (X r) (A r) (B r)) 1:=
    (((xx.const_mul z).mul a).sub (ox.mul b))
  have sh:ContinuousAt (fun r=>2*z*(1-z)*A r/(1+X r)^2-4*z*B r/(1+X r)-2*C r) 1:=
    ((((a.const_mul (2*z*(1-z))).div (ax.pow 2) (pow_ne_zero 2 pn)).sub ((b.const_mul (4*z)).div ax pn)).sub (c.const_mul 2))
  have e:ContinuousAt (fun r : ℝ=>2*lam*f r/(r:ℂ)) 1:=
    (((rx.pow 2).sub_const 1).const_mul (2*lam)).div rx (by norm_num)
  have la:ContinuousAt (fun r : ℝ=>(4*(r:ℂ)*z^2+2*lam*f r/(r:ℂ))*A r-4*normalShape z (X r) (A r) (B r)) 1:=
    (((((rx.const_mul 4).mul_const (z^2)).add e).mul a).sub (ns.const_mul 4))
  have ve:ContinuousAt (fun r : ℝ=> -z*(X r)^2/(1+X r)*sizeShape lam z (X r) (A r) (B r)-(X r)^2*sizeSlope lam z (X r) (A r) (B r) (C r)) 1:=
    (((((xx.pow 2).const_mul (-z)).div ax pn).mul ss).sub ((xx.pow 2).mul ds))
  apply continuousAt_pi.mpr;intro i;fin_cases i
  · exact zz.mul ss
  · exact continuousAt_const
  · exact (zz.mul (xx.pow 3)).mul sh
  · exact continuousAt_const
  · exact zz.mul la
  · exact zz.mul ve

theorem regular_frame (n : ℕ) (lam z : ℂ) :
    ContinuousAt (fun r : ℝ=>asFields (ingoing n lam z r)) 1 := by
  have hx:ContinuousAt x 1:=by unfold x;fun_prop (disch:=norm_num)
  let P:=kernel n z
  have d:ContinuousAt (fun r=>P.derivative.eval ((x r)^2)) 1:=P.derivative.continuousAt.comp (hx.pow 2)
  have dd:ContinuousAt (fun r=>P.derivative.derivative.eval ((x r)^2)) 1:=P.derivative.derivative.continuousAt.comp (hx.pow 2)
  have V:ContinuousAt (fun r : ℝ=>radialD n z (x r)) 1:=((continuousAt_const.mul hx).mul d)
  have W:ContinuousAt (fun r : ℝ=>radialDD n z (x r)) 1:=((continuousAt_const.mul d).add ((continuousAt_const.mul (hx.pow 2)).mul dd))
  have t:ContinuousAt (smooth z) 1:=by unfold smooth;fun_prop (disch:=norm_num)
  exact frame_continuity lam z (P.continuousAt.comp (hx.pow 2)) V W t

theorem regular_at_horizon (n : ℕ) {lam z : ℂ} (ln : lam+2≠0) (zn : z≠0) (root : (z+2*n)*(z+2*n+1)+lam=0) (γ : ℂ) :
    Ingoing 1 (fun _=>1) speed (fun r=>2*(r:ℂ)) (fun _=>0) γ lam z
      (overtoneMetric n lam z) (phase z) (ingoing n lam z) (ingoing n lam z 1) := by
  have p (r : ℝ) (er : 1<r):1+(r:ℂ)⁻¹≠0:=by
    have t:0<r:=by linarith
    exact_mod_cast (show 1+r⁻¹≠0 by positivity)
  refine ⟨(regular_frame n lam z).tendsto.mono_left nhdsWithin_le_nhds,Eventually.of_forall (fun _=>Complex.exp_ne_zero _),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r er
    exact (optical_lift (nonzero_radius er) (speed_nonzero er) (p r er) ln _ _ _ (phase z r) (smooth z r) (Gegenbauer n root (x r))).symm
  · filter_upwards [self_mem_nhdsWithin] with r er
    exact optical_mixed (nonzero_radius er) (speed_nonzero er) (p r er) ln zn _ _ _ (phase z r) (smooth z r) γ (Gegenbauer n root (x r))

theorem nonzero_ingoing_master (n : ℕ) {lam : ℝ} {z : ℂ} (lp : 0<lam) (root : (z+2*n)*(z+2*n+1)+(lam:ℂ)=0) :
    ∃c : ℂ,c≠0 ∧ Tendsto (fun r=>masterField n z r/phase z r) (𝓝[>]1) (𝓝 c) := by
  have t:Tendsto x (𝓝[>]1) (𝓝 (1:ℂ)):=by
    have h:ContinuousAt x 1:=by unfold x;fun_prop (disch:=norm_num)
    simpa only [x,Complex.ofReal_one,inv_one] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))
  have v:=(complex_jets n z 1).1.continuousAt.tendsto.comp t
  refine ⟨_,mul_ne_zero (Complex.exp_ne_zero _) (regular_one n lp root),((smooth_tip z).mul v).congr' ?_⟩
  filter_upwards with r;dsimp [masterField,amplitude];field_simp [show phase z r≠0 from Complex.exp_ne_zero _]

#print axioms regular_at_horizon
#print axioms nonzero_ingoing_master
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Overtone
