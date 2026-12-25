import AdS4CFT3.ThermalPacketPhysical

/-! Interior bulk derivatives for spectral synthesis: analytic Euler
moments jointly continuous on transverse-momentum/rate/depth boxes,
and both derivatives of the genuine radial profile. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def packetA (s k g:ℝ):ℂ:=aMode s k (imaginaryMode g)
def packetB (s k g:ℝ):ℂ:=bMode s k (imaginaryMode g)
def packetP (g:ℝ):ℂ:=horizonExp (imaginaryMode g)
def packetMoment (s:ℝ)(j:ℕ)(k g u:ℝ):ℂ:=moment (packetA s k g) (packetB s k g) s j u
lemma packet_parts (s k g:ℝ):(packetA s k g).re=abscissa s g ∧ (packetB s k g).re=abscissa s g:=by
  simpa only[packetA,packetB,imaginary_im,abscissa] using upper_real_parts s k (imaginaryMode g)
lemma pA_cont {X:Type*}[TopologicalSpace X]{V:Set X}{k g:X→ℝ}(s:ℝ)(K:ContinuousOn k V)(G:ContinuousOn g V):
    ContinuousOn (fun t=>packetA s (k t) (g t)) V:=by unfold packetA aMode gaussA horizonExp imaginaryMode;fun_prop
lemma pB_cont {X:Type*}[TopologicalSpace X]{V:Set X}{k g:X→ℝ}(s:ℝ)(K:ContinuousOn k V)(G:ContinuousOn g V):
    ContinuousOn (fun t=>packetB s (k t) (g t)) V:=by unfold packetB bMode gaussB horizonExp imaginaryMode;fun_prop
lemma posPower_contOn {X:Type*}[TopologicalSpace X]{V:Set X}{p:X→ℂ}{u:X→ℝ}(P:ContinuousOn p V)(U:ContinuousOn u V)(H:∀x∈V,0<u x):
    ContinuousOn (fun x=>posPower (p x) (u x)) V:=by
  unfold posPower
  exact (P.mul (Complex.continuous_ofReal.comp_continuousOn (U.log (fun x h=>(H x h).ne')))).cexp
set_option maxHeartbeats 750000 in
lemma packetMoment_cont {X:Type*}[TopologicalSpace X][FirstCountableTopology X]{V:Set X}{k g u:X→ℝ}{s h:ℝ}
    (S:0<s)(U:s<1)(P:0<h)(K:ContinuousOn k V)(G:ContinuousOn g V)(Z:ContinuousOn u V)(G0:∀x∈V,0≤g x)(L:∀x∈V,h≤u x)(j:ℕ):
    ContinuousOn (fun t=>packetMoment s j (k t) (g t) (u t)) V:=by
  let m:=volume.restrict (Ioi (0:ℝ));let x:=abscissa s 0;have E:0<x:=by unfold x abscissa;linarith
  let F:=fun t w=>thermalJet (packetA s (k t) (g t)) (packetB s (k t) (g t)) s j (u t) w
  let M:=fun w=>‖betaRay (s:ℂ) (x:ℂ) w‖/h^j
  change ContinuousOn (fun t=>∫w,F t w ∂m) V
  apply continuousOn_of_dominated (bound:=M)
  · intro t _;have T:Measurable (F t):=by unfold F thermalJet posPower;fun_prop
    exact T.aestronglyMeasurable
  · intro t V0;filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with w W
    have B:x≤(packetB s (k t) (g t)).re:=by rw[(packet_parts _ _ _).2];unfold x abscissa;linarith[G0 t V0]
    have A:0≤(packetA s (k t) (g t)).re:=by rw[(packet_parts _ _ _).1];unfold abscissa;linarith[G0 t V0]
    apply (jet_bound A _ s j P (L t V0) W).trans
    simpa only[M,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using div_le_div_of_nonneg_right (beta_major (s:=s) B W) (pow_nonneg P.le j)
  · exact (betaRay_integrable (A:=(s:ℂ)) (B:=(x:ℂ)) S E).norm.div_const _
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with w W
    have A:=pA_cont s K G;have B:=pB_cont s K G
    change ContinuousOn (fun t=>posPower (packetA s (k t) (g t)+(s:ℂ)-1) w*posPower (-(packetB s (k t) (g t)+(s:ℂ))) (1+w)*posPower (-(packetA s (k t) (g t)+(j:ℂ))) (w+u t)) V
    have F1:ContinuousOn (fun t=>posPower (packetA s (k t) (g t)+(s:ℂ)-1) w) V:=
      posPower_contOn (p:=fun t=>packetA s (k t) (g t)+(s:ℂ)-1) (u:=fun _=>w)
        ((A.add continuousOn_const).sub continuousOn_const) continuousOn_const (fun _ _=>W)
    have F2:ContinuousOn (fun t=>posPower (-(packetB s (k t) (g t)+(s:ℂ))) (1+w)) V:=
      posPower_contOn (p:=fun t=> -(packetB s (k t) (g t)+(s:ℂ))) (u:=fun _=>1+w)
        ((B.add continuousOn_const).neg) continuousOn_const (fun _ _=>by linarith [show 0<w from W])
    have F3:ContinuousOn (fun t=>posPower (-(packetA s (k t) (g t)+(j:ℂ))) (w+u t)) V:=
      posPower_contOn (p:=fun t=> -(packetA s (k t) (g t)+(j:ℂ))) (u:=fun t=>w+u t)
        ((A.add continuousOn_const).neg) (continuousOn_const.add Z) (fun t T=>by linarith[L t T,show 0<w from W])
    exact (F1.mul F2).mul F3

def packetDrift (s g u:ℝ):ℂ:=(betaMinus s:ℂ)/(u:ℂ)-packetP g/(1-u)
def fieldDu (s k g u:ℝ):ℂ:=radialWeight (packetP g) (betaMinus s) u*
  (-packetA s k g*packetMoment s 1 k g u+packetDrift s g u*packetMoment s 0 k g u)
def kgPotential (s k g u:ℝ):ℂ:=(imaginaryMode g)^2/(4*(1-u))-(angularSpec k:ℂ)/4-(thermalMass s:ℂ)/(4*u)
def fieldDuu (s k g u:ℝ):ℂ:=((1+(u:ℂ))/2*fieldDu s k g u-kgPotential s k g u*growField s k g u)/((u:ℂ)*(1-u))

lemma packet_weight_jet (s g:ℝ){u:ℝ}(H:u∈Ioo (0:ℝ) 1):
    HasDerivAt (radialWeight (packetP g) (betaMinus s)) (packetDrift s g u*radialWeight (packetP g) (betaMinus s) u) u:=by
  have D:HasDerivAt (fun v:ℝ=>1-v) (-1) u:=by convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u) using 1 <;> first|rfl|norm_num
  have J:=((posPower_deriv (packetP g) (sub_pos.mpr H.2)).scomp u D).fun_mul (posPower_deriv (betaMinus s:ℂ) H.1)
  apply J.congr_deriv;unfold packetDrift radialWeight;rw[Complex.real_smul];dsimp only[Function.comp_apply];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr H.1.ne',show 1-(u:ℂ)≠0 by exact_mod_cast (sub_pos.mpr H.2).ne'] <;> ring
lemma field_du {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0≤g){u:ℝ}(H:u∈Ioo 0 1):
    HasDerivAt (growField s k g) (fieldDu s k g u) u:=by
  have A:=packet_parts s k g;have B:0<abscissa s g:=by unfold abscissa;linarith
  have E:= (euler_jets (A.1 ▸ B.le) (A.2 ▸ B) S H.1).1
  apply ((packet_weight_jet s g H).fun_mul E).congr_deriv
  unfold fieldDu packetMoment eulerMode;ring
lemma field_duu {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(G:0<g){u:ℝ}(H:u∈Ioo 0 1):
    HasDerivAt (fieldDu s k g) (fieldDuu s k g u) u:=by
  have A:=packet_parts s k g;have B:0<abscissa s g:=by unfold abscissa;linarith
  have E(v:ℝ)(V:0<v):=(euler_jets (A.1 ▸ B.le) (A.2 ▸ B) S V)
  have Q:=weighted_regular (packetP g) (betaMinus s) (eulerMode (packetA s k g) (packetB s k g) s) (fun v H=>(E v H.1).1.differentiableAt) H (E u H.1).2.differentiableAt
  have D:DifferentiableAt ℝ (deriv (growField s k g)) u:=Q.2
  have EQ:fieldDu s k g =ᶠ[𝓝 u] deriv (growField s k g):=by filter_upwards [isOpen_Ioo.mem_nhds H] with v V using (field_du S U k G.le V).deriv.symm
  apply (D.hasDerivAt.congr_of_eventuallyEq EQ).congr_deriv
  have K:=thermal_compact_solution (xi:=k) S U ((imaginary_im g).symm ▸ G) H
  change (u:ℂ)*(1-u)*deriv (deriv (growField s k g)) u-(1+(u:ℂ))/2*deriv (growField s k g) u+kgPotential s k g u*growField s k g u=0 at K
  rw[(field_du S U k G.le H).deriv] at K;apply (eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr H.1.ne') (by exact_mod_cast (sub_pos.mpr H.2).ne'))).mpr
  linear_combination K

#print axioms field_duu
end
end AdS4CFT3.Scalar.Thermal
