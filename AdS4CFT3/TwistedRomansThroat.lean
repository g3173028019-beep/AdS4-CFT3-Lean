import AdS4CFT3.TwistedRomansMaxwell
/-! # Actual closed magnetic form and degeneration of the static throat.
The near-horizon scaling r=r0+εs, t=T/ε yields the AdS2 radius 1/2
and H² radius 1/√2 rather than only a formal double-zero assertion. -/
noncomputable section
namespace AdS4CFT3.Twisted.Romans
open Real Graviton Renyi.Shape.Tensor Filter
open scoped Topology

theorem magnetic_closed (x:Point)(i j k:I):
    deriv (fun t=>magneticForm (step x i t).ρ j k) 0+
      deriv (fun t=>magneticForm (step x j t).ρ k i) 0+
      deriv (fun t=>magneticForm (step x k t).ρ i j) 0=0:=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>norm_num [magneticForm,step] <;>rw [deriv_neg] <;>ring

theorem throat_factor {r:ℝ}(rp:r≠0):
    lapse r=(r-horizonRadius)^2*((r+horizonRadius)/r)^2:=by
  have h:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have z:Real.sqrt 2≠0:=by positivity
  unfold lapse horizonRadius
  field_simp [rp,z];nlinarith [congrArg (fun t:ℝ=>t*r^2) h,congrArg (fun t:ℝ=>t^2) h]

theorem throat_limit (s:ℝ):
    Tendsto (fun ε:ℝ=>lapse (horizonRadius+ε*s)/ε^2) (𝓝[≠]0) (𝓝 (4*s^2)):=by
  let f:=fun e:ℝ=>s^2*((horizonRadius+e*s+horizonRadius)/(horizonRadius+e*s))^2
  have h:ContinuousAt f 0:=by unfold f;fun_prop (disch:=simpa using horizonRadius_pos.ne')
  have h0:f 0=4*s^2:=by dsimp [f];field_simp [horizonRadius_pos.ne'];ring
  have lim:Tendsto f (𝓝[≠]0) (𝓝 (f 0)):=h.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0] at lim
  apply lim.congr'
  have hr:∀ᶠ e:ℝ in 𝓝 0, horizonRadius+e*s≠0:=by
    have c:Continuous (fun e:ℝ=>horizonRadius+e*s):=by fun_prop
    exact c.continuousAt.eventually_ne (by simpa using horizonRadius_pos.ne')
  filter_upwards [self_mem_nhdsWithin,hr.filter_mono nhdsWithin_le_nhds] with e ne he
  change e≠0 at ne
  rw [throat_factor he];dsimp [f];rw [add_sub_cancel_left,mul_pow];field_simp [ne]

theorem throat_radial (s:ℝ)(sp:0<s):
    Tendsto (fun ε:ℝ=>ε^2/lapse (horizonRadius+ε*s)) (𝓝[≠]0) (𝓝 (1/(4*s^2))):=by
  have h:0<4*s^2:=by positivity
  have e: (fun ε:ℝ=>(lapse (horizonRadius+ε*s)/ε^2)⁻¹)=fun ε=>ε^2/lapse (horizonRadius+ε*s):=by
    funext e;rw [inv_div]
  rw [←e,one_div];exact (throat_limit s).inv₀ h.ne'

#print axioms magnetic_closed
#print axioms throat_limit
#print axioms throat_radial
end AdS4CFT3.Twisted.Romans
