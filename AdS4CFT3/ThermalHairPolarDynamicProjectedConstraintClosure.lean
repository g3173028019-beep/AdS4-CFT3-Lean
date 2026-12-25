import AdS4CFT3.ThermalHairPolarDynamicConstraintPropagation

/-!
# Complete actual five-row dynamics from four projected jets and the constraint

The advanced horizon problem gives C′, φ′, (J−H)′
and the physical KG momentum derivative. The missing
lapse derivative need not be taken from a separately
assumed solution. At a nonzero coefficient of H in
the diagonal covector after the shift difference is
substituted, solve the actual constraint for H and
differentiate. The exact physical residual tangent
identity then forces the remaining derivative. This
is the direct actual-coordinate version of constraint
closure, with no separate Schur inverse or older
Abel determinant machinery.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

structure PhysicalProjectedRows (u:ℝ→Cell) (r:ℝ) (v:Cell):Prop where
  area : HasDerivAt (fun t=>u t 2) (v 2) r
  matter : HasDerivAt (fun t=>u t 3) (v 3) r
  momentum : HasDerivAt (fun t=>u t 4) (v 4) r
  shiftDifference : HasDerivAt (fun t=>u t 1-u t 0) (v 1-v 0) r

theorem projected_constraint_gap_closed_frequency {r d s Z p γ l:ℝ} {z:ℂ}
    (rp:0<r) (dp:0<d) (sp:0<s) (Zp:0<Z) (lp:0<l) (gp:0≤γ)
    (ep:0<r*Z-2*s+l*d) (zp:0≤z.re) (zn:z≠0):
    let c:=diagonalCovector r d s Z p 0 γ l z
    0<(c 0+c 1).re:=by
  have normp:0<Complex.normSq z:=Complex.normSq_pos.mpr zn
  have invp:0≤(z⁻¹).re:=by
    rw [Complex.inv_re]
    exact div_nonneg zp normp.le
  have A:(diagonalCovector r d s Z p 0 γ l z 0).re=
      (r*Z-2*s+l*d)/(2*r^2)+γ*p^2*s:=by
    have e:diagonalCovector r d s Z p 0 γ l z 0=
        ((Z/(2*r)+l*d/(2*r^2)-s/r^2+γ*p^2*s:ℝ):ℂ):=by
      dsimp [diagonalCovector,pack]
      push_cast
      ring
    rw [e,Complex.ofReal_re]
    field_simp [rp.ne'] <;> ring
  have B:(diagonalCovector r d s Z p 0 γ l z 1).re=
      l*d*Z/(4*r^2)*(z⁻¹).re+z.re/r:=by
    have e:diagonalCovector r d s Z p 0 γ l z 1=
        ((l*d*Z/(4*r^2):ℝ):ℂ)*z⁻¹+z*((r⁻¹:ℝ):ℂ):=by
      dsimp [diagonalCovector,pack]
      push_cast
      field_simp [zn,Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring
    rw [e,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp only [div_eq_mul_inv]
  dsimp only
  rw [Complex.add_re,A,B]
  have a:0<(r*Z-2*s+l*d)/(2*r^2):=div_pos ep (by positivity)
  have b:0≤γ*p^2*s:=by positivity
  have c:0≤l*d*Z/(4*r^2)*(z⁻¹).re:=by positivity
  have e:0≤z.re/r:=div_nonneg zp rp.le
  linarith

theorem projected_constraint_gap_positive {r d s Z p γ l:ℝ} {z:ℂ}
    (rp:0<r) (dp:0<d) (sp:0<s) (Zp:0<Z) (lp:0<l) (gp:0≤γ)
    (ep:0<r*Z-2*s+l*d) (zp:0<z.re):
    let c:=diagonalCovector r d s Z p 0 γ l z
    0<(c 0+c 1).re:=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  exact projected_constraint_gap_closed_frequency rp dp sp Zp lp gp ep zp.le zn


theorem all_five_from_actual_projected {R:ℝ} {d s Z p b M:ℝ→ℂ} {γ l z:ℂ}
    (G:ConstraintGeometry R d s Z p b M γ) (zn:z≠0) {u:ℝ→Cell}
    {r:ℝ} (hr:R<r)
    (constraint:∀ᶠ t:ℝ in 𝓝 r,diagonal t (d t) (s t) (Z t) (p t) (b t) γ l z (u t)=0)
    (gap:diagonalCovector r (d r) (s r) (Z r) (p r) (b r) γ l z 0+
          diagonalCovector r (d r) (s r) (Z r) (p r) (b r) γ l z 1≠0)
    (P:PhysicalProjectedRows u r (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z (u r))):
    HasDerivAt u (velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z (u r)) r:=by
  let c:=fun t:ℝ=>diagonalCovector t (d t) (s t) (Z t) (p t) (b t) γ l z
  let c':=covectorDirection r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z
  let v:=velocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ l z (u r)
  have cj(i:Fin 5):HasDerivAt (fun t=>c t i) (c' i) r:=covector_jet (lam:=l) G zn hr i
  let g:=fun t=>c t 0+c t 1
  have gj:HasDerivAt g (c' 0+c' 1) r:=(cj 0).fun_add (cj 1)
  let f:=fun t=>-(c t 1*(u t 1-u t 0)+c t 2*u t 2+c t 3*u t 3+c t 4*u t 4)
  have fj:=((((cj 1).fun_mul P.shiftDifference).fun_add ((cj 2).fun_mul P.area)).fun_add
      ((cj 3).fun_mul P.matter)).fun_add ((cj 4).fun_mul P.momentum)
  have frac:=fj.neg.fun_div gj gap
  obtain ⟨q,Q⟩ : ∃q:ℂ,HasDerivAt (fun t=>u t 0) q r:=by
    refine ⟨_,frac.congr_of_eventuallyEq ?_⟩
    filter_upwards [constraint,gj.continuousAt.eventually_ne gap,Ioi_mem_nhds hr] with t ht gn tr
    have C:=residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans tr).ne')
      (G.nonzeroSpeed t tr) zn (d t) (Z t) (p t) (b t) γ l (u t)
    rw [ht] at C
    symm
    change f t/g t=u t 0
    apply (div_eq_iff gn).mpr
    dsimp [f,g,dot] at *
    linear_combination C
  have J1:HasDerivAt (fun t=>u t 1) (v 1-v 0+q) r:=by
    apply (P.shiftDifference.fun_add Q).congr_of_eventuallyEq
    exact Eventually.of_forall (fun t=>by ring)
  let w:=pack q (v 1-v 0+q) (v 2) (v 3) (v 4)
  have J:∀i,HasDerivAt (fun t=>u t i) (w i) r:=by
    intro i;fin_cases i
    · exact Q
    · exact J1
    · exact P.area
    · exact P.matter
    · exact P.momentum
  have dc:=dot_jet cj J
  have zero:∀ᶠ t in 𝓝 r,dot (c t) (u t)=0:=by
    filter_upwards [constraint,Ioi_mem_nhds hr] with t ht tr
    rw [←residual_covector_exact (Complex.ofReal_ne_zero.mpr (G.radius.trans tr).ne')
      (G.nonzeroSpeed t tr) zn (d t) (Z t) (p t) (b t) γ l (u t),ht]
  have eqq : (fun t=>dot (c t) (u t)) =ᶠ[𝓝 r] (fun _ : ℝ=>(0:ℂ)):=zero
  have dc0:HasDerivAt (fun t=>dot (c t) (u t)) 0 r:=
    (hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq eqq
  have eq0:dot c' (u r)+dot (c r) w=0:=dc.unique dc0
  have T:=constraint_tangent_identity (Complex.ofReal_ne_zero.mpr (G.radius.trans hr).ne') (G.nonzeroSpeed r hr) zn
    (d r) (Z r) (p r) (b r) (M r) γ l (u r)
  rw [constraint.self_of_nhds,mul_zero] at T
  change dot c' (u r)+dot (c r) v=0 at T
  have E:dot (c r) w=dot (c r) v:=by linear_combination eq0-T
  have hq:(c r 0+c r 1)*(q-v 0)=0:=by
    dsimp [dot,w,pack] at E ⊢
    linear_combination E
  have qv:q=v 0:=sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left gap)
  have W:w=v:=by
    funext i;fin_cases i <;> simp [w,pack,qv] <;> ring
  exact (hasDerivAt_pi.mpr J).congr_deriv W

#print axioms all_five_from_actual_projected
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
