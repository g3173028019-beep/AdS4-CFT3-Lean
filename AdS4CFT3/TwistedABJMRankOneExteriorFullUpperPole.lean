import AdS4CFT3.TwistedABJMRankOneActualRatioRotationSum
/-! # Genuine complete abelian exterior Wilson chiral pole

Fix a balanced nonzero flavor point and a simple upper
chiral divisor r₀ with Y₂ r₀=1, Y₃ r₀≠1 and lower
doublet nonzero. Require every other kth-root rotation
of r₀ physically regular (explicit singleton-resonance
hypothesis). Move the actual topological source along
τ(r)=(r^k)^-1. For m=p+q,q>0 the genuine complete
signed inserted index on the punctured neighborhood has
order-q pole normalization (1−Y₂r)^q Z(r) tending to
the nonzero k times the cleared single-ratio term at r₀.
All other actual rotations are controlled by continuity;
none can cancel this leading pole. At r₀ the singular
ratio itself is excluded from the physical sum. This
is a genuine exterior obstruction, not a contribution
assigned to an unphysical chiral root. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {k:ℕ}{Y H:Flavors}

theorem rank_one_lower_doublet_continuous_at (Y:Flavors){r:ℂ}(nr:r≠0):
    ContinuousAt (rankOneLowerLaurentDoublet Y) r:=by
  unfold rankOneLowerLaurentDoublet
  exact (Polynomial.continuous _).continuousAt.comp (continuousAt_id.inv₀ nr)

theorem rank_one_upper_doublet_continuous (Y:Flavors):
    Continuous (rankOneUpperLaurentDoublet Y):=Polynomial.continuous _

theorem rank_one_regular_eventually_at {r:ℂ}(R:regular Y r):∀ᶠs:ℂ in 𝓝 r,regular Y s:=by
  have Cn:Continuous (numerator Y):=by unfold numerator;fun_prop
  have Cd:Continuous (denominator Y):=by unfold denominator;fun_prop
  exact (Cn.continuousAt.eventually_ne R.1).and (Cd.continuousAt.eventually_ne R.2)

theorem rank_one_upper_simple_pole_regular_punctured {r₀:ℂ}(nr:r₀≠0)(h: Y 2*r₀=1)
    (NU:1-Y 3*r₀≠0)(NL:rankOneLowerLaurentDoublet Y r₀≠0):
    ∀ᶠr:ℂ in 𝓝[≠] r₀,regular Y r:=by
  have y2:Y 2≠0:=by intro E;rw [E,zero_mul] at h;exact zero_ne_one h
  have hn:Continuous (fun r:ℂ=>1-Y 3*r):=by fun_prop
  have hd:Continuous (denominator Y):=by unfold denominator;fun_prop
  have de:denominator Y r₀≠0:=by rw [rank_one_laurent_lower_denominator Y nr];exact mul_ne_zero (pow_ne_zero _ nr) NL
  have EN:∀ᶠr:ℂ in 𝓝[≠] r₀,1-Y 3*r≠0:=(hn.continuousAt.eventually_ne NU).filter_mono nhdsWithin_le_nhds
  have ED:∀ᶠr:ℂ in 𝓝[≠] r₀,denominator Y r≠0:=(hd.continuousAt.eventually_ne de).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,EN,ED] with r n R D
  refine ⟨mul_ne_zero ?_ R,D⟩
  intro E
  have T:Y 2*r=1:=(sub_eq_zero.mp E).symm
  exact n (mul_left_cancel₀ y2 (T.trans h.symm))

theorem rank_one_other_rotations_regular_eventually {r₀:ℂ}
    (R:∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r₀)):
    ∀ᶠr:ℂ in 𝓝 r₀,∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r):=by
  apply Filter.eventually_all.mpr
  intro w
  by_cases E:w.val=1
  · exact .of_forall (fun _ N=>(N E).elim)
  · exact (((continuous_const.mul continuous_id).continuousAt (x:=r₀)).tendsto.eventually
      (rank_one_regular_eventually_at (R w E))).mono (fun _ reg _=>reg)

theorem rank_one_upper_simple_pole_all_rotations_punctured {r₀:ℂ}(nr:r₀≠0)(h:Y 2*r₀=1)
    (NU:1-Y 3*r₀≠0)(NL:rankOneLowerLaurentDoublet Y r₀≠0)
    (R:∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r₀)):
    ∀ᶠr:ℂ in 𝓝[≠]r₀,∀w:↥(nthRootsFinset k (1:ℂ)),regular Y (w.val*r):=by
  have E:∀ᶠr:ℂ in 𝓝[≠]r₀,∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r):=
    (rank_one_other_rotations_regular_eventually R).filter_mono nhdsWithin_le_nhds
  filter_upwards [E,rank_one_upper_simple_pole_regular_punctured nr h NU NL] with r H S
  intro w
  by_cases E:w.val=1
  · simpa only [E,one_mul] using S
  · exact H w E

theorem rank_one_signed_wilson_term_continuous_regular (Y:Flavors)(p:ℕ)(m b:ℤ){r:ℂ}(nr:r≠0)(R:regular Y r):
    ContinuousAt (rankOneUniversalNeutralWilsonSignedTerm k Y p m b) r:=by
  obtain ⟨NL,NU⟩:=rank_one_laurent_doublet_nonzero nr R
  unfold rankOneUniversalNeutralWilsonSignedTerm
  apply ContinuousAt.mul
  · apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact continuousAt_const
      · exact continuousAt_id.zpow₀ _ (Or.inl nr)
    · exact (rank_one_lower_doublet_continuous_at Y nr).zpow₀ _ (Or.inl NL)
  · exact (rank_one_upper_doublet_continuous Y).continuousAt.zpow₀ _ (Or.inl NU)

theorem rank_one_upper_exterior_normalized_continuous (Y:Flavors)(p q:ℕ)(b:ℤ){r:ℂ}(nr:r≠0)(NU:1-Y 3*r≠0):
    ContinuousAt (rankOneUpperExteriorPoleNormalized k Y p q b) r:=by
  unfold rankOneUpperExteriorPoleNormalized
  apply ContinuousAt.div
  · apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact continuousAt_const
      · exact continuousAt_id.zpow₀ _ (Or.inl nr)
    · exact (rank_one_lower_doublet_continuous_at Y nr).pow _
  · fun_prop
  · exact pow_ne_zero _ NU

theorem rank_one_upper_exterior_actual_full_pole_limit {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(p q:ℕ)(hq:0<q)
    (D:∑i:J,d i=(k:ℤ)*((p:ℤ)+(q:ℤ)))
    {r₀:ℂ}(nr:r₀≠0)(h:Y 2*r₀=1)(NU:1-Y 3*r₀≠0)(NL:rankOneLowerLaurentDoublet Y r₀≠0)
    (R:∀w:↥(nthRootsFinset k (1:ℂ)),w.val≠1→ regular Y (w.val*r₀)):
    Tendsto (fun r:ℂ=>(1-Y 2*r)^q*
      actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
        ny B H (actualOrbitalMultiTrace (k:=k) (τ:=rankOneRatioTopologicalParam k r) upper d))
      (𝓝[≠]r₀) (𝓝 ((k:ℂ)*rankOneUpperExteriorPoleNormalized k Y p q (rankOneMultitraceUpperWinding upper d) r₀)):=by
  let W:=↥(nthRootsFinset k (1:ℂ))
  let e:W:=⟨1,by rw [mem_nthRootsFinset hk,one_pow]⟩
  let b:=rankOneMultitraceUpperWinding upper d
  let m:ℤ:=(p:ℤ)+(q:ℤ)
  let f:=rankOneUniversalNeutralWilsonSignedTerm k Y p m b
  let P(r:ℂ):ℂ:=(1-Y 2*r)^q
  let C:=rankOneUpperExteriorPoleNormalized k Y p q b
  have Fn(w:W)(hw:w∈(univ:Finset W).erase e):ContinuousAt (fun r:ℂ=>f (w.val*r)) r₀:=by
    have neq:w.val≠1:=by
      intro E
      exact (mem_erase.mp hw).1 (Subtype.ext E)
    have Wn:w.val≠0:=by
      intro E
      have T: w.val^k=1:=(mem_nthRootsFinset hk _).mp w.property
      rw [E,zero_pow hk.ne'] at T
      exact zero_ne_one T
    exact (rank_one_signed_wilson_term_continuous_regular Y p m b (mul_ne_zero Wn nr) (R w neq)).comp
      (continuous_const.mul continuous_id).continuousAt
  have S:ContinuousAt (fun r:ℂ=>∑w∈(univ:Finset W).erase e,P r*f (w.val*r)) r₀:=by
    have PC:Continuous P:=by unfold P;fun_prop
    let g(w:W)(r:ℂ):ℂ:=P r*f (w.val*r)
    have E(s:Finset W)(H:∀w∈s,ContinuousAt (g w) r₀):ContinuousAt (fun r:ℂ=>∑w∈s,g w r) r₀:=by
      induction s using Finset.induction_on with
      | empty=>simpa using (continuousAt_const (y:=(0:ℂ)) (x:=r₀))
      | insert a s na IH=>
        simp only [sum_insert na]
        exact (H a (mem_insert_self a s)).add (IH (fun w W=>H w (mem_insert_of_mem W)))
    exact E _ (fun w hw=>PC.continuousAt.mul (Fn w hw))
  let G(r:ℂ):ℂ:=(k:ℂ)*(C r+∑w∈(univ:Finset W).erase e,P r*f (w.val*r))
  have GC:ContinuousAt G r₀:=
    continuousAt_const.mul ((rank_one_upper_exterior_normalized_continuous Y p q b nr NU).add S)
  have P0:P r₀=0:=by unfold P;rw [h,sub_self,zero_pow hq.ne']
  have G0:G r₀=(k:ℂ)*C r₀:=by unfold G; simp [P0]
  have T:Tendsto G (𝓝[≠]r₀) (𝓝 ((k:ℂ)*C r₀)):=G0 ▸ (GC.tendsto.mono_left nhdsWithin_le_nhds)
  apply T.congr'
  have RN:∀ᶠr:ℂ in 𝓝[≠]r₀,r≠0:=(continuousAt_id.eventually_ne nr).filter_mono nhdsWithin_le_nhds
  filter_upwards [RN,rank_one_upper_simple_pole_all_rotations_punctured nr h NU NL R] with r rn Reg
  rw [rank_one_universal_neutral_wilson_rotated_all_regular_sum upper d hk rn ny B L p m D Reg]
  change G r=P r*((k:ℂ)*∑w:W,f (w.val*r))
  unfold G
  rw [←mul_assoc,mul_comm (P r) (k:ℂ),mul_assoc]
  congr 1
  rw [mul_sum,←Finset.sum_erase_add _ _ (mem_univ e)]
  have E:P r*f (e.val*r)=C r:=by
    change P r*f (1*r)=C r
    rw [one_mul]
    exact rank_one_upper_exterior_pole_normalization_regular Y rn (by simpa only [show e.val=1 from rfl,one_mul] using Reg e) p q b
  rw [E,add_comm]

theorem rank_one_upper_exterior_actual_full_pole_coefficient_nonzero (hk:0<k)(ny:∀a,Y a≠0)
    {r₀:ℂ}(nr:r₀≠0)(NU:1-Y 3*r₀≠0)(NL:rankOneLowerLaurentDoublet Y r₀≠0)(p q:ℕ)(b:ℤ):
    (k:ℂ)*rankOneUpperExteriorPoleNormalized k Y p q b r₀≠0:=
  mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (rank_one_upper_exterior_simple_pole_normalization_nonzero hk ny nr NL NU p q b)

#print axioms rank_one_upper_exterior_actual_full_pole_limit
#print axioms rank_one_upper_exterior_actual_full_pole_coefficient_nonzero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
