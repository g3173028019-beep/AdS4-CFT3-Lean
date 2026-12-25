import AdS4CFT3.MellinOddKKConnectedJetAlgebra
/-! # A controlled decompactification through cancelled leading orders
If the first q−1 coefficients of a compact connected q-point response
vanish, its physical growth is at most linear, not p^q. The next two
certified coefficients give both the slope and the finite offset; a
continuous remainder guarantees the subtracted limit has that value.
-/
namespace AdS4CFT3.MellinOddKKConnectedJetReadout
open Filter
open scoped Topology
open MellinMixedKKAngularMomentPrimitive (Row eval)
open MellinOddKKConnectedJetAlgebra (Rep split)
noncomputable section
theorem weaken {N n:ℕ} {c:Row} {f:ℝ→ℝ} (small:n≤N) (H:Rep N c f) : Rep n (c.take n) f := by
  obtain ⟨r,cr,E⟩:=H.limit
  have powC:ContinuousAt (fun t:ℝ=>t^(N-n)) 0:=by fun_prop
  refine ⟨H.cont,fun t=>eval (c.drop n) t+t^(N-n)*r t,
    (MellinMixedKKAngularMomentPrimitive.continuous _).continuousAt.add (powC.mul cr),?_⟩
  filter_upwards [E] with t ht
  have ex:t^N=t^n*t^(N-n):=by rw [←pow_add];congr 1;omega
  rw [ht,split c n t,ex];ring
theorem shifted (k:ℕ) (a b:ℚ) (t:ℝ) :
    eval (List.replicate k 0++[a,b]) t=t^k*((a:ℝ)+t*(b:ℝ)) := by
  induction k with
  | zero=>simp [eval]
  | succ k ih=>simp only [List.replicate_succ,List.cons_append,eval,Rat.cast_zero,zero_add,ih,pow_succ];ring

theorem extraction {q:ℕ} {row:Row} {f:ℝ→ℝ} {a b:ℚ} (pos:0<q) (d:q≤6) (H:Rep 7 row f)
    (digits:row.take (q+1)=List.replicate (q-1) 0++[a,b]) :
    Tendsto (fun t:ℝ=>f t/t^q-(a:ℝ)/t) (𝓝[≠] 0) (𝓝 (b:ℝ)) := by
  obtain ⟨r,cr,B⟩:=(weaken (show q+1≤7 by omega) H).limit
  have X:Tendsto (fun t:ℝ=>(b:ℝ)+t*r t) (𝓝[≠] 0) (𝓝 (b:ℝ)) := by
    have C:ContinuousAt (fun t:ℝ=>(b:ℝ)+t*r t) 0 :=continuousAt_const.add (continuousAt_id.mul cr)
    simpa using C.continuousWithinAt (s:={0}ᶜ) |>.tendsto
  apply X.congr'
  filter_upwards [B.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t eq nz
  have nonzero:t≠0:=nz
  rw [digits,shifted] at eq
  have T:t^q=t^(q-1)*t:=by rw [←pow_succ];congr 1;omega
  have S:t^(q+1)=t^q*t:=pow_succ _ _
  rw [eq,S,T]
  field_simp [nonzero]
  ring

theorem infinity {q:ℕ} {row:Row} {f:ℝ→ℝ} {a b:ℚ} (pos:0<q) (d:q≤6) (H:Rep 7 row f)
    (digits:row.take (q+1)=List.replicate (q-1) 0++[a,b]) :
    Tendsto (fun p:ℝ=>p^q*f p⁻¹-(a:ℝ)*p) atTop (𝓝 (b:ℝ)) := by
  have I:Tendsto (fun p:ℝ=>p⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop (0:ℝ)).mono (fun p hp=>inv_ne_zero hp.ne')⟩
  have Z:=(extraction pos d H digits).comp I
  apply Z.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with p hp
  change f p⁻¹/(p⁻¹)^q-(a:ℝ)/p⁻¹=_
  simp only [inv_pow,div_inv_eq_mul]
  ring
#print axioms infinity
end
end AdS4CFT3.MellinOddKKConnectedJetReadout
