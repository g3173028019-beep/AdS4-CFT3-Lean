import AdS4CFT3.RenyiChemical
/-! # A genuinely two-source smooth RN neighborhood and its replica jet
The rational expression for the cutoff by itself does not establish that the
chosen zero is an outer horizon. Here it is certified on an open set
containing (q,η)=(1,0), as well as along the whole BPS branch. -/
noncomputable section
namespace AdS4CFT3.Renyi.Chemical
open Real Filter Set
open scoped Topology
lemma exterior {q η:ℝ}(hq:0<q)(hD:0≤disc q η)(hH:1/2<R q η){r:ℝ}(hr:R q η<r):
    0<f (M q η) (Q q η) r:=by
  let H:=R q η
  have pos:0<H:=R_pos hq η
  have pr:0<r:=pos.trans hr
  have qeq:q*(3*H^2-1+η^2)=2*H:=regularity hq hD
  have p:0<3*H^2-1+η^2:=pos_of_mul_pos_right (by rw [qeq];positivity) hq.le
  have p':0<r^2+2*H*r+3*H^2-1:=by
    change (1:ℝ)/2<H at hH
    have hH':(1:ℝ)/2<r:=hH.trans hr
    nlinarith only [mul_self_lt_mul_self (by norm_num:(0:ℝ)≤1/2) hH,
      mul_self_lt_mul_self (by norm_num:(0:ℝ)≤1/2) hH',
      mul_pos pos (sub_pos.mpr hr),sq_nonneg H]
  have fac:f (M q η) (Q q η) r=(r-H)*(H*(3*H^2-1+η^2)+(r-H)*(r^2+2*H*r+3*H^2-1))/r^2:=by
    unfold f M Q;change _=(r-R q η)*(_+(_)*_)/_;dsimp [H];field_simp [pr.ne'] <;> ring
  rw [fac];exact div_pos (mul_pos (sub_pos.mpr hr) (add_pos (mul_pos pos p) (mul_pos (sub_pos.mpr hr) p'))) (sq_pos_of_pos pr)
set_option maxHeartbeats 650000 in
theorem regular_near_round:∀ᶠ p:ℝ×ℝ in 𝓝 (1,0),0<p.1 ∧ 0<disc p.1 p.2 ∧ 1/2<R p.1 p.2:=by
  have c:Continuous (fun p:ℝ×ℝ=>disc p.1 p.2):=by unfold disc;fun_prop
  have d:0<disc 1 0:=by norm_num [disc]
  have b:1/2<R 1 0:=by rw [R_unshifted,Ordinary.root_one];norm_num
  have cr:ContinuousAt (fun p:ℝ×ℝ=>R p.1 p.2) (1,0):=by unfold R disc;fun_prop (disch:=norm_num)
  have hq:∀ᶠ p:ℝ×ℝ in 𝓝 ((1,0):ℝ×ℝ), 0<p.1:=(continuous_fst (X:=ℝ) (Y:=ℝ)).continuousAt.tendsto.eventually_const_lt (by norm_num)
  have hd:∀ᶠ p:ℝ×ℝ in 𝓝 ((1,0):ℝ×ℝ), 0<disc p.1 p.2:=c.continuousAt.tendsto.eventually_const_lt d
  have hb:∀ᶠ p:ℝ×ℝ in 𝓝 ((1,0):ℝ×ℝ), 1/2<R p.1 p.2:=cr.tendsto.eventually_const_lt b
  filter_upwards [hq,hd,hb] with p hp hD hH using ⟨hp,hD,hH⟩
lemma path_velocity:HasDerivAt branch (-(1/2)) 1:=by
  have d:=((((hasDerivAt_id' (1:ℝ)).add_const 1).fun_div ((hasDerivAt_id' (1:ℝ)).const_mul 2) (by norm_num)).sub_const 1)
  apply d.congr_deriv;norm_num
lemma no_mixed {q:ℝ}(hq:0<q)(F₁:ℝ):HasDerivAt (fun t=>deriv (fun η=>energy t η F₁) 0) 0 q:=by
  have he:(fun t=>deriv (fun η=>energy t η F₁) 0)=ᶠ[𝓝 q] (fun _=>0):=by
    filter_upwards [eventually_gt_nhds hq] with t ht
    have p:0<disc t 0:=by unfold disc;norm_num;positivity
    simp [(response ht p F₁).deriv]
  exact (hasDerivAt_const q (0:ℝ)).congr_of_eventuallyEq he
theorem actual_path_jet(F₁:ℝ):
    deriv (fun q=>finitePart q F₁) 1=deriv (fun q=>Ordinary.S q F₁) 1+
      (deriv branch 1)^2/2*deriv (deriv (fun η=>energy 1 η F₁)) 0:=by
  rw [(Ordinary.supersymmetric_slope _).deriv,(Ordinary.slope _).deriv,path_velocity.deriv,(susceptibility _).deriv];ring
end AdS4CFT3.Renyi.Chemical
