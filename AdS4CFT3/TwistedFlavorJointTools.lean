import AdS4CFT3.TwistedFlavorVoltageConcentration
/-! # Finite transfer of rare events and physical Cartan voltage -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter Chamber Chamber.Homotopy Independent FlavorCertificate RadialBethe Baryonic
theorem rare_error {N:ℕ}(hn:0<N)(f g:Fin N→ℝ)(A B:Finset (Fin N)){e C:ℝ}(ep:0≤e)(cp:0≤C)
    (cap:∀i,|f i-g i|≤C)(small:∀i,i∉A→i∉B→|f i-g i|≤e):
    |(∑i,f i)/(N:ℝ)-(∑i,g i)/(N:ℝ)|≤e+C*((A.card:ℝ)/N+(B.card:ℝ)/N):=by
  classical
  have row(i:Fin N):|f i-g i|≤e+(if i∈A then C else 0)+(if i∈B then C else 0):=by
    split_ifs with l r r
    · linarith [cap i]
    · linarith [cap i]
    · linarith [cap i]
    · simpa using small i l r
  have j(J:Finset (Fin N)):(∑i,if i∈J then C else 0)=(J.card:ℝ)*C:=by simp
  have tot:=sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,j] at tot
  have np:0<(N:ℝ):=by exact_mod_cast hn
  rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos np,div_le_iff₀ np]
  apply (abs_sum_le_sum_abs ..).trans
  exact tot.trans_eq (by field_simp;ring)
theorem voltage_inside {N:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w)(i:Fin N):volt (sortedD p η) (voltage η w i):=by
  apply (sorted_volt p η _).2;have z:=Baryonic.halfOk S i i;unfold voltage;constructor <;>linarith [z.1,z.2]
theorem physical_voltage {N k:ℕ}{p:Region}{η t:ℝ}{w:Point N}(S:Baryonic.State p t η w)(i:Fin N):
    (gaugeU (physicalPoint k η w) (high i)).re-(gaugeU (physicalPoint k η w) (low i)).re=voltage η w i:=by
  change (-Complex.I*(w (high i)+levelShift k- -Strip.imShift (η/2))).re-
    (-Complex.I*(w (low i)+levelShift k-Strip.imShift (η/2))).re=voltage η w i
  rw [Baryonic.highEq S i];unfold voltage apart
  simp [Strip.imShift,bar,period,Complex.mul_re,Complex.mul_im];ring
#print axioms rare_error
#print axioms physical_voltage
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
