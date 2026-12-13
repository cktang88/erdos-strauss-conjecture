module

public import ESC.NormReroute

@[expose] public section

/-! Extract two divisors from separate linear forms. See research/SeedIdentity.md. -/
namespace ESC.SeedMatch
variable {p n E U s b h j m v : ℕ}

theorem extract (seed : p*n = U^2+5*E^2)
    (hx : U ≡ E [MOD s]) (hy : 3*U ≡ 2*E [MOD b])
    (hsn : s.Coprime n) (hbn : b.Coprime (9*n))
    (hg : n*(v*h*j) ≡ 6*E^2 [MOD s])
    (hf : b ∣ 49*m*E^2+9*(v*j^2)*n) :
    p ≡ v*h*j [MOD s] ∧ b ∣ m*p+v*j^2 := by
  constructor
  · apply Nat.ModEq.cancel_left_of_coprime hsn
    apply Nat.ModEq.trans _ hg.symm
    rw [mul_comm n,seed,show 6*E^2=E^2+5*E^2 by ring]
    exact (hx.pow 2).add_right _
  · have hy' : 9*(p*n) ≡ 49*E^2 [MOD b] := by
      rw [seed,show 9*(U^2+5*E^2)=(3*U)^2+45*E^2 by ring,
        show 49*E^2=(2*E)^2+45*E^2 by ring]
      exact (hy.pow 2).add_right _
    apply hbn.dvd_of_dvd_mul_left
    rw [show 9*n*(m*p+v*j^2)=m*(9*(p*n))+9*(v*j^2)*n by ring]
    apply (((hy'.mul_left m).add_right (9*(v*j^2)*n)).dvd_iff dvd_rfl).mpr
    rwa [show m*(49*E^2)=49*m*E^2 by ring]

theorem assemble (ht : p ≡ v*h*j [MOD s]) (hb : b ∣ m*p+v*j^2)
    (hbm : b.Coprime m) (hbh : b.Coprime (4*h^2))
    (hh : 4*h^2 ∣ p+s) (link : m*s=4*b+v*j^2) :
    4*(b*h^2) ∣ p+s ∧ s ∣ p^2+4*(b*h^2)*v := by
  have hd : b ∣ p+s := by
    apply hbm.dvd_of_dvd_mul_left
    rw [mul_add,link,show m*p+(4*b+v*j^2)=m*p+v*j^2+4*b by ring]
    exact dvd_add hb (Nat.dvd_mul_left ..)
  constructor
  · rw [show 4*(b*h^2)=b*(4*h^2) by ring]
    exact hbh.mul_dvd_of_dvd_of_dvd hd hh
  apply (((ht.pow 2).add_right (4*(b*h^2)*v)).dvd_iff dvd_rfl).mpr
  exact ⟨v*h^2*m,by rw [show s*(v*h^2*m)=v*h^2*(m*s) by ring,link];ring⟩

/-- No sign test or restriction to small v when v divides the multiplier. -/
theorem force (hp : p.Prime) (hm : p%4=1) (hs : 0 < s) (hl : s < p)
    (seed : p*n = U^2+5*E^2)
    (hx : U ≡ E [MOD s]) (hy : 3*U ≡ 2*E [MOD b])
    (hsn : s.Coprime n) (hbn : b.Coprime (9*n))
    (hg : n*(v*h*j) ≡ 6*E^2 [MOD s])
    (hf : b ∣ 49*m*E^2+9*(v*j^2)*n)
    (hbm : b.Coprime m) (hbh : b.Coprime (4*h^2))
    (hh : 4*h^2 ∣ p+s) (link : m*s=4*b+v*j^2)
    (hv : v ∣ b*h^2) :
    NormReroute.Route p s (b*h^2*v) ∧ Sol p := by
  obtain ⟨ht,hb⟩ := extract seed hx hy hsn hbn hg hf
  obtain ⟨⟨W,row⟩,hn⟩ := assemble ht hb hbm hbh hh link
  exact NormReroute.reroute hp hm hs hl row hn (dvd_mul_of_dvd_left hv _)

theorem example21079081 : NormReroute.Route 21079081 107 1971 ∧ Sol 21079081 := by
  exact force (s:=107) (b:=73) (h:=3) (v:=3) (j:=9) (m:=5)
    (E:=31) (U:=9475737) (n:=4259654) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ESC.SeedMatch
