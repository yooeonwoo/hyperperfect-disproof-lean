/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HyperperfectDisproof.Defs
import Mathlib

/-!
# Disproof of the 2-hyperperfect characterization

We prove `HyperperfectNumber.two_hyperperfect_characterization` by verifying Alexander Violette's
four-prime-factor 2-hyperperfect counterexample
`N = 3^16 * 129140227 * 256572153302107 * 225205396855537107298933866373`.
Primality of the three large prime factors is certified via self-contained Pocklington tests with
explicit binary square-and-multiply chains checked directly by the Lean kernel.
-/

namespace HyperperfectDisproof

/-- Verify a binary square-and-multiply chain for `base ^ e ≡ target [MOD m]`.
Passing concrete intermediate literals `nxt` prevents call-by-name thunk duplication in the
Lean kernel, allowing 30-digit modular exponentiations to check in milliseconds. -/
private def checkChain (base m : ℕ) : ℕ → List (Bool × ℕ) → ℕ → Bool
  | cur, [], target => cur == target
  | cur, (bit, nxt) :: rest, target =>
    let val := if bit then (cur * cur * base) % m else (cur * cur) % m
    (val == nxt) && checkChain base m nxt rest target

private def expChain : ℕ → List (Bool × ℕ) → ℕ
  | e, [] => e
  | e, (bit, _) :: rest => expChain (if bit then 2 * e + 1 else 2 * e) rest

private lemma checkChain_modEq (base m : ℕ) (steps : List (Bool × ℕ)) (e cur target : ℕ)
    (hcur : base ^ e ≡ cur [MOD m])
    (hchk : checkChain base m cur steps target = true) :
    base ^ (expChain e steps) ≡ target [MOD m] := by
  induction steps generalizing e cur with
  | nil =>
    simp only [checkChain, beq_iff_eq] at hchk
    simp only [expChain]
    rwa [← hchk]
  | cons hd tl ih =>
    rcases hd with ⟨bit, nxt⟩
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    simp only [expChain]
    refine ih _ nxt ?_ hrest
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      have hsq : base ^ (2 * e) ≡ cur * cur [MOD m] := by
        rw [two_mul, pow_add]
        exact hcur.mul hcur
      rw [← hstep]
      exact hsq.trans (Nat.mod_modEq _ _).symm
    · simp only [↓reduceIte] at hstep ⊢
      have hsq : base ^ (2 * e + 1) ≡ cur * cur * base [MOD m] := by
        rw [pow_succ, two_mul, pow_add]
        exact (hcur.mul hcur).mul (Nat.ModEq.refl base)
      rw [← hstep]
      exact hsq.trans (Nat.mod_modEq _ _).symm

private lemma modEq_of_chain {base m target : ℕ} (e : ℕ) (steps : List (Bool × ℕ))
    (hexp : expChain 0 steps = e)
    (hchk : checkChain base m 1 steps target = true) :
    base ^ e ≡ target [MOD m] := by
  rw [← hexp]
  exact checkChain_modEq base m steps 0 1 target (by simp [Nat.ModEq]) hchk

private lemma modEq_pow_mul {a e1 e2 e m r1 r2 : ℕ} (he : e = e1 * e2)
    (h1 : a ^ e1 ≡ r1 [MOD m]) (h2 : r1 ^ e2 ≡ r2 [MOD m]) :
    a ^ e ≡ r2 [MOD m] := by
  rw [he, pow_mul]
  exact (h1.pow e2).trans h2

/-- Core Pocklington divisibility step: a prime `q ∣ p - 1` with a witness `a` divides `r - 1`
for every prime divisor `r ∣ p`. -/
private lemma pocklington_dvd_pred {p r q a b u v : ℕ}
    (hp : 1 < p) (hr : r.Prime) (hrp : r ∣ p)
    (hq : q.Prime) (hqp : q ∣ p - 1)
    (hpow1 : a ^ (p - 1) ≡ 1 [MOD p])
    (hpowq : a ^ ((p - 1) / q) ≡ b [MOD p])
    (hb : 1 ≤ b) (hbez : u * (b - 1) = v * p + 1) :
    q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hpow1_r : (a : ZMod r) ^ (p - 1) = 1 := by
    have hmod : a ^ (p - 1) ≡ 1 [MOD r] := hpow1.of_dvd hrp
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have hpowq_r : (a : ZMod r) ^ ((p - 1) / q) ≠ 1 := by
    intro heq
    have hmod : a ^ ((p - 1) / q) ≡ b [MOD r] := hpowq.of_dvd hrp
    have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = (b : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have hb1 : (b : ZMod r) = 1 := by
      rw [← hcast]
      simpa using heq
    have hsub : ((b - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hb, hb1, Nat.cast_one, sub_self]
    have hr_dvd_b1 : r ∣ b - 1 := (ZMod.natCast_eq_zero_iff (b - 1) r).mp hsub
    have hr_dvd_1 : r ∣ 1 := by
      have h1 : r ∣ u * (b - 1) := dvd_mul_of_dvd_right hr_dvd_b1 u
      have h2 : r ∣ v * p := dvd_mul_of_dvd_right hrp v
      rw [hbez] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact hr.not_dvd_one hr_dvd_1
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    have hp1 : p - 1 ≠ 0 := by omega
    rw [h0, zero_pow hp1] at hpow1_r
    exact zero_ne_one hpow1_r
  have hfermat : (a : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hd_r : orderOf (a : ZMod r) ∣ r - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_p : orderOf (a : ZMod r) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow1_r
  have hnd : ¬ orderOf (a : ZMod r) ∣ (p - 1) / q := by
    intro hd
    exact hpowq_r (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hq_d : q ∣ orderOf (a : ZMod r) := by
    by_contra hnq
    have hcop : Nat.Coprime (orderOf (a : ZMod r)) q :=
      (hq.coprime_iff_not_dvd.mpr hnq).symm
    have hd_mul : orderOf (a : ZMod r) ∣ q * ((p - 1) / q) := by
      rwa [Nat.mul_div_cancel' hqp]
    exact hnd (hcop.dvd_of_dvd_mul_left hd_mul)
  exact hq_d.trans hd_r

/-- Pocklington primality test with a single prime factor `q ∣ p - 1` satisfying `p ≤ q^2`. -/
private lemma prime_of_pocklington_one {p q a b u v : ℕ}
    (hp : 1 < p) (hq : q.Prime) (hqp : q ∣ p - 1) (hsq : p ≤ q * q)
    (hpow1 : a ^ (p - 1) ≡ 1 [MOD p])
    (hpowq : a ^ ((p - 1) / q) ≡ b [MOD p])
    (hb : 1 ≤ b) (hbez : u * (b - 1) = v * p + 1) :
    p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hqr : q ∣ p.minFac - 1 := pocklington_dvd_pred hp hr hrp hq hqp hpow1 hpowq hb hbez
  have hr_pos : 0 < p.minFac - 1 := by have := hr.two_le; omega
  have hq_lt : q < p.minFac := by
    have := Nat.le_of_dvd hr_pos hqr
    omega
  have hmin_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt_sq : q * q < p.minFac * p.minFac := Nat.mul_lt_mul'' hq_lt hq_lt
  omega

/-- Pocklington primality test with two distinct prime factors `q1, q2 ∣ p - 1` satisfying
`p ≤ (q1 * q2)^2`. -/
private lemma prime_of_pocklington_two {p q1 q2 a b1 u1 v1 b2 u2 v2 : ℕ}
    (hp : 1 < p) (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (hq1p : q1 ∣ p - 1) (hq2p : q2 ∣ p - 1) (hsq : p ≤ (q1 * q2) * (q1 * q2))
    (hpow1 : a ^ (p - 1) ≡ 1 [MOD p])
    (hpowq1 : a ^ ((p - 1) / q1) ≡ b1 [MOD p]) (hb1 : 1 ≤ b1) (hbez1 : u1 * (b1 - 1) = v1 * p + 1)
    (hpowq2 : a ^ ((p - 1) / q2) ≡ b2 [MOD p]) (hb2 : 1 ≤ b2) (hbez2 : u2 * (b2 - 1) = v2 * p + 1) :
    p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hq1r : q1 ∣ p.minFac - 1 := pocklington_dvd_pred hp hr hrp hq1 hq1p hpow1 hpowq1 hb1 hbez1
  have hq2r : q2 ∣ p.minFac - 1 := pocklington_dvd_pred hp hr hrp hq2 hq2p hpow1 hpowq2 hb2 hbez2
  have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr hne
  have hqr : q1 * q2 ∣ p.minFac - 1 := hcop.mul_dvd_of_dvd_of_dvd hq1r hq2r
  have hr_pos : 0 < p.minFac - 1 := by have := hr.two_le; omega
  have hq_lt : q1 * q2 < p.minFac := by
    have := Nat.le_of_dvd hr_pos hqr
    omega
  have hmin_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hlt_sq : (q1 * q2) * (q1 * q2) < p.minFac * p.minFac := Nat.mul_lt_mul'' hq_lt hq_lt
  omega

private abbrev p1 : ℕ := 129140227
private abbrev p2 : ℕ := 256572153302107
private abbrev p3 : ℕ := 225205396855537107298933866373
private abbrev q0 : ℕ := 894301
private abbrev q2sub : ℕ := 22346131
private abbrev q3sub : ℕ := 137002507849
private abbrev N : ℕ := 3 ^ 16 * p1 * p2 * p3

private def ch_q0_b1 : List (Bool × ℕ) := [
    (true, 2), (false, 4), (false, 16), (true, 512), (true, 524288), (true, 371556),
    (true, 337231), (false, 66395), (true, 572792), (true, 511992), (false, 87546),
    (false, 142546), (true, 792491), (false, 327510), (true, 676320), (false, 609930),
    (false, 592017)]

private def ch_q0_1 : List (Bool × ℕ) := [
    (true, 592017), (false, 411981), (true, 861884), (true, 1)]

private def ch_q0_b2 : List (Bool × ℕ) := [
    (true, 2), (true, 8), (false, 64), (false, 4096), (true, 465295), (true, 687375),
    (true, 263794), (false, 819325), (false, 718791), (true, 18611), (false, 274834),
    (false, 170795)]

private def ch_q2_b : List (Bool × ℕ) := [
    (true, 2), (true, 8), (true, 128), (false, 16384), (false, 281884), (true, 13841371),
    (false, 2607036), (false, 16269384), (true, 13402590), (true, 22290807), (false, 21671160)]

private def ch_q2_1 : List (Bool × ℕ) := [
    (true, 21671160), (false, 15278144), (true, 8254025), (true, 21676657), (true, 2276260),
    (true, 21310759), (true, 7122011), (false, 4849841), (true, 1442679), (true, 9872353),
    (false, 10670048), (false, 6950526), (true, 19396348), (true, 1)]

private def ch_q3_b1 : List (Bool × ℕ) := [
    (true, 2), (false, 4), (false, 16), (false, 256), (true, 131072), (false, 17179869184),
    (true, 125939391882), (true, 76550837855), (true, 7421485479), (false, 70767865239),
    (false, 40662644807), (true, 20254731120), (false, 98416413847), (false, 80411331636),
    (true, 129262925538), (false, 89570386224), (false, 52870661956), (false, 128728743661),
    (true, 45267542498), (false, 25464995726), (false, 57292782352), (true, 44139326755),
    (false, 80906659919), (false, 62341144088), (false, 46504996109)]

private def ch_q3_1 : List (Bool × ℕ) := [
    (true, 46504996109), (true, 84571972512), (true, 16484084509), (false, 80073065392),
    (true, 94407240283), (false, 18938947413), (true, 69298153766), (false, 91472042121),
    (false, 114123216551), (false, 34239581956), (false, 119869674113), (false, 89934173507),
    (true, 1)]

private def ch_q3_b2 : List (Bool × ℕ) := [
    (true, 2), (false, 4), (true, 32), (true, 2048), (true, 8388608), (true, 35912794405),
    (false, 79747028545), (true, 44031811869), (false, 42598422959), (false, 122889783388),
    (true, 105822622889), (true, 70749861007), (true, 84384483968), (true, 131502277206),
    (false, 97510452245), (false, 61396739295), (false, 74949561056), (true, 35684508503),
    (true, 75384743526), (true, 126174909810), (true, 132197968851), (false, 102049908663),
    (false, 59726655857), (false, 100436425476)]

private def ch_p1_b1 : List (Bool × ℕ) := [
    (true, 2), (true, 8), (false, 64), (false, 4096), (true, 33554432), (true, 13398482),
    (true, 10478027), (true, 67675769), (false, 32235788), (true, 28203469), (true, 102707634),
    (false, 26455083), (true, 48455079), (true, 46891875), (false, 24566577), (false, 487841),
    (false, 112543147), (true, 102666511), (true, 5251415), (false, 109727510),
    (true, 115353636), (true, 40380141), (false, 29142947)]

private def ch_p1_1 : List (Bool × ℕ) := [
    (true, 29142947), (false, 123683216), (false, 7549283), (true, 4872564), (true, 1)]

private def ch_p1_b2 : List (Bool × ℕ) := [
    (true, 2), (false, 4), (false, 16), (false, 256), (true, 131072), (true, 8437986),
    (true, 32226075), (false, 32417025), (true, 44089368), (true, 32142211), (true, 82217496),
    (true, 50581989), (false, 69532145), (false, 42352456), (true, 49579666), (false, 126318742)]

private def ch_p2_b : List (Bool × ℕ) := [
    (true, 2), (false, 4), (true, 32), (false, 1024), (true, 2097152), (true, 8796093022208),
    (true, 66048662094727), (true, 153908403130794), (false, 40126941937315),
    (false, 32103308490285), (true, 93646980741858), (true, 128536169996663),
    (false, 44229808617358), (false, 167009451569066), (true, 91457647408454),
    (false, 52235472001757), (false, 40232720090712), (true, 155045423337715),
    (true, 4217623020705), (true, 22111901507646), (true, 18872834565313),
    (true, 200060462494148), (true, 98094292309293), (false, 77673296675807)]

private def ch_p2_1 : List (Bool × ℕ) := [
    (true, 77673296675807), (false, 121707673291553), (true, 146898513861272),
    (false, 224422054848345), (true, 65987436513472), (false, 122501134200619),
    (true, 147765032545072), (false, 112082987364590), (false, 96335501018297),
    (true, 85442312087000), (true, 126631135205903), (true, 147676702428272),
    (true, 65174768105864), (true, 47877562525834), (false, 210971706298593),
    (false, 96139037629620), (true, 178687373010429), (true, 21891770983921),
    (false, 120400120758903), (false, 213693720112604), (true, 127367627392266),
    (false, 241880488358986), (false, 247814798308786), (true, 26075897693680), (true, 1)]

private def ch_p3_r0 : List (Bool × ℕ) := [
    (true, 4096), (false, 16777216), (false, 281474976710656),
    (false, 79228162514264337593543950336), (true, 168717141606828899967791031547),
    (true, 90083561128051270975225094144), (true, 121903198864844931155896812528),
    (false, 190826400537864523064785366167), (true, 112535270964691090309980856789),
    (false, 119946456700879636965868467383), (true, 59313980815677207845033927417),
    (false, 70472278076018842099696269998), (false, 213420500302888189966997666357),
    (true, 124501253396653751408370000286), (true, 210360118082736963300815245013),
    (true, 82390430603096744554016620442), (true, 113751661773964729296877036451),
    (false, 65151033059804849857407744858), (false, 80423925954512642708534845922),
    (false, 157586876042891456223341548197), (true, 188408353795287973737909602156),
    (true, 3009457678830295277412102106), (false, 12788568142652478347955260449),
    (false, 84502517754912003311275607773), (true, 22399007370934379690613488190),
    (false, 97376219878811781155874042064), (true, 23126842482235067271613762157),
    (false, 75989005961888318759402580299), (false, 147104905714962205895614609245),
    (false, 90588664052755866539876076238), (true, 185174439645930105148122701303),
    (false, 215075503910869799856565371594), (false, 208369471727613627529300869172),
    (false, 188099177791860481944974104296), (true, 46017279248686157690979053902),
    (true, 195105223105163985966071937905), (true, 182320277472243565367086498320),
    (true, 12633205353426774848814699427)]

private def ch_p3_b1 : List (Bool × ℕ) := [
    (true, 12633205353426774848814699427), (true, 185383862034030137851996458582),
    (true, 177836755030774092946916602802), (true, 108055661181809099684680155150),
    (true, 172143893512941830988906427954), (true, 146628638623272374942078851433),
    (true, 60468376204042080508711839506), (true, 162253634304861707516144483658),
    (false, 126874353321979035841693313154), (false, 193360247427409387199253679921),
    (true, 72809923204483857641067893573), (false, 133895254759479137423899484505),
    (true, 114563429801875673369730842776), (true, 72271968486375936484606921036),
    (true, 47079305831069851836429134328), (true, 64404641081598125304484035598),
    (true, 165367956452096677237477218075), (true, 46927060735074372563228681570),
    (true, 90117649295459348347087456352), (false, 98600367480075286083716078170),
    (false, 182047660994580431601804255034), (false, 59123954945860545681203418880),
    (true, 87023345049733915170644652811), (false, 64021327340663644873127582898),
    (true, 220466931953726899922374319823), (true, 21357758392521979513925317628),
    (true, 73092928177098348145908154429), (true, 163914801712899941128709167647),
    (false, 73092884374632128138587492431), (false, 53018820194314857718287260225),
    (true, 90597635400240329460653495867), (false, 115453864459848971363998456605),
    (false, 219493976953956916707826342794), (true, 64471320146331849787482806528),
    (false, 143134340546165893836157884295), (false, 196250121989806635585815428038),
    (true, 112387241920012150139279328239)]

private def ch_p3_1 : List (Bool × ℕ) := [
    (true, 112387241920012150139279328239), (true, 106499570896624506846182723536),
    (false, 51717596572279288524480810113), (true, 195265033850632730125854407988),
    (true, 31678870042332210277718247630), (false, 150759301789407960561308641353),
    (true, 118902019612138182291294873706), (false, 96326789624317954160138479345),
    (false, 169144959516920926512483314244), (true, 86979802756720516002552703792),
    (false, 71155509380866608635824953761), (true, 86000520437308665113552737667),
    (false, 66946647631680086149755653798), (true, 210707444801326493014598302607),
    (false, 47158314825187405923795269359), (true, 151959112283529877666705231998),
    (true, 98148699004293998871546514507), (true, 74303091808324473007228327976),
    (false, 18204990281153077207987916858), (true, 1)]

private def ch_p3_b2 : List (Bool × ℕ) := [
    (true, 12633205353426774848814699427), (true, 185383862034030137851996458582),
    (false, 51998157073759287749992448237), (true, 169048118667077447692794834725),
    (true, 27308105140225396102970126617), (false, 172706959141002919088663653400),
    (true, 210683710926856496061192035535), (false, 222029915419463514955482443975),
    (false, 190748462489963901003406565448), (true, 75392463329513729450272678463),
    (false, 82632465345400073505702696242), (true, 86706427942895765616857282348),
    (false, 85591519498356578239155661464), (true, 90245216466780070039341869739),
    (false, 17865684458103908729320528977), (true, 117667376930719494347283759124),
    (true, 11340145254349472440721568339), (true, 119591063125270712250435705538),
    (false, 144440755371886156375890701548), (true, 189667817891412508619602916889)]

private lemma prime_q0 : q0.Prime := by
  have hb1 : 2 ^ ((q0 - 1) / 11) ≡ 592017 [MOD q0] :=
    modEq_of_chain ((q0 - 1) / 11) ch_q0_b1 rfl rfl
  have h1 : 2 ^ (q0 - 1) ≡ 1 [MOD q0] :=
    modEq_pow_mul (by norm_num) hb1 (modEq_of_chain 11 ch_q0_1 rfl rfl)
  have hb2 : 2 ^ ((q0 - 1) / 271) ≡ 170795 [MOD q0] :=
    modEq_of_chain ((q0 - 1) / 271) ch_q0_b2 rfl rfl
  exact prime_of_pocklington_two (q1 := 11) (q2 := 271) (a := 2)
    (b1 := 592017) (u1 := 525368) (v1 := 347787)
    (b2 := 170795) (u2 := 538186) (v2 := 102783)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    h1 hb1 (by norm_num) (by norm_num) hb2 (by norm_num) (by norm_num)

private lemma prime_q2sub : q2sub.Prime := by
  have hb : 2 ^ ((q2sub - 1) / 12211) ≡ 21671160 [MOD q2sub] :=
    modEq_of_chain ((q2sub - 1) / 12211) ch_q2_b rfl rfl
  have h1 : 2 ^ (q2sub - 1) ≡ 1 [MOD q2sub] :=
    modEq_pow_mul (by norm_num) hb (modEq_of_chain 12211 ch_q2_1 rfl rfl)
  exact prime_of_pocklington_one (q := 12211) (a := 2)
    (b := 21671160) (u := 1808655) (v := 1754024)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 hb (by norm_num) (by norm_num)

private lemma prime_q3sub : q3sub.Prime := by
  have hb1 : 2 ^ ((q3sub - 1) / 7489) ≡ 46504996109 [MOD q3sub] :=
    modEq_of_chain ((q3sub - 1) / 7489) ch_q3_b1 rfl rfl
  have h1 : 2 ^ (q3sub - 1) ≡ 1 [MOD q3sub] :=
    modEq_pow_mul (by norm_num) hb1 (modEq_of_chain 7489 ch_q3_1 rfl rfl)
  have hb2 : 2 ^ ((q3sub - 1) / 11047) ≡ 100436425476 [MOD q3sub] :=
    modEq_of_chain ((q3sub - 1) / 11047) ch_q3_b2 rfl rfl
  exact prime_of_pocklington_two (q1 := 7489) (q2 := 11047) (a := 2)
    (b1 := 46504996109) (u1 := 33503694895) (v1 := 11372705691)
    (b2 := 100436425476) (u2 := 73802486515) (v2 := 54104541976)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    h1 hb1 (by norm_num) (by norm_num) hb2 (by norm_num) (by norm_num)

private lemma prime_p1 : p1.Prime := by
  have hb1 : 2 ^ ((p1 - 1) / 19) ≡ 29142947 [MOD p1] :=
    modEq_of_chain ((p1 - 1) / 19) ch_p1_b1 rfl rfl
  have h1 : 2 ^ (p1 - 1) ≡ 1 [MOD p1] :=
    modEq_pow_mul (by norm_num) hb1 (modEq_of_chain 19 ch_p1_1 rfl rfl)
  have hb2 : 2 ^ ((p1 - 1) / 3529) ≡ 126318742 [MOD p1] :=
    modEq_of_chain ((p1 - 1) / 3529) ch_p1_b2 rfl rfl
  exact prime_of_pocklington_two (q1 := 19) (q2 := 3529) (a := 2)
    (b1 := 29142947) (u1 := 50000084) (v1 := 11283469)
    (b2 := 126318742) (u2 := 35690801) (v2 := 34911020)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    h1 hb1 (by norm_num) (by norm_num) hb2 (by norm_num) (by norm_num)

private lemma prime_p2 : p2.Prime := by
  have hb : 2 ^ ((p2 - 1) / q2sub) ≡ 77673296675807 [MOD p2] :=
    modEq_of_chain ((p2 - 1) / q2sub) ch_p2_b rfl rfl
  have h1 : 2 ^ (p2 - 1) ≡ 1 [MOD p2] :=
    modEq_pow_mul (by norm_num) hb (modEq_of_chain q2sub ch_p2_1 rfl rfl)
  exact prime_of_pocklington_one (q := q2sub) (a := 2)
    (b := 77673296675807) (u := 28702675589906) (v := 8689296199105)
    (by norm_num) prime_q2sub (by norm_num) (by norm_num)
    h1 hb (by norm_num) (by norm_num)

private lemma prime_p3 : p3.Prime := by
  have hr0 : 2 ^ (12 * 153174091919) ≡ 12633205353426774848814699427 [MOD p3] :=
    modEq_pow_mul (e1 := 12) (e2 := 153174091919) (r1 := 4096) rfl
      (by norm_num [Nat.ModEq]) (modEq_of_chain 153174091919 ch_p3_r0 rfl rfl)
  have hb1 : 2 ^ ((p3 - 1) / q0) ≡ 112387241920012150139279328239 [MOD p3] :=
    modEq_pow_mul (by norm_num) hr0 (modEq_of_chain q3sub ch_p3_b1 rfl rfl)
  have h1 : 2 ^ (p3 - 1) ≡ 1 [MOD p3] :=
    modEq_pow_mul (by norm_num) hb1 (modEq_of_chain q0 ch_p3_1 rfl rfl)
  have hb2 : 2 ^ ((p3 - 1) / q3sub) ≡ 189667817891412508619602916889 [MOD p3] :=
    modEq_pow_mul (by norm_num) hr0 (modEq_of_chain q0 ch_p3_b2 rfl rfl)
  exact prime_of_pocklington_two (q1 := q0) (q2 := q3sub) (a := 2)
    (b1 := 112387241920012150139279328239)
    (u1 := 111273168739749834954521043388)
    (v1 := 55530128091835388572056924891)
    (b2 := 189667817891412508619602916889)
    (u2 := 203506483651662303501545173774)
    (v2 := 171393009314626383278655315907)
    (by norm_num) prime_q0 prime_q3sub (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    h1 hb1 (by norm_num) (by norm_num) hb2 (by norm_num) (by norm_num)

private lemma sum_properDivisors_eq_sigma_sub {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.properDivisors, d = ArithmeticFunction.sigma 1 n - n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn
  have herase : n.divisors.erase n = n.properDivisors := by
    ext d
    simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hne, hdvd, _⟩
      exact ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hne⟩
    · rintro ⟨hdvd, hlt⟩
      exact ⟨ne_of_lt hlt, hdvd, hn⟩
  have hadd : n + ∑ d ∈ n.properDivisors, d = ∑ d ∈ n.divisors, d := by
    rw [← herase]
    exact Finset.add_sum_erase n.divisors id hmem
  have hsig : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [← pow_one p, ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private lemma isHyperperfect_two_of_four_factors {a b c d sa : ℕ}
    (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (had : Nat.Coprime a d)
    (hbc : Nat.Coprime b c) (hbd : Nat.Coprime b d) (hcd : Nat.Coprime c d)
    (hsa : ArithmeticFunction.sigma 1 a = sa)
    (hne0 : a * b * c * d ≠ 0) (hgt1 : 1 < a * b * c * d)
    (heq : a * b * c * d = 1 + 2 * ((sa * (b + 1) * (c + 1) * (d + 1) - a * b * c * d) - 1)) :
    HyperperfectNumber.IsHyperperfect 2 (a * b * c * d) := by
  have hcop1 : Nat.Coprime (a * b) c := hac.mul_left hbc
  have hcop2 : Nat.Coprime (a * b * c) d := (had.mul_left hbd).mul_left hcd
  have hsig : ArithmeticFunction.sigma 1 (a * b * c * d) =
      sa * (b + 1) * (c + 1) * (d + 1) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab,
      hsa, sigma_one_prime hb, sigma_one_prime hc, sigma_one_prime hd]
  refine ⟨by norm_num, hgt1, ?_⟩
  rw [sum_properDivisors_eq_sigma_sub hne0, hsig]
  exact heq

private lemma isHyperperfect_N : HyperperfectNumber.IsHyperperfect 2 N := by
  have hsig_3 : ArithmeticFunction.sigma 1 (3 ^ 16) = 64570081 := by
    rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_three]
    decide
  exact isHyperperfect_two_of_four_factors
    prime_p1 prime_p2 prime_p3
    (((Nat.coprime_primes Nat.prime_three prime_p1).mpr (by norm_num)).pow_left 16)
    (((Nat.coprime_primes Nat.prime_three prime_p2).mpr (by norm_num)).pow_left 16)
    (((Nat.coprime_primes Nat.prime_three prime_p3).mpr (by norm_num)).pow_left 16)
    ((Nat.coprime_primes prime_p1 prime_p2).mpr (by norm_num))
    ((Nat.coprime_primes prime_p1 prime_p3).mpr (by norm_num))
    ((Nat.coprime_primes prime_p2 prime_p3).mpr (by norm_num))
    hsig_3 (by norm_num) (by norm_num) (by norm_num)

private lemma not_form_N :
    ¬ ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ N = 3 ^ m * (3 ^ (m + 1) - 2) := by
  rintro ⟨m, _, hq, hEq⟩
  set q := 3 ^ (m + 1) - 2
  have hp1_dvd_N : p1 ∣ 3 ^ m * q := by
    rw [← hEq]
    exact ⟨3 ^ 16 * p2 * p3, by ring⟩
  have hp2_dvd_N : p2 ∣ 3 ^ m * q := by
    rw [← hEq]
    exact ⟨3 ^ 16 * p1 * p3, by ring⟩
  have hp1_eq : p1 = q := by
    rcases prime_p1.dvd_mul.mp hp1_dvd_N with h3 | hq1
    · have : p1 ∣ 3 := prime_p1.dvd_of_dvd_pow h3
      have : p1 ≤ 3 := Nat.le_of_dvd (by norm_num) this
      norm_num at this
    · exact (Nat.prime_dvd_prime_iff_eq prime_p1 hq).mp hq1
  have hp2_eq : p2 = q := by
    rcases prime_p2.dvd_mul.mp hp2_dvd_N with h3 | hq2
    · have : p2 ∣ 3 := prime_p2.dvd_of_dvd_pow h3
      have : p2 ≤ 3 := Nat.le_of_dvd (by norm_num) this
      norm_num at this
    · exact (Nat.prime_dvd_prime_iff_eq prime_p2 hq).mp hq2
  have : p1 = p2 := hp1_eq.trans hp2_eq.symm
  norm_num at this

end HyperperfectDisproof

public theorem HyperperfectDisproof.two_hyperperfect_characterization_proof :
    ¬ ∀ n : ℕ, HyperperfectNumber.IsHyperperfect 2 n →
      ∃ m ≥ 1, (3 ^ (m + 1) - 2).Prime ∧ n = 3 ^ m * (3 ^ (m + 1) - 2) := by
  intro hall
  exact HyperperfectDisproof.not_form_N (hall HyperperfectDisproof.N HyperperfectDisproof.isHyperperfect_N)
