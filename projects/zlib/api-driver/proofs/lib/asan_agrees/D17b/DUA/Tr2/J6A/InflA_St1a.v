(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_St1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G3 (       ,           ;          ): the STORED arm (+0xae4; S17 listing
                                 ), machine level, part 1: BYTEBITS and the NEEDBITS(32) loop, in InflGzTmA1's form
   (the same loop shape as TIME's at +0x2224, but `addw s3,s3,8`):
   - ist_bb_small: hold >>= bits & 7, bits <= 31: bits &= 24, a1 = a3 = next, a4 = bits, to the loop head (+0xb04);
   - ist_bb_big: bits > 31: bits &= -8 (+0x1180), to the check (+0x1184);
   - ist_dry: have = 0 at the head: to the leave entry +0x4998 (InflGzOsA1.ios_V, then ios_leave);
   - ist_step_h / ist_step_e: one byte at the head, back to it (old bits <= 23) or on to the check. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
(* zlib 1.4 (                 ): the dry leave is TABLE's stub +0x4890 (InflA_Tab1a.itab_V, InflA_Ll5a.ia_leave_tab),
   so no header text is imported *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_St1a () := KReplay.lz_vm "#$=~C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z02!sD=8positive01!sKG!spH3C<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23J6A;InflA_Tab1aBia_shadow_of_range!v&<>pow_pos_nonneg!vR>t!vR@1!s`<3powI!sa+4Init5Logic4True00!s_<:pow!te'4!sJ&9micromega9SatDivModCZ_div!sP&!u>C3div!sC=sub!sC=add!u>83and00K!sA72eq01!s[29Datatypes:comparison!u}>7!sL%eI!wE?!tM3!t3,4list02I!v`5:ZM!s1';!tB%!z:$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!x#=!sF%!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!zvF3Op203K!usA1!smI5!t_E!t8=6option!u%8!sk27!sIE!#:U=1N!t28!wO33!yF<8B!sJ&!sH6!};-CZ!sT$Checker_sou!y{?bool!#55>!sF$1I!#6|:0!tZA=!tZ0!sR6!},&4findC;!#=>`7ShadowA3SHB!srk9!#>#'C!uy76eq_ind!#?HcD6A9!t@%Sym=!#?C+!#<<>=pow_le_mono_r!tQq7sh_byte!s|g6Segs6a8s6a_segs!yb:x00!w{k7addr_okI45stdpp9bitvector;definitions2bv00I!~uC0C8!tcT8PropExec3rdnC9!sfT2E1:SymEx2Expr2zw!#4kC1C4ELinuxProcessSemantics?!s<26BvBase=bytes_le_to_Z!sc;5Riscv7Prelude5bvmapI!uEU4LibA5ExecF7mstepsF!vua4mkst!zYn7s6a_rom!tb`getrK!z/D1!#FF7!#Hy$!#IZ=mul!y^Y9!y^%Tac6reg_in!#88A2!tR<6eq_dec!|?26Specif7sum!#9@$!#5}73not!s?88!#6>$_r!te,5Lists7ListDef6Forall02I!uuX6!uu%8sidecond00C!snac_denot!wSc3mkEC!wP;3app!x\dNoVals!smc2F0!uadF0'K!x'i1K!#4W?5Instr;branch_!sX$2K!#6|b4e!#FN$!sni1!v$j5!t^j:!vpT!#JjF7!#I,H!#E+85False!}_[!#;~-ed!~KZMemRel<cell_read_at!#5m<modulo!sF=of_n!sf>9mod_small!#GD5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#7f8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#C`;3nat!#[V>add_0!#:0D1!#9@_9scs!#9Ah=!t^%_o!y0$!#?E73and!t~[!t7,7pins_ok!#PZ<prod00I!#4Ih!#QJ=!t6$1!#3#dvv!v2c8vb_go!#<We8f!soj7rg!so$!#Af_6region00K!slg!|8a7flat_ok!#Ae<snd!t0`6sok!t/@fs!}\d8!w]&!xNW!#MV,6acc_in!ska<rng_acc_litZ!#5^<div_mod!#V~<mod_pos_boun!sMBneg!sM25!#8%$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#?LC!#ii%4!#`E=3Pol!#`C?Z!#h87!t685!sOK!#a~E4!sIE5!zRY7!zR%F7accs_ok!sla8run_accsC=!zQU!#vc2:!#vc$St1a3FXG6istH_C!}1c4RVa!#SDc;entry_state!#3/;6length!vpa<symexF!#f6$!#6~_9sym!u$%!#K>Z!#='33!snj@!#K>F5aluop!tBl<!#;Y`s!xp$!#@mZ!wY5!#W0`3run!#<E`reg!~]]!v3+_reg!#@Bdchang!#NmZ!sn-sr_pins!uJ`5sr_i!#?7ainv!vyc4s_pc!sh`9mem!#K%^!v-+_log!$%T=N00C!#c~?;bv_unsigned!sPA5bv_eq!sJA4BvWf!#LU72ex01!#bE;tra!y0b6sr_ge!vlZ!#4=-zaluC3!u[%7tactics<f_equal_hel!#a4V3J6S7InflMem>zalu_sll!#VW$!#ZPE!#Mcd6szwrap!w#]Aux>!sj%32!#X_%!~mb:!#ih$_sub!#utp:addr_slow!#ky<4land!#_DS!#;2j;!$78Bmod!$781!#CFt5ist_H".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

Definition ist_A : Z := (addr! (AddrA.f_inflate + 0xacc)).
Definition ist_H : Z := (addr! (AddrA.f_inflate + 0xaec)).
Definition ist_X : Z := (addr! (AddrA.f_inflate + 0x1168)).
Definition istH_C : cfg := CFG [] [] [] [ist_H] [].
Definition istX_C : cfg := CFG [] [] [] [ist_X] [].

Lemma ist_A_eq : ist_A = pca_arm STORED.
Proof. vm_compute. reflexivity. Qed.

Lemma ist_land24 : forall x, 0 <= x < 32 -> Z.land x 24 = x - Z.land x 7.
Proof.
  intros x Hx. rewrite <- (Z2Nat.id x) by lia. assert (Hn : (Z.to_nat x < 32)%nat) by lia.
  revert Hn. generalize (Z.to_nat x). intros n Hn.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.

(** BYTEBITS, bits <= 31: to the loop head with a1 = a3 = next, a4 = s3 = the rounded bits *)
Lemma ist_bb_small : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (hold bits x : Z),
  getr R 20 = zw hold -> getr R 19 = zw bits -> getr R 26 = zw x ->
  0 <= hold < 2 ^ 64 -> 0 <= bits < 32 -> 0 <= x < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ist_A) M s6a_rom) (mkst R' (zw ist_H) M s6a_rom)
    /\ getr R' 20 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 19 = zw (bits - Z.land bits 7)
    /\ getr R' 14 = zw (bits - Z.land bits 7) /\ getr R' 11 = zw x /\ getr R' 13 = zw x
    /\ (forall q, reg_in q [11; 12; 13; 14; 19; 20]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R hold bits x H26 H19 H21 Hh Hb Hx. unfold ist_A, ist_H.
  symexF s6a_segs istH_C 16%nat [false] (@nil (option expr)) [(20, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat)]
    [(32%nat, 2^64); (33%nat, 32); (34%nat, 2^64)] NoRegions [hold; bits; x] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xacc))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STBS" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  assert (L24 : Z.land bits 24 = bits - Z.land bits 7) by (apply ist_land24; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STBS" T end; fail]|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A, L24; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** BYTEBITS, bits > 31: s3 &= -8 (+0x1180), to the check *)
Lemma ist_bb_big : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (hold bits : Z),
  getr R 20 = zw hold -> getr R 19 = zw bits ->
  0 <= hold < 2 ^ 64 -> 32 <= bits < 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ist_A) M s6a_rom) (mkst R' (zw ist_X) M s6a_rom)
    /\ getr R' 20 = zw (Z.shiftr hold (Z.land bits 7)) /\ getr R' 19 = zw (bits - Z.land bits 7)
    /\ (forall q, reg_in q [11; 12; 19; 20]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R hold bits H26 H19 Hh Hb. unfold ist_A, ist_X.
  symexF s6a_segs istX_C 13%nat [true] (@nil (option expr)) [(20, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^64); (33%nat, 64)] NoRegions [hold; bits] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xacc))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STBB" G end.
  assert (L7 : Z.land bits 7 = bits mod 2 ^ 3) by (change 7 with (Z.ones 3); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound bits (2 ^ 3) ltac:(lia)) as Bm.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STBB" T end; fail]|].
  split; [symex_reg HR (20%bv : reg) as A; rewrite A, zalu_srl_small by lia;
          f_equal; rewrite L7, Z.shiftr_div_pow2 by lia; reflexivity|].
  split.
  { symex_reg HR (19%bv : reg) as A. rewrite A. f_equal. rewrite L7.
    change (-8) with (Z.lnot (Z.ones 3)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. pose proof (Z.div_mod bits (2 ^ 3) ltac:(lia)). lia. }
  fr_done Hfr.
Qed.

(** have = 0 at the head: to the leave entry (+0x4998).
    zlib 1.4: `bnez s11` falls to `j +0x4890`, TABLE's leave stub (s10 := a3, s7 := ret) *)
Definition istV_C : cfg := CFG [] [] [] [itab_V] [].
Lemma ist_dry : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word),
  getr R 27 = zw 0 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw itab_V) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros RNG M R H24. unfold ist_H, itab_V.
  symexF s6a_segs istV_C 10%nat [false] (@nil (option expr)) [(27, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0xaec))) M s6a_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STDRY" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  intros q. apply Hfr. reflexivity.
Qed.

(** a trip: next x lies in an input range [P, P + L) with shz shadow; from the head (have <> 0) *)
Section Trip.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have b P L : Z).
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H13 : getr R 13 = zw x.
  Hypothesis H14 : getr R 14 = zw bits.
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits <= 31.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Variable RNG : footprint.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    unfold SHB in H25;
    pose proof (ia_shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 31 ltac:(lia) ltac:(lia)) as P31.

  Local Ltac post HR Hfr :=
    split; [rg HR (20%bv : reg) ltac:(first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                             | match goal with |- ?G => idtac "G26" G end; fail])|];
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (14%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (27%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|];
    split; [rg HR (26%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (11%bv : reg) ltac:(f_equal; lia)|];
    split; [rg HR (13%bv : reg) ltac:(f_equal; lia)| fr_done Hfr].

  (** old bits <= 23: back to the head *)
  Lemma ist_step_h : bits <= 23 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw ist_H) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_St1a ()) [] "#/WLp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10p,4bitsg000LS11g000jS12Q!s%$g001OS13g0024S14O1O1S15O1S16O1S17O1S18O2S19g002Yp,1xg004<S1:Q11Q13Q!s[';!s6$2!s6+<O2S1=g004dS1>g005@S1?Q1;O2S1@Q10Q1?Q1<O2Q1>Q1?g005^S1AQ1;!s<$S1BO2S1CpB1!u>$D!s/'E!sa'!so$Fg006;S1Gg006WS1H!sf%f1O3pB0000i202HapB0120S1IQ1FQ1G!si'!t1$J!t$%pB1!sI$KQ1:Q!uD&3Q!vG'!uP/LO1S1MO1S1NO1S1OO1S1PO2Q!uL,P!uL'Q!uG&PO2S1QO2!u;'R!s/%!t\'!u+%P!u+,!t~%!t{1!se+!tx%!tu-2Q!wo%SO1S1TO2S1U!t[-T!t[3!sH$V!t[,W!s/'X!t^1T!t^3S1Y!ta1V!ta1S1Z!td%!z2&O2S1[!tX+!s;-\!t_/!s>-]!tc,^!s/'_!tc/!sR&!tg5`!tg1]!tg3ag007;S1bp,1PQ1Bp,2HPO3S1cQ1J!s\%g007lS1d!sH&O2S1e!t^,f!w6-!xe$gO2S1h!w--g!w-3!sH$i!si,j!s/'k!w-1g!uE5l!uE1i!uE3mQ1bg008IS1ng008fS1op,1Pp,1LO2S1p!tv$4O1O2S1q!uD&r!su'qO2!ul+Q1dQ!sH+s!t6-!tx$tp,2Hhg009CS1u!x6+holdO2S1vQ1>!s5&!w:$S1wO2S1xQ1uQ1vQ1wQ!s[,1xO2S1y!sX$1x!{5$O2S1zf0!sQ%p,3Hbb!sW/bO2S1{!sW%b!}F'!s%8!}O&|O1S1}!s2%~O1S20!s2$2!s'$2O2S23O2S24!t3${Q23Q!tM%{Q23f<g009^S25g00:8S26g00:^S27!#3s&!~@$eS28O1S29Q1jf@Q!s3%:Q1^fC!s3&;Q1WfF!s3&<Q1RfI!s3&=Q1Dp-0g00;?S2>Q!s%'g00;]S2?g00<=S2@g00<iS2Ag00=US2B!sI%>>S2C!s1&gS2DQ!s%-g00?FS2E!ue%FO1S2GO1S2HO1S2IO2S2JQ!sn$Q!si$Q2FO2S2K!s4'EO2S2LO3S2MO3g00?eS2NO2Q2?Q2@Q2A!sb1HO2S2O!s:1GO2S2PQ2LO3O3Q2NO2g00@QS2QQ2@O1O3!s~$A1S2R!s7$g00AQS2S!sc$S!uL%AoS2TQ2>f!wk$Uf2g00BMS2VQ2>O1O4S2Wf1!sT%Q!sO%4O2f4Q!sG-XO4S2Yg00BkS2Z!s=$g00CIS2[g00CmS2\!s;'DXS2]g00E7S2^Q2^g00EWS2_g00F7S2`Q!sQ&Q2]Q!sG$Q!sB%[S2a!sB:G?S2b!uB%GjS2cQ2>Q1|O2S2dg00HMS2eQ!s<&4O2S2fO4g00I4S2gO7S2hQ!t$9Q!s{$Q2fg00ITS2ig00J;S2j!s<$d!sy'5O2O3S2kO4Q!sv%lO7g00J^S2mQ2^O1Q2[!t,9!tD@kQ2eg00K@S2n!uR%KcS2o!tA$;O2S2pg00LFS2qQ1SO1O3S2r!tQ+sQ!tJ`!t4%?O2S2tQ2eQ2d!t$+u!t$D`!t?V!t4%!vn%!#3]%2S2v!tD+wg00LdS2x!sk7f6O6S2yO7S2z!tl,!tU]f!tE+{!y0CQ2iQ!we$Q2pQ2qQ1O!}&$!sf%O7O8!s$%g00MH!so,_O2S2|g00Mjf0f2Q25g00N\S2}g00O<S2~O2S30g00O\S31Q!s>$P6f0f2O2Q2~O3dg00P!tR$1?f!t@$S32i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__p!s^%8p-0!uu$!s%'1uQ10f2f0O2S33Q1>f0Q1of2f3O2O2S34O2Q1!s9$3f!s2$VO2S35!#9r$f4O2S36Q1uQ36f7O2!s0%Q1>f4!#:W%!#;m-!s+2124!s+$5!s+$6!s+$7!s+$8f0Q!#H_'!#>^$37p,1L!#=Q$!s=$p,1xp,2Hxp,3HPLp,2HPp,2HbO9i297__arith!vY$9i2:7__sat38!s7$:i2;!s7&6!s7$;i2<!s7&4!s7$<i2=!s7&2!s7$=i2>!s7%29!s7$>i2?2H!wF%?i2@2H!w$%@f1f0O2n20010!s#$12!s/&i2A1a!sc$Ai2B2H!#@T$Bi2C1H!s1$C!sb=!s]'D!tS&7!s7$Di2E!s7&!uP%E!tj'F!u4&!s_%Fi2G!s7&1!s7$G!uK'H!s=&3!s7$H!us'I!s=&5!s7$I!vC'J!s=&!tL%J!s+$:!xe%10g00QAS38g00RMS39p,1xO1!#Cs$!s4'!#Cy&!#@2'MO1O1S3:O1S3;O2S3<O2O2g00S_S3=Q2!sa-!zl'Q38f0!s}$f0Q!sV%i2K1z!va$K!z~$Q1d!#As$BO2S3>!#AJ?!s%82!s%CNO1!u0%?!s/%!s$IS3@!s,%AO2S3Bg00T;!vE&6!uS+Q3B!vS&B!uU$S3CO2!#JN/Q1b!uU-DQ1y!#E}+3>!#Er13EQ1=Q1EQ1IQ!#Ns'!w2%F!#Hd+3;!#Hd'3<!#HY'3G!s/'H!#HY/3;!#HY33!#PA0!sk,!#HY%3JQ1UQ1XQ1YQ1ZQ1[Q1_Q1`Q1aQ1cQ1fQ1hQ1kQ1lQ1mQ1rQ!#Gy%Q!#GK/@!#G'1!#Ey/@!#Ey&Q29Q1jQ2:Q1^Q2;Q1WQ2<Q3GQ2=Q1DQ!#BJ%Q!#BA%!#AN&Q!#A?%!#9jDiQ2p!#9j&3KQ2|Q!#3'%!|j%!s2%!t_%!s1$9S3L!|9%!|V%!|s%!}8%!s+$>!#3L$!#3FB!sR$A!#3;$!#36H!s+$D!s+$!~x&!s+$F!s+$G!tP-H!tb-I!tt-!~A&i2L!~X&!#5S$LS3MO3Q1^g00UWS3N!zZ/gQ3MQ3DQ!z723FQ3HQ3IQ!xxg37!xx>!sC%!xxE!#;R&!x~3TQ2>f1O2S3O!y',!#AtP!#A/83O6S3P!#@3De!#CY&gO2!z#+QO7!#Ad'3QO8!z6;!#>^$!#>+/1uf1Q10f0!#<:%RO2Q10f1!s5$!#<~38f0Q1\!#<U'2HbO!#8l$!xj%!{'~!{'~!u-'LO!#@J$]Q1iO2Q!zx18!zu~!zu$!#4oh3Li2M!}F%4!w`%Mi2N!s7&!xz%N!uc%!uu-<!we~!wGPi2O!ty&!sg%O!u#%i2P!s=&!{-%P!s+$Mi2Q!s=&!#Bw$Q!wi~!wi%9!wi?9!#9ZJ!#3]4!#3SE!~vL8!~v-S!~t,S!~tC!sc$!~f$8O2S3T!~d&8!~d1f!#HI&fQO!se%!~X%M!wp%!x5%!xG-!yq~!yqQ!s+$O!tt-!y[&!s+$Q!~X,!#EZ$!uy$UO2g00V>g00WTS3Vp,1M!#aW&!#K%%Zp!#J{'L!z<&!z00!#B;-!z<A:!tF,W!#d?,8!#BY+U!#BY+X!s/'Y!#d408!#BY4Z!#BY0U!#BY2[!{_H0Q1p!#EG%\!#<L>\!{j1f?!#`E$3]Q3X!{q$^Q2<!{w$=Q1DfL!sE&^!|+$>!#<`7!#]B,2O2S3_f1!#]E,3`!|Haj!|N'vO3S3a!|V$!#Yr&!#W#+!si?!s[&!#V8,3:O1O3S3b!#V;&!#<~F5!uv&!#SW$0f1!#SW%!s7&1f2O2!#G`2!#S&%f0!#R^+3HPL!#=%&i2R!#5v%!#Ni$R!{X-!}`/!#=F'!}`~!}`l!s+$Ri2S!uQ&!#TS$Sp,2HxO:g00XhS3cQ!#Wh+!#j&%!#Wl$d!#Wl%1Q1}O1S3eO2S3fO2S3gQ1ug00YBS3hp,1xf0O2Q3cQ2Rg00ZRS3iQ2q!s\&j!#Ng$kQ3kQ1uQ31g00[5S3lQ3kO1S3mg00[WS3nQ!#3;$g00\WS3oQ3BO1Q2DQ2EO1O4g00][Q3k!ti%pO3S3qQ31!#aX$^=S3rf0O1f1O3O2i2T2bs!w7$TO2!#Yv$si2U1k!s:$US3t!t~&>Q3tQ3cg00_:!u%$5O1S3uQ!u7%20O1S3vO1S3wO2S3xQ3x!up%_fS3y!u#$3RNGg00`nS3zp,2fxp,1RQ3o!#S132!s+72!sD13!tO&{O1S3|O!#RcC!w#$~!vT&aoS40O5S41Q!tY&f0Q!sD%Q40O5O4!wF%Q3wg00cBS42f0g00dCS43Q3uQ11Q3|O1S44g00dfS45O3S46O2!uE$o!#q-%g00eBS47!#p2$]O2S48O2S49O1S4:O3!t3+Q42f0Q!t%+!ue&!uL&S4;Q!t-%<!t--bitsQ3eO2O1S4=!sr>3Q1LO1S4>O1S4?!sp&@O2Q!s\@2!w@-!#qx$4AO1S4B!s2%C!sn&D!t`&np,4have!#u1,4EO1S4F!th@!su'G!su&H!uW,1x!sr/IO1S4J!sr>6O1S4K!sm&LO2Q!sT?4BO1S4M!sT&N!sT'3iQ3uO1S4OQ!#e$&e_S4Pf0Q2?Q4OQ4L!s/'!u:/!v6$QO1S4R!sx&S!sM'N!s/'@!s_4MO1S4T!sW&U!sE'<!s/'H!s/'D!s/'6Q2QQ4OO1S4VO3!s$3S4WO2g00ffS4XO3S4Y!up,2f1O2Q42p,1Rf!vm$ZO3S4[!#8@$i2V1qpB112V!~_%!s$,i2W2R'!~g$WS4\O2S4]f0!~i$s!#5Z/!s{$^Q1>f1!zR$S4_!#eo%!#5J$!sF$`Q3cQ!#53+!#4A%Q!#4<%2O3O2!#46+Q!t8$!t/+3O2S4aQ1>f3!{[%!t+/4!#4P$!t%<5!t%2!s`,5!s`B6!s`/!ta%!s`&7!s`B9!s`/g00gFf9Q1?!s2%fS4b!sU%!s;%3S4cg00hFS4dQ4cO!wu$!sH':!sH&eQ4dQ4eO1!tV&!sC$;!sC&fg00h_S4gQ2>Q1?!tW$gQ!w9B3!uT2i2X2Rk!xy$Xi2Y3Ho!s3%Yi2Z2H!s2%Z!#8e$!w`+!uJ$!#Dx&!w_%!v@%!s?%!tM>!u0$!vB0i=S4hg00i^S4ig00jfS4j!#;1+klS4kp,1Rg00m0S4lQ2>Q2?Q2!$$C$!s0&!$%#$!s3'bits!s@,ave!sW+bQ2Q!#Cs$!|R-mg00mMS4nO3g00nTS4og00oWS4pO4S4qO3S4rg010[S4sQ2~g011cS4tg012US4uQ!#~90!s%pIO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5Eg013]S5FQ1?O1O4S5GQ2?Q4ig014eS5Hg015mQ4uQ!se%I!$8T$5JQ3A!uR$EO1Q!sd-K!sd%Q4sQ4XQ4t!sB'!sJ/!#71$iQ5HQ5I!{Y$!sn&!wL%!tg%MO1S5NO4S5O!sy,!w}$75!t]$!u:$P!s~$!#7s$QO!vO$QO1S5RO4S5SQ2QQ4iO1O3S5TO3S5UO3S5VO3S5W!#Uo_3WQ3YQ3ZQ!#MBH4d!|M%!#<X'?O!x@$X!#MN=!sC%!#V:,!#MG73GQ3^!#bz<!#bp\!#iKE!#|7'5YQ3PO7S5Z!#M5&g017gS5!#W^Wg018KS5\Q2t!#MC&6!#cEQ!#5'$f0O2S5]f1O2S5^!#6t%!#4j$g0192S5_!#yY98f0!$6@%!wt$iO2S5`!s5&p,3HhvO3S5!#wB$9S5b!#KG$!#KY,!#Ma~!#Ma~!#Ma%!s+$S!zu+g019OS5cQ4qQ5EO2S5dQ!s4&!~3&2S5eO3O1eQ!#8D'!sE$GO4eQ4h!}t$rQ5KQ5Vf0!#9P01Q3mQ!#M,'!#Dq$!t+'JO2S5fQ3AO2S5gO1S5h!#32&O4Q3pO3!#:50!tS$!#:5'!t[3K!t[1LQ5UQ!#Sj$!#;6$!sp$5e!sl$!sb3L!sb1OQ5TQ4g!#:^'>!uJBf1!#OK-!u05p,1b!u1/!s-$KS5ig01:SS5!tZ'!t<%!sn%p,1b!s&%2Cb!t[+!#V~$!#3s$1bf0O3!sr'k!#5H~!#5H2!tP+!uP%S5l!#5A>l!#5AN!#5>B!#dDA5\!#4h+!#d+D!#3;$0!vf%!#cs&1bO!sU%9S5m!|@-!~Z~!~Z~!~Z8g01;]S5n!#R]$AQ1;Q47Q3eg01<=S5o!{3+1S5pO2S5qO2S5rO2S5sg01<]S5t!sb$5rg01=@S5!#K9$!$De'!sR%vO2S5w!s@1!t<-!#PU,5xO2S5yO2S5zO2S5{g01=kQ1{Q5v!s+$zg01>T!sn${Q25p-0Q1{O2O3g01?:Q!#[C%>!x=$i2[1x!w%$[!s9%!#5;$?_Q1>!w:%O1i2\1y!sJ$\!sP%!{4'!#3:$!xt$2Q5rQ5yg01@=S5|!t3&!s%/1A!t?$!t:&!s19!sJ$!s%$5!tV%@cS5}!td+AFS5~Q1A!tg&4O2i2]1m!sc$]i2^1n!s1$^Q1;Q1;!#5$&;O2Q5qQ5xQ!tf847!tfE!sJ$!tf+Q!ta'Q5~Q47!t\,!tW%!tR&3eQ3e!sW&3eO2Q5!$La'g01Ajg01BOS6!$8c,5oQ5o!tP:60!tJ'of0O1!t:&[!#D^'!t$&!uj'!yC'O<OBOBO<O6S61!#r_`:Q1;Q!z:$6!$VG,5x!#MO'5y!#kI'63!s/'4!#kI/5x!#kI365!#kI/!sk,!#kI%66!#6oR5{!#6_>{!#6_6fB!#k1$67Q63Q2<Q1^Q2=Q1WQ3^Q3GfO!sE&8!#E6,!#6y5`!#tVci!#tV%22!#tV+69!$DxC{!$EBZw!$&O:4O6O7S6:!$DUC!$D$P3j!$C{3!#llF!s+$!$Ax,1>f0!vB$S6;Q4^Q1uQ4a!$A\$uQ!#YX&!#6<$!#T}$O!$AE8!$A?08f0Q37!$@t+bf8f9!$'M$!#jf$9S6<i2_!#jz%!$<y$_!#8z,!#;<-!$'s1!#;<~!#;<v!s+$_i2`!uc&!$@s$`O4O3O6O8!#cc'?O2S6=g01BnS6>!$<@'!#FVKIO2S6!#Yv$S6@O1S6A!#FV@!s]%NO2!#F^>O!#Ez0!#R\'!#C~~!#C~21!#ZX'5QO2S6B!#4D=!sC%!#C}j!~a9!$$},!#45K5Q!#45'!}_CS6C!wm$T!#dn$5!$g204S6D!$%S+hO!$%S-!#P<~!#P<~!#P<<1>!zf'PO2S6E!s4'RO2!zj5SO4eg01COS6F!zo%O2O6!s$'g01D0S6G!sX-!#[x%GQ5WO3O4S6HeQ6Hg01E7S6I!{Z&!sK&S!s/'!#\$&!#\`+K!so,!#[b+6J!#a}'6Kf0O4Q!tI06KO4S6LeQ6Lg01FES6MQ!#kg&p,1RQ4LO2S6NQ3o!~i&!#n|/!sI%NO2S6O!sI-S6P!sL5@O2S6Q!sL$!$kC$!sO$R!sO5HO2S6S!su0T!sL5<O2S6U!su3V!sO5DO2S6W!sO%have!sO%X!sO56O2S6Y!sO&old!sO%Z!sO5!#t<,3{O1O1S6[Q45O3O2S6\Q3oQ3A!sc%]Q1GO2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2p,3H11Q6MQ6PQ6c!s5$3!s5$RQ6b!s5$4!s5$TQ6ap,3H2!sS%VQ6`!sD$9!s5$XQ6_!sD$!sS%ZQ6^!s5$6!s5$]Q1G!s5$5Q45O4!s$1S6d!u[,!xZ$Q6?O1S6e!x\/6OQ!s72Q!sP$EO1S6f!s?0S!sP3UQ!sH2WQ3oQ5d!yf1!wC$!|i&4uQ5BO1S6gO2!sL2\!sL,5F!w1$S6h!sL'G!#s32S6ieQ6ieg01F`S6jQ4q!x4$2?g01GhS6k!#KQ$HHS6lO2S6mg01IPS6nQ2>Q6lQ4KQ5IO4Q2?Q6mQ!s=,M!s=9?Q5P!s=6G!sT9;!sT9CQ5E!s=64Q6g!s=56[Q6hO4Q2QQ6m!#mO-!~V'oO3S6peQ6pQ6MQ1uQ!$oy,VO2S6qO2S6rQ!#v9%!$pp-3UO2S6sO2S6t!sF'\Q6BO2S6u!s7'!$qX&aveO2S6vQ5!{L$wQ1uQ24!{i&xO2S6yO2S6zO2!tV$yQ6q!#=V~!#=V3y!$?u>y!#haQ!$a40!$nt1PQ2M!$nS%!#=o&O3S6{!$7M2W!$7C/6|!#iHZh!#Il:5O6S6}!$7B-!t#:!$iSD!$h/,{!#I_Q6!#Ie$i2a4__p!#Ck$a!vb31uQ33f3O2Q4aQ!#Iv$6!s3$!#I_E!$cx$8!s+$af0Q37!{G+pO2!$cq8!$ck'!#G0$9S6~!#>2,!#@L~!#@L~!#@L5S70!|u~!|u46q!#G>>q!|u`>Q!|R/Y!|=[yQ2lO7S71!{[Ds!#T6s7O6S72O7S73!#I5O!$BD&!}1X7!}7%!}/9!$W|$4Q34O2S74Q35!}5&7O2S75!#T&%V!#SxG!$n9/!}E00!$J%%xO2S76!$n@DbO9S7!#T@$9S78!{7-!}Q~!}Q~!}Q8O!#C3$tQ6zQ6MQ1vQ6s!#;Y~!#;Y3v!#;Y>v!#}<V!#_+W!#^,C!#]N-{!#\SPS79!tj,3d!#@@'f2O2S7:f3O2S7;Q7:!#\9@S7<!#\<04holdf=!zj%!$JP$9S7=!xM-!#R`~!#R`~!#R`6!#97~!#972s!#97>s!zSZ!#910!%1|+!s+'Uf3!#Bi+f2!s2-!#C%,!#g5f!%'q$}O2S7>O!$S@2!s}V7>!$SW217O1O3S7?!t,K!#:b;!#Di0!uSE!tA+!#DOXS7@!#DA0>!%+#%10f3!#KR$7A!#:;%5!$zU$3!$ZB0!#DQCS7B!#:/%]!~$2<ff!~&%!#9k%!{e-!#9h~!#9h~!#9h<uQ6yQ6M!#O3$!#9h~!#9h3!$^N>1\f!$7~~!$7~B{Q3P!{V/{!$6YHS7C!$6\+3d!$K\$^!zE48S7D!#980!$rm,S7E!wl-!#9/~!#9/~!#9/~!#9/F!#kXm6CQ!#iW-k!#iW&S7F!uU-!~w~!~w~!~w?wQ6x!s/$vQ5`!x'~!x'5!#Ea>6v!~w~!~w,!$C'+!~[L!t:&5^!~Q8Q!$A?'7G!w3-!~>~!~>~!~>~!~>I5`!y9>!sC%!#92~!#92>!%,aF!%Fn1NO!%Fn+S7H!#9o,7H!%,iU>f0!$H\$7I!#AP$1!%Yz2!$I6-!#f0-!$I31!t6$9S7J!xU-!#5>~!#5>~!#5>;24Q1GQ6M!yH&!#A7~!#A72!$4;>1{!#:CO79Q!#QL21bf8!#QI1K!uu-!#4$~!#4$~!#4$~!#4$E23!w{>!sC%!#Xv~!#Xv&!$8GD!#Xv,69!$6KZ6;Q7;Q1>f2Q2!$6#4!$5yB7!z=2L!w{-!#3N~!#3N~!#3N8!#|8-!x}$!#\H%g01J0S7!$+<$AO2S7N!$AJ$7NQ1V!$kr&!sT'Q!sO&BO2S7O!sO&OQ3U!sO;CO2S7!%qe%7P!$1I$!sO8DO2S7Q!sO&QQ1i!sO;MO2S7R!sO&R!$?R$2!#|:/S7SeQ7Seg01K4S7T!$-5%6kQ60Q2>O2S7UQ6n!s4%Q5AQ1VO4S7VQ2?Q!s@0BQ3UO4S7W!s@4CQ5QO4S7X!s@4DQ1iO4S7Y!s@4MQ22O4S7ZQ2QQ7UO1S7[!#{@,7\O2S7]eQ7]Q45Q1GeQ1GeS7^g01L=S7_Q4qQ7[O2S7`eQ7`Q6Mg01MFS7a!$/J-ng01NNS7bQ2}g01OTS7cQ!$fd$!$+4%!%PY$7dO3S7eQ4XO4S7fO4S7gQ1uQ!st2Q!so$Q7c!$f`%!$Hj&3S7h!sb&!ue$j!wH$Q6M!ws&3!y8$k!%-`$Q3>Q7dO2!%Tt+20O1S7lO2S7mO2S7n!#5w~!#5w27k!#5w=!sC%!#U,~!#U,?!#Bv?oQ2>!$_'$7oQ2e!%4P+7oO3S7!%Pk&!#Up1!$g$BeQ!s`+!#VBJq!#VB+10!yq$of0!th&rO!${2$!$tI%of1!s?$!#Cd6S7sf0Q3CQ3>fk!%JK/!#7$\1!#7$M1!#>?~!#>?z:Q1;Q!|I%t!$R$+7lO!$R$&7m!$R$'7u!s/'v!$R$/7l!$R$37w!$R$/!sk/x!wt$0S7y!|lHn!|l?n!|l57uQ67!|r$!$Qp2Q!$Qi/!#Lm~!#Lm-7pQ2iQ!%=8+!|YK!%>m'!}]$7dO2O3!#id/3vO3S7z!|zR{!#MP0Q7r!%cC%!#6Z$f1!#6Y$!ww,!|p1|f0!}Z&!#79$}Q3>fn!|{0!$Okb!}%~!}%_!s+$!uR%`!#A&%!$ZC$g!vZ'Q5f!v[,O2eg01PZS7~Q4qQ7eO2eQ2}p-0g01Q_S80!#;R&fO3S81g01R<S82!#;u+g01S@S83!sN04O4Q!sx%84O2n!#D%&20101eQ7geQ6MQ7jQ1G!$nF01uQ3dQ10Q4I!tm$S85!$P@%KS86!$9J%85Q!$/Vm7tQ7vQ7wQ!~GI85!~G>!sC%!~GT!#p`/!$/hR!$/If!$-gK!~L1!$iV+87!~T%!~F-!$/&u!$-x$7!%QP$of3!tO,!~g1!#Lz<!$-{5Q!$-A'88!|K-!~w]!#L|~!#L|]!s+$!~w,6=Q!$[B,!#3,'6@!#3,'6?!v~2O2e!~3&7h!#3,'Q!#3$+iO3S89Q!~{/Q!~v,!sD$:!~v,:!~v6je!#Np%g01S]S8;!$SI06k!ss%O2S8<Q7fQ2?Q8<Q7iQ2QQ8<!$G?$S8=O4S8>eQ8>Q4hQ6k!s%$l!#Lr$8?Q60O2S8@Q8@Q6kQ!s7$p-0f0!sM+p-0f1g01TfS8A!%Is$Q6nQ3wQ60!$^H-f1O2f0O2O1f!$o?%b1s!xI$12\!xI%12b12U!s:&A!s:'\12^!x}$AS8BQ6n!tS%Q6n!tN%!#L#$O4!$_;+S8C!ub$@!sS7IQ1?!sS1D!v-$@O1S8EO3S8Fg01UkS8G!uC&1oQ1e!#F7$8H!s4$nQ1sQ1eO2!~2/IQ3B!%5;+pp,4FpPs!$o:&pO2S8J!#_~~!#_~30!$pA'!tt-K!#76>K!#`;O2!%uB^87Q2eQ87O!$}3@!tb$!s1$9S8!#Yo~!#Yo~!#YoAS8Mg01W6S8N!&F5+8O!%0`'Q1B!%D+$8PO1S8QQ!%&N&PQ1oQ47!sF$eO2Q5n!sf-RO2O!$tR&8Sg01WWS8T!sG-UQ1C!#4x+8!#X|%8R!sE$!#IO'8Vg01X>S8W!sa-XQ1!td'2S8Y!sl$!s7$!sl%0!sl$?!sl/Zg01XeS8[!sl-\Q8P!uX'!%;,$!sT']g01YKS8^!sT-_!sT,8Rp,1P!sU,`Q1e!s>%!s+$Np!&$N'8aQ!vN-x!vN,3>!vN'!sP'b!vN/cQ!vI$!sB'd!vI1bO2S8e!vL$b!vL2fQ!vG$!s_'gQ!v<0b!v<&b!v<2hQ!v7$!s\'i!ua,3>!v70jQ!v2$!sO'k!v2-bp,1x!sP,lQ3>!s>%!v2%!&J>'8m!v1+!s:$!yX+s!v0$!sN,n!v//oQ8T!sA,p!v-1n!yQ&n!v'2qQ8W!s[,r!v&1n!v&&n!v&2sQ8[!s[,t!y:-s!v%0uQ8^!sN,v!v$-nQ1q!sN,wQ1s!s=&2>!#5|5!u<%ofA!#80%xQ1of:!s3&y!#=u'8yQ5pO2!s1$!y^$1nf3fA!#8Q-!#b7%8z!#ov>!t='F!t0&{Q1of?!s3&|!t=,|!t=,{!t=&8fF!t=7}!#7[&f?Q25Q26Q!&L]%!wR$Q1CeS8~O1S9!%Sm,:O2S91Q1>f:!v_%92O2S93fGQ!sR%!#Ly+f!&2O$fB!sw&S95fO!sL&!#A@+fJO2S97Q1>fJ!sO+8!#;/S!#;%9!#F[$!#F^2!s%6!&LZ64wO2S99!s:1vO2S9:!s:'!&Mo%g01Z1S9;!s1&Z!s-%[;S9<!#<-&9=Q2OO3!$]m'g01[YS9>!sQ%\BS9!%TB$eO2Q2LO3S9@O3S9A!#f@&Q!&NR<4zO2S9B!s:1yO2S9C!s:1xO2S9D!s:&!t|$Q9=Q9:!te,KQ!tE%E!tE2!$__&O3!$D#>TQ2>f7O2S9Ff4!s5&!yG$G!$D6$!sL-8O2S9Hf5!$D?+!$DM$!sI%!s:%f3!sY09O2f6!$`r,9IO4!$DvE!&/2O<O6!#NXAc!vh$QO2S9J!$$W3!%d9&O3S9K!#[$5!tq:!$0Q9!$F@U9KQ!%LA0S9L!#Q%Gg01\kS9M!uC$j!u`-AO2S9N!$H:&LO2O3S9OQ87O3S9P!t<$j!sf%]NS9Q!tS&!sU&2!{d+RO3S9SQ9J!%-b+8!$GsZ!#hAD!tM&6O2S9T!$,/&9U!vZBTQ2iQ!w~e!w8JQ7>!v\+Q!vW,vO3Q9T!vD-S9V!vG~!vG$3{O2S9W!vG+X!|,;=O6S9Y!v8~!v8%9N!v87fO3S9ZQ9W!yY~!tL&2eQ!$P`,!x3B2iQ9O!yK+S9[!tc[u!w=;>O6S9\!w=/!uMV7p!#r3,v!#r3$9]!u[H!wP&]Q!#\m&!s7%7p!s@'M!s+$R!wj$!sK$!%:$,S9^!&W$&!s$'!#]ERi2c4__x!s:%ci2d4__x!sB%di2e4__x!#]i$ei2f4__x!#]q$fi2g4__x9!s4$gi2h5__x1!#nR$h!s+$!#^B%i2i4__p!tO%i!#>sJ1uf:Q1>f9!#Ah&8PQ!%[3&S9_!#ET&nQ1of!&VG%!#SU'9`!#Gg'f4O2S9af;!#G]+Q93Q!sg'f:!sP,5O2f<!#H+,9!&jP+f;O2f?O2!s^86O2S9cf=!t0-!s^$f:f!&w%$f<Q1of:!tR$!$%P%91fC!s0%!#EN$8!#EA$9dQ1of9!s3&e!#EN'9!%M],!s6$d!#ES%:f8!#ES4!tS%!s+P!#b?<c!s+$d!s+$e!s+$f!s+$g!s+$h!#bc-!s+$i!$u,&fX!#FB%fQ97fJfQfX!$j]$!$jp/fKfRfYf?fPf>fWf=f^p!$uM&bO!$Pz$!#oP$!#U:jBi2j2H!$2T$ji2k3H1!#VI$ki2l3H2!#ko$li2m3H2!{4%m!#ooBi2n3H1!{U%ni2o3H1!|A%o!s`Ep2r!}]%pi2q2q!s2%qi2r3H1!%CC$ri2s3H1!u%%si2t3H1!~2%t!u/'u2H!vD%ui2v2r!t'%vi2w2q!s2%wi2x2H!#gA$xi2y2H!#gV$yi2z2H!t6%z!v2'{2H!&Ap${i2|1r!s1$|!s+$Vi2}2H!#t/$}!s+$?!s+$@!s+$B!s+$CO:Q!#bP4!%a+-O2S9geQ!s&'4hQ8@Q8BQ8DQ8E!#pY0!#cA6f0O!%_o,!#ph'9hQ!#aR&!&<|-!#a2/3FpPQ8JQ8M!#a%~!#a%3uQ76Q!#rn$1p!#NC$i!#QD=!sC%!#a#L!#64'!&;j7!&;`$UO4S9j!$-Yw!&E<$!&l8'9k!sVBvQ2i!#q;+!#F;$l!#DF5!tZ9!t,D!#<r&!#<=&!t&-!#;cN!#:$-Q10!&<i&>f1!&<w$2!#7s+10!&<v%!#7r$2!#7R/f1!&j6$!#}y5!#6k%!&=>'x!zv%2HxO!}6%9S9!%bz~!%bz~!%bzAO:!#qr1!~G5!%Mf-O2S9neQ!s&'6F!#38$!%EF$g01^1S9o!sg&!#pt$8@Q8CQ8FO3S9pO3S9qeQ9qQ25Q2R!#ml$9rQ9pO2S9sQ31Q9rg01_7S9tQ3Vg01`>S9uQ5?Q2~Q2?Q2}!s/,4X!s8-QQ2}!#QI$vO3O3S9wQ2?Q3lQ6lO1g01aXS9x!%pr'1!sC-Q9xQ5NO1Q2Q!s9'!so%yO3S9zg01b]S9{Q3}Q6oQ7\g01ciS9|Q2>Q4mO2Q8=O5S9}O7S9~Q!u[$:0dQ:0g01dIS:1p,2fxQ3VQ!u?%9wQ9z!sq%Q8=!%Ch$mQ4nQ4oQ4pQ3}!&<0+g01eTS:2Q5FQ3}O1S:3Q2?Q6lQ4u!#6K$!s4,!%gj&!s9-F!s40G!s40H!s40I!s4/4v!s40w!s40x!s40y!s40z!s4'g01f]S:4Q5I!&#:&!#V0$2S:5!sW&5P!s/&!s8+:4Q!&#j$3e!sQ%6!sQ'R!t3,5!uY052!s403!s4+!sb+:4g01geg01hmS:7Q5NQ5PO3Q6g!#\W$6lQ6h!si-7!sw08!s409!s40:!t;,5!um+iY!ud$~O1S:8!uH$EQ5FQ!#^`&1O2!tE+4uQ5=!sx0>!s40?!s40@O!z_$!z\$3!s$aS:9Q2Qg01jaS:!u<$DQ5MO1S:;Q!$GW2!$F0$3!s%~!s%;2!&E[;!s$%S:<!s95=O1!s$AS:!#_=$:?!ua4BQ11Q!s{$4S:@!sE&!$J|81Q:=O1S:AO4S:B!sQ'Z!sQ32E!v\Z!ts$!s$DS:CO4!tB4!#BD%!sB8F!s=9G!s=9H!s=9I!s=84v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!vw952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=%!$T=-!s$YS:D!s3,!t5$bQ7e!s/'hQ2QQ7b!$1S%:EQ2Q!$2#%7bO2O1S:F!sH'Q2?Q6kQ8@Q6lO2S:GQ6n!s4%Q8DQ5NO4S:HQ2?Q!s@0C!&<K+Q2QQ:GO1S:I!t\$9S:JQ6K!#AU%25Q6kg01kgS:KQ2R!%_#$2S:LQ6nQ!s9,Q!s[$O4S:M!&0#$:Lg01m0S:N!#?:+2~!#?=%9}Q!%_r&8Q:MO3dQ30Q25Q3wQ3~O2S:Of6f5f4f3f2Q4gQ9rQ9p!s+$!#C>+f0O3i2~1lpB012~f1Q9~f0O6ONQ3cQ!&W:+1n1S:P!$BT$o6S:QQ:JO1S:Rf0!%Y7$!&Oh&Q4Pf0g020:S:Sg021BQ6og022JO2S:TQ:RO2O2Q4XO3S:UQ!&Mi&pB112|!t9$23MS:V!$7#,:JO4S:WQ!&Xb,Q!&W,0!$5n%g024QS:X!tj$!xQ%Yg025SS:Z!%Z:$Mg026ZS:[!sI%3S:\!&Wd%!#JN$S:]i301RpB0130S:^!&H_%xQ:^!&Jc%xQ:]Q1uQ!v+$Q:Rf1!uw+:UQ!%`\&f3!%'r$ZO3S:_!uZ2Q!uC=1Q:YQ!tc0!tE%!t<+3!t<86!t<-`!t<M4!t<5!t&57!t&-a!t&M5!t&2!u>%!t&29!t&-b!t&M8!t&3!sT@9!sT0!vn&!sT<<!sT1!sL:=!&^:0S:c!&&\&S:d!s[>!%b<&:3O2O1Q!zV+Q2QQ::O1O3!tGB>!tG3e!vU%ef0O1Q:cg027]S:fQ3i!s8$3if1O1Q!%ci%if2O1f1!}k$31Q2>g028;S:gf3f2O2Q!s/$1O2O3S:h!#e/%!#ft$:g!&Xc%!s/$0O2!sh%3if3O1!sA$!#fB&:iQ:h!sB&4O1!t$$!sB&g028ef2!tO%f0!#Rd/!s-%0i312b2!}6$1i322b1!s2$!#\`$^Q!uO4:ipB1131!s+$2!yS$^f0Q3vQ43Q3vQ3}!&[w$:jQ3~!&00&}!&?^':gQ3vQ:j!uO$!sV$~O2O3d!#Ud%CS:k!zl'!su,g029IS:l!s7%O2dO3Q3~O3S:mQ4g!#6~$!s+$!x1-!&f>,f0!x/+S:n!xH+@!s>-O4i331b!uq$3f1Q:jf0O6S:o!sz;Q:j!sc+!sx+?!s</O4S:pg029lS:qQ3xQ4\f@Q6M!z#;@!z#3rQ!%nl,f@Q46O2Q4:O3S:s!sA3<O!&d[$S:t!sA3!&dv&S:u!sA3DO2Q4FO3S:v!sA3HO!&bP$S:w!sA3!&cA&S:x!sA3!&c-&S:yQ4OQ!&`p-B!#4$'!#3},VS:zO2S:{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2Q:kQ:mQ3=Q3wQ:j!xY3!xB-B!xB0!x=+3~f0!&+U%CS;3Q6MQ:sQ;1g02:FS;4!u8,3Q3uQ44Q45Q:l!s2%!z-$S;5Q4OeS;6O2S;7!#;I-:dS;8Q:9Q!sB%9O2O1!$J\$g02;hQ:7!&<A$!%u1$3S;:!%tC&2S;;O1S;<f<Q;6O1S;=!#?6%;<O2S;>O6!v_&;7Q;<O3S;?!{W&;<!u|$1Q3wf0!y+$!uc%S;@g02<nS;A!}0$wQ3oQ3oQ;;Q49!}E'w!#3p&oO2S;B!#h]$Q48Q!&D8&Q1of0!tt+Q49!t,%2KS;C!#g|~!#g|2!t['Q48!t\1S;D!#h'=!sC%!#h'd!#gs-!#z}EQ!s2$!&|?%;EQ9RO3!$#n,RQ;E!#zu'!#e{V!v+,7!#f%$S;F!#ej$of2Q;F!#wC%!#eQ5!'dQ&!&Kl$!t8$9S;!%:e~!%:e~!%:eB;:g02=KS;H!}/-!zu}Q7CQ7Df0Q23!t>%3Hb!'=r0=S;I!u`x!uJ}2!%NKqQ!$,SE!&?TH!$n=$l!&4j+!#oYCQ!$h>'!'C%$uQ!&rg&!sm$!#ns/!%JE'!#}4$!sn%!x4+!wn%!x4~!x4`!$iW@!%{,@9!s;$!$D1$11Q3!&^+$;K!s?&2JQ2P!#UL$!sU-2JQ2K!s:6LO3!sw0:CO2S;L!sH'O!s\$!#VF+!$Cg/!z,+!%|0E!$@-U!$9l%!%#2'!$6$@g02>Y!s?7O5!$jfIt!$jK3S;M!$:\Y3K!s_Du!teMi!#zn+!te%N!t+D!#{9Be!%ak+S;O!$9|Y6}Q69O7!$:b]y!$zrJ;EQ2i!wd,S;P!$8q[!$o291FQ7x!#Nf%;QQ1@!'fF$!'fc%!$3g-S;RQ7AQ1uf6!%d:$2!#|j,Q1?f6O2S;S!$4z$>Q47f5f6!$ov>!s+/!$4i6!%wy0{!#;m&!#>c$f4f:fr!#:i$!#5`$!#5,$!$3np!$nu<5O6O8Q42fA!&<z$;Tf0O6i341ApB2134Q6MQ:tQ;0Q!#I44;!#I4,;!#I4%U!#I4$VO2S;W!#Um+!#I/%!s=$XO2O1Q4=f<Q;VO1S;Y!#H[%4=O2S;Z!#H[+W!#Mg$;[!#H[%4=!#H[/=!#H[+\Q;Z!u=&<O2f0O6S;]!u8-uQ:~!u86?!u8-?!u8&^!u8%_O2S;`!u84!s=$a!u8-_O1S;bQ!u,/`!u,&c!u,,!to/@!to'd!to-vQ:}!to6C!to-C!to&e!to%fO2S;g!to4!s=$h!#M2%g02?=Q:!&Px$!&t+$!$WO+;iO2S;jO1S;kf<Q;fO1S;l!#M/&kO2S;m!uK,gQ;kO3S;n!#M/&k!wR0F!wR,oQ!#M&2jQ4EQ!#Ln';iQ!&j$+Q4E!#Lb+p!#Lb~!#Lb8;i!tP$S;!&0P>;q!#LVS!#CZ=!$38E!$~N&!ws+O3S;rQ5\!$HP%2f!$HK$!#LRFQ!#P{/!sy,Q1nf0!$C5,3!#Bw,!&I&$!sl$9S;s!#3E,!#L-~!#L-~!#L-7jg02@ES;tQ;i!$<s~!$<s51!wP$:=O1S;uQ;i!#9d$;iQ:AO2O2S;!%fY>;v!zNo!#>6O5YQ!%_^/!%Do\;uO2Q2eQ;!'R&+!#?&?r!#K\+!vB$!#K\Q5]Q!%`t$!wB$;u!%:R$!#5d,w!wI&w!wI&!#Kt3!%a#,!#Ku%S;x!yg-!|%W!%:R~!%:R]O2!#>V,DO2S;y!#`g&!#:N%wQ:|!#:N5G!#:N,G!#:N%z!#:N${O2S;|!#:N3!s=$}!#<?$Jf<Q;{O1S;~!#>Q&JO2S<0!#9}+|!#c~$<1!#<J&J!#9}/J!#9}'<2Q<0!u8&H!#<`%<3!u8-xQ:{!u86K!u8-K!u8%<4!u8$<5O2S<6!u83!s=%7!u8,<5O1S<8Q!u,-<6!u,&9!u,,!to/L!to':!to-yQ:z!to6M!to-M!to&;!to%<O2S<=!to4!s=$>!to-<O1S<?!to0=!to&@!to9N!to'!#DE&4OQ4Yf:f1g02AQf1Q2!'LE1!'L#=!'Ki46!s/'!'Kr,!'Ka6Q4WQ30f0O5O2i352Hq!x\$!#J?$VS<B!&Y]2O4i363Hms!u,$!#hh%i374__rc!s:$7!sh$6i384Hinv!s4$8!}0'11!}050!sh$93Hfr!sS$9!sSE:2H!#|h$:!sRC!s+$W!~W+!sL-12[000i3;1e!u-$;i3<5Hacc!uQ%<i3=4Hac!uK%=i3>4Hsok!s4$>i3?3Hfb!s3$?i3@3Hv!s3%@i3A5Hpin!sk%Ai3B4Hsc0!s4$Bi3C3Hs!sx%!th%X!s+$Y!s+$Zf<f0f8f4f3O9!uT$;f0O1Q4dQ4fO1g02B\p,1xf<Q70f4f0O5Q1u!%%I$!$\{%g02D5!%$;$1Q1LO1O2S<Cf<!#NO'!sR$=!#7?$<C!s0$!'O3$!s?$?!s?+@O2!&nh&!&g=+k!$E-$!'IRc?Q2>fAQ2!'IZ2O3Q4nO3!$F2$O4S<DO3S<EQ!'F0&Q5HQ!'En04uQ:;O1S<FO4S<!sM'4sQ2~Q4tQ<F!'El,<H!sE/g02DSg02EEQ1<!&rO$<IQ!sn%JQ5UO3S<KO3S<LO3S<!$VPwg02FM!%,0+<N!+1-%8e!#Se/<O!%z%;!'E5Hf=!&~f$<PQ!'tP$3XfD!s9&QQ1^fG!s3&RQ1WfJ!s3&SQ3GfM!s3&TQ1DQ!'A=%!#RN$!#:|$!#;6$!#;H$!#;`$IpB!%De~!%De|!%7a+5cQ<DQ5EO2!s1'!'A;'<U!'A;2<D!'A;/<EQ<GQ<Lf8!&ycI!|bpB!|bFVQ5JO2!%`I$1!&zsB<VQ<F!&zs<<DQ<!us2HQ<Kf5!vk3<FO2S<WQ!v^8<H!si1JQ5U!%Xa$!sc&IO2Q<W!tI5J!s^0!'C:25iQ!'B5O!'Avy<NQ!}x>!'AlI!}q-Q!}j$Q!}c$Q!}\$Q!}U&m!{5-!}U~!}U~!}U?5sQ!'?X'Q5uQ5wQ5{Q!'8Ma62Q64Q65Q!'76=!x/A!'7<I!x//2;Q63!x/$^Q<S!x5$TQ3GfP!#6k%XQ1DQ6!v^%`!uz-!xB/L!vp-!xB~!xB~!#da'i3!+KJ%49pB213D!'1D'!$a{0!#6NG<VQ5IO2!%@-$!#55F!'1&><D!'1&/<E!'1&~!z%D!&DGJ!#32F!&D-%!#32~!#32~!#32B!#91'5P!#=[+!'-e3<D!'-e$Q!'-`$<E!'-`-O6!',:,<D!#EW&GQ<MO3O4S<YeQ<YQ!'-X%!sz,V!$P-$!'-d7<J!s/'!#Ea&<GQ!'-Z+O3S<Z!'-\1<VQ<ZO4S<[eQ<[Q!'$r4!#?&sC!#?&E\!|s$O1S<]!'&;1!s72Q!tq&<\!wQ$O1S<^!'&C1!sX2UQ!sH2W!si-EO!'%}2Y!sD,!'&C=<\Q!'&;><_eQ<_eQ6jQ<\!vj$6oO3S<`eQ<`Q6MQ!'#=$!&~{$!&~p$!&~V+!'vh,DO2S<aQ1>fD!'vh$<bO2S<c!&~{$<dO2S<!s=$fO2S<g!'#$~!#3TC!'#-J!#3TF!&yj%!#3T~!#3T~!#3TAS<h!#8;~!#8;9!&yvI!#8;G8!uE-!we~!we~!we>!&t+'<gQ!&t+~!|]B!&t2I!wvH=!uV-!#=3~!#=3~!#=3<!|Z~!|Z:!&qAI!wbH@Q!&kB=ip!&kB3!}+~!}+~!}+KuQ<fQ!&kH~!}+B!&kNI!xHHE!uV-!}+~!}+~!}+~!}+V!#Kum!&i>1n!$Et/!|p~!|p~!|pKwQ<eQ!&iA~!x4B!&iGI!|pHG!uV-!|p~!|p~!|p~!|pU!&gpJ!wbHJ!uB-!|Z~!|Z~!|ZD24Q<dQ!&d]~!#:LA!&dcI!wvHK!uV-!|Z~!|Z~!|Z~!|ZU!&dJJ!wbHL!uB-!|Z~!|Z~!|ZD<c!&n9%<aQ<b!|Z~!|Z;0Q1?fVO2!|a?!sJ$[!sJ%!x+M!$cZ%1>feQ3eO2fefa!$c[/!}'~!}'~!}'~!}'[1>fV!w%%!x3>>f[!sJ+!x3K!&{_~!&{_=!&_m$eO2S<i!$YP&<j!$Bz,<j!&{ZT3fO2Q4_!$Wx3!,?z$Q1?f!zb~!zb~!zbX!&nn1!&np0Q7!$3jrD!#j&Ek!&p+$<!&_N%<l!&p+9<k!&p+$<m!sO&m!&p+9<k!&p+$<!&6a%<n!&p+9<k!&p+$<o!sO&o!&p+9<k!&p+$<p!sO&p!$_J-!sO1:;O2S<q!sO&q!+_w'!#jT/S<reQ<reQ7TQ<kQ!%Am$!&p6'!&o}'!%Kn'!&o['!%KU4:;Q3eO4S<s!%BE1S<tO2S<ueQ<uQ7^Q7_!xKrE!xKD!&pd$<veQ<vQ6M!&oi-!tXpF!y}FwQ7fO4S<xQ!&qB/<wQ7iO4S<y!&pv'7kQ!&pEy!#7s?!&pKJ!#<rGqQ!&lp,n!#50i!&bm~!&bmc!wwl!$ub:!x'A!&kbI!x'+7uQ2;!x1$!$-E2Q!$->$7{Q7|f0Q!&g~$q!x10!$-Sb!&g~~!&g~ip!$-H%!#6]+!$,v%w!+W[$<z!&uS%!%m,$Q<z!&h?/Q7~!~9$!&h:+Q81!&[},<wQ!&gg&!s1%!&[o3<xeQ6MQ!~v$!$:s,!&gH-!#u-m!z3X!&gNJ!z3M!&b}%!$5K~!$5K~!$5KMp!yv'!&c'9!z+,IO2S<{!&N/%!z+'{Q!&c>7<w!&c>09!z12:!z1,!&bz5<y!&bz&Q!&bu+<wQ8=O4S<|eQ<|!%}e&!&b6?Q!&b1>!#<goL!#<gC!&cG2!xf$!&cBL<}!%so$!&#c'Q8HQ!&al:!&aay!}:A!&aRI!#=LF8!#XF~!#XF~!#XFGS<~Q8OQ8SQ8UQ8VQ8XQ8ZQ8\Q8]Q8_Q!&]#2aQ8cQ8dQ8fQ8gQ8hQ8iQ8jQ8kQ!&ZE2mQ8oQ8pQ8qQ8rQ8sQ8tQ8uQ8vQ!&WnB!&Vt?!&Uz+Q9!&:4$4Q95Q96Q!&TRu!&TUE!%674!&RU&!&RJ'!&R6+D!%5r+!&Ts'OQ!&SY+!&S[@}O2!s71|!s73{!s7+!tB,BO3Q!&SDX!&S:$!'pE-!s=%Hf5!&R_%;O2!&S,0!&S3/;Q9GO4f3Q!&Rv_9Y!#WKA!&O|$>O2S=0!&MF~!&MF4!&P|,Q9SQ=0!&I~d9UQ!&G~0!tp:!&N@~!vo%BO2S=1!$v1'!&I~8?O6O!&N:~!&N:3ZQ=1!w+O!t#@!&Se$W!%>9H!&XLXW!&XL2=2!y0[X!t9D2iQ!#`0'!yZF!&O}t@!x}0!&M}4!&N'X!s+$c!s+$d!s+$e!s+$f!s+$g!s+$hi3E5__x1!%c3$E!s;$!%<q&B012ii3F4__p!%[I$F!#80P1uf;Q92!&L9,Q!&MD$9a!&Lk-Q!&Kj$>O2Q!&Lu-=O2S=!&j~$!&Lx09cf?!sd/>f>f=!%dG&f!&p<$!&N}'!sv,!$nL$f?!,>S,10f=!s>,1of=f>O!#^I'=3fHO!&MN,;!&MA$=4Q1of<!s3&5!#Gl'=5!&MN0!sN$Q1nf=f;O!&MNf!s+5!&M`_3EpB!&Mf2!s>$F!$:/$9fQ1>fQQ1BO2!&Ml$XfQfvp!&MnFfffjfrp!&Mt+!#BJ$!&Mtq!s+$j!s+$!,Q9$!%x[$m!#UvG!+u\$o!#UvG!--p$q!s+$!&Ki$!%61$!&M&%!s+$u!s+$v!s+$w!s+$!%,R$y!s+$z!tz-{!s+$!&LS%!s+$!&LMP!#LlyG!#bUD=6!$l\8O2S=7eQ!s&'!#O<$<}!&M{3!&MMN<~!#Lm~!#Lm8!&M@J!#LmF9!$j^~!$j^~!$j^G!&GzE!ze+=6!$ds8O2S=8eQ!s&'!&H7$<}!$^u$!&'r+=6!&EG$=9eQ=9Q!&Gi&Q9t!&,2/2!&G_0!s//!&GU$O3S=:Q!&G:0<FO1Q9yO3S=;Q!&F~'<tQ!&Fy$!|bdH!|b7!&Gu%O7!uN&<dQ=<Q!&Gj3=:Q=;!t]&!&Gj%!t^dI!t^7S==!&Hi8Q:2Q:3Q:9Q!%}{%Q2DQ:;O1Q!#ql$!&?G'!&?14!&>p4<sQ!&4d-O3Q:EQ!&480:GQ!&3t7<FO4Q!&3g'=>Q<Z!y2&25Q!&3R3!sF$O4S=!,<S%:LQ!&3M1!vx%!x]5==!&LX&=@Q!&3i+=?!&3i%!&3^E!#78oJ!#78EA!,<a'~f1!{z3!u_%=@O7!&514Q:PQ=AQ:QQ=>O1S=B!&5#7Q:SQ:TQ=!&j5$4XO3S=C!&4k1S=D!sv$!&4i'=AQ=>!&+8<!&4f&=AQ:X!tL&EO!&,+%=A!si$:[!s?&FO3!&4W/pB0130!&4L'!uA+!w@qK!w@FGQ!vR,!ux4G!uxIGQ!up-G!sa%!uh9!&7''!uewM!ueFH!ue?H!ueIH!ue/H!ue9!uWxN!uWFIQ=B!&:r,=CQ!&:^5!ui,I!ui@1!ui'I!ui/I!ui7!&;-+!uipP!$$^D=B!&<D,=CQ!&<05V!$$qxQ!wVFJ!w#@4!w#'J!w#/J!w#8!uW,a!uW~!uW0R!uWFK!uW@5!uW'K!uW/K!uW5!&?F'=CQ!&?25!uWzU!uWFL!uW@8!uW'L!uW/L!uW6!u=~V!u=FM!u=@9!u='M!u=/M!u=3!~D&!u=zX!~KF!u:><!$~9wY!vzFN!vS/N!vS4!&E%E!u%pZ!u%FO!&FB,=O!u%$!&FB3!&Es2!&<#%:oQ:pQ!&?l0:rQ;2Q!&;R,!%Ui%!&:z+!uXp]!uXFPQ!&<'%;<Q;=Q;>O6Q!&;7-;@Q!&:t7!&:`-!&:>y!#Tm?!&:&J!#TmF;!$b<~!$b<~!$b<H;:Q!&7<~!&7<$!ws%!&6qx!u>&!u,~J!u,~!u,k!$6#F!#kv8!&3|6!&3l'99!&3l699!&3l499!&3l-!&3a'9:!&3aG!+mC12Q2X!+m2P!&1yD!&0\D!#s`_y!#s6D!&17[72!&17b!#st88!#st/!&0z-O!'y8bB!'Al<;QQ;R!#qZ%5!#qZ4;S!'AN$0f5Q3UO2!'B2'5!&1738!'A2$!&14%7f8!&14J!s+/!'zDC!#ow$!&1L&Q1>f!$Qt$fq!#61&!&1X%5f;fefmfu!#9k$!#oV$!-Zb$!&1\~!&1\,p!$=T$!&1b$!&1X$!s9$!&1S3!&1$'=PQ!&0u'Q;Y!&-\$;[Q!&/z:!&/O'=PQ!&/D'Q!&/=&;cQ!&-j:!&-?'=PQ!&-4%;kQ;lQ;mO6Q!&,C-!&,,F!&+oy!#?;@!&+gI!#?;Gs!x'-!#?;~!#?;~!#?;=jQ!&&I|!wkA!&&+I!wkHx!uK-!wkW!$P^~!$P^c!%~8%!%~->!%}['=PQ!%}P'Q;~!%yF$<1Q!%|U:!%|&'=PQ!%{w'Q!%{p&<9Q!%{E:!%zr'=PQ!%zg'Q!%z`&<@Q!%z5'!%xP6!sA$!%xI%!s2$!%xA%p!%x9Gp!%x2Gp!%x+g!tl$!x3$3!xE$3!xW$3>!s+$?!s+$@!s+$!ue%B!s+$Ci3G3Hs!#g-$Gi3H3Hs!$0}$H!ycBCi3I3Hk!tk$3If0O1!$Jz%b01021113;1112^!sS$b!u3$!%xO%!u97!u_4Z!sLHU!v,Ci3J3P2!yi%J!#lE/!&la:3og02G>S=QO1!#YC$!&lk-0Q3oQ!sA0!-Si,Q42f0Q;5!&l0%!s>3UO!-Qb7;^!s>:e!&l#%!s>3zO!-O|7<4!s>:;!s>'!#q30!&%b$<4!s/&!&+O%R!&+O,R!&q;$!sO&;!s/&;^!sX1T!sX-T!sX/;!&'1&;z!s/'e!s/'5!&'$7!#rd%!#ra0!-O43!{o%O2ei3K3P!/0c$3Ki3L2P!xd%Li3M2Rx!s2$M!s+%i3N4Hb!#E?$3No").
Qed.

  (** old bits >= 24: on past the loop to the check *)
  Lemma ist_step_e : 24 <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ist_H) M s6a_rom) (mkst R' (zw ist_X) M s6a_rom)
      /\ getr R' 20 = zw (hold + b * 2 ^ bits) /\ getr R' 19 = zw (bits + 8) /\ getr R' 14 = zw (bits + 8)
      /\ getr R' 27 = zw (have - 1) /\ getr R' 26 = zw (x + 1) /\ getr R' 11 = zw (x + 1) /\ getr R' 13 = zw (x + 1)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hb24. pre. unfold ist_H, ist_X.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - symexF s6a_segs istX_C 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256)]
        NoRegions [x; hold; bits; have; b] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xaec))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STSTE0" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STE0" T end; fail]|].
      post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      symexF s6a_segs istX_C 30%nat [true; true; true; false] [RVal (EVar 37%nat); RVal (EVar 36%nat)]
        [(11, EVar 32%nat); (13, EVar 32%nat); (14, EVar 34%nat); (26, EVar 32%nat); (19, EVar 34%nat);
         (27, EVar 35%nat); (20, EVar 33%nat); (21, ELit 2147450880)]
        [(32%nat, 2^47); (33%nat, 2^31); (34%nat, 32); (35%nat, 2^31); (36%nat, 256); (37%nat, 8)]
        NoRegions [x; hold; bits; have; b; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0xaec))) M s6a_rom) R' HR Hfr Hms.
      all: try exact Rk. all: try sh_sep. all: try side. all: try symexF_acc.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-STSTE1" G end.
      exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-STE1" T end; fail]|].
      post HR Hfr.
  Qed.
End Trip.
End FXG.
