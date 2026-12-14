(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_divtf3_round.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 223 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzFP.SF Require Import F_f128_mul_core1 F_f128_mul F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_multf3_core F_multf3_tail F_divtf3 F_divtf3_core F_divtf3_wide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_divtf3_round () := KReplay.lz_vm "##iII45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzFP3Lib3Mem7mem_inv!t&s5Image5psegs!t&tFrame5munchK!vpA2!w8=prod!z'/!sF81C56Stdlib6ZArith6BinInt1Z3subC!{3@;bv_unsigned!{:>Z!zm/!u;81!v_zwmono!t&y3stk!vY=ad!v/A3!tcs4Step8rw_cellsC;!t+h7PlainE0!t4$1P>F_divtf3_round7saved12!u|<2le!z[25Logic2eq!~Iq4Spec9SoftFloat5mk128!wc=lor!tL~6INF_HI!xm@!{Vt7ZBridge7zr_word!w>83and00!wu>t!vR=powC!sz78eq_ind_rC9!uHh6Common8PropExec6v_addi!#:h@3Sem2w0!#4[@9bv_!#4Y&!#=8B1!sqADZ_to_bv_obligation_!sYB7!sY&K!{w;1!~pxD!#7E&_!u%'add!t8s6MState6w0_lit!wqE5alu64K!sN@5Instr5aluop01!#@WH4sext!zFz8alu!zH%!v[r8StepFast;sf_evt_step!#7fx8!#7f&;!#7m%post!#;dymkRK!#D[B2!wrz7seg_rom!yxHinstr08!{zz2MSK!zzItree02!sSO1!w#D!|F<?!s<2>!t,$!sE+:fetch!#9?6!#C?,bool!#E4>!sF$2!tPZ8is_ecallI!x2M0!#3+ADecodeC:d!s-$_any!~&|8sf_congTK!uuY>machine_result01I!snY=!sn'state00!}#z5v_lui!#>{;6shiftl!#=5Dconca!#7hz5b_lui!~rN1!#@a|slli!#B,76!#B,$!#;bM!#U;I4z!#;b~lu!uI$!v{N9!tZz4v_or!v]N!tV{6alu!tXK!v0%:!sRN3!#4h~_cong!#FMA6!#Dxx!tU+7sf_btgtC<!#A?v!#R#14Walk4Lepi!#O}}4lo64!vNuFModelF:lo64_!#RV$!#Piy6zr_litK!#Ph;1!#5$75proj!#\S=leb!#?&A!sc=6leb_le!t'>tb!sc>tb_lt!vM~_!#Vg~at4hi!yh~:hi!yh'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac flia ::= flia_fast.
Local Ltac unfold_sf_in H ::= unfold_sf_in_recast H.
Local Ltac blia ::= blia_fast.
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

Definition saved12 (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) (j : list byte) : list cell :=
  [CB 8 j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Definition DRr (signHi absHi absLo r3Hi r3Lo bHi bLo gt1 : Z) : Z :=
  let abs1Lo := add64 absLo gt1 in
  let b2Hi := shl64 bHi 1 in
  let ca := b2z (Z.ltb abs1Lo absLo) in
  let b3Hi0 := mulhu bLo 3 in
  let abs1Hi := add64 absHi ca in
  let b3Hi1 := add64 b3Hi0 bHi in
  let b3Hi := add64 b3Hi1 b2Hi in
  let ltInf1 := b2z (Z.ltb abs1Hi INF_HI) in
  let gt3 := b2z (if Z.eqb r3Hi b3Hi then Z.ltb (add64 (shl64 bLo 1) bLo) r3Lo else Z.ltb b3Hi r3Hi) in
  let inc2 := Z.land ltInf1 gt3 in
  let b5Hi0 := mulhu bLo 5 in
  let b5Hi1 := add64 b5Hi0 bHi in
  let b4Hi := shl64 bHi 2 in
  let abs2Lo := add64 abs1Lo inc2 in
  let cb := b2z (Z.ltb abs2Lo abs1Lo) in
  let abs2Hi := add64 abs1Hi cb in
  let b5Hi := add64 b5Hi1 b4Hi in
  let ltInf2 := b2z (Z.ltb abs2Hi INF_HI) in
  let gt5 := b2z (if Z.eqb r3Hi b5Hi then Z.ltb (add64 (shl64 bLo 2) bLo) r3Lo else Z.ltb b5Hi r3Hi) in
  let inc3 := Z.land ltInf2 gt5 in
  let resLo := add64 abs2Lo inc3 in
  let cc := b2z (Z.ltb resLo abs2Lo) in
  let resHi := Z.lor (add64 abs2Hi cc) signHi in
  mk128 resHi resLo.

Lemma div_round_DRr : forall s aH aL rH rL bH bL,
  div_round s aH aL rH rL bH bL =
  let odd := Z.land aL 1 in
  let r3Lo := add64 odd rL in
  let rc := b2z (Z.ltb r3Lo odd) in
  let r3Hi := add64 rH rc in
  DRr s aH aL r3Hi r3Lo bH bL (b2z (if Z.eqb r3Hi bH then Z.ltb bL r3Lo else Z.ltb bH r3Hi)).
Proof. reflexivity. Qed.

Lemma subw_amt : forall wE, -2^30 < wE < 2^30 ->
  bv_swrap 32 (1 - Z.land wE 18446744073709551615) = 1 - wE.
Proof.
  intros. rewrite land_W64. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  Z.div_mod_to_equations. lia.
Qed.

Section IfLemmas.
  Context {T : Type}.
  Lemma if_ltb_t x y (A B : T) : x < y -> (if x <? y then A else B) = A.   Proof. intro; now rewrite (proj2 (Z.ltb_lt x y)). Qed.
  Lemma if_ltb_f x y (A B : T) : y <= x -> (if x <? y then A else B) = B.  Proof. intro; now rewrite (proj2 (Z.ltb_ge x y)). Qed.
  Lemma if_leb_t x y (A B : T) : x <= y -> (if x <=? y then A else B) = A. Proof. intro; now rewrite (proj2 (Z.leb_le x y)). Qed.
  Lemma if_leb_f x y (A B : T) : y < x -> (if x <=? y then A else B) = B.  Proof. intro; now rewrite (proj2 (Z.leb_gt x y)). Qed.
  Lemma if_eqb_t x y (A B : T) : x = y -> (if x =? y then A else B) = A.   Proof. intro; now rewrite (proj2 (Z.eqb_eq x y)). Qed.
  Lemma if_eqb_f x y (A B : T) : x <> y -> (if x =? y then A else B) = B.  Proof. intro; now rewrite (proj2 (Z.eqb_neq x y)). Qed.
  Lemma if_nltb_t x y (A B : T) : x < y -> (if negb (x <? y) then A else B) = B.   Proof. intro; now rewrite (proj2 (Z.ltb_lt x y)). Qed.
  Lemma if_nltb_f x y (A B : T) : y <= x -> (if negb (x <? y) then A else B) = A.  Proof. intro; now rewrite (proj2 (Z.ltb_ge x y)). Qed.
  Lemma if_nleb_t x y (A B : T) : x <= y -> (if negb (x <=? y) then A else B) = B. Proof. intro; now rewrite (proj2 (Z.leb_le x y)). Qed.
  Lemma if_nleb_f x y (A B : T) : y < x -> (if negb (x <=? y) then A else B) = A.  Proof. intro; now rewrite (proj2 (Z.leb_gt x y)). Qed.
  Lemma if_neqb_t x y (A B : T) : x = y -> (if negb (x =? y) then A else B) = B.   Proof. intro; now rewrite (proj2 (Z.eqb_eq x y)). Qed.
  Lemma if_neqb_f x y (A B : T) : x <> y -> (if negb (x =? y) then A else B) = A.  Proof. intro; now rewrite (proj2 (Z.eqb_neq x y)). Qed.
End IfLemmas.
Ltac decide_ifs ::=
  repeat (match goal with
  | |- context [if (?x <? ?y) then ?A else ?B] => first [rewrite (if_ltb_t x y A B) by lia | rewrite (if_ltb_f x y A B) by lia]
  | |- context [if negb (?x <? ?y) then ?A else ?B] => first [rewrite (if_nltb_t x y A B) by lia | rewrite (if_nltb_f x y A B) by lia]
  | |- context [if (?x <=? ?y) then ?A else ?B] => first [rewrite (if_leb_t x y A B) by lia | rewrite (if_leb_f x y A B) by lia]
  | |- context [if negb (?x <=? ?y) then ?A else ?B] => first [rewrite (if_nleb_t x y A B) by lia | rewrite (if_nleb_f x y A B) by lia]
  | |- context [if (?x =? ?y) then ?A else ?B] => first [rewrite (if_eqb_t x y A B) by lia | rewrite (if_eqb_f x y A B) by lia]
  | |- context [if negb (?x =? ?y) then ?A else ?B] => first [rewrite (if_neqb_t x y A B) by lia | rewrite (if_neqb_f x y A B) by lia]
  end).

Section Walk.
  Variables (sp sgw w6 : word).
  Notation spw := (Z_to_bv 64 (bv_unsigned sp + -112)).
  Notation sgn := (bv_unsigned sgw).
  Notation bLo := (bv_unsigned w6).

  Ltac hyp :=
    match goal with
    | H : mem_inv _ ?m |- mem_inv _ ?m => exact H
    | H : munch ?W ?m ?m' |- munch ?W ?m ?m' => exact H
    | H : wmono _ ?m ?m' |- wmono _ ?m ?m' => exact H
    | H : stk _ ?m ?lo ?hi |- stk _ ?m ?lo ?hi => exact H
    | H : rw_cells _ ?m ?A _ |- rw_cells _ ?m ?A _ => exact H
    | H : (?a <= ?b)%Z |- (?a <= ?b)%Z => exact H
    | H : (?a <= ?x < ?b)%Z |- (?a <= ?x < ?b)%Z => exact H
    | |- (_ <= _ <= _)%Z => lia
    | |- (0 <= _ < _)%Z => first [zrange2 | lia]
    end.
  Ltac join L := eapply L; try hyp.
  Ltac exact_HR :=
    lazymatch goal with |- ?g =>
      match goal with
      | HR : ?t |- _ => constr_eq t g; exact HR
      | HR : @eq Z ?r ?t |- _ => fail 0 "exact_HR: goal" g "but HR:" r "=" t
      end
    end.

  Lemma Lepi : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w0 w1
      y1 y5 y6 y7 y8 y9 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) fc (m m1 : word -> option byte) j R,
    mem_inv psegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
    stk psegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells psegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    Z_to_bv 64 (lo64 R) = w0 -> Z_to_bv 64 (hi64 R) = w1 ->
    evt psegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 w0 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0x2b584) fc None m1 (seg_rom psegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO H0 H1. unfold saved12 in FR.
    pose_word_ranges.
    do 15 zstep.
    release_frame FR ST (bv_unsigned sp).
    rewrite <- H0, <- H1. finish.
  Qed.

  Lemma Lzero : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w1
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) fc (m m1 : word -> option byte) j R,
    mem_inv psegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
    stk psegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells psegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (bv_unsigned w1) 0 ->
    evt psegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0x2b34c) fc None m1 (seg_rom psegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO HR.
    pose_word_ranges.
    do 2 zstep. join Lepi; subst R; rewrite ?lo64_mk128, ?hi64_mk128 by zrange; [reflexivity | apply Z_to_bv_bv_unsigned].
  Qed.

  Lemma Linf : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) fc (m m1 : word -> option byte) j R,
    mem_inv psegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
    stk psegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells psegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (Z.lor sgn INF_HI) 0 ->
    evt psegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 sgw y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0x2b28c) fc None m1 (seg_rom psegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#$7]p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%~!s%Bg002;Q!u:$2gS1:!u1$!u%&;O1S1<Q19O2Q10Q11Q!u0%=O1S1>!sc%3LS1?!sD'!uU&@O1pB1!vB$AQ1Ag003nQ1@O1g004NS1Bg004lg006HS1Cf2O2g007dg009@g009`S1DQ1BQ1BO2S1Eg00:@S1F!s9%g00:`g00;=S1GQ18p,2spO2S1Hg00;gS1I!wM1:!s%$!uH&JO1!s$%S1KO1O2S1LQ1HO4g00<EQ1EO1O3f4f3O3g00<eQ1Cf5f4!s4$>A!s4$Q1Lg00?[S1MQ!tA$@8Q!sr'N!so$@VQ1Cf6Q1Ng00B4fUfVfWfXfYfZf[f\f]f^f_f`fcf5O>!sX$CaS1OQ!u/3!s%%7!u$'!s$%Q1H!vL$D=S1PQ1Bf6g00DWS1Qg00F8S1RQ!v4&3sgwO2S1Sg00FU!s[$H7S1TO2S1U!uH$HUS1V!v]%1g00J5S1WQ1OQ1T!t4'JPS1X!u]%Jl!to'!vi$!s3$7!um%YO2O2S1ZeQ1ZQ1V!tI&1Q!st,SO2Q1XQ1SQ!sS'[eQ1[g00KIS1\!y`%KgS1]g00MES1^g00MjS1_!ym$!x7+!x4&`O1S1aO1S1bg00NRS1cQ1bQ1Tg00O5S1d!s4%O2O3S1eO2S1fO2!{U$PQ19f0g00OhS1gQ18!sM$S1hO3i201bpB0120S1iQ!td$Q1h!s]+Q1]f0Q!sp%hO3!sP%!sM'!sq%M!uc$fO2O2Q1ig00PNS1j!sn%O2S1k!sp'h!si$e!s^-G!s/$hO2!sf&g00Ph!su+6!tQ+!sb$!tR'eQ!vG$RRO6g00T0S1lg00TXS1m!s@%UDS1n!v'$8Q1eO3O3S1og00UoQ1^!s>$eO3!t+,o!uf%e!y4$WOS1pQ1Cg00Y4S1qfi!yA$fhfgfffefdfcfbfaf`f_f^f]f\f[f?f>f:f=ODg00Z_fZ!uW'NO2S1r!sa$YfXfWfVfUfT!y?%fSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@OOf?!sv'I!~;1!~J/2!s8-!sD+;O1S1sO1S1t!yX%u!|b/S1v!|s02S1wf>g00\9Q19O1S1xf<g00\[S1yQ1CO1Q1cQ1=!tV$:!t>1!s/%!t9$z!s{01S1{Q1d!s]${!zX%|g00^:Q1m!su$<!su$!s`$}!sO$<Q1}O2O3!sD'T!s<'!{?$Q1eO4S1~!s\$4O1S20g00^fS21g00`@S2!{X$!s+@g00`m!uY%23g00aZS24Q19f@O2Q23O4Q!s5%PO2S25!s8/WO2S26!sr'3!s<&H!s]&S27!sP+hO2S28!tJ1!sV'L!sV+9!s8%!#4d'2:!sR3D!sR+;O4!t++ZO2S2<!uV7!s^'N!s^+=!s8&UO2S2>!sN3F!sN+?!t++YO2S2@!s~9J!sV+A!s8&RO2S2B!sN3B!sN+CO4S2D!u3$1x!w_=!s_'O!s_+E!s8&VO2S2F!sN3G!sN+GO4S2H!s=&gO2!s~9K!sV+I!s8&SO2S2J!sN3C!sN+KO4S2L!v4'Q1rO2S2M!u2?M!sb+N!s['!xv$O!sO3E!sO+P!w<+XO2S2Q!t#9I!sV+R!s8&QO2S2S!sN3A!sN+TO4!s$%!#3D5!}l+vO1S2UO1S2V!~d-2Wf>Q1xf<Q!~U&O7Q1jQ1?Q1>O1S2X!t;$>Q1|O2S2YO2Q1PQ2Xg00b<S2ZQ1CQ1wO2Q2YO3dQ1jg00c>S2[g00c^S2\O2S2]!sZ$[g00d>S2^Q1|O1Q2\!sW%!t9$Dg00e>S2_!#AE$2`O1S2aQ24Q2`Q1FQ!s?$Q1~Q20O4O2S2b!tW&ag00ejS2c!s{&bO3dg00f[S2dQ!#D&&h=S2eg00iES2fQ21!zV=!s+%TQ2S!~g&QQ2R!w{+iO2S2g!sL'NQ2:Q2P!}_-[O2S2h!sF'HQ2<Q2LO4O4S2i!{uC!#4$$S2jQ26Q27O4S2kQ!#3Z+!#3B%fTO2S2lQ2;O4S2mO4S2nQ!ze3!~b'0O2S2oQ2?O4S2pQ2@Q!}P%O4f@Q2Wf?Q1xf=!xf,O2i211tpB0121!#;o$f0O5Q!#@J&jLg00kiS2qQ!#@B%zO1S2rQ1cQ2r!#8w,!s%AJ!#9%0!#93,2sO1S2tQ1dQ2rQ2tO2O3S2uO2!t&$aO1S2vO2O1S2wQ!#@w+!{X:!s%:!t2%x!tP;yO1S2zO2S2{!#A5+j!vu${!z1%!s1$Q2{O3e!s5'w!s5'nQ1=Q18g00lIQ1=!v4$bQ2u!tq$!#C4%5O3S2|g00m1Q2uO1!#@$'2|Q2{!#@$$Q1p!|g$qfj!#?v$i!#?x=@f?f;f>OD!xn'!z&/!y48O!y&$!y#'S2}!y&;!#>A3!#?b'!#?w1:Q!vq,S2~!vv430!#>U%30!xC$31g00nN!#>4%2v!#>4&IQ!sc$2O3Q2uO2S32Q20!}h-!|U5!|36!wq$S33Q!#<4&MQ!uY+!#B:4!#5d/34!{|4Q1jQ!#5\'3!sK$5!#5\&Q!#5W$2WO2Q35O3dQ!#5B&Q2^Q31!#5=-!#4}4!uS$O4O2S36!#4}&Q2c!s^%36!su$!#4s%Q2eQ!#4iGCQ2B!#4i%@Q2A!#4I'jO2S37!xr-:!xr$!sF+\O2S38!vs-hQ2mO4O4S39!#4iB!#6&$S3:!#6,&S3;Q!#5~/o!#5~'!zK2E!zK$GO4!#6&&S3<!wp$AQ3!wu$xf>!#4O-!#4J%!|9$!#4J/o:!|K$GQ11Q1`O1S3=Q1cQ3=!#Gn04!zN'>O1S3?Q1dQ3=Q3?!zS%@O2O2S3AQ!#3cZ!s%k2y!|P3!s$]S3BO2S3C!#4}/BQ2z!#4}%BQ2z!#NY%!|F%DO3S3EdQ3Eg010XS3F!sK'B!#MZ&!v2$2qf0!vY%2Q3CO3i221z!t2$2!#61%3C!#61'3C!sJ$eQ3Df0O6i232H1pB2123!sH'A!sH&1lg0114S3GQ2{g011`!x5$8Q3@O3O3S3Hg012KQ2{Q!wx$!#6>&3HQ3C!#6>2k!#6>$j!#6@=Af@f<f?!#6>'!{W5!{5233!{5-!zn=!#MVB!s5+:!s>?3>!x9/I!xL5!#<=3S3K!#6k&K!{>%Lg013kQ3G!#6n5!sf$!#N?+!sA0I!sA&3@O4S3M!#71/!vDD!#71$3CO2S3N!vO7!|h6:Q2UO1S3O!uD+2S3P!~f4!#790LO2S3Q!#79134O2Q3Q!#793L!#79AM!#79'R!#79/LO1Q3R!#79WKQ2J!#79%<Q2IO4S3S!#6t%kO2S3T!#5c,:Q2G!#7<,]O2S3U!v~,!#7H+NQ2>!vs$S3VO4S3WO4S3X!#7PB!#8i0S3YQ37Q2p!#7?5jQ2OQ!#R@$!#8X$S3Z!w~$BQ3PfAQ1xf?!#7?5!}:$!#7?-14W!#RN$!xx&[Q!#6Z4RQ1SQ!#4T$\O2S3]!#4Y13B!#4Y'3B!#4Y%!st%^O3S3_dQ3_Q!#4T$3B!#4T2!t+$f0!#4T$!t$'!#4O'!w#$`!#3G&]!sH$eQ3^f0O6!#4L0[!sB&1lg0163S3a!uN,3S3bg016_!ua-!#4E+bQ3]!#4E2l!#4E$k!#4G=BfAf=f@ODS3c!xp'!xO4!x0&!s8%=Q3N!#=l'MQ3ZO4S3d!wz9!#4K<:!#4E9!#I9-!s>+a!#3}-e!#484f!s95g!#4K&g!#4K$hg018=Q3a!#[g,:!#]d$3iO1S3j!#4@,f!#4[/!sA0e!#4v82vO2O3O4S3k!#Dy0!vd/SQ!}<04!y2,l!}G'3UQ3W!#W|$3dO4S3mfB!#D|5!#4i+S3nO2S3o!|;4!#4l0hO2S3p!#4l2PO2Q3p!#4l3h!#4lAk!#4l'q!#4l/hO1Q3q!#4lW;Q2l!#3<%hQ29O4S3r!#4L%lO2S3s!#38,oQ27!#4l,^O2S3t!zh-U!zh,2F!zh&S3u!#[rD!#6>0!ws03N!#61'!#4q03:Q2O!#Tl$38Q3V!t;%vO4fCQ3ofBQ1xf@!#4q6bQ3]!#4q$!}d$3cQ!xZ$!x84!#M36!#M67!s%J!sb'3i!|?1w!|R3!sC/!#R#3S3y!|o'y!|o%zg018i!#e73IQ!sc$!|A'1Q1tO1S3{!s@$wO1S3|Q1dQ3{Q3|!so%}O2S3~!|T&!{f:!uH3!v/+uO!u:;40O2S41!|6BzO2S42!|63oO2Q42!|64z!|6B!#\6'43!|60zO1Q43O3dg019U!|5B3rQ!{d/3l!{d'3tQ!{;'!z-%f0!z,6i241y!z2$4g01;7Q18Q3oQ1nQ3{!s2$}O3O3Q41g01;\Q3nQ40!wT$}!#;]%40O2O5O4g01==fl!#9C>Q1hQ3]!#n~%ZfYfXQ3CfUfT!#nVJf?f>f=f<f;f:f9f8f7Q1\Q1BQ1U!#<_1g01>lS44f0O1!#qx%i251R!u`$5!s\'T!s\2f!xr$5!#s{+2Q1kQ44Q1QQ3\!#tn$46O1g01@L!s8%g01B0S47!s1%COS48!#w0&!sT$9Q1X!s4$YO2S4:g01CjS4;!y<%g01DES4<!sU'g01DbS4=O3S4>Q49!#}p$Q49Q4>!s2%g01EBS4?!sX'!yp$[Q4=O2S4@O4Q!t%-EbS4A!tJ'Q!s|%BQ4:!s|':Q4B!s|+F?S4C!sS,@O4!zX%Dg01F_!#AQ$!#yg-47Q3BQ!uc+3BO2S4EQ1X!sN$!uc$F!t[+Q!uY%3B!tV+GQ4E!tV'EQ4G!s2'?!sN,!uD/Q4A!s~'!sg&HQ4F!s['FQ4H!s2'C!sN,!u:&O4S4IO4!#vy+gQ18!xC$U!y2+ef=f6O6!yd>H>S4J!yd&!#CG'!y_'3\!sW,45!#Cg-3`Q4JQ!yJ&I^!yJ%Q4DQ!ta7J!ta'3]!ta+OiOBOBi263sfEpB2126OB!s-9i272H0!s2$7i281H!s1$8i292H!{_%9i2:4SPLO!s4$:i2;2F!s@%;i2<2ST!s2$<i2=2WM!s2$=i2>2MU!s2$>i2?2MI!s2$?!uv%i2@1j!s1$@i2A2m1!s2$Ai2B1m!s1$Bi2C2fc!s2$Ci2D1F!s1$Di2E3y3!sU%Ei2F3y30!s3$Fi2G3y29!s3$Gi2H3y28!s3$Hi2I3y27!s3$Ii2J3y26!s3$Ji2K3y25!s3$Ki2L3y24!s3$Li2M3y2!wT%Mi2N3y2!#<P$Ni2O3y2!tP%Oi2P3y2!tP%Pi2Q3y1!tP%Qi2R3y1!tP%Ri2S3y1!tP%Si2T3y1!tP%Ti2U3y1!tP%Ui2V3y1!tP%Vi2W3y1!tP%Wi2X3y1!tP%Xi2Y3y1!tC%Yi2Z2y!tB%Zi2[2y!tA%[i2\2y!t@%\i2]2y!t?%]i2^2y!t>%^i2_2y!u@%_i2`3s1!s3%`i2a3s!t0&ai2b2s!t0%bi2c2s!t0%ci2d2s!t0%di2e2s!t0%ei2f2s!t0%fi2g2s!uG%gi2h2s!uF%hi2i2s!uE%ii2j2s!tG%ji2k2s!tF%ki2l2tp!s2$li2m2g!s2%mi2n2ra!s2$no").
Qed.

  Ltac flag_join n G body K :=
    set (G := body);
    let w := getreg n in
    lazymatch w with Z_to_bv 64 ?e =>
      replace (Z_to_bv 64 e) with (Z_to_bv 64 G)
        by (subst G; first [ rewrite (proj2 (Z.eqb_eq _ _) K) | rewrite (proj2 (Z.eqb_neq _ _) K) ]; first [ reflexivity | f_equal; zeq ])
    end;
    let RG := fresh "R" G in assert (RG : 0 <= G < 18446744073709551616) by (subst G; apply zr_b2z).

  Lemma Lround : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (absHi absLo r3Hi r3Lo bHi : Z) (g1 : bool)
      y1 y5 y6 y7 y8 y9 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) fc (m m1 : word -> option byte) j R,
    mem_inv psegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono psegs m m1 ->
    stk psegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells psegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    (0 <= absHi < 2^64)%Z -> (0 <= absLo < 2^64)%Z -> (0 <= r3Hi < 2^64)%Z -> (0 <= r3Lo < 2^64)%Z -> (0 <= bHi < 2^64)%Z ->
    R = DRr sgn absHi absLo r3Hi r3Lo bHi bLo (Z.b2z g1) ->
    evt psegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 (Z_to_bv 64 absLo) sgw w6 (Z_to_bv 64 bHi) (Z_to_bv 64 r3Lo) (Z_to_bv 64 absHi) (Z_to_bv 64 r3Hi) (Z_to_bv 64 (Z.b2z g1))
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0x2b4ec) fc None m1 (seg_rom psegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO R1 R2 R3 R4 R5 HR.
    pose_word_ranges.
    name_as gt1 (Z.b2z g1).
    zstep. model_reg 17 abs1Lo (Z.land (absLo + gt1) 18446744073709551615).
    do 3 zstep. model_reg 7 b2Hi (Z.land (Z.shiftl bHi 1) 18446744073709551615).
    zstep. model_reg 28 ca (Z.b2z (abs1Lo <? absLo)).
    zstep. zstep. model_reg 5 b3Hi0 (Z.shiftr (bLo * 3) 64). mulhu_rng b3Hi0.
    zstep. model_reg 15 abs1Hi (Z.land (absHi + ca) 18446744073709551615).
    zstep. model_reg 5 b3Hi1 (Z.land (b3Hi0 + bHi) 18446744073709551615).
    zstep. model_reg 6 b3Hi (Z.land (b3Hi1 + b2Hi) 18446744073709551615).
    zstep. model_reg 5 ltInf1 (Z.b2z (abs1Hi <? 9223090561878065152)).
    zstep. if_cases K2; zify_cond K2; [ do 3 zstep | do 2 zstep ];
      flag_join 6%Z gt3 (Z.b2z (if r3Hi =? b3Hi then Z.land (Z.land (Z.shiftl bLo 1) 18446744073709551615 + bLo) 18446744073709551615 <? r3Lo else b3Hi <? r3Hi)) K2;
      ( zstep; model_reg 5 inc2 (Z.land ltInf1 gt3);
        do 2 zstep; model_reg 6 b5Hi0 (Z.shiftr (bLo * 5) 64); mulhu_rng b5Hi0;
        zstep; model_reg 6 b5Hi1 (Z.land (b5Hi0 + bHi) 18446744073709551615);
        zstep; model_reg 7 b4Hi (Z.land (Z.shiftl bHi 2) 18446744073709551615);
        zstep; model_reg 13 abs2Lo (Z.land (abs1Lo + inc2) 18446744073709551615);
        zstep; model_reg 17 cb (Z.b2z (abs2Lo <? abs1Lo));
        zstep; model_reg 15 abs2Hi (Z.land (abs1Hi + cb) 18446744073709551615);
        zstep; model_reg 17 b5Hi (Z.land (b5Hi1 + b4Hi) 18446744073709551615);
        zstep; model_reg 10 ltInf2 (Z.b2z (abs2Hi <? 9223090561878065152));
        zstep; if_cases K3; zify_cond K3; [ do 3 zstep | do 2 zstep ] );
      flag_join 12%Z gt5 (Z.b2z (if r3Hi =? b5Hi then Z.land (Z.land (Z.shiftl bLo 2) 18446744073709551615 + bLo) 18446744073709551615 <? r3Lo else b5Hi <? r3Hi)) K3;
      ( zstep; model_reg 10 inc3 (Z.land ltInf2 gt5);
        zstep; model_reg 10 resLo (Z.land (abs2Lo + inc3) 18446744073709551615);
        zstep; model_reg 12 cc (Z.b2z (resLo <? abs2Lo));
        do 2 zstep; model_reg 11 resHi (Z.lor (Z.land (abs2Hi + cc) 18446744073709551615) sgn);
        assert (E : R = mk128 resHi resLo);
        [ rewrite HR; change (Z.b2z g1) with gt1; cbv beta delta [DRr]; sf_vocab;
          fold_model_lets2;
          repeat (first [ progress fold_model_lets2
                        | match goal with |- (let x := ?b in _) = _ =>
                            first [ change b with gt3 | change b with gt5 ] end ]);
          reflexivity
        | join Lepi; rewrite E; rewrite ?lo64_mk128, ?hi64_mk128 by zrange; reflexivity ] ).
  Time Qed.

End Walk.
