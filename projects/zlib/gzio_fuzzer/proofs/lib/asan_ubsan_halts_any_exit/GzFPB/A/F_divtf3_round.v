(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/F_divtf3_round.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 6 of its 225 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFP.SF Require Import F_f128_mul_core1 F_f128_mul F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPB.A Require Import F_multf3_core F_multf3_tail F_divtf3 F_divtf3_core F_divtf3_wide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_divtf3_round () := KReplay.lz_vm "##i7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr000I!tM+4Init9Datatypes6option!sH>4list!sF/!vs4Z00C!u0d4GzFP3Lib3Mem7mem_invC!v/n6ImageA5bsegs!t~n5Frame5munchK!vcA2!w'=prod!zx/!sF81C56Stdlib6ZArith6BinInt1Z3subC!|$@;bv_unsigned!|/>Z!{b/!u;81!vZuwmono!s}t3stk!vO=ad!u}A3!t^n4Step8rw_cells!{;jB1A>F_divtf3_round7saved12!uk<2le!z@25Logic2eq!}yl4Spec9SoftFloat5mk128!wM=lor!tGy6INF_HI!xR@!{1o7ZBridge7zr_word!w/83and00!wf>t!vH=powC!sz78eq_ind_rC9!uCc6Common8PropExec6v_addi!#;-@3Sem2w0!#4+@9bv_!#4&&!#=VB1!sqADZ_to_bv_obligation_!sYB7!sY&K!{c;1!~KsD!#6i&_!t|'add!t3n6MState6w0_lit!wgE5alu64K!sN@5Instr5aluop01!#@kH4sext!z7u8alu!z9%!vQm8StepFast;sf_evt_step!#72l8!#72&;!#79%post!#:rtmkRC!#DTs3fcvK!#DPB2!xUu7seg_rom!zVHinstr08!|Su2MSK!{SItree02!sSO1!vuD!|w<?!s<2>!t,$!sE+:fetch!#9a6!#C7,bool!#E+>!sF$2!tPZ8is_ecallI!x,M0!#3]ADecodeC:d!s-$_any!~`w8sf_congTK!upY>machine_result01I!snY=!sn'state00!|pu5v_lui!#?;;6shiftl!#=RDconca!#87u5b_lui!~^N1!#@twslli!#B;76!#B;$!#<#M!#UlI4z!#<#|sll!vqO9!tUu4v_or!vSN!tQv6alu!tSK!u~%:!sRN3!#4E~!#FLA6!#D|s!tP+7sf_btgtC;!#AMj!#QY14Walk4Lepi!#O\x4lo64!v8pFModelF:lo64_!#R'$!#PCt6zr_litK!#PB;1!#4L75proj!#[[=leb!#>:A!sc=6leb_le!t'>tb!sc>tb_lt!vH{!#V2z4hi!yTzhi!yT'".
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
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv bsegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono bsegs m m1 ->
    stk bsegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells bsegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    Z_to_bv 64 (lo64 R) = w0 -> Z_to_bv 64 (hi64 R) = w1 ->
    evt bsegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 w0 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xbc090) fc None m1 (seg_rom bsegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO H0 H1. unfold saved12 in FR.
    pose_word_ranges.
    do 15 zstep.
    release_frame FR ST (bv_unsigned sp).
    rewrite <- H0, <- H1. finish.
  Qed.

  Lemma Lzero : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w1
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv bsegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono bsegs m m1 ->
    stk bsegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells bsegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (bv_unsigned w1) 0 ->
    evt bsegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xbbe58) fc None m1 (seg_rom bsegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO HR.
    pose_word_ranges.
    do 2 zstep. join Lepi; subst R; rewrite ?lo64_mk128, ?hi64_mk128 by zrange; [reflexivity | apply Z_to_bv_bv_unsigned].
  Qed.

  Lemma Linf : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv bsegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono bsegs m m1 ->
    stk bsegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells bsegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (Z.lor sgn INF_HI) 0 ->
    evt bsegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 sgw y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xbbd98) fc None m1 (seg_rom bsegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#$8pp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%~!s%Bg002;Q!u:$2gS1:!u1$!u%&;O1S1<Q19O2g003L!sU%4fS1=Q10Q11Q!uG'>O1pB1!v4$?Q1?g005HQ1>O1g005hS1@g006Fg007]S1Af2!sw$96g00:Mg00:mS1BQ1@Q1@O2S1Cg00;MS1D!s9%g00;mg00<JS1EQ18p,2spO2S1Fg00=4S1G!w?1:!s%$!u:&HO1!s$%S1IO1O2S1JQ1FO4g00=RQ1CO1O3f4f3O3g00>2Q1Af5f4!s4$?I!s4$Q1Jg00@^S1KQ!tA$A;Q!sr'L!so$AYQ1Af6Q1Lg00C2fUfVfWfXfYfZf[f\f]f^f_f`fcf5O>!sX$DSS1MQ!u/3!s%%7!u$'!s$%Q1F!vL$DoS1NQ1@f6g00EIS1Og00FeS1PQ!v4&3sgwO2S1Qg00GB!s[$H_S1RO2S1S!uH$I=S1T!v]%1g00JXS1UQ1MQ1R!t4'K3S1V!u]%KO!to'!vi$!s3$7!um%WO2O2S1XeQ1XQ1T!tI&1Q!st,QO2Q1VQ1QQ!sS'YeQ1Yg00KlS1Z!y`%LJS1[g00McS1\g00NHS1]!ym$!x7+!x4&^O1S1_O1S1`g00O0S1aQ1`Q1Rg00OSS1b!s4%O2O3S1cO2S1dO2!{G$NQ19f0g00PFS1eQ18!sM$S1fO3i201bpB0120S1gQ!td$Q1f!s]+Q1[f0Q!sp%fO3!sP%!sM'!sq%K!uc$dO2O2Q1gg00PlS1h!sn%O2S1i!sp'f!si$e!s^-E!s/$fO2!sf&g00QF!su+6!tQ+!sb$!tR'eQ!vG$RkO6g00TDS1jg00TlS1k!s@%UXS1l!v'$8Q1cO3O3S1mg00VCQ1\!s>$cO3!t+,m!uf%e!y4$W^S1nQ1Ag00Y>S1ofi!yA$fhfgfffefdfcfbfaf`f_f^f]f\f[f?f>f:f=ODg00Z]fZ!uW'LO2S1!sa%YfXfWfVfUf!y?&fSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@OOf?!sv'G!~>4!s22:!s%-!s5+;O1S1qO1S1r!y^%s!|j1S1t!s/'u!s<+2S1vg00\2S1wf!#4q$]HQ19O1S1xf<g00]jS1yQ1AO1Q1a!zn$6O1S1z!tu$!tl2!u++!tZ${O1S1|!tS3}Q1bQ1zQ1}!{#%~g00_DQ1k!t,$<!s}${O1S20!sO$<Q20O2O3!sD'R!s<&!{f%Q1cO4S2!}f%4O1S22g00`0S23g00aES24Q19Q!s+@g00b2!ui%25g00b_S26Q19f@O2Q25O4Q!s5%PO2S27!s8/WO2S28!sr'5!s<&H!s]&S29!sP+hO2S2:!tJ1!sV'L!sV+;!s8%!#53'2<!sR3D!sR+=O4!t++ZO2S2>!uV7!s^'N!s^+?!s8&UO2S2@!sN3F!sN+A!t++YO2S2B!s~9J!sV+C!s8&RO2S2D!sN3B!sN+EO4S2F!u3$1x!w_=!s_'O!s_+G!s8&VO2S2H!sN3G!sN+IO4S2J!s=&gO2!s~9K!sV+K!s8&SO2S2L!sN3C!sN+MO4S2N!v4'Q1pO2S2O!u2?M!sb+P!s['fO2S2Q!sO3E!sO+R!w<+XO2S2S!t#9I!sV+T!s8&QO2S2U!sN3A!sN+VO4!s$%!#3k5:Q!~n02WQ!~i%Q1xf<Q!~Z&O7Q1hQ!#AA%zO1S2XO1S2YQ26Q2XQ1~O2S2ZO2Q1NQ2Yg00cAS2[Q1AQ1vO2Q2ZO3dQ1hg00dCS2\g00dcS2]O2S2^!sZ$\g00eCS2_Q1~O1Q2]!sW%!tA$Bg00fCS2`!#Ai$2aO1S2b!tI$aQ1DQ!s?$Q21Q22O4O2S2c!tW&bg00foS2d!s{&cO3dg00g`S2eQ!#D@&i=S2fg00jES2gQ23!zS=!s+%VQ2U!~d&SQ2T!wx+iO2S2h!sL'PQ2<Q2R!}\-[O2S2i!sF'JQ2>Q2NO4O4S2j!{rC!#3}$S2kQ28Q29O4S2lQ!#3W+!#3?%fTO2S2mQ2=O4S2nO4S2oQ!zb3!~_'0O2S2pQ2AO4S2qQ2BQ!}M%O4f@Q!xs%?!xs%=!xs,O2i211tpB0121!#<@$f0O5Q!#@s&kLg00ldS2rQ!#@k%|O1S2sQ1aQ2s!#9%,!s%AH!#9'0!#95,2tO1S2uQ1bQ2sQ2uO2O3S2vO2!t&$_O1S2wO2O1S2xQ!#AH+!#<G6!s%=!t2%y!tP;!{d${O2S2|!#A^+h!vz$|!z6%!s1$Q2|O3e!s5'x!s5'lQ1zQ18g00mDQ1z!v4$`Q2v!tq$!#C]%5O3S2}g00mlQ2vO1!#@Q'2}Q2|!#@Q$Q1n!|l$ofj!#@G$i!#@I=@f?f;f>O!#7>'!z//!y98Q!y/$!y+'S2~!y/@Q1aQ!#>P/!#?~-2!#3o,:Q!vv,S30!v{431!#>\%31!xH$32g00oD!#>;%2w!#>;&GQ!sc$2O3Q2vO2S33Q22!}r-!|_5!|=6!wv$S34Q!#<;&OQ!u^+!yG<:Q!#A}$S35O1S36!u3+2S37!|C9Q1hQ!#6$'32O2S38!#6$&Q!#5{$2WO2Q38O3dQ!#5f&Q2_Q32!#5a-!#5I4!um$O4O2S39!#5I&Q2d!s^%39!su$!#5?%Q2fQ!#55GEQ2D!#55%BQ2C!#4m'jO2S3:!y9-<!y9$!sF+\O2S3;!w5-iQ2nO4O4S3<!#55B!#6N$S3=!#6Q&S3>Q!#6J/p!#6J'!zj2G!zj$IO4!#6N&S3?!x2$AQ!wV%@!wV%>!#4s-!#4n%!|]$!#4n-100!|o$EQ11Q1^O1S3@Q1aQ3@!#;v04!zm'AO1S3BQ1bQ3@Q3B!zr%CO!xR$DQ!#4/Z!s%k2z!|o3!s$]S3EO2S3F!#5I/@Q2{!#5I%@Q2{!#ON%!|e%GO3S3HdQ3Hg011IS3I!sK'@!#NO&!v2$2rf0!vY%2Q3FO3i221z!t2$2!#6U%3F!#6U'3F!sJ$eQ3Gf0O6i232H1pB2123!sH'D!sH&1jg011eS3JQ2|g012Q!x5$8Q3CO3O3S3Kg013<Q2|Q!wx$!#6b&3KQ3F!#6b2k!#6b$j!#6d=Af@f<f?!#6b'!{\5!{:234!{:-!zsB!#6_3!xQ%:!x`1!#6w-!s>73A!x>/L!xQ5M!s95N!#77&N!{C%Og014WQ3J!#7:6M!#7:%!sA6L!sA&3CO4S3P!#7U/!vID!#7U$3FO2S3Q!vT7!#FR4!#7@0R!~h9!#7@0OO2S3S!#7@137O2Q3S!#7@3O!#7@AP!#7@'T!#7@/OO1Q3T!#7@WMQ2L!#7@%>Q2KO4S3U!#6{%kO2S3V!#5j,<Q2I!#7C,]O2S3W!v{,!#7O+PQ2@!vp$S3XO4S3YO4S3Z!#7WB!#8p0S3[Q3:Q2q!#7F5kQ2QQ!#Rh$!#8_$S3\!w{$BQ!w\%!{D$xf?!#7F5!}A$!#7F/5C!#R{$!xz&]Q!#6a4PQ1QQ!#4[$^O2S3_!#4`13E!#4`'3E!#4`%!st%`O3S3adQ3aQ!#4[$3E!#4[2!t+$f0!#4[$!t$'!#4V'_O2S3b!#3N&_!sH$eQ3`f0O6!#4S0]!sB&1jg016ZS3c!uN,3S3dg017F!ua-!#4L+dQ3_!#4L2l!#4L$k!#4N=BfAf=f@ODS3e!xu'!xT4!x5&!s8%?Q3Q!#=x'OQ3\O4S3f!x#>!#4R<:!#4L9!#Ii-!s>+_!#4+-g!#4?4h!s95i!#4R&i!#4R$jg018_Q3c!#\A,qO1S3k!#4?,h!#4Z/!sA0g!#4u82wO2O3O4S3l!#ED0!va/UQ!}>06!y/,m!}I'3WQ3Y!#XN$3fO4S3nfB!#a1835!u]/oO2S3p!|B9!#4x0jO2S3q!#4x2RO2Q3q!#4x3j!#4xAl!#4x'r!#4x/jO1Q3r!#4xW=Q2m!#3H%iQ2;O4S3s!#4X%lO2S3t!#3D,pQ29!#4x,!~2$u!zo-W!zo,2H!zo&S3v!#\ND!#6J0!w}03Q!#6='!#4}03=Q2Q!#UK$3;Q3X!t;%wO4fCQ!wa%B!wa%@!#4}6dQ3_!#4}$!}p$3eQ!xi$!xB9!#Mj6!#Mm7!s%J!#g4%S3x!|O3!yz/!#RT3S3z!|l'z!|l%{g019K!#ef3GQ!sc$!|F'1!ts${!si%|!sE$xO1S3}Q1bQ3|Q3!#f}$3~O2S40!|^&!{p;!#3;1!uS5:Q!#ik$!s$?S41O2S42!|OG{O2S43!|O3pO2Q43!|O4{!|OA!uT$!|O$44!|O0{O1Q44O3dg01:7!|NB3sQ!{}/3m!{}'3uQ!{T'!zG%f0!zF;i241y!zK$4g01;TQ18!z;$lQ3|!s2$~O3O3Q42g01<9Q3oQ41!wr$~!#<&%41O2O5O4g01=Ufl!#9h>Q1fQ3_!#pG%ZfYfXQ3FfUfT!#owJf?f>f=f<f;f:f9f8f7Q1ZQ1@Q1S!#=+1g01?8S45f0O1!#sA%i251R!u`$5!s\'R!s\2f0O2S46!#uD+2Q1iQ45Q1OQ3^!#v7$47O1g01@S!s8%g01B2S48!s1%CLS49!#xQ&!sT$:Q1V!s4$WO2S4;g01CgS4<!yA%g01DBS4=!sU'g01D_S4>O3S4?Q4:!$#9$Q4:Q4?!s2%g01E?S4@!sX'!yu$\Q4>O2S4AO4Q!t%-E_S4B!tJ'Q!s|%CQ4;!s|';Q4C!s|+F<S4D!sS,AO4!z]%Eg01F\!#Av$!#{0-48Q3EQ!uc+3EO2S4FQ1V!sN$!uc$G!t[+Q!uY%3E!tV+HQ4F!tV'FQ4H!s2'@!sN,!uD/Q4B!s~'!sg&IQ4G!s['GQ4I!s2'D!sN,!u:&O4S4JO4!#xB+eQ18!xC$S!y2+ef=f6O6!yd>H6S4K!yd&!#Cl'!y_'3^!sW,46!#D4-3bQ4KQ!yJ&IQ!yJ%Q4EQ!ta7K!ta'3_!ta+OiOBOBi263sfEpB2126OB!s-9i272H0!s2$7i281H!s1$8i292H!{_%9i2:4SPLO!s4$:i2;2F!s@%;i2<2ST!s2$<i2=2WM!s2$=i2>2MU!s2$>i2?2MI!s2$?!uv%i2@1j!s1$@i2A2m1!s2$Ai2B1m!s1$Bi2C2fc!s2$Ci2D1F!s1$Di2E3y3!sU%Ei2F3y30!s3$Fi2G3y29!s3$Gi2H3y28!s3$Hi2I3y27!s3$Ii2J3y26!s3$Ji2K3y25!s3$Ki2L3y24!s3$Li2M3y2!wT%Mi2N3y2!#<i$Ni2O3y2!tP%Oi2P3y2!tP%Pi2Q3y1!tP%Qi2R3y1!tP%Ri2S3y1!tP%Si2T3y1!tP%Ti2U3y1!tP%Ui2V3y1!tP%Vi2W3y1!tP%Wi2X3y1!tP%Xi2Y3y1!tC%Yi2Z2y!tB%Zi2[2y!tA%[i2\2y!t@%\i2]2y!t?%]i2^2y!t>%^i2_2y!u@%_i2`3s1!s3%`i2a3s!t0&ai2b2s!t0%bi2c2s!t0%ci2d2s!t0%di2e2s!t0%ei2f2s!t0%fi2g2s!uG%gi2h2s!uF%hi2i2s!uE%ii2j2s!tG%ji2k2s!tF%ki2l2tp!s2$li2m2g!s2%mi2n2ra!s2$no").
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
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv bsegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono bsegs m m1 ->
    stk bsegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells bsegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    (0 <= absHi < 2^64)%Z -> (0 <= absLo < 2^64)%Z -> (0 <= r3Hi < 2^64)%Z -> (0 <= r3Lo < 2^64)%Z -> (0 <= bHi < 2^64)%Z ->
    R = DRr sgn absHi absLo r3Hi r3Lo bHi bLo (Z.b2z g1) ->
    evt bsegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 (Z_to_bv 64 absLo) sgw w6 (Z_to_bv 64 bHi) (Z_to_bv 64 r3Lo) (Z_to_bv 64 absHi) (Z_to_bv 64 r3Hi) (Z_to_bv 64 (Z.b2z g1))
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xbbff8) fc None m1 (seg_rom bsegs)).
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
