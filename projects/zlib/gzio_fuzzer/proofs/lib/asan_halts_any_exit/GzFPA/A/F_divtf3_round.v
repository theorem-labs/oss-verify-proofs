(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_divtf3_round.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 6 of its 225 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import Fcsr0.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.SF Require Import F_f128_mul_core1 F_f128_mul F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import F_multf3_core F_multf3_tail F_divtf3 F_divtf3_core F_divtf3_wide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_divtf3_round () := KReplay.lz_vm "#$59I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA3Lib5Fcsr05fcsr000I!tG+4Init9Datatypes6option!sH>4list!sF/!vm4Z00C!u&^4GzFP3Lib3Mem7mem_invC!u{h6ImageA5asegs!trh5Frame5munchK!vQA2!vq=prod!z`/!sF81C56Stdlib6ZArith6BinInt1Z3subC!{h@;bv_unsigned!{o>Z!{J/!u;81!vTowmono!swn3stk!vC=ad!uqA3!tXh4Step8rw_cells!zue1A>F_divtf3_round7saved12!u_<2le!z$25Logic2eq00!y=A7Z_to_bv!v$d4Spec9SoftFloat4lo64!s{thi!s{f3Lib7ZBridge7zr_word!v]83and!#9<?Z!}X>2lt!zW=pow!u=h8StepFast;sf_evt_step!z@g8!z@';!zG&post!}nomkRC!#;+m3fcvK!#;$B2C9!t@]6Common8PropExec7seg_romK!#?nC1!}8AD!}8&_obligation_1K!#?9?5Instr5instr06!sRHmsize04!#8:<bool!#8:i6MState2MSK!#APG4tree02!sSO1!x[D!sH3!#5h+1!#C6:?!s<2>!tG$!sE+:fetch!#356!ve30!w,B2!tPZ8is_ecallI!y5M0!#EtADecodeC:d!s-$_any!#4Hp?sf_install_load!{sA6bv_add!#GxH4sext!w1<3nat!#@k=!sE$!}QB:bv_extract!#8T=N!yhM6BvBase@le_bytes_to!yf$K!x~Y>machine_result01!y-A3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#Jli!zB0load8_directI!#:ggCells4cell00K!sxs5!sxt1!vrq=sf_addr_ztobv!#@y;6of_natC!#7368eq_trans!#=-n9b_addsext!#ISlD!#M_&_!#=B&add!uI87f_equal!sC86eq_sym!vJ<9add_assoc!wqq6!wq$!xnr7sf_refl!xH<ind_r!xHo6!w=$i!#7Y@9bv_!wr%!wI<ind!y1m@!y$'lit_self!xL<7add_0_rC!#6yC5alu64!#C]Galuop01!w,o8alu!w/$!#EZM8!yrq8sf_congT!#>kEn!#?8Enot!w<E2w!#F|o6ret_pc!syo;!sy%_fold!typw1_lit!x^N4!#Oqm;stk_release!|K<>pow_pos_nonneg!#T]74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uM$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#K\=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4f!#:Qj!#D>$:cells_size!tC6;ZifyClasses;rew_iff_rev!sQB5mkre!#>L9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#P,?0!z<I!#9-h4Exec3evt!stm8evt_done!#XZ9x01!#g^9x!#Wj3!#dA,!ufe!#fV15mk128!#d]<lor!tAs6INF_HI!#>UF0!#<Zp0_lit!#C7n5v_lui!#N@<shiftl!#G]Dconca!thqb_lu!#DvN1!#JNqslli!#GnM!#}`I4zext!#HAs!tzL!vI%9!tOo4v_or!vGN!tKp6alu!tMK!ur%:!sRN3!#Kax!#STubtgtC;!s|]!#y494Walk4Lepi!u%jFModelF:lo64_!#7`$!t#g!#w9&6zr_li!#[x85proj!$%L=leb!#5^<leb_l!#K%<3lt!sc?tb_lt!u_u!#:xe!w\1hi!w\'".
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
    mem_inv asegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono asegs m m1 ->
    stk asegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells asegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    Z_to_bv 64 (lo64 R) = w0 -> Z_to_bv 64 (hi64 R) = w1 ->
    evt asegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 w0 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xb9788) fc None m1 (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#'1[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%Eg002;Q!u@$2gS1;!u7$!u/&<O1S1=Q1:O2g003L!sU%4`S1>Q10Q11Q15!sP%?O1pB1!v:$@Q1@g005BS1AQ1?O1S1Bg005bS1Cg006@S1Dg007QS1Ef2!t$$8dS1Fg00:5S1Gg00:US1HQ1CQ1CO2S1Ig00;5S1J!s9%g00;US1Kg00<2S1LQ19p,2spO2S1Mg00<\S1N!wW1;!s%$!uL$!s$%S1OO1S1PO1S1QO2S1RQ1MO4g00=:S1SQ1IO1O3S1Tf4f3O3g00=ZS1UQ1Ef5f4!s7$>kS1V!s7$Q1Rg00@:S1WQ!tP$@WS1XQ!t+%YO2S1Z!t%$A5Q1Ef6Q1Zg00BHfVfWfXfYfZf[f\f]f^f_f`fafdf5O>!sX$CcS1[Q!uD3!s%%!yX$\O1S1]O1S1^!uQ'Q1M!vs$D?S1_!wx%DYS1`Q19g00E?S1af6O1O2fWO3Q!sI$Q!sD'FTS1bf7!sD'g00Gi!vz%1g00I>S1cQ1[g00IYS1d!t8'J7S1e!up%JS!t|'!yY&f!s6$!tz$gO2S1hO2O2S1ieQ1ig00K0S1jQ1Eg00LJS1kf!t=%fhfgfffefdfcfbfaf`f_f^f]f\f[f>f=f9f<ODS1lg00McS1mfX!u:%Q1ZO2S1n!sg$WfVfUfTfSfZfYfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?OOf>!sr'N!yY1!ye2;!s;';!s>1!|D$oO1S1p!z/,!z5'qO1S1rO1S1s!s7%t!sD+2S1ug00O2S1vf=!w8$PBQ1:O1S1wf;g00PdS1xQ1E!sB$R8S1y!}:$7O1S1z!t}$;!tw1!u152!sJ1!sS52!uL-!x2&{O1S1|O1S1}!s7%~!uH-20O!u[321!s952g00R[S23Q1zQ22O2O3S24g00SNS25g00T:S26g00TfS27Q1yQ1=!uH$3O1Q23!s4&!t$$!sa$8!sI'f!sD-0!sD%Q!v6&2Q!u1$29O1S2:!st$~O1S2;Q23Q2:Q2;!sr%<O5S2!t<%4O1S2>g00UFS2?g00VUS2@Q1:Q!s+@g00W!wq&2Ag00WoS2BQ1:f?O2Q2AO4Q!s5%OO2S2C!s8$S2D!s;&UO2S2E!su'A!s<&G!s`&S2FO4S2G!s=&hO2S2H!tP1!sY'K!sY+I!s8&YO2S2J!sN3C!sN+KO4O4S2L!s?&iO2S2M!u[7!sa'M!sa+N!s8&SO2S2O!sN3E!sN+P!us+WO2S2Q!s~9I!sV+R!s8&QO2S2S!sN3A!sN+TO4S2U!u6%VQ1w!wg=!sb'N!sb+W!s8&TO2S2X!sN3F!sN+YO4S2Z!s=&gO2S2[!t%9J!sY+\!s8&RO2S2]!sN3B!sN+^O4S2_!v:'Q1nO2S2`!u5?L!sb+a!s8&ZO2S2b!sN3D!sN+cO4S2d!s=&VO2S2e!t%9H!sY+f!s8&PO2S2g!sN3@!sN+hO4S2iO4S2j!wI%k!#645;Q!#54/2lQ!#5/$Q1wf;Q!#4x%O7S2mg00XQS2nQ!#??%zO1S2oO1S2pQ2BQ2oQ24O2S2qO2Q1_Q2pg00XkS2rQ1EQ1uO2Q2qO3dQ2ng00YmS2sg00ZMS2tO2S2u!sZ$!s9$mS2vQ24O1Q2t!sW%!tA$Hg00[mS2w!#?X$2xO1S2y!tI$xQ1JQ!s?$Q2=Q2>O!tW$z!tW&yg00\YS2{!s{&zO3dg00]JS2|!tj$!u[%f;g00^hS2}!v@$ng00_MS2~Q2:Q19Q2<O3O3S30g00`8S31Q!s%7g00`W!#6X332Q1Bg00a6!#=Y$a_!s-%b=f0O1O4i202bspB0120S33fi!#4]$c=S34!uo%dES35Q1@O2S36Q1JQ!s4$g00dnS37g00eWS38Q1=!xz$8f0!|y=!s+%hQ2g!y>%39Q2eQ2fO4S3:Q2MQ2dO4S3;Q!#4C+!|m'XO2S3<Q2_O4S3=O4!~1C!#6D%3>Q2EQ2FO4Q!#5m+IQ2OQ2KO4S3?O4Q!|f3!#4i&[O2S3@Q!#4Q$QQ2UO4S3!s{$BO4O5f?Q!wv&u!{A&2>O2S3CO3Q1vf>!{/$O5f<O4O2i211x!w+$1Q34g00fGS3DQ2mO2S3Eg00gNS3FQ1Ef;Q1ZQ1Gg00hlS3Gg00j>S3HQ32f:O2Q1GQ!s;$kPS3If[O1!s8%Q3If\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/e!s3/f!s3/iO1Q1SQ3GO1O3!s$=S3JQ!{8:!s%~!s%~!s%w2!~65K!s95L!s95M!s95N!s95O!s95P!s95Q!s95R!s95S!s95T!s95U!s95VfiQ30f4!#6s%3GO1Q2B!yc,O!#Os$lbS3WQ30Q1WQ1MQ1XQ15O1S3XO2S3Y!s<$Zg00n>S3ZQ3VO1!s\$n^S3[Q1:!s_$!#9~$WQ1ZQ2;O2S3\O2S3]!s?&3YO2Q!sS6L!#7B$O2S3^!#DJ$2Q3]g00o<S3_Q1nQ2:Q2<O3g010RS3`!t-'O6g0121S3aQ1CQ!#Me&O1S3bQ3\!u>'WQ1Y!s}&S3cg012NS3dQ1CQ3cQ3\g012jS3e!sR$!sO$3O4O6!t&$3MS3fQ1MQ3XQ1YQ3V!va$CQ3XO2O5O5O:g014bS3gQ3EO1O;Q1jQ1EQ1lQ2kf>Q!#<h8Q1yQ!#JU>!#J-4!#JU?2!uh$hO1S3iO1S3jO1S3kO1S3l!xp'm!y'5n!s95oQ!#JD$3oO2O3S3pQ25Q26Q!#J5/!y%$q!#Ir+!so$!sU$r!#J85!tH$!#J8%!#J$$!tm%s!#J$%3s!sb%tO5S3uQ2>Q2?!#8|&!#E3:!#Ds&fO2S3vQ2YO4S3wQ2[!#:b%xQ2`Q2jO4S3yO4S3z!#Pf8!vl%sO1S3{O1S3|!v%+2S3}!#Ah93~Q2nQ!#AS'3pO2S40!#AS&Q!#AN$2lO2Q40O3dQ!#A9&Q2vQ3p!#A4-!#@t4!uv$O4O2S41!#@t&Q2{!s^%41!s^$!#@j0!#;m&nQ!#@`'3tO3O3S42Q32Q33ff!||$4Q!#?G,Q37Q!#?='3r!#?=13;!v}&jO2S43Q3=O4S44Q1wQ!#=412lQ!#=%8!#<|'Q3DQ3~O2S45Q!#<r,3JQ3UffQ42!#4B9f!#4B$Q3WQ42!#4=,6O1S46O2S47!#3l%3ZQ3UO1!#3^'42!#43/3sO2S48O2S49!s?&47!sS83^!zJ%2Q49Q!#3{'3tO3Q!#3v$!sD$6Q!#3q'3bQ48!#3i/!sf%S4:Q!#3d$4:Q48Q!#3_'3s!#3_&Q!#3Z$46!s=$U!#3Z%46!#3Z&Q3gQ45!#3U0!{+$!zU9!#3UB!#3C1!#W+CoO1S4;!~q$4<!~~-4=!#3934>!s95?!#3L%4?!~9$4@!#3L6;!#UH$4A!#Vc-!st$!sZ$B!#3Q5!tM$!#3Q/4<O1S4C!#3Q%4C!sb%DO5S4E!#3Q0!s+%LQ!#Sj2!#Eg&eO2S4FQ2PO4S4G!#Ej'4HO4S4I!{b$yO4S4J!#N'7!#3A/4K!#3A94L!#3A/4@O2S4M!#3A13}O2Q4M!#3A24@!#3A@!uf$!#3A$N!#3A-!s^$4N!#3AH4D!#3A$O!#3A%e!#3AA4B!#3A'4!#JT93>Q2[Q2FO4S4PQ2HQ3?O4S4QQ2`Q3AO4S4R!#3Y/3}!#3YF4LO2S4S!#3Y2TfeQ4O!#3Y9e!#3Y,O!#3Y+3hO1S4TO2S4U!#3Y,T!#3Y-O!#3Y/4CO2S4VO2S4W!#3Y&U!sS83^!zR%2Q4W!#3Y+4D!#3Y'!sD$!#3Y1V!#3Y/!sf%S4X!#3Y&XQ4V!#3Y+4C!#3Y2TQ1YQ3T!#3Y&T!#3Y/S!#3Y0!{4$!zm9!#@0E!#eR1!#3Y@2!#es$4YO1S4ZO1S4[O1S4\!#38$]!#3A&^!#3T4_!s95`!#3g&`!~O%a!#3g62Q4AO1S4b!#3g/_!#3g&c!#3g6^!#3g3\O1S4d!#3g&d!sb%eO5S4f!#3g/!#3&$!{Z&xQ!#\>@dO2S4!#TV%4hQ2bQ2cO4S4iQ2eQ2iO4S4jO4S4kO4S4l!#j3:3{O1S4!#C_+2S4n!#4$:o!#4$0aO2S4p!#4$14KO2Q4p!#4$3a!#4$Af!#4$'q!#4$/aO1Q4q!#4$Ie!#4$$r!#4$%d!#4$Bc!#@C443!s2'wQ!#Wu&4sO4S4tQ1wQ!#3o14K!#3oGoO2S4u!#3o2SfdQ4r!#3o9d!#3o,r!#@J,7O1S4vO2S4w!#3o,S!#3o-r!#3o0!y>$xO2S4y!#3o&w!sS83^!zZ%2Q4y!#3o,e!#3o+d!#3o4x!#3o0!sf$S4z!#3o&zQ4x!#3o,d!#3o2vQ1YQ3S!#3o&v!#3o/u!#3o1lf>Q!z\9!#@JE!#3oK4b!~~%{!#33-|!#3F4}!s95~!#3Y&~!~A$50!#@B84AO1!#3V/}!#3V%51!#3V6|!#3V3{O1S52!#3V%5!#qC$53O5S54!#@?6!s+%GQ!#n6:cO2S55!#3P$56Q2J!#_b$57O4S58Q2MQ4HO4S59!{h$kO4S5:!#@P7!#3N/5;!#3N95<!#3N/50O2S5=!#3N2nO2Q5=!#3N250!#3N@!uw$O4O2S5>!#3N-!s^$5>!#3NH5!#^6$5?!#3N%c!#3NA51!#@P+t!#7h+!#@-$!#7h74F!w4&@Q!#cG%S5A!#D^'5BO4S5C!#3p0n!#3pF5<O2S5D!#3p2RfcQ5?!#3p9c!#3p+5?!#3p+4[O1S5EO2S5F!#3p,R!#3p,5?!#3p/52O2S5GO2S5H!s?&5F!sS83^!zt%2Q5H!#3p+53!#3p'!sD$!#3p05G!#3p/!sf%S5I!#3p%5IQ5G!#3p+52!#3p15EQ1YQ3R!#3p%5E!#3p-5D!#3p0!{E$!z~9!#YkH!#M9-!#3p-^O1O1S5J!#3A35!#ad45L!#3T%5L!~?%M!#3T54Z!#3O-!sl$!sR$N!#3O5!tE$!#3O,g!#3G%1g!sZ%OO5S5P!#3G/!~Q%!#;i/!#Xp$!#3M6bO2S5Q!{?&RQ2]Q2^O4S5SO4S5TQ2`Q4jO4S5!{I$V!#YD;!vH%rO1S5WO1S5XO1S5YO!#3_,Z!#3_:[!#3_0MO2S5\!#3_15;O2Q5\!#3_3M!#3_AP!#3_']!#3_/MO1Q5]!#3_IO!#3_$^!#3_%b!#3_BN!#qc7!#qA$4iO4S5_Q43Q4sO4S5`Q1wQ!#3=15;!#3=G[O2S5a!#3=2QfbQ5^!#3=9b!#3=,^!#3=+3iO1S5!xy$c!#3=,Q!#3=-^!#3=/1gO2S5dO2S5e!#3=&c!sS83^!zj%2Q5e!#3=,O!#3='!sD$!#3=1d!#3=/!sf%S5f!#3=&fQ5d!#3=+1g!#3=2bQ1YQ3Q!#3=&b!#3=/a!#3=1Vf>Q!z\9!#YSH!#3=:!s/%P!~u%g!s,%h!#374i!s95j!#3J&j!~B%k!#?x9!|n$!#31,i!#3O&l!#3O6h!#?x21OO1S5m!#?x&m!sb%nO5S5o!#?x5!#?;$!#;l%!#Xv$!#3W6aO2S5p!#3W%qQ2SQ2TO4S5rO4S5!{Y$t!{Y$UO4S5u!#?x7!#3?0v!#3?:w!#3?0kO2S5x!#3?2ZO2Q5x!#3?3k!#3?Ao!#3?'y!#3?/kO1Q5y!#3?In!#3?$z!#3?%a!#3?Bl!#3?'!~u%!v~/!#Y9$!sD&6!#|Y'5{O4S5|Q2`Q!#?g$}!#3P0Z!#3PGwO2S5~!#3P2PfaQ5z!#3P9a!#3P,z!#3P+!yj$60O2S61!#3P,P!#3P-z!#?g0mO2S62O2S63!s?&6!sS93^!zc%2Q63!#3P,n!#?g+m!#3P362!#?g0!sf$S64!#3P%64Q62!#?g,m!#3P160Q1YQ3P!#3P%60!#3P/~!#3P1uf>Q!zm9!#YJH!#3P9!#r%$S65!#30366!s957!#3C%67!~-$68!#?g6;!#3>-!sl$!sR$9!#3>5!tE$!#q|0iO1S6:!#3>%6:!sb%;O5S6<!#?o0!#G~,!#?2$!{2&!#X<$!#3D6`O2S6=!#3D$6>Q2gQ2hO4S6?O4S6@O4S6!s@$B!#Xh:5XO1S6C!v/+2S6D!#3F96E!#3F/68O2S6F!#3F2vO2Q6F!#3F268!#3F@!v#$O4O2S6G!#3F-!s^$6G!#3FH6;O3O3S6H!#3F%`!#3FA69!#?_1!#?N$!s2%!#Xh$5SO4S6IO4S6JQ1wQ!#352v!#35F6EO2S6K!#352Of`Q6H!#359`!#35+6H!#35,8O1S6LO2S6M!#35,O!#35,6H!#35/6:O2S6NO2S6!#eE&6M!sS83^!zZ%2Q6O!#35+6;!#35'!sD$!#351N!#35/!sf%S6P!#35&PQ6N!#35+6:!#352LQ1YQ3O!#35&L!#35-6K!#350!{'$!z\9!#XhH!#359!#e%$S6!$,/46!$,/46S!#35&S!}}%T!#?R6p!#35/R!#35&U!#356Q!#3524[O1S6V!#35&V!sb%WO5S6X!#XG<!s+%DQ!$H24_O2S6Y!#3%%ZO4S6[Q2HQ57O4S6\Q2MQ5sO4S6]Q1wQ!#35$^!#?M7!#3,0_!#3,:`!#3,0TO2S6a!#3,16DO2Q6a!#3,3T!#3,AX!#3,'b!#3,/TO1Q6b!#3,IW!#3,$c!#3,%_!#3,BU!#3,'!~c%!#33%|!#7G+!#W}$5rO4S6dO4S6e!#3,/6D!#3,G`O2S6f!#3,2Nf_Q6c!#3,9_!#3,,c!#3,+4{O1S6gO2S6h!#3,,N!#3,-c!#3,0VO2S6iO2S6j!#3,&h!sS83^!zR%2Q6j!#3,,W!#3,+V!#3,4i!#3,0!sf$S6k!#3,&kQ6i!#3,,V!#3,2gQ1YQ3N!#3,&g!#3,/f!#3,1^f>Q!z\9!#W}H!#3&-!#Kf-]O1S6lO1S6!$2@46!$2@46!$2@&6!$2@$6!$2@63hO1S6!$2@,6!$2@&6!$2@66!$2@317O1S6!$2@&6!$2@$6tO5S6!$2@0!~=%!#395WQ3v!#392^O2S6v!#39%wO4S6xQ2[!#;T%yQ2`Q!#?B$zO4S6{!$2Q=5WO1S6|O1S6!#gp+2S6~!#3C970!#3C0pO2S71!#3C2_O2Q71!#3C3!$2QA6!$2Q'72!#3C/pO1Q72!#3CI!$2Q$73!#3C%^!#3CBr!$Jh=!$JW$6>O4S74!#X<'75Q43Q6IO4S76Q1wQ!#3T2_!#3TF70O2S77!#3T2Mf^Q73!#3T9^!#3T+73!#3T,\O1S78O2S79!#3T,M!#3T,73!#3T0sO2S7:O2S7;!s?&79!sS83^!zs%2Q7;!#3T,!$2i+6!$2i47:!#3T0!$2i$7<!#3T%7<Q7:!#3T,!$2i278Q1YQ3M!#3T%78!#3T-77!#3T1{f>Q!zm9!#X<H!#3T93kO1O1S7!$2E47!$2E47!$2E&7!$2E$7!$2E929O!#X//7!$2B&7A!#3S57!$2B0!#44$!s/$!sZ%BO5S7C!#?X5!#>s$!{50NQ4F!#3K2]O2S7D!#3K$7E!$Q4$5rO4S7FO4S7G!{A$zO4S7H!#?U8!#38-7I!#38:J!#38/7@O2S7K!#382~O2Q7K!#3827!$2HA!ut$!#38$L!#38-!s^$7L!#38H7B!#38$M!#38%]!#38A7A!#38'!~]%!#3>5>Q2[Q6ZO4S7NQ2HQ5{O4S7OQ2`Q6dO4S7P!#380~!#38GJO2S7Q!#382Lf]Q7M!#389]!#38,M!#38,<O1S7RO2S7S!#38,L!#38-M!#380qO2S7TO2S7U!#38&S!sS83^!z`%2Q7U!#38+7B!#38+q!#384T!#380!sf$S7V!#38&VQ7T!#38,q!#382RQ1YQ3L!#38&R!#38/Q!#380!{4$!zm9!#W|H!#?f:!$1w$7!$^[47X!s95Y!#38&Y!~'%Z!#386}!#33/X!#33&[!#336W!#?`36O1S7\!#3;%7\!sb%]O5S7^!#3;/!~H%!#3A%y!#x|2!$1K%!#3A0\O2S7_!#3A%`O4S7aQ2eQ6?O4O4S7bO4S7c!#Wy:6|O1S7dO!#3C,e!#3C:f!#3C0ZO2S7g!#3C17IO2Q7g!#3C3Z!#3CA^!#3C'h!#3C/ZO1Q7h!#3CI]!#3C$i!#3C%\!#3CB[!#?U1!#?3$!wC&x!#Wy'7jO4S7kQ1wQ!#3217I!#32GfO2S7l!#322Kf\Q7i!#329\!#32,!#J-'X!$QZ$7mO2S7n!#32,K!#32-i!#32/7!y5$oO2S7p!#32&n!sS83^!zW%2Q7p!#32,]!#32'!sD$!#321o!#32/!sf%S7q!#32&qQ7o!#32+7\!#322mQ1YQ3K!#32&m!#32/l!#321cf>Q!z\9!#WyH!#32:8!~d%r!~w5s!s95t!#32&t!}z%u!$Jc9|O!#?D0s!#37&v!#376r!#37/3!#?D&3!#?D%wO5S7x!#Wv;!#WJ$!s2%!$0|%!#3%&3@!~w&yO4O4Q2MQ7F!$jh$7bO4!#?17!~l1z!~l;{!~l1uO2S7|!~l3eO2Q7|!~l4u!~lBx!~l+}!~l0uO1Q7}!~lJw!~l%~!~l&[!~lCv!#?1+k!#7'+!#>g$!w4/!$0p$7EO4S80!#C-'81O4S82!~}1e!~}H{O2S83!~}32f[Q7~!~}:[!~}-~!~},1~O1S84O2S85!~}-2!~}/~!~}03qO2S86O2S87!s?&85!sS83^!zM%2Q87!~}-w!$W-+!#?1486!~}0!sf%S88!~}&88Q86!$W-,!#?1284!s=$2!~}&84!~}/83O1O;g0168S89Q1:g016VS8:Q1ng017iS8;!xy$!#<r$Q!|a&1Q!|a$8<O2S8=O2S8>Q1:Q1_Q1:f0!%4H$3i221b!wk$2S8?Q!t,$!vU08=!v$%?!#~g,QO!%5R$C!uj'dO2S8@!sX&1QO2S8AO3g018QS8B!uH$@!sU$!%6/+f0O2S8C!tU+31z!tU$3S8D!tU$C!v6$!s2%:!sM$Q8?!v>$!s4%!|=%!s3&!sm&!$%z&!%6Z$18mS8E!%7%%O6Q8@g01:HS8FQ1M!s8%Af0O6i242H2pB2124!xt0!ur&!xc%!s3$6!u9&8>!t@'g01:ig01;QS8G!}M08!$zw$8Hg01<=!y\&!s;$!sl+H!uN%1:eO3!#8M&kfj!%7m$i!%7o=?f>f:f=OD!#5z5!#V2$7aO4Q43Q7jO4S8IQ1wQ82O4f?Q!#5?$!}]%f<!#9OA;!#9R02!s%7!s>$!$&y$O1S8!$7G48!$7G48!$7G&8!$7G$8Mg01=RQ8G!#9'58K!#9'+!sA3!$7>&8<O4S8N!#90/8I!#540B!yR,S8OQ81O4!v0$!#D^5!uS/q!u43O2S8P!vc7O7!#8y/8MO2S8Q!#8y2zO2Q8Q!#8y28!$6CA!uR$O4O2S8R!#8y-!s^$8RO3dg01>>S8S!|r$!#8P$D!#m,?!s+%TQ2SQ2A!#T8%q!yM%80!%4%'kO2S8T!ve'NQ2JQ5{O4O4S8UQ!%$7A!$Si%8VQ2H!#]h$8W!$-},hQ2X!$T$$8XO4S8Y!tA&!~z$Z!sz93!#b_%8[Q7_Q6wO4S8\!#F@'8]!xB$@Q!wg%?!wg%=!wg,O2i251tpB0125!}8'f0O5!#5R%8:fjQ!#6N/!$Vz&1!$Vz$8^O2S8_O2S8`Q!#6N&g01?US8aQ19f0g01@:S8bQ19g01@_S8cO2S8dO3g01ADS8efkO1O3!#6u$!#6r0!%=K$O2S8f!t'+Q!s~$Q8:fkQ8_O2Q!t%$f0!{^%!ss5C!$wu$fjO2S8g!#6v+!sm&C!sf%Q8fO2S8h!sj33!t_%fj!tN2f0Q!sS5!u4'8efjO1!sX+f0!sM32n!sM,!#7`&!s\'!s<&3e!t7&j!t7$g01BW!s?$6!#=E&gO2Q8E!s:'WQ8g!w[$Q8FQ8g!s;%!u_/`!u#+!t,'cg01CoO6!#@D$fj!#7S,^O3S8iO3S8jQ3_fjQ2:!s;$!s{3jQ8d!s{+!#7`2k!yd%j!#7b=@f?f;f>!#7`'!|R/8YQ8OQ!{%%S8k!{+<!#7R3!#7U,6l!#6h2l!#6h&l!z~%mg01E!$lL'd!#6J+1]!#6e0!%Do2!zX%O3!vK&n!#6j%!tw%!x]$!}%9!#5j0mO2S8o!#5j18PO2Q8o!#5j3m!#5jAn!#5j'p!#5j/mO1Q8pO3dQ!#5eS^Q2]!#5e$3<Q5RO4Q8TQ8\!#5e'lO2S8q!wx'WQ2bQ8XO4!%6sD!#6c$S8rQ2M!#6f'!sE%5@Q2E!$R%$8sO4Q8O!sj:[!sj&tQ7DQ6ZO4!#74+O4fAf0Q1vf@!wH%>!#5K-!#5F&!{'$!{d%kQ8iO3!{5+kO1f0O5g01EnQ1Ef=Q1RQ1Z!%4a&HQ32f<O2!%6C~!%6CRg!s3/h!s3/!zJ$!%6]E8uf7f6g01GEQ1f!$Gu$8vQ1eQ1dQ1fO2Q1[!s1$gO2!s<'hO2!%ZM$!%ZS%8w!sK'fO2S8xg01GmS8yg01HI!s|%f!#5_$000i262Ha!wT$6S8zQ8xQ8y!sf'!t$/!sF${Q1CQ1Sg01HmS8|O1Q1AQ8|O1g01IYQ1Cf1O2S8}g01J7S8~Q1C!sB$JUS90g01K9S91!s;'KdS92g01LCS93Q93g01LcS94g01MCS95Q1Cg01Mn!s-%NQ!tJ$3O2S96g01O4S97!s9$QO2S98O3g01OWg01P>S99Q1CQ96Q!sI&!#b<$9:O4g01PaS9;O7g01QAQ!t]&Q94O2S9<g01Qcf0f2!~>$sQ27!}}&sg01RUf0f2O2Q27!#@l$SA!t+$df1O3O4S9=i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wE$:!sr$[Q1Kf0!uK$Q1Wf0!u2$S9>!wP$12:f0Q1MO1S9?i2;7__arith!st$;i2<7__sat3!#JZ$<i2=!s7&3!s7$=O8Q!%]|$!|Z%!#Q\%g01S`Q8u!#Dx$!vA$U!#9[$C!#PO&!#R'$!%;6:V!#Ef2S9@O1S9AO2S9BO3S9C!su,!#NG%U!#Qb$!s?&O1Q1Cf0!#TK%!s9,!xi%VF!s9%f1f0O3O1i2>1y!sR$>!sX'MQ1!#v#&1MO2Q9BQ8Ag01Vd!t5'!s%/W!t<0!s19W!sS&2!z>&W!%c7'1WmQ1W!t[$2O4O2i2?1m!s]$?i2@1n!s1$@Q1ZQ1Z!tb'ZO2Q9AQ1Qg01XQg01Y6S9D!ta,3!w$$!tY99D!sl&3Zf0O1!#Wj'9@Q1!$R&&1QO2O<OBO<Q8vQ8wQ8zQ!}d'Q!}_/Q8}Q!}N&Q90!{e,2Q!}:$Q94Q!}0$Q!|s$YUQ!|Y&:Q98O3O4Q9;O7Q9<Q9=!{K%!{?%!{6%!{--!wv$0Q1WQ9>!#UP%!{#%Q9?!zm%!zb%!zW&4Q9C!#DZ%9B!sg$!zf$@Q1Rf0O4!t#$3f1Q1Mf0O6!sD&?Q!%fh%Q8BQ!#F1+af>O1O2S9E!#G/$Z<S9F!#AG%o!#AG$nfmflfk!#AO7DfCf?fBODS9G!#=5EPQ2E!#=5%@Q5@O4S9H!#=0%nO2S9I!#;z3M!#;z$9JQ6YQ5q!#aT$!sW$oO2S9K!#<Y9O!s]&LQ8TQ56O4S9MQ7!#C='tQ2Q!%&4$9NO4S9O!#>?DX!sx&PQ8qQ4hO4S9Q!tX&mO2S9R!sX4H!sX&SQ3<!%Op$9TO4S9U!#>`;43!sY&VQ8Z!#@M$7_!u&'[Q2e!%<Z$9W!#>q%DQ8efoO1Q1vf!~b$wfA!#>v,3i2A2w!|$%A!xe1b!xe'XQ1:Q!x`%!x0;9HQ!w_+9J!th$!wN%9KQ!vX1!uQ59V!vB%!z,,?!tF%YO2!uW+!uF%S9Z!uIHB2w!#8R$Bg01[J!zj&n!zj%!zh=`fCfBf>fAO!#DvFc!x_'Q2b!x\$Q!xO+9S!uI&9XO2Q6>!v%%I!sl7A!#Ed&S9[Q43!ug2!z039MQ8qQ9N!#Dq49J!tA'EO2!#ET$3@Q8s!xu&CQ8efn!vR%B!vR%@!#iy,9\g01\]S9]!wO$:g01]7S9^!s4%Q!s/~!s//@!s%$cQ1_!#I@G9[Q!$jp%!$wc,!#yA&rO2S9!#yA%9`!~p+{O2S9a!wI4!sB$vO2S9b!sY&c!zS1bfL!zS%dO2!s^,9I!sT&e!#3{,|!sH,!s+$6>!s?&xO2S9f!tD3pO2S9!#Y=%9hO4S9i!#JV+!sR2tO2S9j!sR&kQ4gQ9PO4S9l!#Ke<5q!sb&yO2S9m!sx3qO2S9n!sx&o!u:+zO2S9p!tS9uO2S9q!sY&r!$1w0!#7`$S9!z5$!#LT<!sn$wO2S9t!x-&!~_1!w2&u!w20K!t&&v!#r[$!sz8sO2S9w!sO&xQ55Q9LO4S9y!{m&QQ8ef|!{m%P!{m%N!#Q~-?Q1mf|!#3-${fzf=f<f;fyfxQ9uQ9df:f9f8f7f6f5fwfvfuftfsfrfqfpfofnf4f3f2f1OO!t870!#4S-!{N$FQ1TfOf0!s5&UQ1E!s5-DQ1Ef0O2!#=4%0!#=4&O2S9zO2O2O2i2C2m'pB012CO2i2D2t6!s4$DO2i2E2t5!s4$EO2i2F2t!#>6$FO2i2G2t!#ZY$GO2i2H2a7!s4$HO2i2I2a!sl%IO2i2J2a!sl%JO2i2K2a!sl%KO2i2L2a!sl%LO2i2M2a!#B&$MO2i2N2t!s4%NO2i2O2t!#79$OO2i2P2t!#9j$Pf\Q!#3{&!#3m~!#3m]8rQ!$k-%Q2[Q!|3$!|%+9r!#3,2K!zy%{!zy0R!zP&|!#8W$!#4-06ZQ9tQ9vO4S9}Q2MQ!zl%!#8I3iQ9mQ9l!#8I5!#4Z1a!tS'~O2Q9e!#5u-9`Q5QQ9[O4S:0!{z&PQ8ef{!zh%O!zh%M!{z4{!{z%zfyfi!{z$xfwQ9~Q9{!{z0!{x5m!{z-!t86!{z:N!{z1!s5%!{['!{U'!{O'!{I'!{C'!{='!{7'!{1'!{''!z}'!zw'!zq'!zk'!ze%f[!zW~!zW0!zNSVQ!$f8%Q3vQ9hO4Q!#7~'9k!zN3J!xy$:1!zN/8!#7d%:2!zN%!#8706wQ9b!yN$S:3Q2HQ!y@%!zN4}Q9f!zj$!zN4!{{2a!tS'4O2Q9|!|V%!sQ&oQ5pQ8rO4S:5!zN&OQ8efz!y<%N!y<%L!zN4z!zN%yfxfhfgf;fwfvQ:4Q:1!zN0!zL5l!zN-!t86!zN:M!zN1M!zN~!zN3fZ!zF~!z=V3>Q!$aL%Q4FQ9vO4Q!#@c'9x!z=3I!xh%6!z=0T!z=&7!z=%m!t-07EQ9q!y=$S:8Q2[Q!y/%!z=3:3Q9t!zY$!z=4!{j2a!tS'9O2Q:2!|E%!sQ&hQ6=Q8VO4S::!z=&NQ8efy!y'%M!y'%K!z=4y!z=%xfw!#Ja%vfuQ:9Q:6!z=0!z;5k!z=-!t86!z=:L!z=1L!z=~!z='fW!z5y!z+R2WQ!$\?%Q4g!#:k$9t!x+'`!z+3H!xW%;O2Q9V!ys%f!ys1`Q9j!xs$S:<Q3vQ!xe%!ys48Q9b!z7$!ys4!{H2a!tB'=O2Q:7!{{%!sQ&vQ6YQ3>O4S:>!ys&MQ8efx!xa%L!xa%J!ys4x!ys%wfv!#QT%uftQ:=Q:;fa!ys-!yq5j!ys-!t86!ys:K!ys1K!ys~fV!ykp!ybSNQ!$VV%Q55!#:#$9!$Ja&9o!yb3G!xF%?O2Q9J!yb%t!yb1yQ9w!xb$S:@Q4FQ!xT%!yb4<Q9q!y~$!yb4!z~2a!tB'A!z~&Q4!&3'&9e!{m$WO4S:B!yb&LQ8efw!xP%K!xP%I!yb4w!yb%vfu!#X6%tfsQ:AQ:?f`f_!yb+!y`5i!yb-!t86!yb:J!yb1J!ybvfU!yZg!yQSaQ!$Pf%Q5Q!#9;$9!#xq&9h!yQ3F!x5%CO2Q9S!yQ%b!s{7AQ2!#Vm$Q9_!x_$S:DQ4gQ!xQ%!y_4@Q9j!y{$!y_4!z{2a!tP'E!z{&Q55!sQ'|!{j$NO4S:F!y_&KQ8efv!xM%J!xM%H!y_4v!y_%uft!#^m%sfrQ:EQ:C!$%-%!y_%!y]5h!y_-!t86!y_:I!y_1I!y_nfT!yW^!yNSI!$K=&Q5p!#8n$9j!wQ'v!yN3E!w|%GO2Q8t!yN%q!yN:J!yN&n!xN$S:HQ55Q!x@%!yN4DQ9w!yj$!yN4!zx2a!tP'I!zx&Q5!%>{&:2!{g$aO4S:J!yN&JQ8efu!x<%I!x<%G!yN4u!yN%tfs!#e;%rfqQ:IQ:G!&Q%'6f5!yL6g!yN-!t86!yN:H!yN1H!yNffS!yFU!y=S\!~h+6=!#8I$9!#jO'e!y=3D!wk%KO2Q8[!y=%j!y=93<!y=&g!x=$S:LQ5QQ!x/%!y=4HQ9_!yY$!y=4!zg2a!tP'M!zg&Q5!#PP&:7!{V$IO4S:N!y=&IQ8eft!x'%H!x'%F!y=4t!y=%sfr!#kP%qfpQ:MQ:K!y;&ZfYf5!y;6f!y=-!t86!y=:G!y=1G!y=^fR!y5L!y+SR!~F+6Y!#7n$9!#rI&9|!y+3C!wZ%OO2Q5@!y+%!#t\7!%^H$!y+$K!x+$S:PQ5pQ!wv%!y+4LQ9n!yH$!y+4!zV2a!tP'Q!zV&Q6=!sQ'V!{E$\O4S:R!y+&HQ8efs!wr%G!wr%E!y+4s!y+%rfq!$;g%pfoQ:QQ:O!y&+XfW!#yt7!y+,!t86!y+:F!y+1F!y+VfG!x|C!xsSf!}|+6v!#7;$9n!wc'2!xs3B!wI%SO2Q4h!xs%_!xs:e!xs&I!ws$S:TQ6=Q!we%!xs4PQ9g!y7$!xs4!zE2a!tP'U!zE&Q6Y!sQ'J!{4$RO4S:V!xs&GQ8efr!wa%F!wa%D!xs4r!xs%qfp!$AZ%ofnQ:UQ:S!xq-V!#w}7K!xs+!t86!xs:E!xs1E!xsNfF!xk:!xbSF!}Z+7D!#6`$9!#J$&:7!xb3A!w8%WO2Q56!xb%n!wk1sQ9R!$&%$:XQ6YQ!wF%!xT4TQ9K!xp$!xT3!y~3a!tB'Y!y~&!zY$T!xC&FQ8efq!w1%E!w1%C!xC4q!xC%pfo!#Dm%nfmQ:YQ:W!xA-U!#}@7JfI!xC&!t86!xC:D!xC1D!xCFfE!x;1!x2SY!|q+7_!#5f$!$,`'!$%$2bf@!vn%Z!$%$%!x_/9Q!v|,!wy4XQ9I!x=$!wy4!y=2a!t1'[!y=&Q7DQ9!#=9&EQ8efp!vg%D!vg%B!wy4!$_&$fofn!#C@%mflQ:[Q:!ww/T!$&97!&lz$1OO!t87!wy:C!wy1C!wy>fD!wq$!whF!$,~1!wL2!$,N$:\!$%w%O!$-=/!$,QE!vG&!$5&,!#@J$lfkQ9YQ:\!vE-S!$,X7!&pA%OO!t87!vG:B!vG1B!vG6f@g01]QS:]!v;&9\!tz&!$/:,!#<@$kfjQ9EQ9!tx/R!$/R7!&r;%OO!$,3B:^!t}/Af@O3S:_!u$,!s8&`!s8$DQ1Ef@O2S:a!$9j,Q1MO4S:bO2S:cO2S:dO2Q2nQ3DQ:^O2Q:]Q:_Q:df<!s1$`Q:cf;!s1$aQ:bf=f!#uC%!s$A!$2CPQ9\OEeO4f^f6O6f_f7O6i2Q2STpB212Q!$gV$i2R2FR!s2$ROBi2S3sfE!s5$SOB!s-'!s$;i2T1H!sK$Ti2U2H!#|0$Ui2V2H!#|-$Vi2W4SPLO!s4$W!s+$R!s+$Qi2X2WM!s2$Xi2Y2MU!s2$Yi2Z2MI!s2$Zi2[1!sU%[i2\1j!s1$\i2]2m!t:%]!s+$?i2^2fc!s2$^i2_1F!s1$_i2`3y3!sP%`i2a3y3!te%ai2b3y!$?g%bi2c3y28!s3$ci2d3y2!$#T$di2e3y2!$#S$ei2f3y2!$#R$fi2g3y2!$#Q$gi2h3y2!$#P$hi2i3y2!{@%ii2j3y2!tP%ji2k3y2!tP%ki2l3y1!tP%li2m3y1!tP%mi2n3y1!tP%ni2o3y1!tP%oi2p3y1!tP%pi2q3y1!tP%qi2r3y1!tP%ri2s3y1!tP%si2t2y!t5%ti2u2y!t4%ui2v2y!t3%vi2w2y!t2%wi2x2y!t1%xi2y2y!u3%!$Gf$B!s+$Ai2z3s1!s?%zi2{3s1!uL%{i2|2s!t<%|i2}2s!t<%}i2~2s!t<%~i302s!t<$30i312s!t<$31i322s!uF$32i332s!uE$33i342s!uD$34i352s!tG$35i362s!tF$36i372tp!s2$7i382g!s2%8i392ra!s2$9o").
Qed.

  Lemma Lzero : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w1
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv asegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono asegs m m1 ->
    stk asegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells asegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (bv_unsigned w1) 0 ->
    evt asegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 w1 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xb9550) fc None m1 (seg_rom asegs)).
  Proof.
    intros until R. intros MI MU WM ST FR SPLO HR.
    pose_word_ranges.
    do 2 zstep. join Lepi; subst R; rewrite ?lo64_mk128, ?hi64_mk128 by zrange; [reflexivity | apply Z_to_bv_bv_unsigned].
  Qed.

  Lemma Linf : forall ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      y1 y5 y6 y7 y8 y9 y10 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
      (F : bvmap 5 word) (fc : fcsr0) (m m1 : word -> option byte) j R,
    mem_inv asegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono asegs m m1 ->
    stk asegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells asegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    R = mk128 (Z.lor sgn INF_HI) 0 ->
    evt asegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 y10 sgw y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xb9490) fc None m1 (seg_rom asegs)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#$8\p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%~!s%Bg002;Q!u:$2gS1:!u1$!u%&;O1S1<Q19O2g003L!sU%4`S1=Q10Q11Q!uG'>O1pB1!v4$?Q1?g005BQ1>O1g005bS1@g006@g007QS1Af2!sw$8dg00:5g00:US1BQ1@Q1@O2S1Cg00;5S1D!s9%g00;Ug00<2S1EQ18p,2spO2S1Fg00<\S1G!w?1:!s%$!u:&HO1!s$%S1IO1O2S1JQ1FO4g00=:Q1CO1O3f4f3O3g00=ZQ1Af5f4!s4$>k!s4$Q1Jg00@:S1KQ!tA$@WQ!sr'L!so$A5Q1Af6Q1Lg00BHfUfVfWfXfYfZf[f\f]f^f_f`fcf5O>!sX$CcS1MQ!u/3!s%%7!u$'!s$%Q1F!vL$D?S1NQ1@f6g01]lS1Og01_BS1PQ!v4&3sgwO2S1Qg01__!s[$IYS1RO2S1S!uH$GiS1T!v]%1g00I>S1UQ1MQ1R!t4'J7S1V!u]%JS!to'!vi$!s3$7!um%WO2O2S1XeQ1XQ1T!tI&1Q!st,QO2Q1VQ1QQ!sS'YeQ1Yg0168S1Z!y`$16VS1[g01a6S1\g017iS1]!ym$!x7+!x4&^O1S1_O1S1`g00R8S1aQ1`Q1Rg00R[S1b!s4%O2O3S1cO2S1dO2!{G$NQ19f0g00DYS1eQ18!sM$S1fO3i201bpB0120S1gQ!td$Q1f!s]+Q1[f0Q!sp%fO3!sP%!sM'!sq%K!uc$dO2O2Q1gg00XQS1h!sn%O2S1i!sp'f!si$e!s^-E!s/$fO2!sf&g010R!su+6!tQ+!sb$!tR'eQ!vG$a[O6g01:iS1jg01;QS1k!s@$0_MS1l!v'$8Q1cO3O3S1mg01<=Q1\!s>$cO3!t+,m!uf%e!y4$K0S1nQ1Ag00LJS1ofi!yA$fhfgfffefdfcfbfaf`f_f^f]f\f[f?f>f:f=ODg00McfZ!uW'LO2S1!sa%YfXfWfVfUf!y?&fSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@OOf?!sv'!~A5!s/8!s5/:Q!#4o$q!yY%r!~g,s!s1,t!s,%uO1S1v!}'+2S1wg00O2S1xf!#4t$PBQ19O1S1yf<g00PdS1zQ1AO1Q1a!zq$6O1S1{!tx$:!to72!t]&|O1S1}O!~B0S1~Q1bQ1{Q1~!{&$20g01=RQ1k!t,$<!s}$|O1S21!sO$<Q21O2O3!sD'R!s<&!{i%Q1cO4S22!s\$4O1S23g00UFS24g00VUS25Q19Q!s+@g00W!ui&26g00WoS27Q19f@O2Q26O4Q!s5%PO2S28!s8/WO2S2!sr+6!s<&H!s]&S2:!sP+hO2S2;!tJ1!sV'L!sV+<!s8%!#56'2=!sR3D!sR+>O4!t++ZO2S2?!uV7!s^'N!s^+@!s8&UO2S2A!sN3F!sN+B!t++YO2S2C!s~9J!sV+D!s8&RO2S2E!sN3B!sN+FO4S2G!u3$1y!w_=!s_'O!s_+H!s8&VO2S2I!sN3G!sN+JO4S2K!s=&gO2!s~9K!sV+L!s8&SO2S2M!sN3C!sN+NO4S2O!v4'Q1pO2S2P!u2?M!sb+Q!s['fO2S2R!sO3E!sO+S!w<+XO2S2T!t#9I!sV+U!s8&QO2S2V!sN3A!sN+WO4!s$%!#3n5:Q!~n02XQ!~i%Q1yf<Q!~Z&O7Q1hQ!#AD%{O1S2YO1S2ZQ27Q2YQ20O2S2[O2Q1NQ2Zg00XkS2\Q1AQ1wO2Q2[O3dQ1hg00YmS2]g00ZMS2^O2S2_!sZ$!s9$mS2`Q20O1Q2^!sW%!tA$Bg00[mS2a!#Al$2bO1S2c!tI$bQ1DQ!s?$Q22Q23O4O2S2d!tW&cg00\YS2e!s{&dO3dg01>>S2!#;C$9g00c=S2gg00fGS2hQ24!zS=!s+%WQ2V!~d&TQ2U!wx+iO2S2i!sL'QQ2=Q2S!}\-[O2S2j!sF'KQ2?Q2OO4O4S2k!{rC!#3}$S2lQ29Q2:O4S2mQ!#3W+!#3?%fTO2S2nQ2>O4S2oO4S2pQ!zb3!~_'!wx$qQ2BO4S2rQ2CQ!}M%O4f@Q!xs%?!xs%=!xs,O2i211tpB0121!#<C$f0O5Q!#@v&bng01d@S2sQ!#@n%}O1S2tQ1aQ2t!#9%,!s%AH!#9'0!#95,2uO1S2vQ1bQ2tQ2v!#9:$wO!#8P$_O1S2xO2O1S2yQ!#AK+!#<J9!s%:!t2%z!tP;!{d$|O2S2}!#Aa+h!vz$}!z6%!s1$Q2}O3e!s5'y!s5'lQ1{Q18g01d`Q1{!v4$`Q2w!tq$!#C`%5O3S2~g01eHQ2wO1!#@T'2~Q2}!#@T$Q1n!|l$ofj!#@J$i!#@L=@f?f;f>OD!xs'!z//!y98R!y/$!y+'S30!y/@Q1aQ!#>P/!#@2'!#>S-!s5$!vv,S3!v{532!#>\%32!xH$33g01fZ!#>;%2x!#>;&GQ!sc$2O3Q2wO2S34Q23!}r-!|_5!|=6!wv$S35Q!#<;&PQ!u^+!yG6:Q1uO1S36!t~+2S37!|69Q1hQ!#5s'33O2S38!#5s&Q!#5n$2XO2Q38O3dQ!#5Y&Q2`Q33!#5T-!#5<4!u`$O4O2S39!#5<&Q2e!s^%39!su$!#52%Q2gQ!#5$GFQ2E!#5$%CQ2D!#4`'jO2S3:!y+-=!y+$!sF+\O2S3;!w$-jQ2oO4O4S3<!#5$B!#6A$S3=!#6D&S3>Q!#6=/q!#6='!z]2H!z]$JO4!#6A&S3?!w}$AQ!wV%@!wV%>!#4f-!#4a%!|P$!#4a/gF!|b$EQ11Q1^O1S3@Q1aQ3@!#;i04!z`'AO1S3BQ1bQ3@Q3B!ze%CO2O2S3DQ!#3zZ!s%k2{!|b3!s$]S3EO2S3F!#5</@Q2|!#5<%@Q2|!#OD%!|X%GO3S3HdQ3Hg018QS3I!sK'@!#NE&!v2$2sf0!vY%2Q3FO3i221z!t2$2!#6H%3F!#6H'3F!sJ$eQ3Gf0O6i232H1pB2123!sH'D!sH&1jg01hYS3JQ2}g01iE!x5$8Q3CO3O3S3Kg01j0Q2}Q!wx$!#6U&3KQ3F!#6U2k!#6U$j!#6W=Af@f<f?!#6U'!{\5!{:235!{:-!zsB!#6R3!xQ%:!x`1!#6j-!s>73A!x>/L!xQ5M!s95N!#7&&N!{C%Og01kEQ3J!#7,6MO!#N]-!sA0L!sA&3CO4S3P!#7H/!vID!#7H$3FO2S3Q!vT7!#FE4!#7@0R!~h9!#7@0OO2S3S!#7@137O2Q3S!#7@3O!#7@AP!#7@'T!#7@/OO1Q3T!#7@WNQ2M!#7@%?Q2LO4S3!#Ii&kO2S3V!#5j,=Q2J!#7C,]O2S3W!v{,!#7O+QQ2A!vp$S3XO4S3YO4S3Z!#7WB!#8p0S3[Q3:Q2r!#7F5lQ2RQ!#R[$!#8_$S3\!w{$BQ!w\%!{D$yf?!#7F5!}A$!#7F/l1!#Rn$!xz&]Q!#6a4PQ1QQ!#4[$^O2S3_!#4`13E!#4`'3E!#4`%!st%`O3S3adQ3aQ!#4[$3E!#4[2!t+$f0!#4[$!t$'!#4V'_O2S3b!#3N&_!sH$eQ3`f0O6!#4S0]!sB&1jg01mBS3c!uN,3S3dg01mn!ua-!#4L+dQ3_!#4L2l!#4L$k!#4N=BfAf=f@ODS3e!xu'!xT4!x5&!s8%@Q3Q!#=x'PQ3\O4S3f!x#>!#4R<:!#4L9!#I\-!s>+_!#4+-g!#4?4h!s95i!#4R&i!#4R$jg01oAQ3c!#\4,qO1S3k!#4?,h!#4Z/!sA0g!#4u82xO2O3O4S3l!#E70!va/UQ!}>07!y/,m!}I'3WQ3Y!#XA$3fO4S3nfB!#>_<:Q!#`<$!ug/oO2S3p!|L9!#5&0jO2S3q!#5&2RO2Q3q!#5&3j!#5&Al!#5&'r!#5&/jO1Q3r!#5&W>Q2n!#3R%jQ2<O4S3s!#4b%lO2S3t!#3N,qQ2:!#5&,!~<$u!zy-W!zy,2I!zy&S3v!#\KD!#6T0!x/03Q!#6G'!#5/03=Q2R!#UH$3;Q3X!t;%wO4fCQ!wa%B!wa%@!#5/6dQ3_!#5/$!}z$3eQ!xs$!xB9!#Mg6!#Mj7!s%J:Q!#g<,3x!|^3!z#/y!s95z!|{'z!|{%{g01om!#eh3GQ!sc$!|U'1!tE$|!si%|!sE$xO1S3}Q1bQ3|Q3}!st%~O2S40!|m&!|#;!#PV31:Q!#iT+!u#241O2S42!|;G{O2S43!|;3pO2Q43!|;4{!|;A!u;$!|;$44!|;0{O1Q44O3dg020Y!|:B3sQ!{i/3m!{i'3uQ!{@'!z3%f0!z2;i241y!z7$4g00^hQ18!z#$lQ3|!s2$~O3O3Q42g0220Q3oQ41!wY$~!#;x%41O2O5O4g023Ffl!#9^>Q1fQ3_!#p3%ZfYfXQ3FfUfT!#ocJf?f>f=f<f;f:f9f8f7Q1ZQ1@Q1S!#<z1g00E?S45f0O1!#s,%i251R!u`$5!s\'R!s\2f0O2S46!#u0+2Q1iQ45Q1OQ3^!#u{$47O1g024c!s8%g026<S48!s1$1]QS49!#x=&!sT$:Q1V!s4$WO2S4;g027PS4<!yA%g027kS4=!sU'g00TfS4>O3S4?Q4:!#~}$Q4:Q4?!s2%g028HS4@!sX'!yu$]Q4>O2S4AO4Q!t%-8hS4B!tJ'Q!s|%CQ4;!s|';Q4C!s|+9ES4D!sS,AO4!z]%Eg029e!#Al$!#zt-48Q3EQ!uc+3EO2S4FQ1V!sN$!uc$G!t[+Q!uY%3E!tV+HQ4F!tV'FQ4H!s2'@!sN,!uD/Q4B!s~'!sg&IQ4G!s['GQ4I!s2'D!sN,!u:&O4S4JO4!#x-+eQ18!xC$S!y2+ef=f6O6!yd>FTS4K!yd&!#Cb'!y_'3^!sW,46!#D&-3bQ4KQ!yJ&;9!yJ%Q4EQ!ta7K!ta'3_!ta+OiOBOBi263sfEpB2126OB!s-9i272H0!s2$7i281H!s1$8i292H!{_%9i2:4SPLO!s4$:i2;2F!s@%;i2<2ST!s2$<i2=2WM!s2$=i2>2MU!s2$>i2?2MI!s2$?!uv%i2@1j!s1$@i2A2m1!s2$Ai2B1m!s1$Bi2C2fc!s2$Ci2D1F!s1$Di2E3y3!sU%Ei2F3y30!s3$Fi2G3y29!s3$Gi2H3y28!s3$Hi2I3y27!s3$Ii2J3y26!s3$Ji2K3y25!s3$Ki2L3y24!s3$Li2M3y2!wT%Mi2N3y2!#<U$Ni2O3y2!tP%Oi2P3y2!tP%Pi2Q3y1!tP%Qi2R3y1!tP%Ri2S3y1!tP%Si2T3y1!tP%Ti2U3y1!tP%Ui2V3y1!tP%Vi2W3y1!tP%Wi2X3y1!tP%Xi2Y3y1!tC%Yi2Z2y!tB%Zi2[2y!tA%[i2\2y!t@%\i2]2y!t?%]i2^2y!t>%^i2_2y!u@%_i2`3s1!s3%`i2a3s!t0&ai2b2s!t0%bi2c2s!t0%ci2d2s!t0%di2e2s!t0%ei2f2s!t0%fi2g2s!uG%gi2h2s!uF%hi2i2s!uE%ii2j2s!tG%ji2k2s!tF%ki2l2tp!s2$li2m2g!s2%mi2n2ra!s2$no").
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
    mem_inv asegs m1 ->
    munch [(bv_unsigned sp - 112, bv_unsigned sp)] m m1 -> wmono asegs m m1 ->
    stk asegs m1 (bv_unsigned sp - 112) (bv_unsigned sp + -112) ->
    rw_cells asegs m1 (bv_unsigned sp + -112) (saved12 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra j) ->
    (4096 <= bv_unsigned sp)%Z ->
    (0 <= absHi < 2^64)%Z -> (0 <= absLo < 2^64)%Z -> (0 <= r3Hi < 2^64)%Z -> (0 <= r3Lo < 2^64)%Z -> (0 <= bHi < 2^64)%Z ->
    R = DRr sgn absHi absLo r3Hi r3Lo bHi bLo (Z.b2z g1) ->
    evt asegs (divtf3_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc R m)
      (MS (mkR y1 spw gp tp y5 y6 y7 y8 y9 (Z_to_bv 64 absLo) sgw w6 (Z_to_bv 64 bHi) (Z_to_bv 64 r3Lo) (Z_to_bv 64 absHi) (Z_to_bv 64 r3Hi) (Z_to_bv 64 (Z.b2z g1))
               y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 0xb96f0) fc None m1 (seg_rom asegs)).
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
