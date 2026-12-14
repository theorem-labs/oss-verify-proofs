(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_divtf3_round.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 223 lines of code is new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.SF Require Import F_f128_mul_core1 F_f128_mul F_sf_helpers3 F_f128_div_wide F_f128_div_core1 F_f128_div_core2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.P Require Import F_multf3_core F_multf3_tail F_divtf3 F_divtf3_core F_divtf3_wide.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_divtf3_round () := KReplay.lz_vm "#$3@I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4GzFP3Lib3Mem7mem_inv!swh5Image5psegs!swiFrame5munchK!vOA2!vo=prod!yb/!sF81C56Stdlib6ZArith6BinInt1Z3subC!zj@;bv_unsigned!zq>Z!zL/!u;81!vTowmono!swn3stk!vC=ad!uqA3!tXh4Step8rw_cell!yze1P>F_divtf3_round7saved12!u^<2le!z#25Logic2eq00!y<A7Z_to_b!|ye4Spec9SoftFloat4lo64!s{thi!s{f3Lib7ZBridge7zr_word!v]83and!#8=?Z!}W>2lt!zV=pow!u=h8StepFast;sf_evt_step!z?f8!z?';!zF&post!}lomkRK!#:+B2C9!t?]6Common8PropExec7seg_romK!#=vC1!|?AD!|?&_obligation_1K!#=A?5Instr5instr06!sRHmsize04!#7@<bool!#7@i6MState2MSK!#?XG4tree02!sSO1!x[D!sH3!#4o+1!#A>:?!s<2>!tG$!sE+:fetch!~<7!ve30!w,B2!tPZ8is_ecallI!y5M0!#C|ADecodeC:d!s-$_any!#3Op?sf_install_load!{sA6bv_add!#F$H4sext!w1<3nat!#?q=!sE$!}QB:bv_extract!#7[=N!yhM6BvBase@le_bytes_to!yf$K!x~Y>machine_result01!y-A3Sem4core00K!sOJ1!wPI9bvmap_setI!u@Y=!u@'state!#Ipi!zB0load8_directI!#9ogCells4cell00K!sxs5!sxt1!vrq=sf_addr_ztobv!#@$;6of_natC!#7368eq_trans!#=-n9b_addsext!#HYlD!#Le&_!#=B&add!uI87f_equal!sC86eq_sym!vJ<9add_assoc!wqq6!wq$!xnr7sf_refl!xH<ind_r!xHo6!w=$i!#7Y@9bv_!wr%!wI<ind!y1m@!y$'lit_self!xL<7add_0_rC!#6yC5alu64!#C]Galuop01!w,o8alu!w/$!#EZM8!yrq8sf_congT!#>kEn!#?8Enot!w<E2w!#F|o6ret_pc!syo;!sy%_fold!typw1_lit!x^N4!#Nym;stk_release!|K<>pow_pos_nonneg!#Sd74True00!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uM$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#K\=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4f!#:Qj!#D>$:cells_size!tC6;ZifyClasses;rew_iff_rev!sQB5mkre!#>L9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#P,?0!z<I!#9-h4Exec3evt!stm8evt_done!#XZ9x!#qy3!s@,0!sZ83and!uff!#e]15mk128!#cd<lor!tAs6INF_HI!#>UF0!#<Zp0_lit!#C7n5v_lui!#N@<shiftl!#G]Dconca!thqb_lu!#DvN1!#JNqslli!#GnM!#{hI4zext!#HAs!tzL!vI%9!tOo4v_or!vGN!tKp6alu!tMK!ur%:!sRN3!#Kax!#STubtgtC;!s|b!#x:34Walk4Lepi!u$jFModelF:lo64_!#7_$!t#g!#v?&6zr_li!#[w85proj!$$Q=leb!#5]<leb_l!#K$<3lt!sc?tb_lt!u_u!#:we!w\1hi!w\'".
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
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#'+rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%Eg002;Q!u@$2gS1;!u7$!u/&<O1S1=Q1:O2Q10Q11Q!u3%>O1S1?!sc%3LS1@!sD'5!s^%AO1pB1!vH$BQ1Bg003nS1CQ1AO1S1Dg004NS1Eg004lS1Fg006=S1Gf2O2g007NS1Hg008_S1Ig009?S1JQ1EQ1EO2S1Kg009_S1L!s9%g00:?S1Mg00:\S1NQ19p,2spO2S1Og00;FS1P!we1;!s%$!uZ$!s$%S1QO1S1RO1S1SO2S1TQ1OO4g00;dS1UQ1KO1O3S1Vf4f3O3g00<DS1WQ1Gf5f4!s7$=US1X!s7$Q1Tg00>dS1YQ!tP$?AS1ZQ!t+%[O2S1\!t%$?_Q1Gf6Q1\g00A2fVfWfXfYfZf[f\f]f^f_f`fafdf5O>!sX$BLS1]Q!uD3!s%%!yf$^O1S1_O1S1`!uQ'Q1O!vs$BhS1a!wx%CBS1bQ19g00ChS1cf6O1O2fWO3Q!sI$Q!sD'E=S1df7!sD'g00FR!vz%1g00GgS1eQ1]g00HBS1f!t8'H`S1g!up%I<!t|'!yg&h!s6$!tz$iO2S1jO2O2S1keQ1kg00IYS1lQ1Gg00K3S1mfi!t=$fhfgfffefdfcfbfaf`f_f^f]f\f[f>f=f9f<ODS1ng00LKS1ofX!u:%Q1\O2S1!sg%WfVfUfTfSfZfYfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?OOf>!sr'P!yV-!ye52!s+-!s/%!|L$qO1S1r!z%,!u~%sO1S1tO1S1u!s?-2S1vf=g00MZQ1:O1S1wf;g00N<S1xQ1G!w=$OPS1yQ1>!t^$;!t[4!tm>2!sS7!u,/!wk&zO1S1{O1S1|!s7%}!u1/~!uB1O1S20!s951g00P3S22Q1>Q21O2O3S23g00PfS24g00QRS25g00R>S26Q1yQ1=!uH$3O1Q22!s4&!t$$!sa$7!sI'h!sD,!tY$2O3!sA$1!u;$zO1S28O1S2!wv%}O1S2:Q22Q29Q2:!sr%;O5S2!zX%4O1S2=g00R^S2>g00SmS2?Q1:Q!s+@g00T!wi&2@g00UGS2AQ1:f?O2Q2@O4Q!s5%OO2S2B!s8$S2C!s;&UO2S2D!su'@!s<&G!s`&S2EO4S2F!s=&hO2S2G!tP1!sY'K!sY+H!s8&YO2S2I!sN3C!sN+JO4O4S2K!s?&iO2S2L!u[7!sa'M!sa+M!s8&SO2S2N!sN3E!sN+O!us+WO2S2P!s~9I!sV+Q!s8&QO2S2R!sN3A!sN+SO4S2T!u6%UQ1w!wg=!sb'N!sb+V!s8&TO2S2W!sN3F!sN+XO4S2Y!s=&gO2S2Z!t%9J!sY+[!s8&RO2S2\!sN3B!sN+]O4S2^!v:'Q1pO2S2_!u5?L!sb+`!s8&ZO2S2a!sN3D!sN+bO4S2c!s=&VO2S2d!t%9H!sY+e!s8&PO2S2f!sN3@!sN+gO4S2hO4S2i!wI%j!#5m5!#3K$uO1S2k!~j+2S2lf=Q1wf;Q!#4s%O7S2mg00UiS2nQ1@Q1?O1S2o!tD$?Q23O2S2pO2Q1aQ2og00VCS2qQ1GQ1vO2Q2pO3dQ2ng00WES2rg00WeS2sO2S2t!sZ$rg00XES2uQ23O1Q2s!sW%!t9$Jg00YES2v!#?4$2wO1S2xQ2AQ2wQ1LQ!s?$Q2<Q2=O4O2S2y!tW&xg00Z1S2z!s{&yO3dg00ZbS2{!tj$!uS%f;g00\@S2|!v;$pg00\eS2}Q29Q19Q2;O3O3S2~g00]PS30Q!s%7g00]o!#6S331Q1Dg00^N!#=5$_7!s-&Uf0O1O4i202bspB0120S32fi!#4X$`US33!uo%a]S34Q1BO2S35Q1LQ!s4$g00bFS36g00boS37Q1=!xu$7f0!|t=!s+%gQ2f!y9%38Q2dQ2eO4S39Q2LQ2cO4S3:Q!#4>+!|h'XO2S3;Q2^O4S3<O4!~+C!#6?%3=Q2DQ2EO4Q!#5h+HQ2NQ2JO4S3>O4Q!|a3!#4d&[O2S3?Q!#4L$PQ2TO4S3!s{$AO4O5f?Q!wv&v!{<&2=O2S3BO3f>Q1wO5f<O4O2i211x!w#$1Q33g00c_S3CQ2mO2S3Dg00dfS3EQ1Gf;Q1\Q1Ig00fDS3Fg00gVS3GQ31f:O2Q1IQ!s;$hhS3Hf[O1!s8%Q3Hf\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/e!s3/f!s3/iO1Q1UQ3FO1O3!s$=S3IQ!{3:!s%~!s%~!s%w1!~15J!s95K!s95L!s95M!s95N!s95O!s95P!s95Q!s95R!s95S!s95T!s95UfiQ2~f4!#6n%3FO1Q2A!yc,O!#OJ$j:S3VQ2~Q1YQ1OQ1ZQ15O1S3WO2S3X!s<$\g00kVS3YQ3UO1!s\$l6S3Z!~7$~!#9t&YQ1\Q2:O2S3!~C$\!s?&3XO2Q!sS6N!#7=$O2S3]!#D@$2Q3\g00lTS3^Q1pQ2!#7L$g00mjS3_!t-'O6g00oIS3`Q1EQ!#M<&O1S3aQ3[!u>'YQ1[!s}&S3bg00ofS3cQ1EQ3bQ3[g010BS3d!sR$!sO$3O4O6O6g010eS3eQ1OQ3WQ1[Q3U!va$EQ3WO2O5O5O:g012:S3fQ3DO1O;Q1lQ1GQ1nQ2jf>Q!#<V3Q!#JFA!#Iw4!#JF?28O1S3gO1S3hO1S3iO1S3jO1S3!#>+%S3l!x~5m!s95nQ!#J5$3nO2O3S3oQ24Q25Q!#I~/!x|$p!#Ic+!so$!sU$q!#J%5!tH$!#J%%!#Iq$!tm%r!#Iq%3r!sb%sO5S3tQ2=Q2>!#8r&!#D|:!#Dd&fO2S3uQ2XO4S3vQ2Z!#:X%wQ2_Q2iO4S3xO4S3y!#P87!#AA/3z!#AA43{Q2nQ!#A4'3oO2S3|!#A4&Q!#A/$2lO2Q3|O3dQ!#@r&Q2uQ3o!#@m-!#@U4!ua$O4O2S3}!#@U&Q2z!s^%3}!s^$!#@K0!#;N&pQ!#@A'3s!#8/$~Q31Q32ffQ1:Q33Q!#?$,Q36Q!#>v'3q!#>v13:!vh&jO2S40Q3<O4S41Q1wQ!#<m12lQ!#<b3!#<]'Q3CQ3{O2S42Q!#<S,3IQ3TffQ3!#3{:f!#3{$Q3VQ3!#3v-6O1S43O2S44!#3M%3YQ3TO1!#3?'3!#3l03rO2S45O2S46!s?&44!sS83]!z0%2Q46Q!#3\'3sO3Q!#3W$!sD$6Q!#3R'3aQ45!#3J/!sf%S47Q!#3E$47Q45Q!#3@'3r!#3@&Q!#3;$43!s=$T!#3;%43!#3;&Q3fQ42!#360!zj$!zK4Q!#VVJ!#36H1;!#XQ$48O1S49!~Z$4:!~g-4;!~z44<!s95=!#35%4=!}z$4>!#356;!#Tz$4?!#V=-!st$!sZ$@!#3:5!tM$!#3:/4:O1S4A!#3:%4A!sb%BO5S4C!#3:0!s+%KQ!#SD2!#EF&eO2S4DQ2OO4S4E!#EI'4FO4S4G!{`$xO4S4H!#M]8!v[%tO1S4IO1S4!#>d+2S4K!#3J44L!#3J/4>O2S4M!#3J13zO2Q4M!#3J24>!#3J@!uq$O4O2S4N!#3J-!s^$4N!#3JH4BO3O3S4O!#3J%e!#3JA4@!#3J'!#3/$!#7F43=Q2ZQ2EO4S4PQ2GQ3>O4S4QQ2_Q3@O4S4R!#3b/3z!#3bA4LO2S4S!#3b2SfeQ4O!#3b9e!#3b+4O!#3b+3gO1S4TO2S4U!#3b,S!#3b,4O!#3b/4AO2S4VO2S4W!#3b&U!sS83]!zX%2Q4W!#3b+4B!#3b'!sD$!#3b1V!#3b/!sf%S4X!#3b&XQ4V!#3b+4A!#3b2TQ1[Q3S!#3b&T!#3b/S!#3b0!{:$!zc4!#?rE!#3S-!#3bCqO1S4YO1S4ZO1S4[!#31$\!#3:&]!#3M4^!s95_!#3`&_!~H%`!#3`62Q4?O1S4a!#3`/^!#3`&b!#3`6]!#3`3[O1S4c!#3`&c!sb%dO5S4e!#3`/!~{%!{H&wQ!#[i@dO2S4!#T-%4gQ2aQ2bO4S4hQ2dQ2hO4S4iO4S4jO4S4k!#@,7!#3a0!#ZH54m!#3a0`O2S4n!#3a14KO2Q4n!#3a3`!#3aAe!#3a'o!#3a/`O1Q4o!#3aId!#3a$p!#3a%d!#3aBb!#@,44!s8'3vQ!#W@&4qO4S4rQ1wQ!#3P14K!#3PBmO2S4s!#3P2RfdQ4p!#3P9d!#3P,p!#@4,7O1S4tO2S4u!#3P,R!#3P-p!#3P0cO2S4vO2S4w!#3P&u!sS83]!zH%2Q4w!#3P,d!#3P+c!#3P4v!#3P0!sf$S4x!#3P&xQ4v!#3P,c!#3P2tQ1[Q3R!#3P&t!#3P/s!#3P1kf>Q4l!#@4T!#3PK4a!~g%y!~t/z!#3/4{!s95|!#3B&|!~&%}!#?|84?O1!#3?/{!#3?&~!#3?6z!#3?3yO1S50!#3?%50!sb$51O5S52!#?y6!s+%FQ!#mJ:cO2S53!#39$54Q2I!#^{$55O4S56Q2LQ4FO4S57!{^$jO4S58!#fi:4IO1S59!v4+2S5:!#3G45;!#3G0}O2S5<!#3G2lO2Q5<!#3G3}!#3G@!uz$O4O2S5=!#3G/}O1Q5=!#3GH51O3O3S5>!#3G%c!#3GB~!#@&+r!#7T+!#?`$!#7T74D!w7&?Q!#bc%S5@!#DC'5AO4S5B!#3i0!#LwB5;O2S5C!#3i2QfcQ5>!#3i9c!#3i+5>!#3i+4ZO1S5DO2S5E!#3i,Q!#3i,5>!#3i/50O2S5FO2S5G!s?&5E!sS83]!zr%2Q5G!#3i+51!#3i'!sD$!#3i05F!#3i/!sf%S5H!#3i%5HQ5F!#3i+50!#3i15DQ1[Q3Q!#3i%5D!#3i-5C!#3i0!{C$!zt4!#Y/H!#Lt-!#3i-`O1O1S5I!#3:35!#`{45K!#3M%5K!~8%L!#3M54Y!#3H-!sl$!sR$M!#3H5!tE$!#3H,i!#3@%1i!sZ%NO5S5O!#3@/!~J%!#;X/!#X4$!#3F6bO2S5P!{5&QQ2\Q2]O4S5RO4S5SQ2_Q4iO4S5!{?$U!#?Y7!#380V!#385W!#38/5LO2S5X!#3815:O2Q5X!#3825L!#38AO!#38'Y!#38-!s^$5Y!#38IN!#38$Z!#38%b!#38A5M!#pX7!#p6$4hO4S5[Q40Q4qO4S5\Q1wQ!~n25:!~nCWO2S5]!~n3PfbQ5Z!~n:b!~n-Z!~n,3hO1S5^O2S5_!~n-P!~n/Z!~n01iO2S5`O2S5a!~n'_!sS83]!zH%2Q5a!~n-N!~n+!sD$!~n2`!~n0!sf%S5b!~n'bQ5`!~n,1i!~n3^!~n$P!~n'^!~n0]!~n2Uf>Q!zR4!#XgH!~n;!s/%R!~N%c!s,%d!~h5e!s95f!~{'f!}s%g!#?J6r!~{0e!~{'h!~{7d!#?E21QO1S5!#3'&5!#3'%jO5S5k!#?E5!#>`$!#;6%!#W}$!#3'6aO2S5l!#3'%mQ2RQ2SO4S5nO4S5oO4S5p!{J$TO4S5q!#XQ;!v]%sO1S5rO1S5!s0$tO!#3C,u!#3C5v!#3C0gO2S5w!#3C2VO2Q5w!#3C3g!#3CAk!#3C'x!#3C/gO1Q5x!#3CIj!#3C$y!#3C%a!#3CBh!#3C'!~y%!w9/!#XH$!sD&4!#{R'5zO4S5{Q2_Q!#?D$|!#3T0V!#3TBvO2S5}!#3T2OfaQ5y!#3T9a!#3T,y!#3T+!yx%~O2S60!#3T,O!#3T-y!#?D0iO2S61O2S62!s?&60!sS83]!zq%2Q62!#3T,j!#?D+!#3T461!#?D0!#3T$63!#3T%63Q61!#?D,!#3T3~Q1[Q3O!#3T&~!#3T/}!#3T1qf>Q!zc4!#XYH!#3T9!#pz$S64!#34365!s956!#3G%66!~7$67!#?D69!#3G-!sl$!sR$8!#3G5!tE$!#pu0hO1S69!#3G%69!sb%:O5S6;!#?L0p!zz,!#>g$!{$&!#WS$!#3M6`O2S6<!#3M$6=Q2fQ2gO4S6>O4S6?O4S6!s@$A!#?L8!#3/-6B!#3/46C!#3//67O2S6D!#3/2uO2Q6D!#3/267!#3/@!ur$O4O2S6E!#3/-!s^$6E!#3/H6:O3O3S6F!#3/%`!#3/A68!#?L1!#?;$!s2%!#X#$5RO4S6GO4S6HQ1wQ!~v3u!~vB6CO2S6I!~v3Nf`Q6F!~v:`!~v,6F!~v-8O1S6JO2S6K!~v-N!~v-6F!~v069O2S6LO2S6M!~v'K!sS83]!zH%2Q6M!~v,6:!~v+!sD$!~v2L!~v0!sf%S6N!~v'NQ6L!~v,69!~v26J!~v$N!~v&6J!~v/6I!~v1!zq$!zR4!#X#H!~v:!#d%$S6!$'w46!$'w46Q!~v'Q!}f%R!#Wc98O!#Wc/!sq$!sW$S!~{7O!~{34ZO1S6T!~{'T!sb%UO5S6V!#Wc<!s+%CQ!$Fb4_O2S6W!~o&XO4S6YQ2GQ55O4S6ZQ2LQ5oO4S6[Q1wQ!~{%\!#Wc:5sO1S6!#gN+2S6^!#3'5_!#3'0RO2S6`!#3'16BO2Q6`!#3'3R!#3'AV!#3''a!#3'/RO1Q6a!#3'IU!#3'$b!#3'%_!#3'BS!#3''!~a%!#31%{!#78+!#WA$5nO4S6cO4S6d!#3'/6B!#3'B!wm$e!#3'2Mf_Q6b!#3'9_!#3',b!#3'+4yO1S6fO2S6g!#3',M!#3'-b!#3'0TO2S6hO2S6i!#3'&g!sS83]!zP%2Q6i!#3',U!#3'+T!#3'4h!#3'0!sf$S6j!#3'&jQ6h!#3',T!#3'2fQ1[Q3M!#3'&f!#3'/e!#3'1\f>Q!zR4!#WAH!#3$-!#KQ-_O1S6kO1S6!$0x46!$0x46!$0x&6!$0x$6!$0x63gO1S6!$0x,6!$0x&6!$0x66!$0x317O1S6!$0x&6!$0x$6sO5S6!$0x0!~6%!#325VQ3u!#322^O2S6u!#32%vO4S6wQ2Z!#;H%xQ2_Q!#?%$yO4S6z!#?%7!~|1{!~|6|!~|1oO2S6}!~|3^O2Q6}!~|4!$11A6!$11'6~!~|0oO1Q6~!~|J!$11$70!~|&^!~|Cq!$I%=!$Hp$6=O4S71!#W`'72Q40Q6GO4S73Q1wQ!#352^!#35B|O2S74!#352Lf^Q70!#359^!#35+70!#35,[O1S75O2S76!#35,L!#35,70!#350rO2S77O2S78!s?&76!sS83]!zY%2Q78!#35,!$1I+6!$1I477!#350!$1I$79!#35%79Q77!#35,!$1I275Q1[Q3L!#35%75!#35-74!#351zf>Q!zc4!#W`H!#3593j!~d$7:!~w47!$1047<!#32%7<!}w$7=!#?:82!#?:17!$0T%S7>!#345!tJ$!#34+!#3m$!s/$!sZ%?O5S7@!#?25!#>M$!{'0MQ4!#?83]O2S7A!#3+$7B!$OC$5nO4S7CO4S7D!{7$yO4S7E!$0x=5rO1S7FO1S7G!v1+2S7H!#3947I!#39/7=O2S7J!#392{O2Q7J!#3927=!#39@!v#$O4O2S7K!#39-!s^$7K!#39H7?!#39$L!#39%]!#39A7>!#39'!~^%!#3?5=Q2ZQ6XO4S7MQ2GQ5zO4S7NQ2_Q6cO4S7O!#390{!#39A7IO2S7P!#392Kf]Q7L!#399]!#39,L!#39,:O1S7QO2S7R!#39,K!#39-L!#390pO2S7SO2S7T!#39&R!sS83]!zf%2Q7T!#39+7?!#39+p!#394S!#390!sf$S7U!#39&UQ7S!#39,p!#392QQ1[Q3K!#39&Q!#39/P!#390!{:$!zc4!#WEH!#?H:^!~k%V!~~5W!s95X!#39&X!~+%Y!#396|!#34/W!#34&Z!#346V!#?B36O1S7[!#3<%7[!sb%\O5S7]!#3</!~I%!#3B%x!#wp2!$0'%!#3B0\O2S7^!#3B%_O4S7`Q2dQ6>O4O4S7aO4S7b!#??7!#3+0c!#3+5d!#3+0YO2S7e!#3+17HO2Q7e!#3+3Y!#3+A]!#3+'f!#3+/YO1Q7f!#3+I\!#3+$g!#3+%\!#3+BZ!#??1!#>u$!w6&w!#WB'7hO4S7iQ1wQ!~s27H!~sCdO2S7j!~s3Jf\Q7g!~s:\!~s-g!~s,3iO1S7kO2S7l!~s-J!~s/g!~s07[O2S7mO2S7n!~s'l!sS83]!zE%2Q7n!~s-\!~s+!sD$!~s2m!~s0!sf%S7o!~s'oQ7m!~s,7[!~s3k!~s$J!~s'k!~s0j!~s2bf>Q!zR4!#WBH!~s;8!~M%p!~`5q!s95r!~s'!#J#$7s!$H}9{O!#?-0q!~x't!~x7p!~x03!#?-&3!#?-%uO5S7v!#W:;!#Vf$!s2%!$/\%!~j'3?!~`&wO4O4Q2LQ7C!$ha$7aO4!#V|:!#>k$xO!~e-y!~e6z!~e1sO2S7{!~e3cO2Q7{!~e4s!~eBv!~e+|!~e0sO1Q7|!~eJu!~e%}!~e&[!~eCt!#>k+i!#6o+!#>I$!w7/!$/P$7BO4S7~!#Bs'80O4S81!~v1c!~vCzO2S8!$UI31f[Q7}!~v:[!~v-}!~v,1}O1S83O2S8!$UI-1!~v/}!~v03pO2S85O2S8!$UI&84!sS83]!zK%2Q8!$UI,7u!$UI+!#>k48!$UI1!#>k$8!$UI&87Q8!$UI-!#>k28!$UI$1!~v&8!$UI/82O1O;g013PS88Q1:g013nS8!$tB$15AS8:!xt$!#<Y$S!|_&1S!|_$8;O2S8<O2S8!xg$1aQ1:f0!%1s$3i221b!wk$2S8>Q!t,$!vU08<!v$%>!#}n,S!%2}%E!uj'fO2S8?!sX&1SO2S8@O3g015iS8A!uH$?!sU$!%3Z+f0O2S8B!tU+31z!tU$3S8C!tU$E!v6$!s2%:!sM$Q8>!v>$!s4%!|8%!s3&!sm&e!u1'OO2g016ES8D!%4T%O6Q8?g017`S8EQ1O!s8%@f0O6i242H2pB2124!xt0!ur&!xc%!s3$6!u9&8=!t@'g018Ag018iS8F!}H08!$xn$8Gg019U!y\&!s;$!sl+G!uN%1:eO3!#8F&mfj!%5@$i!%5B=?f>f:f=OD!#5x5!#Uh$7`O4Q40Q7hO4S8HQ1wQ81O4f?Q7y!}X$f<!#9HA;!#9K02!s%7!s>$!$&$$O1S8!$6#48!$6#48!$6#&8!$6#$8Lg01:jQ8F!#8|58J!#8|+!sA3!$5v&8;O4S8M!#9%/8H!#5&0A!yM,S8NQ80O4!v'$!#D@5!#8Y-8O!vJ2O7!#8V/8LO2S8P!#8V2yO2Q8P!#8V28!$5#A!u9$O4O2S8Q!#8V-!s^$8QO3dg01;VS8R!|T$!#8,$C!#l%?!s+%SQ2RQ2@!#SZ%m!y/&~!%1U'kO2S8S!vL'MQ2IQ5zO4O4S8TQ!$}hA!$Qj%8UQ2G!#]$$8V!$,p,gQ2W!$R%$8WO4S8X!tA&!~\$Y!sz93!#ab%8ZQ7^Q6vO4S8[!#En'8\!x%$@Q8Of?Q1wf=!wb,O2i251tpB0125!|m'f0O5!#5/%89fjQ!#6'/f!#6'&!$1N$8]O2S8^O2S8_Q!#6'&g01<mS8`Q19f0g01=RS8aQ19g01>7S8bO2S8cO3g01>\S8dfkO1O3!#6R$!#6O0!%:r$O2S8e!t'+Q!s~$Q89fkQ8^O2Q!t%$f0!{@%!ss5E!$uN$fjO2S8f!#6S+!sm&B!sf%Q8eO2S8g!sj33!t_%fj!tN2f0Q!sS5!u4'8dfjO1!sX+f0!sM32n!sM,!#7=&!s\'!s<&3e!t7&j!t7$g01?o!s?$!#<z'fO2Q8D!s:'YQ8f!w[$Q8EQ8f!s;%!u_/_!u#+!t,'bg01AGO6!#?t$fj!#70,]O3S8hO3S8iQ3^fjQ2!s;%!s{3iQ8c!s{+!#7=2k!yd%j!#7?=@f?f;f>!#7='!|M/8XQ8NQ!z|%S8j!{#7!#7/3!#72,6k!#6E2k!#6E&k!zy%lg01B!#T:'f!#6#+1_!#6B0!%B92!zS%O3!vF&m!#6G%!tr%!xX$!|w4!#5[0lO2S8!$\728OO2Q8!$\738l!#5[Am!#5['!$\7/!s^$8oO3dQ!#5VS]Q2\!#5V$3;Q5QO4Q8SQ8[!#5V'!u6$p!wn'VQ2aQ8WO4!%4=D!#6T$S8qQ2L!#6W'!sE%5?Q2!$mL%8rO4Q8N!sj:Z!sj&sQ7AQ6XO4!#6}+O4fAf0f@Q1wf>!#5<-!#57&!zt$!{U%kQ8hO3!z~+kO1f0O5g01CFQ1Gf=Q1TQ1\!%2'&GQ31f<O2!%3e~!%3eRg!s3/h!s3/kO!%4#H8tf7f6g01D]Q1h!$FJ$8uQ1gQ1fQ1hO2Q1]!s1$iO2!s<'jO2!%WF$!%WL%8v!sK'hO2S8wg01EES8xg01Ea!s|%f!#5P$000i262Ha!wT$6S8yQ8wQ8x!sf'!t$/!sF$zQ1EQ1Ug01FES8{O1Q1CQ8{O1g01G1Q1Ef1O2S8|g01GOS8}Q1E!sB%mS8~g01HQS90!s;'I<S9!s-$[S92Q92g01J;S93g01J[S94Q1Eg01KF!s-&i!tJ$3O2S95g01LLS96!s9$SO2S97O3g01Log01MVS98Q1EQ95Q!sI&!#`9$99O4g01N9S9:O7g01NYQ!t]&Q9!t#$;g01O;f0f2!~9$rQ26!}x&rg01Omf0f2O2Q26!#@X$PY!t+$ff1O3O4S9<i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1!wE$:!sr$]Q1Mf0!uK$Q1Yf0!u2$S9=!wP$12:f0Q1OO1S9>i2;7__arith!st$;i2<7__sat3!#J$$<i2=!s7&3!s7$=O8Q!%Zu$!|Z%!#Q&%g01Q8Q8!$:A$2!vA$RNQ!#M4%O!#QQ,!%8X:UO!#GG29?O1S9@O2S9AO3S9B!su,!#Mm%S9!s6$!#>:$EO!yR$0!#Sq%!s9,!xi%S^!s9%f1f0O3O1i2>1y!sR$>!sX'OQ1!$A<&1OO2Q9AQ8@g01T<!t5'!s%/Y!t<0!s19!xI%E!s{%g01Tb!t^+UEQ1Y!t[$2O4O2i2?1m!s]$?i2@1n!s1$@Q1\Q1\!tb'\O2Q9@Q1Sg01Uig01VNS9C!ta,3YQ3!td;9C!sl&3Yf0O1!#W8'9?Q1!$u\&1SO2O<OBO<Q8uQ8vQ8yQ!}d'Q!}_/Q8|Q!}N&Q8~!{e,1Q!}:$Q93Q!}0$Q!|s$VmQ!|Y&9Q97O3O4Q9:O7Q9;Q9<!{K%!{?%!{6%!{--!wv$0Q1YQ9=!#Tv%!{#%Q9>!zm%!zb%!zW&4Q9B!#DK%9A!sg$!zf$@Q1Tf0O4!t#$3f1Q1Of0O6!sD&?Q!%ca%Q8AQ!#Ez+cf>O1O2S9D!#Fx$WTS9E!#A8%o!#A8$nfmflfk!#A@7DfCf?fBODS9F!#=0EOQ2!$e#$Q3?Q5?O4S9G!#='%nO2S9H!#;u3L!#;u$9IQ6WQ5m!#`x$!sW$oO2S9J!#<T9N!s]&KQ8SQ54O4S9LQ7A!sH&8sQ2P!%#g$9MO4S9N!#>:D!$:[%9OQ8pQ4gO4S9P!tX&mO2S9Q!sX4G!sX&RQ3;!%M5$9SO4S9T!#>[;40!sY&UQ8Y!#@H$7^!u&'ZQ2d!%:%$9V!#>l%DQ8dfoO1fCQ1wfA!#>q,3i2A2w!{{%A!x`1d!x`'WQ1:Q!x[%!x';9GQ!wZ+9I!tc$!wI%9JQ!vS1!uL59U!v=%!z$,?!tF%XO2!uR+!uA%S9Y!uDCB2w!#8H$Bg01Xb!z`&n!z`%!z^=`fCfBf>fAOD!z]Fb!xU'Q2a!xR$Q!xE+9R!uD&9WO2Q6=!u|%H!sl7@!#EU&S9ZQ40!ub2!y~39LQ8pQ9M!#Db49I!tA'DO2!#EE$3?Q8r!xk&CQ8dfnO1fBQ1wf@!#i3,9[g01Z5S9\!wE$:g01ZOS9]!s4%Q!s/~!s//B!s%$eQ1a!#I+G9ZQ!$hl%!$uX,!#x?&rO2S9!#x?%9_!~a+{O2S9`!wD4!sB$vO2S9a!sY&b!zI1dfL!zI%cO2!s^,9H!sT&d!#3l,|!sH,!s+$6=!s?&xO2S9e!tD3pO2S9!#Xr%9gO4S9h!#JB+!sR2tO2S9i!sR&jQ4fQ9OO4S9k!#KQ<5m!sb&yO2S9l!sx3qO2S9m!sx&n!u:+zO2S9o!tS9uO2S9p!sY&q!$0v0!$uR%9!z0$!#L@<!sn$wO2S9s!x-&!~U1!w2&t!w20J!t&&u!#qp$!sz8sO2S9v!sO&wQ53Q9KO4S9x!{h&QQ8df|O1fPQ1wfN!#Qe->Q1of|!~|%{fzf=f<f;fyfxQ9tQ9cf:f9f8f7f6f5fwfvfuftfsfrfqfpfofnf4f3f2f1OO!t320!#4D-!{D$HQ1VfOf0!s5&WQ1G!s5-FQ1Gf0O2!#<s%0!#<s&O2S9yO2O2O2i2C2m'pB012CO2i2D2t6!s4$DO2i2E2t5!s4$EO2i2F2t!#=u$FO2i2G2t!#Z1$GO2i2H2a7!s4$HO2i2I2a!sl%IO2i2J2a!sl%JO2i2K2a!sl%KO2i2L2a!sl%LO2i2M2a!#Ai$MO2i2N2t!s4%NO2i2O2t!#7&$OO2i2P2t!#9V$Pf\Q!#3q&!#3c~!#3c]8qQ!$iL%Q2ZQ!|%$!{w+9q!~{3K!zo%z!zo0Q!zF&{!#8H$!#3|06XQ9sQ9uO4S9|Q2LQ!zb%!#8:3hQ9lQ9k!#8:5!#4P1c!tS'}O2Q9d!#5k-9_Q5PQ9ZO4S9~!{p&PQ8df{O1fOQ1wfM!{p4{!{p%zfyfi!{p$xfwQ9}Q9z!{p0!{n5m!{p-!t31!{p:N!{p1!s5%!{Q'!{K'!{E'!{?'!{9'!{3'!{,'!{#'!zy'!zs'!zm'!zg'!za'!z[%f[!zM~!zM0!zDSUQ!$dC%Q3uQ9gO4Q!#7j'9j!zD3J!xo$:0!zD/8!#7P%:1!zD%!#7{06vQ9a!yD$S:2Q2GQ!y6%!zD4|Q9e!z`$!zD4!{q2c!tS'3O2Q9{!|L%!sQ&nQ5lQ8qO4S:4!zD&OQ8dfzO1fNQ1wfL!zD4z!zD%yfxfhfgf;fwfvQ:3Q:0!zD0!zB5l!zD-!t31!zD:M!zD1M!zD~!zD3fZ!z<~!z3V3=Q!$__%Q4DQ9uO4Q!#@E'9w!z33I!x^%5!z30S!z3&6!z3%l!t-07BQ9p!y3$S:7Q2ZQ!x}%!z33:2Q9s!zO$!z34!{`2c!tS'8O2Q:1!|;%!sQ&gQ6<Q8UO4S:9!z3&NQ8dfyO1fMQ1wfK!z34y!z3%xfw!#J9%vfuQ:8Q:5!z30!z15k!z3-!t31!z3:L!z31L!z3~!z3'fW!z'y!yzR2VQ!$ZO%Q4f!#:M$9s!wz'_!yz3H!xM%:O2Q9U!yi%e!yi1_Q9i!xi$S:;Q3uQ!x[%!yi47Q9a!z,$!yi4!{>2c!tB'<O2Q:6!{q%!sQ&uQ6WQ3=O4S:=!yi&MQ8dfxO1fLQ1wfJ!yi4x!yi%wfv!#Pz%uftQ:<Q::fa!yi-!yg5j!yi-!t31!yi:K!yi1K!yi~fV!yap!yXSMQ!$T{%Q53!#9a$9!$I,&9n!yX3G!x<%>O2Q9I!yX%s!yX1wQ9v!xX$S:?Q4DQ!xJ%!yX4;Q9p!yt$!yX4!zt2c!tB'@!zt&Q4!&/Z&9d!{c$VO4S:A!yX&LQ8dfwO1fKQ1wfI!yX4w!yX%vfu!#WR%tfsQ:@Q:>f`f_!yX+!yV5i!yX-!t31!yX:J!yX1J!yXvfU!yPg!yGS`Q!$O$%Q5P!#8u$9!#wy&9g!yG3F!x'%BO2Q9R!yG%a!s{7@Q2!#V1$Q9^!xU$S:CQ4fQ!xG%!yU4?Q9i!yq$!yU4!zq2c!tP'D!zq&Q53!sQ'{!{`$MO4S:E!yU&KQ8dfvO1fJQ1wfH!yU4v!yU%uft!#^#%sfrQ:DQ:B!$$#%!yU%!yS5h!yU-!t31!yU:I!yU1I!yUnfT!yM^!yDSH!$Id&Q5l!#8P$9i!wG'u!yD3E!wr%FO2Q8s!yD%p!yD:I!yD&m!xD$S:GQ53Q!x6%!yD4CQ9v!y`$!yD4!zn2c!tP'H!zn&Q5!%<]&:1!{]$`O4S:I!yD&JQ8dfuO1fIQ1wfG!yD4u!yD%tfs!#dC%rfqQ:HQ:F!&Lx'6f5!yB6g!yD-!t31!yD:H!yD1H!yDffS!y<U!y3S[!~T+6<!#8'$9v!wa'd!y33D!wa%JO2Q8Z!y3%i!y393;!y3&f!x3$S:KQ5PQ!w}%!y34GQ9^!yO$!y34!z]2c!tP'L!z]&Q5!#H_&:6!{L$HO4S:M!y3&IQ8dftO1fHQ1wfF!y34t!y3%sfr!#jN%qfpQ:LQ:J!y1&ZfYf5!y16f!y3-!t31!y3:G!y31G!y3^fR!y'L!xzSQ!~2+6W!#7P$9!#q8&9{!xz3C!wP%NO2Q5?!xz%v!xz92!#iQ%9J!wz$S:OQ5lQ!wl%!xz4KQ9m!y>$!xz4!zL2c!tP'P!zL&Q6<!sQ'U!{;$[O4S:Q!xz&HQ8dfsO1fGQ1wfE!xz4s!xz%rfq!$:B%pfoQ:PQ:N!xx+XfW!#x^7!xz,!t31!xz:F!xz1F!xzVfG!xrC!xiSe!}h+6u!#6u$9m!wY'1!xi3B!w?%RO2Q4g!xi%^!xi:d!xi&H!wi$S:SQ6<Q!w[%!xi4OQ9f!y,$!xi4!z;2c!tP'T!z;&Q6!&QU&9I!{&$QO4S:U!xi&GQ8dfrO1fFQ1wfD!xi4r!xi%qfp!$@'%ofnQ:TQ:R!xg-V!#vg7K!xi+!t31!xi:E!xi1E!xiNfF!xa:!xXSE!}F+7A!#6B$9!#ID&:6!xX3A!w-%VO2Q5!#X%$!y,+!w6&rQ9Q!$$\$:WQ6WQ!w<%!xJ4SQ9J!xf$!xJ3!yt3c!tB'X!yt&!zO$S!x9&FQ8dfqO1fEQ1wfC!x94q!x9%pfo!#D;%nfmQ:XQ:V!x7-U!#{x7JfI!x9&!t31!x9:D!x91D!x9FfE!x11!x$SX!|]+7^!#5H$!$+1'!$#V2df@!vd%Y!$#V%!xU/9P!vr,!wo4WQ9H!x3$!wo4!y32c!t1'Z!y3&Q7AQ9!#<i&EQ8dfpO1fDQ1wfB!wo4!$\t$fofn!#Bf%mflQ:ZQ:Y!wm-T!$$g7!&h?$1OO!t32!wo:C!wo1C!wo>fD!wg$!w^F!$+J1!wB2!$'r$:[!$$H%O!$+a/!$'u@!v=&!$3D,!#?p$lfkQ9XQ:[!v;-S!$'|7!&kT%OO!t32!v=:B!v=1B!v=6f@g01ZiS:\!v1&9[!tu&!$,Y,!#;k$kfjQ9DQ9W!ts-R!$,q7!&mI%OO!$'R=:]!tx/Af@O3S:^!t{,!s8&_!s8$FQ1Gf@O2S:`!$7z,Q1OO4S:aO2S:bO2S:cO2Q2nQ3CQ:]O2Q:\Q:^Q:cf<!s1$_Q:bf;!s1$`Q:af=f0!{7%!s$A!$0]PQ9[OEeO4f^f6O6f_f7O6i2Q2STpB212Q!$e4$i2R2FR!s2$ROBi2S3sfE!s5$SOB!s-'!s$;i2T1H!sK$Ti2U2H!#zY$Ui2V2H!#zW$Vi2W4SPLO!s4$W!s+$R!s+$Qi2X2WM!s2$Xi2Y2MU!s2$Yi2Z2MI!s2$Zi2[1!sU%[i2\1j!s1$\i2]2m!t:%]!s+$?i2^2fc!s2$^i2_1F!s1$_i2`3y3!sP%`i2a3y3!te%ai2b3y!$=w%bi2c3y28!s3$ci2d3y2!#}}$di2e3y2!#}|$ei2f3y2!#}{$fi2g3y2!#}z$gi2h3y2!#}y$hi2i3y2!{;%ii2j3y2!tP%ji2k3y2!tP%ki2l3y1!tP%li2m3y1!tP%mi2n3y1!tP%ni2o3y1!tP%oi2p3y1!tP%pi2q3y1!tP%qi2r3y1!tP%ri2s3y1!tP%si2t2y!t5%ti2u2y!t4%ui2v2y!t3%vi2w2y!t2%wi2x2y!t1%xi2y2y!u3%!$Ev$B!s+$Ai2z3s1!s?%zi2{3s1!uL%{i2|2s!t<%|i2}2s!t<%}i2~2s!t<%~i302s!t<$30i312s!t<$31i322s!uF$32i332s!uE$33i342s!uD$34i352s!tG$35i362s!tF$36i372tp!s2$7i382g!s2%8i392ra!s2$9o").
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
    ltac2:(KReplay.run1z (kr_t_F_divtf3_round ()) [] "#$7]p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%~!s%Bg002;Q!u:$2gS1:!u1$!u%&;O1S1<Q19O2Q10Q11Q!u0%=O1S1>!sc%3LS1?!sD'!uU&@O1pB1!vB$AQ1Ag003nQ1@O1g004NS1Bg004lg006=S1Cf2O2g007Ng008_g009?S1DQ1BQ1BO2S1Eg009_S1F!s9%g00:?g00:\S1GQ18p,2spO2S1Hg00;FS1I!wM1:!s%$!uH&JO1!s$%S1KO1O2S1LQ1HO4g00;dQ1EO1O3f4f3O3g00<DQ1Cf5f4!s4$=U!s4$Q1Lg00>dS1MQ!tA$?AQ!sr'N!so$?_Q1Cf6Q1Ng00A2fUfVfWfXfYfZf[f\f]f^f_f`fcf5O>!sX$BLS1OQ!u/3!s%%7!u$'!s$%Q1H!vL$BhS1PQ1Bf6g01[DS1Qg01\ZS1RQ!v4&3sgwO2S1Sg01]7!s[$HBS1TO2S1U!uH$FRS1V!v]%1g00GgS1WQ1OQ1T!t4'H`S1X!u]%I<!to'!vi$!s3$7!um%YO2O2S1ZeQ1ZQ1V!tI&1Q!st,SO2Q1XQ1SQ!sS'[eQ1[g013PS1\!y`$13nS1]g01^NS1^g015AS1_!ym$!x7+!x4&`O1S1aO1S1bg00OPS1cQ1bQ1Tg00P3S1d!s4%O2O3S1eO2S1fO2!{U$PQ19f0g00CBS1gQ18!sM$S1hO3i201bpB0120S1iQ!td$Q1h!s]+Q1]f0Q!sp%hO3!sP%!sM'!sq%M!uc$fO2O2Q1ig00UiS1j!sn%O2S1k!sp'h!si$e!s^-G!s/$hO2!sf&g00mj!su+6!tQ+!sb$!tR'eQ!vG$_3O6g018AS1lg018iS1m!s@$0\eS1n!v'$8Q1eO3O3S1og019UQ1^!s>$eO3!t+,o!uf%e!y4$IYS1pQ1Cg00K3S1qfi!yA$fhfgfffefdfcfbfaf`f_f^f]f\f[f?f>f:f=ODg00LKfZ!uW'NO2S1r!sa$YfXfWfVfUfT!y?%fSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@OOf?!sv'I!~;1!~J/2!s8-!sD+;O1S1sO1S1t!yX%u!|b/S1v!|s02S1wf>g00MZQ19O1S1xf<g00N<S1yQ1CO1Q1cQ1=!tV$:!t>1!s/%!t9$z!s{01S1{Q1d!s]${!zX%|g01:jQ1m!su$!|n%!s`$}!sO$<Q1}O2O3!sD'T!s<'!{?$Q1eO4S1~!s\$4O1S20g00R^S21g00SmS2!{X$!s+@g00T!uY&23g00UGS24Q19f@O2Q23O4Q!s5%PO2S25!s8/WO2S26!sr'3!s<&H!s]&S27!sP+hO2S28!tJ1!sV'L!sV+9!s8%!#4d'2:!sR3D!sR+;O4!t++ZO2S2<!uV7!s^'N!s^+=!s8&UO2S2>!sN3F!sN+?!t++YO2S2@!s~9J!sV+A!s8&RO2S2B!sN3B!sN+CO4S2D!u3$1x!w_=!s_'O!s_+E!s8&VO2S2F!sN3G!sN+GO4S2H!s=&gO2!s~9K!sV+I!s8&SO2S2J!sN3C!sN+KO4S2L!v4'Q1rO2S2M!u2?M!sb+N!s['!xv$O!sO3E!sO+P!w<+XO2S2Q!t#9I!sV+R!s8&QO2S2S!sN3A!sN+TO4!s$%!#3D5!}l+vO1S2UO1S2V!~d-2Wf>Q1xf<Q!~U&O7Q1jQ1?Q1>O1S2X!t;$>Q1|O2S2YO2Q1PQ2Xg00VCS2ZQ1CQ1wO2Q2YO3dQ1jg00WES2[g00WeS2\O2S2]!sZ$[g00XES2^Q1|O1Q2\!sW%!t9$Dg00YES2_!#AE$2`O1S2aQ24Q2`Q1FQ!s?$Q1~Q20O4O2S2b!tW&ag00Z1S2c!s{&bO3dg01;VS2dQ!#D&&`US2eg00c_S2fQ21!zV=!s+%TQ2S!~g&QQ2R!w{+iO2S2g!sL'NQ2:Q2P!}_-[O2S2h!sF'HQ2<Q2LO4O4S2i!{uC!#4$$S2jQ26Q27O4S2kQ!#3Z+!#3B%fTO2S2lQ2;O4S2mO4S2nQ!ze3!~b'0O2S2oQ2?O4S2pQ2@Q!}P%O4f@Q2Wf?Q1xf=!xf,O2i211tpB0121!#;o$f0O5Q!#@J&`Fg01aXS2qQ!#@B%zO1S2rQ1cQ2r!#8w,!s%AJ!#9%0!#93,2sO1S2tQ1dQ2rQ2tO2O3S2uO2!t&$aO1S2vO2O1S2wQ!#@w+!{X:!s%:!t2%x!tP;yO1S2zO2S2{!#A5+j!vu${!z1%!s1$Q2{O3e!s5'w!s5'nQ1=Q18g01b8Q1=!v4$bQ2u!tq$!#C4%5O3S2|g01b`Q2uO1!#@$'2|Q2{!#@$$Q1p!|g$qfj!#?v$i!#?x=@f?f;f>OD!xn'!z&/!y48O!y&$!y#'S2}!y&;!#>A3!#?b'!#?w1:Q!vq,S2~!vv430!#>U%30!xC$31g01d2!#>4%2v!#>4&IQ!sc$2O3Q2uO2S32Q20!}h-!|U5!|36!wq$S33Q!#<4&MQ!uY+!#B:4!#5d/34!{|4Q1jQ!#5\'3!sK$5!#5\&Q!#5W$2WO2Q35O3dQ!#5B&Q2^Q31!#5=-!#4}4!uS$O4O2S36!#4}&Q2c!s^%36!su$!#4s%Q2eQ!#4iGCQ2B!#4i%@Q2A!#4I'jO2S37!xr-:!xr$!sF+\O2S38!vs-hQ2mO4O4S39!#4iB!#6&$S3:!#6,&S3;Q!#5~/o!#5~'!zK2E!zK$GO4!#6&&S3<!wp$AQ3!wu$xf>!#4O-!#4J%!|9$!#4J/d^!|K$GQ11Q1`O1S3=Q1cQ3=!#Gn04!zN'>O1S3?Q1dQ3=Q3?!zS%@O2O2S3AQ!#3cZ!s%k2y!|P3!s$]S3BO2S3C!#4}/BQ2z!#4}%BQ2z!#NY%!|F%DO3S3EdQ3Eg015iS3F!sK'B!#MZ&!v2$2qf0!vY%2Q3CO3i221z!t2$2!#61%3C!#61'3C!sJ$eQ3Df0O6i232H1pB2123!sH'A!sH&1lg01f1S3GQ2{g01f]!x5$8Q3@O3O3S3Hg01gHQ2{Q!wx$!#6>&3HQ3C!#6>2k!#6>$j!#6@=Af@f<f?!#6>'!{W5!{5233!{5-!zn=!#MVB!s5+:!s>?3>!x9/I!xL5!#<=3S3K!#6k&K!{>%Lg01h]Q3G!#6n5!sf$!#N?+!sA0I!sA&3@O4S3M!#71/!vDD!#71$3CO2S3N!vO7!|h6:Q2UO1S3O!uD+2S3P!~f4!#790LO2S3Q!#79134O2Q3Q!#793L!#79AM!#79'R!#79/LO1Q3R!#79WKQ2J!#79%<Q2IO4S3S!#6t%kO2S3T!#5c,:Q2G!#7<,]O2S3U!v~,!#7H+NQ2>!vs$S3VO4S3WO4S3X!#7PB!#8i0S3YQ37Q2p!#7?5jQ2OQ!#R@$!#8X$S3Z!w~$BQ3PfAQ1xf?!#7?5!}:$!#7?/iI!#RN$!xx&[Q!#6Z4RQ1SQ!#4T$\O2S3]!#4Y13B!#4Y'3B!#4Y%!st%^O3S3_dQ3_Q!#4T$3B!#4T2!t+$f0!#4T$!t$'!#4O'!w#$`!#3G&]!sH$eQ3^f0O6!#4L0[!sB&1lg01jZS3a!uN,3S3bg01kF!ua-!#4E+bQ3]!#4E2l!#4E$k!#4G=BfAf=f@ODS3c!xp'!xO4!x0&!s8%=Q3N!#=l'MQ3ZO4S3d!wz9!#4K<:!#4E9!#I9-!s>+a!#3}-e!#484f!s95g!#4K&g!#4K$hg01lYQ3a!#[g,:!#]d$3iO1S3j!#4@,f!#4[/!sA0e!#4v82vO2O3O4S3k!#Dy0!vd/SQ!}<04!y2,l!}G'3UQ3W!#W|$3dO4S3mfB!#D|5!#4i+S3nO2S3o!|;4!#4l0hO2S3p!#4l2PO2Q3p!#4l3h!#4lAk!#4l'q!#4l/hO1Q3q!#4lW;Q2l!#3<%hQ29O4S3r!#4L%lO2S3s!#38,oQ27!#4l,^O2S3t!zh-U!zh,2F!zh&S3u!#[rD!#6>0!ws03N!#61'!#4q03:Q2O!#Tl$38Q3V!t;%vO4fCQ3ofBQ1xf@!#4q6bQ3]!#4q$!}d$3cQ!xZ$!x84!#M36!#M67!s%J!sb'3i!|?1w!|R3!sC/!#R#3S3y!|o'y!|o%zg01mE!#e73IQ!sc$!|A'1Q1tO1S3{!s@$wO1S3|Q1dQ3{Q3|!so%}O2S3~!|T&!{f:!uH3!v/+uO!u:;40O2S41!|6BzO2S42!|63oO2Q42!|64z!|6B!#\6'43!|60zO1Q43!#\1$n1!|5B3rQ!{d/3l!{d'3tQ!{;'!z-%f0!z,6i241y!z2$4g00\@Q18Q3oQ1nQ3{!s2$}O3O3Q41g01oHQ3nQ40!wT$}!#;]%40O2O5O4g020^fl!#9C>Q1hQ3]!#n~%ZfYfXQ3CfUfT!#nVJf?f>f=f<f;f:f9f8f7Q1\Q1BQ1U!#<_1g00ChS44f0O1!#qx%i251R!u`$5!s\'T!s\2f!xr$5!#s{+2Q1kQ44Q1QQ3\!#tn$46O1g022:!s8%g023SS47!s1$1ZiS48!#w0&!sT$9Q1X!s4$YO2S4:g024gS4;!y<%g025BS4<!sU'g00R>S4=O3S4>Q49!#}p$Q49Q4>!s2%g025_S4?!sX'!yp$[Q4=O2S4@O4Q!t%-6?S4A!tJ'Q!s|%BQ4:!s|':Q4B!s|+6\S4C!sS,@O4!zX%Dg027<!#AQ$!#yg-47Q3BQ!uc+3BO2S4EQ1X!sN$!uc$F!t[+Q!uY%3B!tV+GQ4E!tV'EQ4G!s2'?!sN,!uD/Q4A!s~'!sg&HQ4F!s['FQ4H!s2'C!sN,!u:&O4S4IO4!#vy+gQ18!xC$U!y2+ef=f6O6!yd>E=S4J!yd&!#CG'!y_'3\!sW,45!#Cg-3`Q4JQ!yJ&8P!yJ%Q4DQ!ta7J!ta'3]!ta+OiOBOBi263sfEpB2126OB!s-9i272H0!s2$7i281H!s1$8i292H!{_%9i2:4SPLO!s4$:i2;2F!s@%;i2<2ST!s2$<i2=2WM!s2$=i2>2MU!s2$>i2?2MI!s2$?!uv%i2@1j!s1$@i2A2m1!s2$Ai2B1m!s1$Bi2C2fc!s2$Ci2D1F!s1$Di2E3y3!sU%Ei2F3y30!s3$Fi2G3y29!s3$Gi2H3y28!s3$Hi2I3y27!s3$Ii2J3y26!s3$Ji2K3y25!s3$Ki2L3y24!s3$Li2M3y2!wT%Mi2N3y2!#<P$Ni2O3y2!tP%Oi2P3y2!tP%Pi2Q3y1!tP%Qi2R3y1!tP%Ri2S3y1!tP%Si2T3y1!tP%Ti2U3y1!tP%Ui2V3y1!tP%Vi2W3y1!tP%Wi2X3y1!tP%Xi2Y3y1!tC%Yi2Z2y!tB%Zi2[2y!tA%[i2\2y!t@%\i2]2y!t?%]i2^2y!t>%^i2_2y!u@%_i2`3s1!s3%`i2a3s!t0&ai2b2s!t0%bi2c2s!t0%ci2d2s!t0%di2e2s!t0%ei2f2s!t0%fi2g2s!uG%gi2h2s!uF%hi2i2s!uE%ii2j2s!tG%ji2k2s!tF%ki2l2tp!s2$li2m2g!s2%mi2n2ra!s2$no").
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
