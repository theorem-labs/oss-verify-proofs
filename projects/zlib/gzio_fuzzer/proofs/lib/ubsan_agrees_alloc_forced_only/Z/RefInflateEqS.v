(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqA2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateEqS () := KReplay.lz_vm "#$<YC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z?RefInflateSafeD4COREI47Corelib4Init5Logic3and00!sA82eq!s@49Datatypes6option00!u'l5ZProg3blk!syl<!u{'tate=is_window_blkK!uOC2!uq,7Numbers7BinNums1Z!umn!tr08is_wsizeK!tK?1C!x98not!tdl6ZIface7arr_len!udy9!wX+!u-s5shl32!vc@!sD>8positive03!xU~bitsC56Stdlib6ZArith6BinInt1Z2le!tI~hav!t,~wnext!uP>t!tIy7is_wrap!t+}lens!yLG!yqH1!u|~ork!xM}codes!u3}sane!#3u|length!z[<3pow!#;S9x00I!#:6y!s3%_state!#9Pm:RefUpdWin19updw_cor!vym=!#?J+EqD3IEQ!#7kr<wrap32_range!wy<6shiftl!tKs6!tK%!{N}mode!#4Y}as!#6ey;is_havedict!#3k|flag!#3k}dmax!u3}total!u3}head!t+~ol!t+~bits!#6Ex7codeptr!#Hiz:!#94$c!}m|;is_distc!~w~s_nex!#B^}back!v<}self_!#P-{8is_check!#RR;4bool!yvn!#<10;LIVE!#@/%K!tQA1!tQ~E_offse!y;z9is!t-s!u91:!u9$extra!y=}!t,q!u71<!xu'bits!#4y~!t/q!wL7!#JH}!#6'&!vC}7LENLENS!y\}!#9Bp!wG19!wG$n!#ZY{7is!t+~!v<$dis!#:H}!#XQo!#^l-g!#69z7order_!#5,zCODELENS!#R]8or!#;>{6tbl_eqK!uMycodetype01!t/~!t/$2!t/~!t/$3!#Rb;8eqb_spec!#@I;7reflect00!#XJ<eqbK!#XJ:1!s@83and!sA:2eq!#hv98eq_ind_r!#@s<list01I4!tx&9micromega:ZM!s1';!u5%!w-$!#nf=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!wT%!tXK!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!xPF8!sJF7!vLI1!sqF3!#7,75False00!|HB2K!v9@!|H02!u&D5Psatz06!sOK4!ym>3Pol!#37-!#qN53!t6K2!u|<3nat!sEC1!vBN1!#3D?3!sD@2!|sE2!#I\{et!#rJ~!t/&!#VP|!t/&siz!#f}<3leb!#K%{et!#z>y8arr_bli!#u}<3subC!~E<negb!v1>t!sC>add!#V\A2!#=M75proj2!s~<7eqb_neq!sb89False_i!#7[7;ZifyClasses7rew_iff!t5<4of_N!skB5mkrel!$'E=N00!tu87iff_sym!tL34Znat3N2Z7inj!tm7!sG+9is_nonneg!u8<>pow_po!sN'!#8674True!#C1=:pow!sf&!#9BE5!#:5H5C:!#IVvS4UpdW7sA_con!v5=6leb_l!~F=8le!#FaA8BoolSpec!#Kpm!#t8&!$/,%!}i%!#LuwS:blit!sT%!#Gw8or!#9CF!#JC=lt!v`%!skE4!ylF6!}<+!t7&:!s,%_dec;Z_lt_le_d!wv46Specif7sum!#d|$!uc<1!x4s9!#yF%id!uxE7!#@2=N02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Dispatch.
  Variable flush : Z.
  Hypothesis fastc : FASTC.

  Theorem dispatch_cong : forall s1 s2 c r,
    WINV (mkW s1 c r) -> IEQ s1 s2 -> UW s1 c r ->
    RES2 (dispatch ivar_ref flush (mkW s1 c r)) (dispatch ivar_ref flush (mkW s2 c r)).
  Proof.
    intros s1 s2 c r HW HQ HU. pose proof HW as HW0. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & HMF & HWF & HWB).
    unfold dispatch. rstep gs_eq. cbv zeta. destruct HQ as [[Qm Qrest1] Qrest2]. rewrite Qm.
    assert (HQ : IEQ s1 s2) by (split; [split; [exact Qm|exact Qrest1]|exact Qrest2]). clear Qrest1 Qrest2.
    Ltac tryc lem ftac := lazymatch goal with |- RES2 ((if is_mode ?s =? ?M then _ else _) _) _ =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE]; [apply lem; [ftac | exact E | assumption | assumption] |] end.
    tryc (arm_HEAD_cong ivar_ref) ltac:(exact I).
    tryc (arm_gz_cong FLAGS FTrue arm_FLAGS eq_refl) ltac:(exact I).
    tryc (arm_gz_cong TIME FTrue arm_TIME eq_refl) ltac:(exact I).
    tryc (arm_gz_cong OS FTrue arm_OS eq_refl) ltac:(exact I).
    tryc (arm_gz_cong EXLEN FTrue arm_EXLEN eq_refl) ltac:(exact I).
    tryc (arm_gz_cong EXTRA FTrue arm_EXTRA eq_refl) ltac:(exact I).
    tryc (arm_gz_cong NAME FTrue arm_NAME eq_refl) ltac:(exact I).
    tryc (arm_gz_cong COMMENT FTrue arm_COMMENT eq_refl) ltac:(exact I).
    tryc (arm_gz_cong HCRC FTrue arm_HCRC eq_refl) ltac:(exact I).
    tryc (arm_DICTID_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_DICT_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_TYPE_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_TYPEDO_cong ivar_ref flush TYPEDO (or_intror eq_refl)) ltac:(exact I).
    tryc (arm_STORED_cong ivar_ref flush) ltac:(exact I).
    tryc (arm_COPY__cong) ltac:(exact I).
    tryc (arm_COPY_cong) ltac:(exact I).
    tryc (arm_TABLE_cong flush fastc) ltac:(exact HW0).
    tryc (arm_LENLENS_cong flush fastc) ltac:(rewrite E in HMF, HWF; mred_in HMF; mred_in HWF; destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs); unfold LL; repeat (split; [first [assumption | lia]|]); exact HWB).
    tryc (arm_CODELENS_cong flush fastc) ltac:(rewrite E in HMF, HWF; mred_in HMF; mred_in HWF; destruct HMF as (HCm & Hbx & Hnl & Hnd & Hh & HLs & HT); unfold CL; repeat (split; [first [assumption | lia]|]); exact HWB).
    tryc (arm_LEN__cong fastc) ltac:(exact HC).
    tryc (arm_LEN_cong fastc) ltac:(exact HC).
    tryc (arm_LENEXT_cong) ltac:(exact HC).
    tryc (arm_DIST_cong) ltac:(exact HC).
    tryc (arm_DISTEXT_cong) ltac:(exact HC).
    tryc (arm_MATCH_cong) ltac:(exact HC).
    tryc (arm_LIT_cong) ltac:(exact I).
    tryc (arm_CHECK_cong) ltac:(exact I).
    tryc (arm_LENGTH_cong LENGTH FTrue ltac:(discriminate) ltac:(discriminate)) ltac:(exact I).
    tryc (arm_DONE_cong DONE FTrue) ltac:(exact I).
    tryc (arm_BAD_cong FTrue) ltac:(exact I).
    tryc (arm_MEM_cong FTrue) ltac:(exact I).

    destruct (Z.eqb_spec (is_mode s1) SYNC) as [E|NE'].
    - apply (arm_SYNC_cong FTrue); [exact I | exact E | exact HQ | exact HU].
    - exfalso. unfold MF in HMF.
      repeat match goal with N : is_mode s1 <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
      cbn [orb] in HMF. exact HMF.
  Qed.
End Dispatch.

Section Loop.
  Variable flush : Z.
  Hypothesis fastc : FASTC.

  Lemma WMID_c : forall w1 w2, WMID w1 w2 -> w_c w2 = w_c w1.
  Proof. intros w1 w2 (Ec & _). exact Ec. Qed.

  Lemma iter_cong : forall m w1 w2, WINV w1 -> WMID w1 w2 ->
    let '(st1, w1') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w1 in
    let '(st2, w2') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w2 in
    st2 = st1 /\ WMID w1' w2'.
  Proof.
    induction m as [|m IH]; intros w1 w2 HW HM.
    - cbn [Z.of_nat]. rewrite !iterZ_le0 by lia. split; [reflexivity|exact HM].
    - rewrite !iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
      destruct w1 as [s1 c r]. destruct w2 as [s2 c2 r2]. destruct HM as (Ec & Er & HQ & HU). cbn [w_s w_c w_r] in Ec, Er, HQ, HU. subst c2 r2.
      pose proof (dispatch_safe flush (mkW s1 c r) s1 c r HW ltac:(lia)) as D.
      pose proof (dispatch_cong flush fastc s1 s2 c r HW HQ HU) as R.
      unfold lstep at 1 3.
      destruct (dispatch ivar_ref flush (mkW s1 c r)) as [u w1'|w1'|rc w1'];
        destruct (dispatch ivar_ref flush (mkW s2 c r)) as [u2 w2'|w2'|rc2 w2']; cbn [RES2] in R; try contradiction.
      + destruct R as [-> R]. destruct D as [HW' _]. apply IH; [exact HW'|exact R].
      + split; [reflexivity|exact R].
      + destruct R as [-> R]. split; [reflexivity|exact R].
  Qed.

  Theorem inf_loop_cong : forall w1 w2, WINV w1 -> WMID w1 w2 ->
    let '(st1, w1') := inf_loop ivar_ref flush w1 in
    let '(st2, w2') := inf_loop ivar_ref flush w2 in
    st2 = st1 /\ WMID w1' w2'.
  Proof.
    intros w1 w2 HW HM. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    change (fun w0 : iw => match dispatch ivar_ref flush w0 with ARun _ w' => inl w' | ALeave w' => inr (SLeave, w') | ARet rc w' => inr (SRet rc, w') end) with (lstep flush).
    rewrite (WMID_c _ _ HM).
    set (n := 64 * (ic_avail_in (w_c w1) + ic_avail_out (w_c w1) + 64)).
    destruct (Z_lt_le_dec n 0) as [Hn|Hn].
    - rewrite !iterZ_le0 by lia. split; [reflexivity|exact HM].
    - rewrite <- (Z2Nat.id n) by lia. apply iter_cong; [exact HW|exact HM].
  Qed.
End Loop.

Lemma blit_agree : forall (w1 w2 src : arr) dofs sofs n j,
  arr_len w2 = arr_len w1 ->
  (arr_get w2 j = arr_get w1 j \/ (dofs <= j < dofs + n /\ 0 <= j < arr_len w1)) ->
  arr_get (arr_blit w2 dofs src sofs n) j = arr_get (arr_blit w1 dofs src sofs n) j.
Proof.
  intros w1 w2 src dofs sofs n j HL H. rewrite !arr_get_blit. unfold arr_inb. rewrite HL.
  destruct H as [H|[H1 H2]].
  - destruct ((dofs <=? j) && (j <? dofs + Z.max 0 n) && ((0 <=? j) && (j <? arr_len w1))); [reflexivity|exact H].
  - replace ((dofs <=? j) && (j <? dofs + Z.max 0 n) && ((0 <=? j) && (j <? arr_len w1))) with true; [reflexivity|].
    symmetry. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Ltac ieq_facts HQ :=
  let HQ' := fresh "XQ" in pose proof HQ as HQ';
  unfold IEQ in HQ'; cbv zeta in HQ';
  destruct HQ' as ((Xmode & Xlast & Xwrap & Xhavedict & Xflags & Xdmax & Xtotal & Xhead & Xwbits & Xwsize & Xwhave & Xwnext
                    & Xwblk & Xhold & Xbits & Xlencode & Xdistcode & Xnext & Xsane & Xback & Xself & XLwin & XLlens & XLwork & XLcodes)
                   & Xcheck & Xlength & Xoffset & Xextra & Xlenbits & Xdistbits & Xncode & Xnlen & Xwin & Xlens1 & Xlens2 & Xctbl & Xtbls).

Ltac ieq_xfer :=
  unfold IEQ; cbv zeta; sacc;
  repeat match goal with |- _ /\ _ => split end;
  first [ assumption | reflexivity | idtac ].

Section UpdW.
  Variable t1 : inflate_state.
Variable t2 : inflate_state.
Variable src : arr.
Variable e : Z.
Variable copy : Z.
  Hypothesis HC : CORE t1.
  Hypothesis Hb : is_window_blk t1 <> None.
  Hypothesis HQ : IEQ t1 t2.
  Hypothesis Hcopy : 0 <= copy.

  Let V := wrap32 (Z.shiftl 1 (is_wbits t1)).

  Lemma sA_cong : exists u1 u2,
    updw_core t1 src e copy = updw_core u1 src e copy /\ updw_core t2 src e copy = updw_core u2 src e copy
    /\ IEQ u1 u2 /\ is_wsize u1 = V /\ 0 <= is_whave u1 <= V /\ 0 <= is_wnext u1 /\ (V <> 0 -> is_wnext u1 < V)
    /\ (is_whave u1 < V -> is_wnext u1 = is_whave u1) /\ arr_len (is_window u1) = V /\ is_wbits u1 = is_wbits t1 /\ 0 <= V.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateEqS ()) [] "#';&p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,2HCg0000p,2t1O1g001NS10g001iS11g002CS12g002eS13!sH$48S14!sW,5\S15Q13O1O3S16Q!s\$6>S17g006\S18!sR,8;S19O3S1:pB1000S1;Q!t<$8YS1<Q16O1Q10Q11Q!sd$92S1=!s1%:JS1>!so&O2S1?g00;jS1@g00=@S1Ag00=^S1B!t6$>CS1C!sT-DO3S1EQ1<!t%%Q!sC+Q!t]%FO1S1GO2S1H!tg'I!tW$<Q1:O1S1J!s_'!uC'Q1DO3!sR'K!u;%?bS1LQ19g00@>S1M!tO-N!st$!sC&A]S1O!sC-P!sC$:!up+Q!sa+!tm&Q!s>'O!s>1RO2S1S!tT'T!sg$J!tZ%C<S1U!sW/!u/'O2!tV$M!s?6S1VO2S1W!sw'X!sw'U!sV9!td5!ui+3S1Y!sm'Z!s/'[!sv$F!s+$6!wS+g00CXS1\!uQ/O1O2!s\']!v6-!x{&E6S1^!u,-_Q!xn$FTS1`Q!s%1g00G9S1a!s4$BO1O1S1bO1!s$03S1c!t35G^S1d!t3-eQ1A!t'2Q!s~&!t%,fO1S1g!t+3h!t+5I<S1i!t+-j!t+-a!s/1aQ!u$4!s~&k!|;/J[S1l!vc+A!ta%3S1m!z9/L9S1n!x/-UQ!s5+g00MY!tT'!uE&o!uj1!uT$p!tN%S1qO2S1rO2O2S1sO2S1tO2S1uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20g00N6S21g00NPS22Q22Q21!s+$2!uX&22g00P6S23!t|$p,3srcp,1ep,4copyO4S24Q23f!sA7O3!sl+Q!sg%2!sg85Q23f0!sg8S26!|f%QTS27f1f0O2!xC-8f1O1p,1V!t9&!w7&Q1Mf1!}%,!sK+2!sc&!sJ%O!sJ'0!{z+p,1V!~B%28O1S29!wp$Of2!sg'!|'%!sY$U!t$0!}J+f2!}G$f2O1!#4W&!zD2Q1>!tH%!u/-!#5t%f!yZ$!#6@'3!ty%!t0%S2:O2!s$5i202u2pB0120O2i212u1!s4$1S2;O2S2<f0Q1;Q2!tU%IQ1~Q!s:%!s1$10Q1KQ1}!s:&!s1$10Q1NQ1|!s:&!s1$10Q1PQ1{!s:&!s1$10Q1TQ1z!s:&!s1$10Q1XQ1y!s:&!s1$10Q1[Q1x!s:&!s1$10Q1]Q1w!s:&!s1$10Q1cQ1v!s:&!s1$10Q1hQ1u!s:&!s1$10Q1kQ1t!s:&!s1$10Q1mQ1s!s:&mQ1sf]p,2HbO1Q1H!sF$EQ1G!sF&EQ1Gg00Rog00TLS2=!}p'!wD-2S2>!#;^%!}|&TlS2?Q2>O1S2@!}}%2@Q!}B%p,2HQQ27!|6&2t2O2S2A!se$!#33+VCS2B!sD%1Q!s0%!#3Z$2C!sM/WaS2D!sM+D!sM-E!sM+Q!#7a$!z,$\!sH-F!so/Y?S2G!so+G!sM-H!sM/ZaS2I!sM+I!sM-J!sM/\@S2K!sM+K!sM-L!sM/]^S2M!sM+!#::,2N!sM/_=S2O!sM+O!sM-P!u[-C!u[+!{},S2Q!sH-8!sH+8!sH-R!sH-!t[+!#;o-2S!sH-!tV+1!tV/T!sH'2Q13O1Q!#B]$2!s0+!sM&U!uL/`[S2V!uL+V!sM-W!sM/b9S2X!sM+X!sM-Y!sM%g00cWS2Zg00e7S2[!sR+[!sR-\!sy&!sM$fXS2]!sM+]!sM-^!tH/h:S2_!sM+_!sM-`!v/-l!u`+l!sH-a!so/iXS2b!so+b!sM-!#=l'3g00k6S2d!sM+d!sM-e!t>-!#5o%!sN&O2Q1?O3S2f!sI4^!sI-_O3S2g!sI4d!sI-eO3S2h!sF1i!sF-jO3S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S3!#:i,!}'+Q19O3!w&+lXS33!v['!s0%!v[$!#C'%34!yC+n7S35g00nWS36!#3a,1g010:S37!s|'!#?`%!xJ$n!sw48!ta&35g010ZS39!sr/Q!sm,g012=S3:!tk+:!sr4;!sr/3]S3<!sr=5?S3=!sr+=!sr4>!sr/6^S3?!sr=8BS3@!sr+@!sr4A!sr/9cS3B!sr4S3C!su+;ES3!#73'3D!su4!#79,!sm+g01<gS3FO3S3G!sp+>ES3H!sp+H!sp4I!tg/?dS3J!u[6!}7+1AES3!#75'3!#75+!sJ/BcS3L!sJ+L!sJ-!sG&DBS3!#5v'3!#5v+O2!#J%'3!#7]$7!s+$LQ19f!{%$OQ1Uf0!#6R,2!#A=&g01E`S3P!~20f1O3Q!s:/1!s:%O3S3Q!t8%i221ipB1122S3RQ10Q3G!tF&!t<'3!t</S3S!w?&!s~&!~{'!s6%g01G8f1O3S3T!tJ,!#L/&Q3TO3!wB'i231k!tH$!wS+U!xE9HVS3VO3S3W!t0%J5S3X!tp/1AQ1aQ!#KS%!ts$YQ3S!#DP'!tx2!v4/^!v40!tV%!v+%!tb'Z!t7$Wg01JOS3[Q!#L9'!#5'+g01KmS3\!#8w+!{i-5!so']Q3C!sr$!sj;MNS3^!sj9!s[=NoS3_!#9q+!|;-5!yc,`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3l!#CE$!#67$2CQ31Q!s:$!t&'mf!s='10Q2EQ30Q!s:%!s1$10Q2FQ2~!s:&!s1$10Q2HQ2}!s:&!s1$10Q2JQ2|!s:&!s1$10Q2LQ2{!s:&!s1$10Q2NQ2z!s:&!s1$10Q2PQ2y!s:&!s1$10Q2QQ2x!s:&!s1$10Q2RQ2w!s:&!s1$10Q2SQ2v!s:&!s1$10Q2TQ2u!s:&!s1$10Q2UQ2t!s:&!s1$10Q2WQ2s!s:&!s1$10Q2YQ2r!s:&!s1$10Q2\Q2q!s:&!s1$10Q2^Q2p!s:&!s1$10Q2`Q2o!s:&!s1$10Q2aQ2n!s:&!s1$10Q2cQ2m!s:&!s1$10Q2eQ2l!s:&!s1$10Q2fQ2k!s:&!s1$10Q2gQ2j!s:&!s1$10Q2hQ2i!s:&!s1%!se$34Q3k!xn&!s1$10Q38Q3j!s:&!s1$10Q3;Q3i!s:&!s1$10Q3>Q3h!s:&!s1$10Q3AQ3g!s:&!s1$10Q3EQ3f!s:&!s1$10Q3IQ3e!s:&!s1$10Q3NQ3d!s:&!s1$10Q3RQ3c!s:&!s1$10Q3UQ3b!s:&!s1$10Q3ZQ3a!s:&!s1$10Q3]Q3`!s:&]Q3`g01PPS3n!#^6-9O2g01Q2S3oQ1:g01QUS3p!sH2S3qO2Q3qQ35Q!sN$Q2<f1Q1:p+02mf0O1Q1!#Fv$QQ1R!#L{%!s1$3n!#R[&2Q3oQ28Q3p!s8+S3rO2Q3r!s}&28!s}%28g01R2S3sQ22Q2;!tX$Q!s4&!#VA+Q24Q24O3S3!zf%6!s+$!#M@$!#U#2!uC&!#Ry$S3!#OS$!#Q;$!#^|,!#Rp%3vO2S3!#PG$P!s{$!#T_%!sM0!~{'!#Q'$U!sl5yQ!#^s'3z!t[-?!tT'{!s;-!#cH+!#KV,3|Q2:O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44!#Ta$!#T[$S45p,2t2g01RLS46Q!v<%!vP&5Q25O3S47!uM$AQ44O2S48O2S49g01RgS4:!vy%O2S4;Q46Q47Q48Q!s=&5O2S4<Q46!sc%p,2HQg01SAS4!#G'$9!#=g&1Q17f0!#W2%43O2i241z!tr$4Q!sS7!#W8&3S4!#Bt$!#;B$L!sk&!#Y[&!wW$!w;'!sB'!sh'!wh'f!#Xs+3~!#W{+!tL9!t=+!#Z_%9O2S4?!w@%4@!tV'!xt&f!#ZP7!#YB&4A!uo&!#fQ%4B!tTL!uz'f0!#\c'4?Q3O!um%4?!s:$!#\>%f0!t,&CO1!tN%f1!ta4!{i%!s|&!sV&D!sJ-!zK&!t>'3|!t;$!s$/i251V!t|$5!xw$D!tf,4?O2S4E!ti04DO1S4F!tL%!ve&G!{g&4H!sQ$GQ!tQ'S4I!tT/!tn&J!tX&!t,%KO2S4LO2S4MO2S4NO2S4OO2Q4:!uK%O2S4P!th$EQ4O!s/$?!s%$!sF$!#YA$1!#_e&2@O3S4QeS4RQ4!zr$_S4Sg01T?S4TO1g01TkS4UQ!s3&UKS4VQ17!s3%iS4W!s3'VGS4Xg01VkS4Y!s;'WVS4Zg01X5S4[Q4[g01XUS4\g01Y5S4]!#C\$Y`!u0,^g01ZCS4_Q4^O4g01ZjS4`O7g01[JQ!t$&Q4\O2S4ag01[lf0f!us$35Q37!uS%35g01\^f0f2O2Q37O3dg01]J!yb&1O3O4S4bi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8Q4?f0i297__arith!s<$9S4ci2:5heq_V!s8$:S4dQ4dO4!wA'NQ4d!s2$HQ4MQ4FQ!w2$p-0Q4S!vv$Q!v~&Q!vy&Q!vt,]iS4e!um,ZQ!ve$Q!v`$^MS4f!sB7Q4X!s=9]Q17Q!w%$_1S4g!w%$Q4`O7O6Q15Q4[!tB$_XS4h!sg7f2O6O8Q4aQ4b!vR%!vF%!v=%i2;4__p!#d>$;!uU$Dg01`<S4i!{D%f1!#H5,;f0Q4Gf!~X$2129!vZ%pB0000!vL$IQ4L!|&$P!s;-JQ4K!v^%!x:$7g01`YS4jQ4Tg01a9S4kg01aeS4l!sD%bNS4m!s1%c!sW&cX!#li$2S4ng01d6S4o!s@%d_S4pQ4pg01e>S4qO1O1S4rO2S4sO3S4tQ!s}$Q!sx$Q4nQ!s_$Q4pQ!sR$2S4uO3!s;'qO2S4vO3S4wO3g01e]S4xO2Q!t{$Q4k!sr's!s/'uQ!sU%yO3Q!sP%!y5%O3O3Q!}9,fIS4z!t~%fgS4{Q17f2O2f!yU+O4S4|!yZ'Q!yU9!y9@g01gES4}!w%$`!vK+~Q!yI/S50!yJ'!t2WQ!t,&BO2S51!t$$~!t$+2!t$,!si?!s^&!t`,3O8!z^?<4__x!z^%<i2=4__x!#9m$!#9j$7Q4B!#:G&f2O3S54!s5&2!#7/$55!z~+!{+'<!s+$=!#<`$Q1?f2p+02WO4!{;/Q46!#7e$!#7J&!#il,56Q4dO4!s$/p,1Vf0O6!#=O,4O6!#B$+f5O6!#CC+f9O6!sb,i2>2V0!uK$>f0O1Q29!#DQ&;g01ghS57g01iIS58g01jjS59!so$!#>p&9!s'&S5:!#E293Q5:!#sE85;Q!#EH,Q5:!#EF2Q5:O1S5<p,!#sK5!sC&=O2Q1LQ5=!#@n/!#sK%!sJ&>!s<%!#EW$5>!#?b5!se'!tI&5>Q5=!#s$<!s}&?O2S5@!tk-!#E[%!sE&A!#s3/!#s#2S5B!#@W,0Q57Q58Q!v|%2!v|5CQ46Q5;!vy-5!vy$C!vy:D!vs+Q5CO2S5EQ5!|J$FO2!#Ak0!st$35Q22g01lKS5GQ18!s7%Q3p!#A[$2S5H!x5$2t1n010!s#$20000S5IO1S5J!tK'2!u?%g01lhS5KQ5Ig01nJS5L!vY'!sV$MQ19!u0%g01ocS5Np,1eQ5JO2Q5JO6!us'!s7$!tk&20@S5OQ3pQ2?Q5N!t@&Q35Q17g020^S5P!s;'!sH$Q5J!xr$!t@$QO2O1S5RO2!sJ'5R!uA3S!sJ%T!tJ$O1!wZ'K!s%$IQ!u:%5MQ5Q!u2%!tT$!w?,2S5UQ5SO6S5VO2S5W!sX'V!ud+!sX&Q5TO2Q5T!u_$!s2%!u_+Q5PQ1M!wG+Q2?g021;S5XQ5QQ!tr'Y!vJ&8!s%$WQ5YO2S5Z!vT&Z!uP-101S5[O1S5\!|a$[O1!wl&[!vE$XQ5\!s}&O2Q5[!sa1!s4?!t~'!yG/r!{/+Q5:!#Dl%!{+,]Q5:!w;3^O1S5_!yV2!w8$^Q!yL,!sL$`!vf5_O2Q5_!yG-_!vf,!yB:Q!y=4_!y=$!t1$a!v}%b!y=-b!u$01S5c!sJ%d!y=8!u''5`Q5a!t{'UQ5cO6S5eO2S5f!sH'e!uE5dO2Q5d!y,%d!uE2!y,3!x%$aQ!t]'g!v'&!y$%fQ5gO2S5h!v5&h!y$3iO1S5j!y$$i!y$+i!s}'j!s}&O2Q5i!y$MO3!#NU+35g021XS5k!w=$!#3m+!yG1p!#LU'5l!#3i:mO1S5n!y97m!y9-!sL$o!vr5nO2Q5n!y9-n!y9Vn!y9$!t1$p!w6%q!y9-q!u$3r!sJ%s!y98!u''5oQ5p!y9-rO6S5tO2S5u!sH't!uE5sO2Q5s!y9%s!uE2!y98pQ!t]'v!v'&!y9%uQ5vO2S5w!v5&w!y93xO1S5y!y9$x!y9+x!s}'y!s}&O2Q5x!#3;^f0Q!~w8zO1S5{!xd7z!xd-!sL$|!vE5{O2Q5{!xd-{!xdV{!xd$!t1$}!va%~!xd-~!~w260!sJ$61!xd8!u''5|Q5}!xd,60O6S62O2S63!sH&62!uE461O2Q61!uE$!s2$!uE/!xd8}Q!t]'4!v'&!xd$63Q64O2S65!v5%65!xd266O1S67Q18Q66!xd'66!s}&67!s}&O2Q66!~wOi2?1b!~|$?!#^E%!xw+5<!xS7:!vN'?!xK5<O2Q5<!xK-<!xKV<Q5>!v@%8!xC,68!zE26!x9$S6:!xC8!ts-5>!xC-9O6S6;O2S6<!xC';!xC5:O2Q6:!xC%:!u=2!xC8>Q!t]'=!u{&!xC%<Q6=O2S6>!xC&>!xC3?O1S6@!xC$?!xC+?!xC'@!s}&O2Q6?!xCN2Q3rg0228!#Y;$Q3rQ5kO3S6AQ29!#Gc%29Q6A!s2%g022Sp!#i,&f0O4S6B!#Kb2!#8x<q!#8m96CO1S6D!yZ66C!#3/+!sL%E!wK5DO2Q6DO6O2S6F!#@;%8Q6F!v,$!yjR6DQ1O!t9&G!wo%H!yr-H!u03I!sJ%J!yr7!u3+6EQ6G!yr-I!tz%K!uR-KO1!uO5JO2Q6J!sS%L!s5%18Q6L!uO/!y|11O!yd$K!y-&1O!t$%!tu%O2S6MO1!sj$M!yZ%8Q6M!z0&M!z03NO1S6O!sT$N!z0+N!z0'O!s{+Q6N!z0M!y,7pQ5<!#?#$6P!#ES0?Q!$>9,5A!t>&1!#Ee&!#9i46QO1S6R!y`7Q!w4-!sL$S!w75RO2Q6R!w7%T!y`,T!y`XR!wE$!t9$U!y<%V!y`-V!u001S6W!sJ%X!y`8!u3'6SQ6U!y`-W!tz%Y!uR-Y!y`7XO2Q6X!sS%Z!s5%18Q6Z!y`DY!y`-YO1Q!tu%O2S6[!y`&[!y`+[!y`&!#KG1S6\O1S6]!sT$\!y`+\!y`']!s{+Q6\!y`MS6^O3e!#3s?!ya&p,2t1!#L81!#457_O1S6`!yS7_!w#-!sL$a!w&5`O2Q6`!w&%b!yS,b!ySX`!w8$!t9$!#J<$6d!yS-d!yS3e!sJ%f!yS8!u3'6aQ6c!yS-e!tz%g!uR-g!yS7fO2Q6f!sS%h!s5%18Q6h!ySDg!yS-gO1Q!tu%O2S6i!yS&i!yS+i!yS&!#Kr1S6jO1S6k!sT$j!yS+j!yS'k!s{+Q6j!#45M!ySR1D!ySDlO1S6m!yS7l!w#-!sL$n!w&5mO2Q6m!w&%o!yS,o!ySXm!w8$!t9$!#LY$6!#LY,6!#LY26!#Jz$6!#LY7!u3+6nQ6!#LY,6r!tz%t!uR-t!yS7sO2Q6s!sS%u!s5%18Q6u!ySDt!yS-tO1Q!tu%O2S6v!yS&v!yS+v!yS&v!yS3wO1S6x!sT$w!yS+w!yS'x!s{+Q6w!ySN!yG5!#:W11@!#:T0!#:R@yO1S6z!yP7y!v|-!sL${!w#5zO2Q6z!w#%|!yP,|!yPXz!w5$!t9$!#ME$6!#ME,6!#ME27!#Kf$7!#ME7!u3+6{Q6!#ME,70!tz$72!uR,72!yP671O2Q71!sS%3!s5%18Q73!yPC72!yP,!t$$!tu%O2S74!yP%74!yP'74!vP%74!yP275O1S76!sT$5!yP'75!t$&76!s{+Q75!yPMO3eQ5;eQ46Q5DQ5F!#fF&!$3'+7!#4B;5H!#4B/!u[$!$Xg3!ta$O1S77!#4^22!z4278O1S79!z4678!w`-!sL$:!wc5!vS$9!wc%;!z4+7;!z4W79!wq$!t9$<!u5%=!z4,7=!u03!#OZ$7?!z47!u3+7:Q7<!z4->!tz%@!uR-@!z47?O2Q7?!sS%A!s5%18Q7A!z4D@!z4-@O1Q!tu%O2S7B!z4&B!z4+B!z4&B!z43CO1S7D!sT$C!z4+C!z4'D!s{+Q7C!#4^_3pQ18Q5!t=$E!t[$S7F!#4q,C!yt4!sS&GO!#HR3C!wf3HO1S7I!yp7H!wD-!sL$J!wG5IO2Q7!#M8$7K!yp,K!ypXI!wU$!t9$L!yL%M!yp-M!#4~2N!sJ%O!yp8!u3'7JQ7L!yp-N!tz%P!uR-P!yp7OO2Q7O!sS%Q!s5%18Q7Q!ypDP!yp-PO1Q!tu%O2S7R!yp&R!yp+R!yp&R!yp3SO1S7T!sT$S!yp+S!yp'T!s{+Q7S!ypMS7U!#gW-1!$<o/7!#B=J!#4y1f0!yz3!#4n7VO1S7W!y|7V!wP-!sL$X!wS5WO2Q7!#MT$7Y!y|,Y!y|XW!wa$!t9$Z!yX%[!y|-[!u03\!sJ%]!y|8!u3'7XQ7Z!y|-\!tz%!#p`,7^!y|7]O2Q7]!sS%_!s5%18Q7_!y|D^!y|-^O1Q!tu%O2S7`!y|&`!y|+`!y|&`!x}3aO1S7b!sT$a!y|+a!y|'b!s{+Q7a!#4nM!y|59!#;pBC!yJ8cO1S7d!yJ7c!vv-!sL$!#r947dO2Q7!#r9$!uu%d!yBVd!w#$!t1$f!xv%g!yB-g!u$3h!sJ%i!yB8!u''7eQ7f!yB-hO6S7jO2S7k!sH'j!uE5iO2Q7i!uE$!s2%d!y8;!x,&fQ!t]'l!sS%58!x|$kQ7lO2S7m!v5&m!y+3nO1S7o!y+$n!y++n!s}'o!s}&O2Q7n!y+N!#3^5!#zZ-CQ!#A;0S7p!#:J5qO1S7r!y$7q!y$-!sL$s!va5rO2Q7r!y$-r!y$Vr!y$$!t1$t!v}%u!y$-u!u$01S7v!sJ%w!y$8!u''7sQ7t!y$-vO6S7xO2S7!#Hd&7x!uE5wO2Q7w!y$%w!uE2!y$8tQ!t]'z!sS%!y$&yQ7zO2S7{!v5&{!y$3|O1S7}!y$$|!y$+|!s}'}!s}&O2Q7|!y$M!#zZ0Q!#zU@5l!#3':~O1S80!y%7~!y%-!sL$!#6~480O2Q80!y%,!s7$!y%R80!y%$!t1$2!v~$83!y%,83!u$284!sJ%5!y%8!u''81Q82!y%,84O6S86O2S87!sH'6!uE55O2Q85!uE$!s2%0!y%A82Q!t]'8!sS%!y%%87Q88O2S8!#~i$Q89!y%28:O1S8;Q18Q8:!y%'8:!s}';!s}&O2Q8:!#3'^f0Q!~g78<O1S8=!xd68<!xd,!sL%>!vE5=O2Q8=!xd-=!xdV=Q1O!t1&?!va%@!xd-@!~g28A!sJ%B!xd7!u'+8>Q8?!xd-AO6S8CO2S8D!sH'C!uE5BO2Q8B!xd%B!uE2!xd8?Q!t]'E!sS%!xd&DQ8EO2S8!#qM%8F!xd3GO1S8H!xd$G!xd+G!s}'H!s}&O2Q8G!~gT!#zE37E!xN65!#si,5CO1S8I!#5p4EO2Q7E!#87,E!#87UEQ1O!t1&J!vK%K!xN-K!zP3!#Kw$8M!xN7!u'+8IQ8J!xN-LO6S8NO2S8O!sH'N!xN5MO2Q8M!xN%M!uE2!xN8JQ!t]'P!sS%!xN&OQ8PO2S8Q!xN&Q!xN3RO1S8S!xN$R!xN+R!s}'S!s}&O2Q8R!xNN2Q3rQ!#ypQ!#8;78TO1S8U!~U7T!~U-!sL$!$=Z48UO2Q8UO6O2S8W!#?Q%8Q8W!#JdV8U!~]$!t9$X!w2%Y!y5-Y!u03!#K0$8[!~]8!u3'8VQ8X!y5-Z!tz%\!uR-\!#Jd58[O2Q8[!sS%]!s5%18Q8]!#JdB8!#r4&1O!t$%!tu%O2S8^!#Jd$8^!#Jd&8^!yK&^!yK3_O1S8`!sT$_!yK+_!yK'`!s{+Q8_!yKMQ7U!#laM2!#s65!yS4aO1S8b!yS7a!w#-!sL$c!w&5bO2Q8b!w&%d!yS,d!ySXb!w8$!t9$!#rj$8f!yS-f!u001S8g!sJ%h!yS8!u3'8cQ8e!yS-g!tz%i!uR-i!yS7hO2Q8h!sS%j!s5%18Q8j!ySDi!yS-iO1Q!tu%O2S8k!yS&k!yS+k!yS&k!yS3lO1S8m!sT$l!yS+l!yS'm!s{+Q8l!ySU!#e;&p+01l!#4,'!s7&h!#40>p!%:h-9!yC,!z+&!#mH,!#fH-!z@CnO1S8o!z@7n!wl-!sL$p!wo5oO2Q8o!wo%q!z@,q!z@Xo!w}$!t9$!#sW$8s!z@-s!u03!#LY$8u!z@8!u3'8pQ8r!z@-t!tz%v!uR-v!z@7uO2Q8u!sS%w!s5%18Q8w!z@Dv!z@-vO1Q!tu%O2S8x!z@&x!z@+x!z@&!$A11S8yO1S8z!sT$y!z@+y!z@'z!s{+Q8y!z@N!yj5!#f01!yY-7G!#s{2!#Fn3{O1S8|!yP7{!v|-!sL$}!w#5|O2Q8|!w#%~!yP,~!yPX|!w5${O1S9!#sW$91!yP,91!#4j19!#M$$93!yP8!u3'8}Q90!yP,92!tz$94!uR,94!yP693O2Q93!sS%5!s5%18Q95!yPC94!yP,!t$$!tu%O2S96!yP%9!$B&%8Q96!vP%9!$Au1S97O1S98!sT$7!yP'97!t$&98!s{+Q97!yPMO3eQ5D!#s{$EQ5BQ4!$_V$C!s+$E!s+$F!s+$H!s+$J!s+$L!s+$N!s+$!$}S$!%Hc+p,1V!$^3$S99Q10!$u%%4DQ2uO2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9BO2S9CO2S9DO2Q10Q!%A#$!%@4$!%?F$!%>X$!%=j$!%<y$!%<5$!%:S-!%7A'9O2O2S9EQ!%9h&!%9c%9FQ3cO2S9GO2S9HO2S9IO2S9JO2S9KO2S9LO2S9MO2S9NO2Q46Q2CQ9Dp+02L!s4$EQ9Cp+02H!s4$FQ9Bp+02D!s4$HQ9Ap+02@!s4$JQ9@p+02!$}s$LQ9?p+028!s4$NQ9>p+024!s4$PQ9=p+020!s4$QQ9<p+01lQ46Q99Q9;!$fz$!${X%9!$w>$DQ9:Q!$wS%DQ2u!s2&2UQ2tp+01\!s4$WQ2sp+01X!s4$YQ2rp+01T!s4$\Q2qp+01!s^%^Q2pp+01!u\%`Q2op+01!u\%aQ2np+01!u\%cQ2mp+01!u\%eQ2lf{!s1$fQ2kfw!s1$gQ2jfs!s1$hQ2ifofn!$hw0!s$EQ46Q34Q9Nfj!s1$8Q9Mff!s1$;Q9Lfb!s1$>Q9Kf^!s1$AQ9JfZ!s1$EQ9IfV!s1$IQ9HfR!s1$NQ9GfNQ46Q!xu$Q17Q9Eg0234Q3Q!$rx$g023SQ2e!{D%g024:S9PQ!%LF'O1S9QQ!s8+1!s8%RO3S9Sg024Xg025=S9T!zO$1Q9TO1Q9P!su%O1Q9TQ9Tg025[!s9%Q9Pf1!sI$f0!%C4&9Tf1f0O3g0268!%^H$O3i2@1ypB012@i2A1x!s1$A!tg,Q9Q!$m8%9QO2!tm,Q9R!s>'RO2O<f~O4Q!tz$6YS9U!uP/!$jH%!sf$!s@+1!s@/RO2g027<Q1oQ1qO2S9V!%$&&oO2!$k0&qO2!s<'r!$jy&!%$1%9W!sK'oO2S9Xg027dS9Yg028@!s|%!%,?$0000i2B2Ha!u_$BS9ZQ9XQ9Y!sf'!t$/!sF$[p-!~d$!${^3z!s<$!s+/!$uA$f!sB8{Q17f1O2S9\!$ul-!s2;!s@=!$vCAg028dS9]!$|rVQ4_Q!$v`+!%i7$!%g[%O2S9!$u&&!smA9^g029HS9_!$}a,7!$v;+!$}\83O6S9`!$v#<!$uw$!$}]+!|q$f2!$uL3;f0Q4if8f7O3!$uE$i2C7__sat15!s7$Ci2D!s7&!t0%Di2E5cstr0!s5$Ei2F4cstr!s4$Fi2G6Xself!sD%G!$v<$O2i2H2Hi!t_$H!s+$2!~i$UQ3bfF!s1$ZQ3afB!s1$]Q3`f>f=!#4C=1!$ra,2BQ5CO1!s-$:O1S9a!$rZ-2D!sD&D!sD$!$ru/\!sA%1\!sA42G!s\&G!sA5I!sA&I!t=&b!sD0K!sD&K!s_5M!sA&M!sA5!#\u$!s-$!sA27GQ5A!s70EQ5<!u=0!s~&5=!s</8JQ5>!s7,!%_8'!ui&4!tR5V!tR&V!sA5X!sA&X!sA12ZQ2[!sA&[!v+&c!sD0]!sD&]!sD&d!s}0_!sD&_!wa5l!tv&l!t[5b!s\&b!sA23Q2d!sA&d!sw5=!v3$IO2Q5@!s?51^!s`$S9eO2!s9-!u&$fO2!sW6!t9%!sT,!tA&!sQ$!sN/i!t#&g!sQ,i!t#&hO2!%UN$!s$O!tW,9bQ!%]R+Q33!ur%33!ur&!${p/35Q36Q9a!%ZY/Q1n!w+&n!sZ;9!sZ43:!t6&:!sZ;<!sZ5=!sZ&=!sZ;?!sZ5@!sZ&@!vL&i!s]6B!s],S9j!s`'!~P&3!~P%S9k!$~u49aQ3FO3S9l!s['H!s[&H!tq;J!tq/!sn'3!~M&3!~M53L!sA&L!sA+!s>%!}e&3!%%e%9m!%[C-!sf$!#Gk/5=O!%[/'!%W`%8I!%Wm,5?!%Wf4Q10Q9l!so29mO2O2S9n!sr09eQ!%ZL,9f!%ZE/!%Z@-!v[1VO3S9o!sm$XQ3YQ9n!tr29e!tr-9f!%YZ:!tx$oQ3[Q9hQ9gQ3\Q9cQ9i!%Y1&Q9!%Ps$!sF+^!sF'!s:-_Q9dQ9k!%XD+!|M=S9peQ9peQ5EeQ!#IO$10Q!%FL$!%C7$29Q4!$dL%S9q!s>$A!%B|+9rQ3~O2S9sO2S9tO2S9uO2Q!#J+%@Q9u!s/$?Q2:!%:C%9VQ9WQ9ZQ9[Q4ci2I6__sat!%;:$Ii2J!s6%!#<n$J!#;w$S9v!sd5!#B899\!%87B!#@m\51!%6W&9wQ9!s-$x!#@&'9w!#?gHS9y!u1&!zK$f1!#Ez&!#Cg$z!y'-!#?|%S9{f0Q1U!$hg$rO2S9|p,1V!%6W$!#@8%!v^%!vT1}!%BQ'9tQ9v!xO$qQ9s!xC$!vnl!%BQ953O6S9~!%;YB!v`-!wHC9!wH-!%:v>!#Cu54CQ!%BR&!|q$zf2!#J-&f2!#J,0!#D>1!w1%f4p+02X!%:d/!w30!%Bp+!{y$!|3$!%C,,3{Q3}!{h61!%<T$!%A7'w!%@v1!#JO+!%@NC!%>b,52!v;H!%={&11Q17f0f1O3Q54!u|4!%=b+p+02Y!z/=!u_$|Q2:Q56Q9}!#Ez15Be!s4,!tN$>f0O1i2K1ri2L1ei2M1nn10212?12K01021112L1112M!t0$?!s+$Ki2N3WN!%=j$Ni2O3WH!s3%O!#QN$n20!#\O$1012!s/$00i2P1a!se$Pi2Q2Z!sW%Q!%]%$JQ!%\16!%Xo%!uL$tQ49Q!%X6/!%X'1p+039!st$3up+02j!&/r$Wp+02g!&0c$!#U[$uQ43!}3<!x}3!%H&:rO1S:0O2S:!y:$v!%GF%S:!%Gs&:!%GR7!#Pc53O2S:3f2!#P=W!#6IX!#P2$fO2S:4!~20!#OE:5O6S:5!#Om-!{hD!t~;~!%Hp`^Q4_Q:4!t~'!|~/S:6O8!#4DI=i2R4__x!$+5$R!#4X/!s%&0Q1Uf2f0O2f3O2Q54Q55!#4q,LQ19f5O2S:!}u'4f5!#?7&S:8!#5#1!~/2!s+$R!#59'1V!%c:0!$$C,5f6f7p+038O8!~U%i2S!#=8$!~_%Si2T!#Ro%!#RB$T!~j-wQ4!|M$1NQ3v!#5T8!#=UUw!#<aMS:9Q17Q3OQ!#<G0S::!%y2-p+03<!%S~/S!uC1!#7_9!}f9!}]':0O1S:;O2S:<!sB&:1!}d$!}f+=!}f'=!}f/S:>!}i9!#[j%2!}s&4O2S:?!}i$:3!}d~Q1a!%RR&:@Q9!#[--!s?&!sA$A!#[%G51!|S$A!#Z|5!}IV:A!%S00:B!suDf!t4\!%[c+S:C!#3Pf@!#3P2!vXF!ub+!#3u$!#3wH!#3o$i2U4__x!#<l$UQ!{&/!#3w&3O2S:DQ1Lf0f3!#N$+f4f!#Ty'f5!#So$!#4<&S:EQ:7Q1Lf4f5!#B&3!#4/BUf0!$gF-!#460M!#46<!}\5!#Fk$1PQ41!}g6:9Q!~R%O!~R-8!~R?6Q3xQ40!#GS:!#7V/!}gD:3!#<HP!#G{:0!%bw+!~Eo51Q9!}K-S:FQ!#<`F!||E!|6E!#h<]!~T,G!#>z:6O6S:H!|pN9!|p6!|rO!#=c$i2V4__p!%XI$V!yD34B!#KT/1Uf1f3O2f4!|}-3O3Q:EQ10Q:7f8O2Q1Uf5f6!|n@!#=}=!s+$Vf0Q9|Q!#=x-!|v%!%_=+f6f7f8p+02RO:!|&;!#LF,zQ3~Q3y!#FPA!#;k=!s%%:;O1S:IO1S:JO1O2!sL0:JO2S:K!#G/+:<O3!#<3'!t$3:K!sc1IO2S:L!#<e-!sX4L!#=4,y!sMIs!sM<!tt,K!#Hj0M!#>&&M!#>&-!s$'!#3F7:3f2Q!#=x%!%iB+:N!%iB^Q4~!~J$!#FD3!sr;!t1]A!#GO6!~nZ:FQ!}~1!#>k[!upL!#4jEw!sjDG!us0!s$/!#3ZQU!#JE67!#3C$!#Ws$f!#3H-2f3O3S:O!#3m/2f5O2f6!sK+6f5!#=l'7!#=l0!#=i$Q19f7!sU+7f8!#c;,!s+G!#>07!#K?/8!#>/7!#4A/5!#4C'39p+03=O<!#4HE!#Yh8!#4EBt!}h/P!}h'P!#ST7!}>E!#:zV!#Rs$!|J,!{\G!zhE!#Rz,!#Q_N!z>F0Q:D!#:X-!y]3OQ!#QEM!y29!#DE2?f5f7p+02S!#CK$9!x};!#]$/!#DB49yQ9{!#`r'p+02Q!#]t/!#E51!s$/i2W2F!#Ea$Wi2X2F!v[%Xi2Y2F!sj%Y!#^,1Qf0O1!#]vHZ5Xtbls!s]$Zi2[5Xctbl!s5$[!#]z>\1!$#5$\i2]6Xlens!#?h$]!s[+1!s[3!sV'^!sV%!%x[$^!sVE_4Xwin!s4$_!sTE`5Xnle!sU%`!sUEa6Xncode!s6$a!sVEb9Xdistbit!vR%b!sYEc8Xlen!sX+c!sXEd6Xextr!$1r$d!sVEe7Xoffset!s7$e!sWEf7Xlength!s7$f!sWEg6Xcheck!s6$g!sVEh7XLcode!ui%hi2i6XLwor!sg%i!yp=!sg'j6XLlen!sf%j!sVEk5XL!y<'k!sUEl5Xself!s5$l!uEEm5Xba!ut&m!sUEn5Xsan!yj%n!sUEo5Xnex!x'%o!sUEp!zA%!zt+p!sYEq!zA$!sX+q!sXEr5X!zp+r!sUEs5Xhold!s5$s!sUEt5Xwbl!vn%t!sUEu6Xw!v@+u!sVEv6Xwhav!uc%v!sVEw6Xwsiz!sV%w!sVEx6Xw!v<+x!sVEy5Xhea!v<%y!sUEz6Xtota!#7+$z!sVE{5Xdma!$@a${!sUE|6Xflag!u4%|!sVE}9Xhavedic!wG%}!sYE~5Xwrap!s5$~!sUD305Xlas!t+$30!sUE15Xm!{1&31!sUC!sF'1!sF4i322XQpB2132i332VR!s2$3Q2<ei342WB!t0$4i352WL!s2$5!t<+!#3`5212Pi363C14!sS$6i373C13!s3$7!s`?!uM%83C12!sS$8!sSE93C11!sS$9!vOE:3C1!s3$3:!sSE;2C9!sR$;!sRE<2C8!sR$<!sRE=2C7!sR$=!sRE>2C6!sR$>!sRE?2C5!sR$?!sRE@2C!wb%@!sREA2C!x%%A!sREB2C!x$%B!sREC2C!x#%C!sR?212\o").
Qed.

  Lemma updw_core_cong : IEQ (updw_core t1 src e copy) (updw_core t2 src e copy).
  Proof.
    destruct sA_cong as (u1 & u2 & -> & -> & HQu & W1 & W2 & W3 & W4 & W5 & L1 & WBu & VP).
    pose proof (wrap32_range (Z.shiftl 1 (is_wbits t1))) as VR. fold V in VR.
    clear HQ HC Hb. ieq_facts HQu.
    Ltac nz W1 := sacc;
      repeat match goal with X : ?f ?b = ?f ?a |- context [?f ?b] => lazymatch f with is_window => fail | _ => rewrite !X end end;
      rewrite ?W1.
    unfold updw_core, sA. nz W1. unfold shl32. rewrite ?WBu. fold V.
    destruct (Z.eqb_spec V 0) as [V0|V0].
    {
      nz W1. rewrite V0. rewrite (proj2 (Z.leb_le 0 copy) Hcopy). ieq_xfer; try (rewrite !arr_len_blit; exact XLwin).
      intros i Hi. exfalso. lia. }
    nz W1.
    rewrite (wrap32_id (V - is_wnext u1)) by lia.
    destruct (Z.leb_spec V copy) as [LE|GT]; nz W1.
    - ieq_xfer.
      + rewrite !arr_len_blit. exact XLwin.
      + intros i Hi. apply blit_agree; [exact XLwin|]. right. rewrite L1. lia.
    - set (dist := if copy <? V - is_wnext u1 then copy else V - is_wnext u1).
      assert (Hd : 0 <= dist <= copy /\ dist <= V - is_wnext u1 /\ (dist = copy \/ dist = V - is_wnext u1))
        by (subst dist; destruct (Z.ltb_spec copy (V - is_wnext u1)); lia).
      rewrite (wrap32_id (copy - dist)) by lia.
      destruct (Z.eqb_spec (copy - dist) 0) as [CD|CD]; cbn [negb]; nz W1.
      + rewrite (wrap32_id (is_wnext u1 + dist)) by lia.
        assert (AG : forall i, 0 <= i < (if is_whave u1 <? V then is_whave u1 + dist else is_whave u1) ->
                  arr_get (arr_blit (is_window u2) (is_wnext u1) src (e - copy) dist) i = arr_get (arr_blit (is_window u1) (is_wnext u1) src (e - copy) dist) i).
        { intros i Hi. apply blit_agree; [exact XLwin|]. rewrite L1.
          destruct (Z_lt_le_dec i (is_wnext u1)) as [A|A]; [left; apply Xwin|].
          - destruct (Z.ltb_spec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia].
          - destruct (Z_lt_le_dec i (is_wnext u1 + dist)) as [B|B]; [right; lia|left; apply Xwin].
            destruct (Z.ltb_spec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia]. }
        destruct (Z.eqb_spec (is_wnext u1 + dist) V) as [EV|EV]; nz W1;
          (destruct (Z.ltb_spec (is_whave u1) V) as [WH|WH]; nz W1); rewrite ?(wrap32_id (is_whave u1 + dist)) by lia;
          ieq_xfer; try (rewrite !arr_len_blit; exact XLwin); intros i Hi; apply AG;
          first [rewrite (proj2 (Z.ltb_lt _ _) WH); exact Hi | rewrite (proj2 (Z.ltb_ge _ _) WH); exact Hi].
      + ieq_xfer.
        * rewrite !arr_len_blit. exact XLwin.
        * intros i Hi. apply blit_agree; [rewrite !arr_len_blit; exact XLwin|]. rewrite arr_len_blit, L1.
          destruct (Z_lt_le_dec i (copy - dist)) as [A|A]; [right; lia|left].
          apply blit_agree; [exact XLwin|]. rewrite L1.
          destruct (Z_lt_le_dec i (is_wnext u1)) as [B|B]; [left; apply Xwin|right; lia].
          destruct (Z_lt_le_dec (is_whave u1) V); [pose proof (W5 ltac:(lia)); lia|lia].
  Qed.
End UpdW.

Definition UWS (s : inflate_state) : Prop :=
  is_wrap s = 5 /\ gzb (is_mode s) = false
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD \/ is_mode s = MEM))).

Lemma UW_UWS : forall s c r, UW s c r -> UWS s.
Proof.
  intros s c r (W & G & [F|(F & M & _)]); (split; [exact W|]); (split; [exact G|]); [left; exact F|right].
  split; [exact F|]. destruct M as [M|M]; [left; exact M|right; left; exact M].
Qed.
Lemma UWS_UW : forall s c r, UWS s -> is_mode s <> MEM -> ir_put r = 0 -> ir_out r = arr_len (ic_outbuf c) -> UW s c r.
Proof.
  intros s c r (W & G & [F|[F M]]) NM Hp Ho; (split; [exact W|]); (split; [exact G|]); [left; exact F|right].
  split; [exact F|]. split; [|exact (conj Hp Ho)]. destruct M as [M|[M|M]]; [left; exact M|right; exact M|exfalso; exact (NM M)].
Qed.

Lemma lv_fin_cong : forall flush t1 t2 c r,
  IEQ t1 t2 -> UW t1 c r -> REGS c r ->
  snd (lv_fin flush t1 (c_rest c r) r) = snd (lv_fin flush t2 (c_rest c r) r)
  /\ IEQ (fst (lv_fin flush t1 (c_rest c r) r)) (fst (lv_fin flush t2 (c_rest c r) r))
  /\ UWS (fst (lv_fin flush t1 (c_rest c r) r)).
Proof.
  intros flush t1 t2 c r HQ HU HR. ieq_facts HQ.
  pose proof HR as (RN & RH & RNH & RP & RL & RPL & _).
  assert (OUT0 : is_flags t1 <> 0 -> wrap32 (ir_out r - ic_avail_out (c_rest c r)) = 0).
  { intros F. destruct HU as (_ & _ & [F0|(_ & _ & P0 & O0)]); [exfalso; exact (F F0)|].
    unfold c_rest. sacc. rewrite O0, <- RPL, P0. replace (0 + ir_left r - ir_left r) with 0 by lia. reflexivity. }
  unfold lv_fin, dt_model, UPDATE_CHECK_bytes. cbv zeta.
  sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
  destruct (Z.eqb_spec (is_flags t1) 0) as [F0|F0]; cbn [negb].
  - rewrite (Xcheck F0).
    match goal with |- context [if ?cnd then _ else _] => destruct cnd eqn:C end; sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
    + split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
    + split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
  - rewrite (OUT0 F0). rewrite Z.eqb_refl. cbn [negb]. rewrite !Bool.andb_false_r. sacc; rewrite ?Xwrap, ?Xtotal, ?Xflags, ?Xbits, ?Xlast, ?Xmode.
    split; [reflexivity|]. split; [ieq_xfer|]. apply (UW_UWS _ c r). destruct HU as (A1 & A2 & A3). sacc. exact (conj A1 (conj A2 A3)).
Qed.

Definition ZC (zc : ZCall) : Prop :=
  0 <= zc_avail_out zc < 2 ^ 32 /\ zlength (zc_input zc) < 2 ^ 32 /\ bytes_ok (zc_input zc).

Lemma WINV_entry' : forall st zc,
  INV st -> ZC zc ->
  WINV (W0 st zc) /\ PHI (W0 st zc) < 64 * (ic_avail_in (w_c (W0 st zc)) + ic_avail_out (w_c (W0 st zc)) + 64).
Proof.
  intros st zc (HC & HBs & HM) (Hao & Hlen & Hby).
  pose proof (zlength_nonneg (zc_input zc)) as LN. destruct HBs as [B1 B2].
  assert (HR : REGS (icall_of_zcall zc) (mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold st) (is_bits st) (zlength (zc_input zc)) (zc_avail_out zc) Z_OK)).
  { unfold REGS, HB, icall_of_zcall. cbn [ic_input ic_outbuf ir_next ir_have ir_put ir_left ir_hold ir_bits].
    rewrite arr_len_of_list. unfold arr_make. rewrite arr_len_init.
    repeat (split; [first [lia | intros i; apply arr_get_of_list_byte; exact Hby] |]). lia. }
  unfold W0, s_entry. destruct (Z.eqb_spec (is_mode st) TYPE) as [ET|ET].
  - split.
    + unfold WINV. cbn [w_s w_c w_r]. sacc. split; [core_keep HC; apply CORE_length; exact HC|]. split; [exact HR|].
      rewrite ET in HM. split; [revert HM; mred; intros HM; split; [common_keep (proj1 HM) | exact (proj2 HM)]|].
      split; [mred; unfold icall_of_zcall; cbn [ic_outbuf]; unfold arr_make; rewrite arr_len_init; reflexivity|].
      intros _; reflexivity.
    + unfold PHI. cbn [w_s w_c w_r]. sacc. unfold icall_of_zcall. cbn [ic_avail_in ic_avail_out]. mred. lia.
  - split.
    + unfold WINV. cbn [w_s w_c w_r]. cbn [ir_hold ir_bits ir_out ir_put]. split; [exact HC|]. split; [exact HR|]. split; [exact HM|].
      split; [|intros _; reflexivity].
      unfold WF. destruct ((is_mode st =? LENGTH) || (is_mode st =? DONE) || (is_mode st =? BAD)); [exact I|].
      unfold icall_of_zcall. cbn [ic_outbuf]. unfold arr_make. rewrite arr_len_init.
      destruct ((is_mode st =? HEAD) || (is_mode st =? FLAGS)); [split|]; reflexivity.
    + unfold PHI. cbn [w_s w_c w_r]. cbn [ir_have ir_bits ir_left]. unfold icall_of_zcall. cbn [ic_avail_in ic_avail_out].
      pose proof (rank_range (is_mode st)). lia.
Qed.

Lemma inf_loop_MEM : forall flush w,
  is_mode (w_s w) = MEM -> 0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  inf_loop ivar_ref flush w = (SRet Z_MEM_ERROR, w).
Proof.
  intros flush [s c r] E Hai Hao. cbn [w_s w_c] in E, Hai, Hao. unfold inf_loop. cbn [w_c].
  rewrite iterZ_step by lia. unfold dispatch at 1. unfold abind at 1. rewrite gs_eq. cbn [w_s]. cbv zeta. rewrite E.
  mred. reflexivity.
Qed.

Lemma W0_WMID : forall s1 s2 zc, IEQ s1 s2 -> UWS s1 -> is_mode s1 <> MEM -> 0 <= zc_avail_out zc ->
  WMID (W0 s1 zc) (W0 s2 zc).
Proof.
  intros s1 s2 zc HQ HUS NM Hao. ieq_facts HQ. unfold W0, s_entry. rewrite Xmode, Xhold, Xbits.
  apply WMID_mk.
  - destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; [|exact HQ].
    unfold IEQ; cbv zeta; sacc. live_red. cbn [tbl_eq].
    repeat match goal with |- _ /\ _ => split end; first [assumption | reflexivity | (intros X; discriminate X) | idtac].
  - apply UWS_UW.
    + destruct HUS as (A1 & A2 & A3). destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; [|exact (conj A1 (conj A2 A3))].
      split; [sacc; exact A1|]. split; [reflexivity|]. sacc. destruct A3 as [F|(F & M)]; [left; exact F|exfalso].
      rewrite ET in M. destruct M as [M|[M|M]]; discriminate M.
    + destruct (Z.eqb_spec (is_mode s1) TYPE) as [ET|ET]; sacc; [intros X; discriminate X|exact NM].
    + reflexivity.
    + cbn [ir_out icall_of_zcall ic_outbuf]. unfold arr_make. rewrite arr_len_init. reflexivity.
Qed.

Section TwoHooks.
  Context {St : Type}.
  Variable H1 : zhooks St.
Variable H2 : zhooks St.
  Hypothesis HZ : forall a b, srel (fun r1 r2 => option_map fst r1 = option_map fst r2) (zalloc H1 a b) (zalloc H2 a b).
  Hypothesis HF : forall b, srel eq (zfree H1 b) (zfree H2 b).

  Definition UWO (s1 : inflate_state) (o1 o2 : option inflate_state) : Prop :=
    match o1, o2 with
    | None, None => True
    | Some t1, Some t2 => IEQ t1 t2 /\ is_mode t1 = is_mode s1 /\ is_wrap t1 = is_wrap s1 /\ is_flags t1 = is_flags s1
    | _, _ => False
    end.

  Lemma updw_core_mwf : forall s src e copy,
    is_mode (updw_core s src e copy) = is_mode s /\ is_wrap (updw_core s src e copy) = is_wrap s /\ is_flags (updw_core s src e copy) = is_flags s.
  Proof.
    intros. pose proof (updw_core_fields s src e copy) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & _).
    exact (conj F1 (conj F2 F3)).
  Qed.

  Lemma updatewindow_cong : forall s1 s2 src e copy,
    CORE s1 -> is_wbits s1 <> 0 -> IEQ s1 s2 -> 0 <= copy ->
    srel (UWO s1) (updatewindow H1 s1 src e copy) (updatewindow H2 s2 src e copy).
  Proof.
    intros s1 s2 src e copy HC Hwb HQ Hcopy. ieq_facts HQ.
    rewrite !updatewindow_unfold. rewrite Xwblk, Xwbits.
    pose proof HC as (C1 & C2 & _).
    destruct (is_window_blk s1) as [b|] eqn:EB.
    - eapply (srel_bind (fun o1 o2 => o1 = Some s1 /\ o2 = Some s2)).
      + apply srel_ret. split; reflexivity.
      + intros o1 o2 [-> ->]. rewrite !updw_body_eq. apply srel_ret. cbn [UWO]. split; [|apply updw_core_mwf].
        apply updw_core_cong; [exact HC | rewrite EB; intros X; discriminate X | exact HQ | exact Hcopy].
    - eapply (srel_bind (fun o1 o2 => match o1, o2 with
                                       | None, None => True
                                       | Some t1, Some t2 => IEQ t1 t2 /\ CORE t1 /\ is_window_blk t1 <> None /\ is_wbits t1 = is_wbits s1
                                                             /\ (is_mode t1 = is_mode s1 /\ is_wrap t1 = is_wrap s1 /\ is_flags t1 = is_flags s1)
                                       | _, _ => False end)).
      + eapply srel_bind; [apply HZ|]. intros r1 r2 Er.
        destruct r1 as [[b1 g1]|]; destruct r2 as [[b2 g2]|]; cbn [option_map fst] in Er; try discriminate Er.
        * injection Er; intros <-. apply srel_ret. split; [|split; [apply CORE_fresh_window; [exact HC|first [exact EB|reflexivity]|exact Hwb]|split; [sacc; intros X; discriminate X|split; [reflexivity|sacc; repeat split; reflexivity]]]].
          pose proof (C1 ltac:(first [exact EB|reflexivity])) as Z0. pose proof HC as (_ & _ & _ & _ & _ & C6 & _). destruct (C6 Z0) as [WH0 _].
          ieq_xfer; unfold iarr_u8_of; rewrite ?arr_len_init; try reflexivity.
          intros i Hi. exfalso. rewrite WH0 in Hi. lia.
        * apply srel_ret. exact I.
      + intros o1 o2 Ho. destruct o1 as [u1|]; destruct o2 as [u2|]; try contradiction; [|apply srel_ret; exact I].
        destruct Ho as (HQ' & HC' & Hb' & Hwb' & (M1 & M2 & M3)). rewrite !updw_body_eq. apply srel_ret. cbn [UWO]. rewrite <- M1, <- M2, <- M3. split; [|apply updw_core_mwf].
        apply updw_core_cong; [exact HC' | exact Hb' | exact HQ' | exact Hcopy].
  Qed.

  Definition IRES (p1 p2 : inflate_state * ZRet) : Prop :=
    snd p1 = snd p2 /\ IEQ (fst p1) (fst p2) /\ UWS (fst p1).

  Lemma IEQ_MEM : forall a b, IEQ a b -> IEQ (iset_mode a MEM) (iset_mode b MEM).
  Proof.
    intros a b HQ. ieq_facts HQ. unfold IEQ; cbv zeta; sacc. live_red. cbn [tbl_eq].
    repeat match goal with |- _ /\ _ => split end; first [assumption | reflexivity | (intros X; discriminate X) | idtac].
  Qed.
  Lemma UWS_MEM : forall a, UWS a -> UWS (iset_mode a MEM).
  Proof.
    intros a (A1 & A2 & A3). unfold UWS. sacc. split; [exact A1|]. split; [reflexivity|].
    destruct A3 as [F|(F & _)]; [left; exact F|right]. split; [exact F|]. right; right; reflexivity.
  Qed.

  Lemma inf_leave_cong : forall flush s1 s2 c r,
    WINV (mkW s1 c r) -> IEQ s1 s2 -> UW s1 c r ->
    srel IRES (inf_leave H1 flush (mkW s1 c r)) (inf_leave H2 flush (mkW s2 c r)).
  Proof.
    intros flush s1 s2 c r HW HQ HU. ieq_facts HQ.
    unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & HMF & HWF & HWB).
    pose proof HR as (RN & RH & RNH & RP & RL & RPL & HBr & RIN & RNI & RNO).
    pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & _).
    intros g. rewrite !(inf_leave_eq _). revert g.
    match goal with |- forall g, mrel _ (?m1 g) (?m2 g) => change (srel IRES m1 m2) end.
    assert (EQc : lv_cond flush (s_rest s2 r) (c_rest c r) r = lv_cond flush (s_rest s1 r) (c_rest c r) r)
      by (unfold lv_cond, s_rest; sacc; rewrite Xwsize, Xmode; reflexivity).
    rewrite EQc.
    assert (HQr : IEQ (s_rest s1 r) (s_rest s2 r)) by (unfold s_rest; ieq_xfer).
    assert (HUr : UW (s_rest s1 r) c r) by (unfold s_rest; destruct HU as (A1 & A2 & A3); split; [sacc; exact A1|]; split; [sacc; exact A2|sacc; exact A3]).
    assert (HCr : CORE (s_rest s1 r)) by (unfold s_rest; core_keep HC; apply CORE_length; exact HC).
    destruct (lv_cond flush (s_rest s1 r) (c_rest c r) r) eqn:LC.
    -
      assert (WB : is_wbits s1 <> 0).
      { intros W. destruct (C9 W) as [N _]. pose proof (C1 N) as Z0. pose proof (HWB W) as P0.
        assert (NLD : is_mode s1 <> LENGTH /\ is_mode s1 <> DONE).
        { split; intros E; rewrite E in HMF; revert HMF; mred; intros [X _]; exact (X W). }
        unfold WF in HWF.
        revert LC. unfold lv_cond, s_rest, c_rest. sacc. rewrite Z0, Z.eqb_refl. change (negb true) with false. rewrite Bool.orb_false_l.
        destruct (Z.eqb_spec (is_mode s1) BAD) as [EB'|NB].
        - rewrite EB' in *. replace (BAD <? BAD) with false by reflexivity. rewrite Bool.andb_false_r. cbn [andb]. intros X; discriminate X.
        - assert (EO : ir_out r = ir_left r).
          { destruct NLD as [N1 N2]. rewrite (proj2 (Z.eqb_neq _ _) N1), (proj2 (Z.eqb_neq _ _) N2) in HWF. cbn [orb] in HWF.
            destruct ((is_mode s1 =? HEAD) || (is_mode s1 =? FLAGS)); [destruct HWF as [E1 _]|rename HWF into E1]; rewrite E1, <- RPL, P0; lia. }
          rewrite EO. replace (ir_left r - ir_left r) with 0 by lia. change (wrap32 0 =? 0) with true. cbn [negb andb]. intros X; discriminate X. }
      eapply srel_bind.
      { apply updatewindow_cong; [exact HCr | unfold s_rest; sacc; exact WB | exact HQr | pose proof (wrap32_range (ir_out r - ic_avail_out (c_rest c r))); lia]. }
      intros o1 o2 Ho. destruct o1 as [t1|]; destruct o2 as [t2|]; try contradiction.
      + destruct Ho as (HQt & M1 & M2 & M3). apply srel_ret.
        assert (HUt : UW t1 c r).
        { destruct HUr as (A1 & A2 & A3). split; [rewrite M2; exact A1|]. split; [rewrite M1; exact A2|rewrite M1, M3; exact A3]. }
        destruct (lv_fin_cong flush t1 t2 c r HQt HUt HR) as (E1 & E2 & E3).
        split; [exact E1|]. split; [exact E2|exact E3].
      +
        apply srel_ret.
        destruct (lv_fin_cong flush (s_rest s1 r) (s_rest s2 r) c r HQr HUr HR) as (E1 & E2 & E3).
        rewrite (lv_fin_pre flush (s_rest s1 r)), (lv_fin_pre flush (s_rest s2 r)) in E1, E2. rewrite (lv_fin_pre flush (s_rest s1 r)) in E3.
        cbn [fst snd] in E1, E2, E3.
        unfold lv_mem. split; [| split]; cbn [fst snd].
        * unfold zret_of_icall. f_equal; [exact (f_equal zr_consumed E1) | exact (f_equal zr_output E1) | exact (f_equal zr_strm E1)].
        * exact (IEQ_MEM _ _ E2).
        * exact (UWS_MEM _ E3).
    - apply srel_ret. destruct (lv_fin_cong flush (s_rest s1 r) (s_rest s2 r) c r HQr HUr HR) as (E1 & E2 & E3).
      split; [exact E1|]. split; [exact E2|exact E3].
  Qed.

  Theorem inflate_m_cong : forall flush s1 s2 zc,
    FASTC ->
    INV s1 -> ZC zc -> IEQ s1 s2 -> UWS s1 ->
    srel IRES (inflate_m ivar_ref H1 s1 zc flush) (inflate_m ivar_ref H2 s2 zc flush).
  Proof.
    intros flush s1 s2 zc fastc I1 Hzc HQ HUS. pose proof Hzc as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    pose proof (INV_check s1 I1) as CK1.
    assert (CK2 : inflateStateCheck s2 = false) by (unfold inflateStateCheck; rewrite (proj1 (proj1 HQ)); exact CK1).
    rewrite (inflate_m_W0 H1) by exact CK1. rewrite (inflate_m_W0 H2) by exact CK2.
    destruct (Z.eq_dec (is_mode s1) MEM) as [EM|NM].
    -
      assert (EM2 : is_mode s2 = MEM) by (rewrite (proj1 (proj1 HQ)); exact EM).
      rewrite (inf_loop_MEM flush (W0 s1 zc)); cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      rewrite (inf_loop_MEM flush (W0 s2 zc)); cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM2. change (MEM =? TYPE) with false. cbv iota. exact EM2. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [|unfold W0, s_entry; cbn [w_s]; rewrite EM; change (MEM =? TYPE) with false; cbv iota; exact HUS].
      unfold W0, s_entry. cbn [w_s]. rewrite EM, EM2. change (MEM =? TYPE) with false. cbv iota. exact HQ.
    - destruct (WINV_entry' s1 zc I1 Hzc) as [HW HP].
      pose proof (W0_WMID s1 s2 zc HQ HUS NM ltac:(lia)) as HM.
      pose proof (inf_loop_cong flush fastc _ _ HW HM) as L. pose proof (inf_loop_post flush _ HW HP) as P.
      destruct (inf_loop ivar_ref flush (W0 s1 zc)) as [st1 w1']. destruct (inf_loop ivar_ref flush (W0 s2 zc)) as [st2 w2'].
      destruct L as [-> HM']. destruct P as [HW' Pst].
      destruct w1' as [t1 c1 r1]. destruct w2' as [t2 c2 r2]. destruct HM' as (Ec & Er & HQ' & HU'). cbn [w_s w_c w_r] in Ec, Er, HQ', HU'. subst c2 r2.
      destruct st1 as [|rc].
      + apply inf_leave_cong; [exact HW' | exact HQ' | exact HU'].
      + apply srel_ret. split; [reflexivity|]. cbn [fst]. split; [exact HQ'|exact (UW_UWS _ _ _ HU')].
  Qed.
End TwoHooks.

Lemma inflate_INV' : forall s zc flush ch s' zr,
  INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some (s', zr) -> INV s'.
Proof.
  intros s zc flush ch s' zr HI Hz E.
  unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
  destruct (WINV_entry' s zc HI Hz) as [HW HP].
  pose proof (inf_loop_post flush (W0 s zc) HW HP) as L.
  destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop w'].
  destruct stop as [|rc].
  - destruct L as [HW' _]. destruct w' as [s1 c1 r1].
    destruct (inf_leave hooks_pure flush (mkW s1 c1 r1) ch) as [p| | |] eqn:EL; try discriminate E.
    destruct p as [[s2 zr2] ch']. cbn [fst] in E.
    assert (E2 : s2 = s') by (injection E; intros _ X; exact X). subst s2.
    exact (inf_leave_INV flush s1 c1 r1 ch s' zr2 ch' HW' EL).
  - destruct L as [_ HI']. unfold sret in E. cbn [fst] in E.
    assert (E2 : w_s w' = s') by (injection E; intros _ X; exact X). rewrite <- E2. exact HI'.
Qed.

