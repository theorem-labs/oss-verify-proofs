(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zc_drc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefZApi ZApiInst ZApiInstC.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState Inflate HarnessSmall InflateCall.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_Zc_drc () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00C47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz=flush_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_statusC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8set_strmI47Corelib4Init9Datatypes4bool00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strstartC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz;putShortMSBC56Stdlib6ZArith6BinInt1Z3addI47Corelib7Numbers7BinNums1Z00K47Corelib7Numbers7BinNums1Z01C56Stdlib6ZArith6BinInt1Z3lorC56Stdlib6ZArith6BinInt1Z6shiftlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface:Z_DEFLATEDC56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_w_bitsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C47Corelib4Init9Datatypes3orbC56Stdlib6ZArith6BinInt1Z3lebC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface>Z_HUFFMAN_ONLYC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_strategyC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_levelK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;PRESET_DICTC56Stdlib6ZArith6BinInt1Z6moduloC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8cs_adlerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_strmC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:cset_adlerC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z9DeflateLz<adler32_initC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:BUSY_STATEI47Corelib4Init5Logic2or00I47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes6option00C47Corelib4Init9Datatypes3sndI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>set_last_flushK47Corelib7Numbers7BinNums1Z03K47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface4Z_OKK47Corelib4Init9Datatypes6option02K47Corelib4Init5Logic2or02K47Corelib4Init5Logic2eq01K47Corelib4Init5Logic2or01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7DeflateCdeflate_zlib_header".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition cint (v : Z) : Prop := - 2^31 <= v < 2^31.

Definition drc4 (rc : Z) : Prop := rc = Z_OK \/ rc = Z_STREAM_END \/ rc = Z_STREAM_ERROR \/ rc = Z_BUF_ERROR.

Lemma drc4_cint : forall rc, drc4 rc -> cint rc.
Proof. intros rc [-> |[-> |[-> | ->]]]; unfold cint, Z_OK, Z_STREAM_END, Z_STREAM_ERROR, Z_BUF_ERROR; lia. Qed.

Lemma zlib_header_rc : forall s, snd (deflate_zlib_header s) = None \/ snd (deflate_zlib_header s) = Some Z_OK.
Proof. ltac2:(KReplay.run1 (kr_t_Zc_drc ()) [] "p%1p%2p'2g0000S10g001US11g0023S12g002Pg0040S13g005PS14g0070S15g008NS16Q10Q11Q12g008nS17g00:OS18f0g00;mS19Q16g00<JS1:Q11Q12Q17f0O1g00<hS1;O2O1g00=FS1<Q1<g00=cS1=Q19g00>CS1>Q1=g00?]S1?g00@:S1@f0O1g00AYS1Ag00B7S1BQ1BQ1Bg00B\S1CO1O1S1DO1S1EO1S1FO2Q1AQ1DO1S1GO2O2Q1FO2Q1=Q16Q1:g00CAS1Hg00C^S1Ig00D;S1Jg00EYS1Kf0O1O2g00G:S1Lg00GWS1Mf0O1Q1AQ1BQ1CO1O1S1NO2O2Q1;Q16Q1:Q1LQ1Mf0O1Q1AQ1Bg00I5S1OQ1CO1O1O1S1PO2Q1AQ1CO1Q16Q1:Q12Q1Mf0O1Q1PO2Q1NQ1AQ1OQ1CO1O1S1Qn0100000020000n0100000020000n0100000020000Q1PO2O2S1Rg00IZS1SO2Q1Rn0100000020101S1TQ1?Q1AQ1OQ1OQ1OQ1OQ1CO1O1O1O1S1UO1S1Vg00K;S1WQ1TQ1VO2O2O2O2S1XO1Q1;O2O1Q18Q18Q1Xg00K[S1Yg00M1S1Zg00MQS1[g00NoS1\Q1XO1O1S1]Q1AQ1BQ1EO1O1S1^O2O1O2g00PLS1_Q1]Q1AQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1OQ1UO1O1O1O1O1O1O1O1O1O1O1O1S1`O2O2Q1Xn0100000020101S1ag00PjS1bQ1\Q1aO1g00RJS1cO2O2g00SiS1dO2O1S1eO1Q1;O2O1S1fQ16Q16g00UIS1gg00UcS1hg00V=S1iQ1:O1g00V_S1jQ10Q1iQ1:O1Q16g00W<Q10Q1iQ1:O1O2S1kf0g00W\S1lQ10Q1iQ1:O1g00X<S1mQ13Q14Q15Q16Q10Q11Q12Q17Q18f2Q19Q16Q1:Q11Q12Q17f2O1Q1;O2O1Q1<Q1<Q1=Q19Q1>Q1=Q1?Q1@f2O1Q1FO2Q1GO2O2Q1FO2Q1=Q16Q1:Q1HQ1IQ1JQ1Kf2O1O2Q1LQ1Mf2O1Q1NO2O2Q1;Q16Q1:Q1LQ1Mf2O1Q1PO2Q1AQ1CO1Q16Q1:Q12Q1Mf2O1Q1PO2Q1NQ1Qn0100000020000n0100000020000n0100000020000Q1PO2O2S1nQ1SO2Q1nn0100000020101S1oQ1?Q1VQ1WQ1oQ1VO2O2O2O2S1pO1Q1;O2O1Q18Q18Q1pQ1YQ1ZQ1[Q1\Q1pO1O1S1qQ1^O2O1O2Q1_Q1qQ1`O2O2Q1pn0100000020101S1rQ1bQ1\Q1rO1Q1cO2O2Q1dO2O1S1sg00Y`S1tQ1CO1O2g00Z>Q1:g00Z`O2S1uO4Q1lQ10Q1iQ1:O1Q1sg00\4S1vQ1:O1O4n0100000020101O3S1wQ1vQ1:O1O3Q1hQ1iQ1:O1Q1wQ1uO3O2f0g00\VQ1hQ1iQ1:O1Q1uQ1vQ1:O1O3Q1hQ1iQ1:O1Q1uQ1uO3g00]0S1xQ1iQ1:O1Q1uO2O3Q1gQ1hQ1iQ1:O1Q1jQ10Q1iQ1:O1Q1lQ10Q1iQ1:O1Q1mQ13Q14Q15Q16Q10Q11Q12Q17Q18f1Q19Q16Q1:Q11Q12Q17f1O1Q1;O2O1Q1<Q1<Q1=Q19Q1>Q1=Q1?Q1@f1O1Q1FO2Q1GO2O2Q1FO2Q1=Q16Q1:Q1HQ1IQ1JQ1Kf1O1O2Q1LQ1Mf1O1Q1NO2O2Q1;Q16Q1:Q1LQ1Mf1O1Q1PO2Q1AQ1CO1Q16Q1:Q12Q1Mf1O1Q1PO2Q1NQ1Qn0100000020000n0100000020000n0100000020000Q1PO2O2S1yQ1SO2Q1yn0100000020101S1zQ1?Q1VQ1WQ1zQ1VO2O2O2O2S1{O1Q1;O2O1Q18Q18Q1{Q1YQ1ZQ1[Q1\Q1{O1O1S1|Q1^O2O1O2Q1_Q1|Q1`O2O2Q1{n0100000020101S1}Q1bQ1\Q1}O1Q1cO2O2Q1dO2O1S1~Q1tQ1CO1O2Q1uO4O3S20Q1vQ1:O1O3Q1hQ1iQ1:O1Q20Q1uO3O2eg00]JQ1hQ1iQ1:O1Q1vQ1:O1Q1vQ1:O1O3Q1hQ1iQ1:O1Q1vQ1:O1Q1uO3Q1xQ1iQ1:O1Q1vQ1:O1O2O3Q1gQ1hQ1iQ1:O1Q1jQ10Q1iQ1:O1Q1lQ10Q1iQ1:O1Q1~Q1vQ1:O1O4O3S21Q1vQ1:O1O3Q1hQ1iQ1:O1Q21Q1uO3O2ei201bn0112001020101pB2120Q1gQ1hQ1iQ1:O1Q1jQ10Q1iQ1:O1Q16Q1kQ1fQ1lQ10Q1iQ1:O1Q1mQ1eQ1tQ1CO1O2Q1uO4Q1lQ10Q1iQ1:O1Q1eQ1vQ1:O1O4n0100000020101O3S22Q1vQ1:O1O3Q1hQ1iQ1:O1Q22Q1uO3O2eQ1gQ1hQ1iQ1:O1Q1jQ10Q1iQ1:O1g00]df0O1O3S23Q1vQ1:O1O3Q1hQ1iQ1:O1Q23Q1uO3O2ei211spB0121o").
Qed.

Lemma gzip_header_rc : forall s, snd (deflate_gzip_header s) = None \/ snd (deflate_gzip_header s) = Some Z_OK.
Proof. intros s. unfold deflate_gzip_header. cbv zeta. destruct (negb (ds_pending _ =? 0)); cbn [snd]; auto. Qed.

Lemma trailer_rc : forall s, drc4 (snd (deflate_trailer s)).
Proof. intros s. unfold deflate_trailer. cbv zeta. cbn [snd]. destruct (negb (ds_pending _ =? 0)); unfold drc4; auto. Qed.

Lemma blocks_rc : forall s flush, snd (deflate_blocks s flush) = None \/ snd (deflate_blocks s flush) = Some Z_OK.
Proof.
  intros s flush. unfold deflate_blocks.
  match goal with |- context [if ?c then _ else (s, None)] => destruct c end; [|left; reflexivity].
  destruct (run_compress_func s flush) as [s1 b]. cbv zeta.
  destruct (block_state_eqb b need_more || block_state_eqb b finish_started); [right; reflexivity|].
  destruct (block_state_eqb b block_done); [|left; reflexivity].
  destruct (cs_avail_out _ =? 0); [right; reflexivity | left; reflexivity].
Qed.

Lemma deflate_core_rc : forall s flush, drc4 (snd (deflate_core s flush)).
Proof.
  intros s flush. unfold deflate_core.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [cbn [snd]; unfold drc4; auto|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [cbn [err_return snd]; unfold drc4; auto|].
  destruct (cs_avail_out (ds_strm s) =? 0); [cbn [err_return snd]; unfold drc4; auto|].
  cbv zeta.
  match goal with |- drc4 (snd (let '(s0, r) := ?t in _)) => destruct t as [s1 [rc1|]] eqn:E1 end.
  { cbn [snd]. revert E1.
    destruct (negb (ds_pending _ =? 0)); [destruct (cs_avail_out _ =? 0); intros E1; [injection E1; intros <- _; unfold drc4; auto | discriminate E1]|].
    destruct (_ && _ && _); intros E1; [| discriminate E1]. unfold err_return in E1. injection E1; intros <- _. unfold drc4; auto. }
  clear E1.
  destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)); [cbn [err_return snd]; unfold drc4; auto|].
  set (s2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1). clearbody s2.
  match goal with |- drc4 (snd (let '(s0, r) := ?t in _)) => destruct t as [s3 [rc3|]] eqn:E3 end.
  { cbn [snd]. revert E3. destruct (ds_status s2 =? INIT_STATE); intros E3; [| discriminate E3].
    destruct (zlib_header_rc s2) as [X|X]; rewrite E3 in X; cbn [snd] in X; [discriminate X | injection X; intros ->; unfold drc4; auto]. }
  clear E3.
  match goal with |- drc4 (snd (let '(s0, r) := ?t in _)) => destruct t as [s4 [rc4|]] eqn:E4 end.
  { cbn [snd]. revert E4. destruct (ds_status s3 =? GZIP_STATE); intros E4; [| discriminate E4].
    destruct (gzip_header_rc s3) as [X|X]; rewrite E4 in X; cbn [snd] in X; [discriminate X | injection X; intros ->; unfold drc4; auto]. }
  clear E4.
  destruct (deflate_blocks s4 flush) as [s5 [rc5|]] eqn:E5.
  { cbn [snd]. destruct (blocks_rc s4 flush) as [X|X]; rewrite E5 in X; cbn [snd] in X; [discriminate X | injection X; intros ->; unfold drc4; auto]. }
  destruct (negb (flush =? Z_FINISH)); [cbn [snd]; unfold drc4; auto|].
  destruct (ds_wrap s5 <=? 0); [cbn [snd]; unfold drc4; auto|].
  apply trailer_rc.
Qed.

Lemma deflate_m_rc : forall s zc flush, drc4 (zr_rc (snd (deflate_m s zc flush))).
Proof.
  intros s zc flush. unfold deflate_m. cbv zeta.
  pose proof (deflate_core_rc (set_strm s (cstrm_of_call zc)) flush) as H.
  destruct (deflate_core _ flush) as [s' rc]. cbn [snd zret_of_cs zr_rc] in *. exact H.
Qed.

Lemma zdc_rc : forall inp x aout flush, cint (snd (zdc_deflate inp x aout flush)).
Proof.
  intros inp x aout flush. unfold zdc_deflate.
  pose proof (deflate_m_rc (dz_s x) (mkZCall inp aout (dz_z x)) flush) as H.
  destruct (deflate_m _ _ flush) as [s' zr]. cbn [snd] in *. apply drc4_cint. exact H.
Qed.

Lemma zic_rc : forall inp x aout ok, cint (snd (zic_inflate inp x aout ok)).
Proof.
  intros inp x aout ok. unfold zic_inflate, cint.
  pose proof (inflate_p_rc_range (wans ok) (iz_s x) (mkZCall inp aout (iz_z x)) Z_NO_FLUSH) as H.
  destruct (inflate_p _ _ _ _) as [[s' zr] asked]. cbn [fst snd] in *. exact H.
Qed.
