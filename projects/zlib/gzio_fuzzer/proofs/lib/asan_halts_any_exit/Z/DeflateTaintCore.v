(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 16 of its 625 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintHuff.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateTaintRle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintCore () := KReplay.lz_vm "#$N$I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t%`?!t%&TaintBlk4DRELI!symRel3INV00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z!uUc!vX0:ds_pendingK!tB?1!tBa@!uv/Core:WRUN_start!t$r4WRUN!t|sDREL_cleanC!xvp5!sz%!xv78eq_ind_r!x\n;ds_str!w=$!z;83and!yvqset!}L$us!s|n8!s|%rm!u;29Datatypes4bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!t}a9!t}&Lz;putShortMSB!t?=add!sC=lor!sC<6shiftl!t|a6ZIface:Z_DEFLATED!t[=sub!x8n9ds_w_bits!#4,?2!sD=8positive!sKI3!y%<3or!y$>leb!w&h>Z_HUFFMAN_ONLY!~;uategy!u>>t!x,o8ds_level!wAG1!ucoPRESET_DICT!|&=modulo!w~h6wrap32!}>B!#7Sn8cs_adle!szo7!y:%m!u=<4land!#8Nncset!u=g!#6O+<!st$32_init!tyoBUSY_STATE!v=<2le!#F5m5cstrm!#:D3!#<y$6eq_sym!uWa!#?V2?clean_eq_fieldTK!#EX:!#Cvr@WRUN_!#;QF8eqb_spec!#=r;7reflect00K!#>=@1K!#@r;!uVs?!#FN$!#@{i!t,4=!t,-rm!#6Fncs_avail_in!s}n<!s}+outC4!xY&9micromega9SatDivModCZ_mod_nonneg!s,&!xE=list01I!sw5:ZM!s1';!yg%!u7$!#Mz3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op2!spG1K!urA!sF=6option!tZ8!t323!t}I3!wm<8B!v;&C!z^@CZ!sT$Checker_sound!sXA=!sX0C!zR<4fi!#=So;set!#Ut&!s}n?!s}-_buf!#B~g7arr_se!#>On>!#Xj+!tul5wrap8!#<Kr!#<F,!#8o$!#;>7not!#;wA2!tgrD!tg2!#[6e;!wh'afe7zhdr_s!sxb=RefDeflSafeI42ST!#_}8or!#Xgo9ds!#Xft<FINISH!#FC%!v4m12DC!#9u<pro!#[{c5ZProg3blkI!#7qB0!uOn22KV!#Ug<s!#6Lb7!wc&>!#hn&block!#DKoall2DQ!u:=f!|,p12DDI!suoSV00!swiateRel3dwf!sxk!uh'X!~Wp<ds_lookahead!#b~<and!#\_h:Z_NO_FLUSH!v5a!#cY,!{,$!#p{h!|1'Arun_compress_funcC!t|j?!t|-_eqbK!u|w1!s|x3K!#6s@!tDy4!{Tn>set_last_flush!#fc?3!#I<C1!{xh4Z_OK!vXx2!zrk=!vL$!#HJh!ul&?Z_PARTIAL!~k%!#=FaTrees8tr_align!tph7Z_BLOCK!ssh<Z_FUL!ubh!w],:clear_hash!v]g?tr_stored!#>W$!}-n:set_inser!#M$n?set_!{W+!t%p<!#]s%!s~%!#HP66!#{W$!tBa!#=r06dx_fin!#SX'4Bool!s'$<andb_false_r!#J/75False!$'K94True!#b~3!sB/1!uZ89!s{$!u]$:!u]_!$%L4Core7rcf_r!#qc-!#9L2list!#Xz7!#_F:!#[&D5Psatz06!sOK4!#ZH=3P!#fT$!spI2!u^<3nat!sEC1!u|N1!#a|?3!sD@!#_~F7!sJF6!sJF5!|Kn47bf_cal!$#aa>!sz'tored7;!#5f%safe!#3da!t#&Fast69fast!s{nSlow69slow!s{f=RefFlushBlk137fb!szj!wq'L0>!#9\&f_spec!t%n3<huff!t#uI6:FB_CALL_ok!t~n4;rle!u~v2<!yx$!t#u5<!y|$!t#h!#^z/!w~$!vzc!#c\&Z_RLE!tkm6rle!xfpI46BFPOST!syn25OUT!ulc!v_&8Z_!#`I$!#4MaD!#B0,Bds_match!#w0$abl!#3Za!#{;4DREL!#{;k!$$:2>INV!#|@yall7!u2$DQ!v1rC!v1+!#RS+!v5qB!v5'!t/-!#DZu:bdone0_rel".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma DREL_clean s1 s2 : DREL s1 s2 -> clean s1 = clean s2.
Proof. intros (W & C & B & bnd & ms & pm & R & _). exact (r_clean _ _ _ _ _ _ _ _ R). Qed.

Lemma DQ_set_strm s1 s2 c : DQ s1 s2 -> DQ (set_strm s1 c) (set_strm s2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_set_last_flush s1 s2 v : DQ s1 s2 -> DQ (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DQ_err_return s1 s2 e : DQ s1 s2 -> snd (err_return s1 e) = snd (err_return s2 e) /\ DQ (fst (err_return s1 e)) (fst (err_return s2 e)).
Proof.
  intros D. pose proof (DQ_clean _ _ D) as EC. unfold err_return. cbn [fst snd]. split; [reflexivity|].
  rewrite <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). apply DQ_set_strm. exact D.
Qed.
Lemma DREL_set_status s1 s2 v : DREL s1 s2 -> DREL (set_status s1 v) (set_status s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_last_flush s1 s2 v : DREL s1 s2 -> DREL (set_last_flush s1 v) (set_last_flush s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_last_flush; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma DREL_set_wrap s1 s2 v : DREL s1 s2 -> DREL (set_wrap s1 v) (set_wrap s2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_wrap; exact R|]. unfold WHI, PBC, SYMB, HWI in *. dsr. repeat (split; [assumption|]). exact HH.
Qed.
Lemma INV_err_return s e : INV s -> INV (fst (err_return s e)).
Proof. intros I. unfold err_return. cbn [fst]. apply INV_set_strm; [dsr; exact (iv_ain s I)|dsr; exact (iv_aout s I)|exact I]. Qed.

Lemma bi_flush_noop s : ds_bi_valid s <= 7 -> ds_pending (bi_flush s) = ds_pending s.
Proof.
  intros H. rewrite bi_flush_pending. destruct (Z.eqb_spec (ds_bi_valid s) 16); [lia|]. destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia|reflexivity].
Qed.

Lemma flush_pending_DREL W C B bnd ms pm s1 s2 :
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  (forall i, i < WHI s1 -> W i) -> (ds_level s1 <> 0 -> bnd <= ds_strstart s1) -> SYMB B s1 -> HWI s1 ->
  0 <= ds_pending_out s1 -> (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i) ->
  (ds_pending_out s1 = 0 \/ ds_pending (bi_flush s1) = ds_pending s1) ->
  ds_pending_out s1 + ds_pending (bi_flush s1) <= 65536 ->
  DREL (flush_pending s1) (flush_pending s2) /\ INV (flush_pending s1) /\ INV (flush_pending s2)
  /\ lzm (flush_pending s1) = lzm s1 /\ ds_sym_next (flush_pending s1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in (ds_strm s1).
Proof.
  intros R I1 I2 HW Hb HS HH PO0 PB PZ HL.
  pose proof (iv_bl s1 I1) as BL1.
  pose proof (flush_pending_rel _ _ _ _ _ _ _ _ R I1 I2 PO0 ltac:(rewrite BL1; exact HL) PB PZ) as (R' & K1 & K2).
  pose proof (bi_flush_pending_le s1) as BFL.
  pose proof (flush_pending_shape s1 (iv_aout s1 I1) (iv_pend s1 I1) ltac:(lia)) as SH.
  cbv zeta in SH. destruct SH as (po & st & E & Ei & En & Ea & Eo & El & Hlen & Hpo & _).
  pose proof (k_bi_flush lzv true true keeps_lzv eq_refl s1) as L3.
  pose proof (k_bi_flush ds_sym_next true false keeps_sym_next eq_refl s1) as SN3.
  pose proof (iv_po _ K1) as PO'.
  revert R' K1 K2 PO'. rewrite E. set (s9 := bi_flush s1) in *. clearbody s9. set (t2 := flush_pending s2). clearbody t2. intros R' K1 K2 PO'.
  assert (LL : lzm s9 = lzm s1) by (apply lzm_of_lzv; exact L3).
  split; [|split; [exact K1|]; split; [exact K2|]; dsr; lzm_rw LL; split; [reflexivity|]; split; [exact SN3|rewrite Ea; reflexivity]].
  exists W, C, (Bx B (ds_pending s1) (ds_pending s9)), bnd, ms, pm. split; [exact R'|].
  revert PO'. unfold WHI, PBC, SYMB, HWI, Bx in *. lzm_rw LL. intros PO'.
  split; [exact HW|]. split; [exact Hb|]. split.
  { rewrite Eo. destruct Hpo as [[A1 A2]|[[A1 [A2 A3]]|[A1 A2]]].
    - left. split; [exact A2|intros; lia].
    - right. split; [lia|]. intros i Hi. destruct PZ as [PZ|PZ]; [|left; apply PB; lia].
      rewrite PZ in *. destruct (Z_lt_le_dec i (ds_pending s1)); [left; apply PB; lia|right; lia].
    - rewrite A1 in *. destruct (Z.eq_dec (ds_pending s9) 0) as [Z0|Z0].
      + left. split; [apply PO'; lia|intros; lia].
      + right. split; [lia|]. intros i Hi. destruct PZ as [PZ|PZ]; [|left; apply PB; lia].
        rewrite PZ in *. destruct (Z_lt_le_dec i (ds_pending s1)); [left; apply PB; lia|right; lia]. }
  rewrite ?SN3. split; [intros i Hi; left; apply HS; exact Hi|exact HH].
Qed.

Lemma CFG_lzv s t : lzv t = lzv s -> CFG s -> CFG t.
Proof.
  intros E (C1 & C2 & C3). pose proof (lzv_fields _ _ E) as F. repeat match type of F with _ /\ _ => destruct F as [? F] end.
  unfold CFG. repeat match goal with H : ?f t = ?f s |- context [?f t] => rewrite H end. split; [assumption|]. split; assumption.
Qed.

Definition WRUN (s1 t1 t2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    REL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2
    /\ (forall i, i < WHI s1 -> W i) /\ (ds_level s1 <> 0 -> bnd <= ds_strstart s1) /\ SYMB B s1 /\ HWI s1
    /\ lzm t1 = lzm s1 /\ ds_sym_next t1 = ds_sym_next s1 /\ ds_pending_out t1 = 0 /\ 0 <= ds_pending t1
    /\ cs_avail_in (ds_strm t1) = cs_avail_in (ds_strm s1) /\ cs_avail_out (ds_strm t1) = cs_avail_out (ds_strm s1).

Lemma WRUN_start s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 -> WRUN s1 s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
  exists W, C, B, bnd, ms, pm. split; [rewrite Hp; apply rel_Bx_same; exact R|].
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hpo|]. split; [lia|]. split; reflexivity.
Qed.

Lemma WRUN_put_byte s1 t1 t2 c : WRUN s1 t1 t2 -> WRUN s1 (put_byte t1 c) (put_byte t2 c).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split.
  { pose proof (put_byte_rel _ _ _ _ _ _ _ _ c R) as R1. rewrite put_byte_pending in *.
    apply (rel_weaken _ _ _ _ _ _ _ _ _ _ _ R1); [auto| |apply Z.le_refl]. unfold Bx. intros i [X|X]; [left; left; exact X|]. destruct (Z_lt_le_dec i (ds_pending t1)); [left; right; lia|right; lia]. }
  split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. unfold put_byte. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_putShortMSB s1 t1 t2 b : WRUN s1 t1 t2 -> WRUN s1 (putShortMSB t1 b) (putShortMSB t2 b).
Proof. intros H. unfold putShortMSB. apply WRUN_put_byte, WRUN_put_byte, H. Qed.
Lemma WRUN_set_strm s1 t1 t2 st1 st2 :
  WRUN s1 t1 t2 -> st1 = st2 -> cs_avail_in st1 = cs_avail_in (ds_strm t1) -> cs_avail_out st1 = cs_avail_out (ds_strm t1) ->
  WRUN s1 (set_strm t1 st1) (set_strm t2 st2).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) <- E1 E2. exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_strm; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. rewrite E1, E2. split; [exact Eai|exact Eao].
Qed.
Lemma WRUN_set_status s1 t1 t2 v : WRUN s1 t1 t2 -> WRUN s1 (set_status t1 v) (set_status t2 v).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao). exists W, C, B, bnd, ms, pm.
  split; [apply rel_set_status; exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
  split; [rewrite <- L; reflexivity|]. dsr. split; [exact Esn|]. split; [exact Hpo|]. split; [lia|]. split; [exact Eai|exact Eao].
Qed.

Lemma WRUN_flush s1 t1 t2 : WRUN s1 t1 t2 -> INV t1 -> INV t2 -> ds_bi_valid t1 <= 7 -> ds_pending t1 <= 65536 ->
  DREL (flush_pending t1) (flush_pending t2) /\ INV (flush_pending t1) /\ INV (flush_pending t2)
  /\ lzm (flush_pending t1) = lzm s1 /\ ds_sym_next (flush_pending t1) = ds_sym_next s1
  /\ cs_avail_in (ds_strm (flush_pending t1)) = cs_avail_in (ds_strm s1).
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HS & HH & L & Esn & Hpo & Hp & Eai & Eao) K1 K2 Hbv Hpl.
  pose proof (bi_flush_noop t1 Hbv) as NB.
  assert (Lf : lzm t1 = lzm s1) by exact L.
  pose proof (lzm_fields _ _ L) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  pose proof (flush_pending_DREL W C (Bx B 0 (ds_pending t1)) bnd ms pm t1 t2 R K1 K2) as X.
  unfold WHI, SYMB, HWI in X, HW, HS, HH. rewrite E1, E2, E3, E4, E10, Esn, Hpo, NB in X.
  specialize (X HW Hb ltac:(intros i Hi; left; apply HS; exact Hi) HH ltac:(lia) ltac:(intros i Hi; right; lia) ltac:(left; reflexivity) ltac:(lia)).
  destruct X as (D & J1 & J2 & L' & Esn' & Eai'). split; [exact D|]. split; [exact J1|]. split; [exact J2|].
  rewrite L', Esn', Eai'. split; [exact Lf|]. split; [reflexivity|exact Eai].
Qed.

Lemma putShortMSB_strstart s b : ds_strstart (putShortMSB s b) = ds_strstart s. Proof. reflexivity. Qed.
Lemma putShortMSB_strm s b : ds_strm (putShortMSB s b) = ds_strm s. Proof. reflexivity. Qed.

Lemma zhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (zhdr_st s1) (zhdr_st s2) /\ ds_pending (zhdr_st s1) <= 6.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$`#p%1p%2p%3p%4p%5p'2g0000S10Q10g001Kf1f0O2g002^f2O1g0042S1!s-$LS12g004jS13f3!sB$6@S14O3g006^f4f3f2!sf$5g0088S15f4f4f3!sG$9Lf5!s3%Q11!t<%:fS16f5O1Q16f4O1!sN$<:S17Q!t8$<XS18f6O1!s5%=oS19Q15f7g00>JS1:g00?`S1;g00A4S1<!s}%ATS1=g00B2S1>f0Q14O2O1S1?g00BOS1@Q!s%$!sm$CcS1AQ1<Q12Q1=Q1>Q18f7O1!s[+Bg00D@S1CQ1Cg00D]S1DQ1Ag00E=S1EQ1Dg00FMS1Fg00FjS1Gf7!v9$H?S1Hg00H]S1IQ!s%$g00IBS1JO1O1S1KO1S1LO1S1MO2Q1HQ!s8%NO2O2Q!s:%D!th%g00IgS1Og00JDS1Pg00JaS1Qg00L5S1Rf7O1!wz$MLS1Sg00MiS1T!u=%H!tI$!tA&U!t&%4!ug'SQ!sM/g00O=S1V!sU&O1S1W!th&JO1!sZ'>!sZ+!sC$U!sF$!sZ'S1Xn010!s#$20000!s4?!sh$O2S1Yg00ObS1ZO2S1[Q1Y!sN-101S1\Q1F!t6'!s%+!ts&O1S1]O1S1^g00Q9S1_Q1\Q1^O2!s$%S1`g00QYS1ag00ReS1bg00SES1cg00TYS1dQ1`!sn%e!vN'L!s6%fO2!vx&UlS1gQ!sG&V!s%C]!tg'h!tr'!s$,S1i!te%jQ1`!u_3kg00VJS1lQ1dQ1k!y_$W`S1mO2!tU$Y5S1nO2S1oQ1:Q1;!w[$0!zx+Q1@f6Q!{756!{7-pQ!{2$!ys$AQ!{$$!v|$G!sL%!z6$!zB6Q1OQ1PQ1QQ1Rf6O1O!yU'!s\$!yo86!y;+!yX66!yX/!yKWqQ1ZO2Q1q!vb3r!uE$^Q1_Q1r!xw+S1sO2S1tO1S1u!v'&!~f%Q1tQ1aQ1bQ1c!w=$!sJ$vO1S1wQ!xq'Q1gQ1wQ!x&'xQ1t!tF3yQ!w}&yO1Q!wx%Q!ws%zO3g00ZKS1{Q13Q1o!ur&O2i201zpB0120Q17!v<$8!#5g$2Q!#5B%!xW1BQ!yN8|!tJ'|!tJ3}!sf1?Q!u28~!sf'~!sf1O3Q!u&&}!u&+!t}+g00ZgS20Q1d!x=$20!u&<!w-%`!w-+f0O1!vz&S2!v}'!s<&iO2S2!tO$!u]323!tu&23!u]224!tA1p!u]825!sf'5!u]:24!wa-11c!ub$1Q17!uS$d!wa$!u]NQ1df7!~S$26!ue+7!ue%26!ua&8!ua89!ty'9!ua3:!ua4!{+'!vh$!vY%!uq4;!sv';!uq;:!xP11g00\:S2!}j%!#3J%!z[$g00\VS2=!s?'f5f!#>}%^4S2>!s=&0O1O2i221s!su$2O6O4Q11!{J/!s{$O3!{`,7!{`/8!#597f8O!#4z'2?!ur'@f8!#5M+2?!#59;!sc$!#59G8!#59,!s\$!#5978O!#59=!sC,!#59US2@O2S2A!#5<$2A!x>3B!#5<+2B!#;5-2C!z=08!z=%D!z=+E!z=&D!z=&FO2Q2C!t,3G!yE'G!z=3H!#3W3!#B-'!#9p,?Q!#=_62I!u+-I!u+0JQ!|#$!{t$2J!s^3K!t]'K!z|;H!z|10Q!zw&G!yk%!#:|$!zr&Gf7f6f1Q10Q!zm&G!zm%!zh5!#;\%!sl$!zh,!y_&!zh'9!zh99!zh-L!vE,9!zh-L!zh<9!zhL9!zh-9!zh&S2M!zk59!zk?9!zkLS2N!zn6O2S2O!zk&O!x,3P!xe-P!xe0Q!zk09!zk%R!zk+S!zk&R!zk&TO2Q2Q!t,3U!y4'U!zk3V!w`0!wL/8!wLDf0!wG5!}K%W!u^&W!tW3X!u^-X!u^0YQ!}/$!||%!{}4Z!u7'Z!{E;V!{E:R!zH%R!{L$!{E&Rf8f7f2!{E-R!{E;!s^%!#5E%!{E+!yj$!{E,:!{E9:!{E-[!vw,:!vw-[!{E<:!{E6S2\!{H9:!{H-:O!#72::!{E?:O!#EE`2]!xb&]!x&3^!xb-^!xb0_!{B0:!{B%`!{B+a!{B&`!{B&bO2Q2_!t,3c!y1'c!{B3d!{B1[!#3h8!wI'!vz7f0O2Q!#30&!~4<e!up&e!ti3f!up-f!up0gQ!}p$!}e%g!s^3h!uI'h!{T;d!{T:!#4U%!#<I$!{T&Tf9f8f3!{T-T!{T;!#=%%!sl$!{T,!y3&!{T';!{T9;!{T-i!w1,;!w1-i!{T<;!{T8j!{T9;O1O2S2k!{=&;!{W<;!{W?;!{Wcl!xe&l!x,3m!xe-m!#Mv+2!zS$o!{Z0;!{Z%p!#M]/2p!#M]%Q2o!t&3q!y1'q!{T3r!{T1i!#3w8!wI'!vz2!vk$f0!vf6f0!va9!s>+!v\Zs!v\&s!uX3t!v\-t!|C0uQ!~q$!~f%u!s^3v!v8'v!|C;r!|C6!#K|$!{F$d!|J$2=!s:'f9f4!|C&!s8%!|C-S2w!|F'!sB%!},$!#4r$3!#L|+;!#L|-<!|F9<!|F-x!w{,<!w{-x!|F<<O!#A;J<!#8q,<!|@<<!|@?<!|@cy!xb&y!x&3z!xb-z!|@-{O2S2|!|@0<!|@%}!|@1}!|@+|!t&3!#Th&2!#Th1S30!|@1!wC-;Q!tI$31!#P@,31!t$232!t$&32!z0:30!z011Q2n!#c4$^NS33f<f<f;f0f7O5!y7&@f<f0O2!tR$f0O2O3g00_nQ18f=!y>&g00`PS3!#P9,!s@&3!yg&!sO'O!w~%8f>!s7&Q1<Q!s^/?!s^+!#^N+f1O1!z+<A!z+LA!z+-A!z+<A!z+?A!z+b35!z+$S36Q35!x%37!z/,37!z/+!tK$5fBQ1@fB!wN'A!wN%S38!}~&C!}~2f3O!#^g'@fCf1O2S39!zs0C!zs$3:!#@i&3;O2S3<Q1gQ3:!#@l$3=O2S3>Q39!tz00S3?!y}'?!{#3@!tX@B!tX%AQ!t<%BQ!t1%CQ3A!t13D!t1'D!{0;@!{0+i232W1pB1123i243hdrpB2124f1!yq,@!yq&S3E!yt/g00a3S3FO1Q!w]8G!w]-G!w]038!#6T+C!#6T-D!uz'@fDf!xf$HQ1lf0!u=$S3I!vK+J!sO,C!sO%!#S:&3!#S::3JO!}v2!tR+B!tR7!tI$Q1df!ve'S3LO2S3M!tQ&N!sN'KQ!tg+!t;,N!t;&S3O!#36+<!uj-!tE'!#:@&CfBf=Q!#:$$S3P!#:'+B!sS%CO1O3S3Q!u+,D!u+/E!v/,Ef3O2S3R!u5&E!u5+S!v]+T!w-/!sT$U!u;7T!vP2g00aSS3V!vE%!ux0!v9$W!sf'3Og00anS3XfDQ3MQ!s@$g00cMS3YfDQ3H!s[%Q3Lf1!#=&%3LO2!#FR$g00djS3Z!x=$HO1S3[O1S3\O2!zR&3ZQ3LO1Q3\O3S3]eQ3]e!sa+fAS3^Q!sY%_!sY,^!sY&_O3S3`eQ3`eO9O5!#Gl&!#m[,!{8$!#64:!x{$!#64GD!#64,!s\$!#647DO!#64=!sC,!#64Ya!#=:$3a!}R3b!}R-b!#=:+3c!vO'f2Q3cO3S3deQ3dg00gYS3e!vCJE!vCLE!vC-E!vC<E!vC?E!vCcf!vC&f!vC3g!v7$!{s$4Q3g!s1+1^O2S3h!s4'_!v4JG!v4LG!v4-G!v4<G!v4?G!v4ci!#<_%jQ3i!v71!yE&pB1000!s+%!}0%hJS3kg00hjS3lO1g00iVS3mQ!s3&j6Q12!#:e$ng00jTS3oQ1!$&T$k2S3pg00kVS3q!s;'lAS3rg00l`S3sQ3sg00m@S3tg00m`S3uQ!sQ&Q3rQ!sG$Q!sB$nDS3v!t`%no!v0$JO2S3wg00oRg0109S3x!s>$4O2O4g010\S3yO7S3zg011<S3{Q3sO1Q!t19Q!t+&11^S3|Q12Q!s+&wQ!s~&!wV%O2S3}O3Q3}O3S3~g012AS40!sK'WO2S41O4Q3yO7O8g012h!t=,tO2S42g013Jf0f!#5o$<Q3FO!}V%<g014<f0f2O2Q3FO3dg014h!uL%f1O3O4S43i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128!sr$!~i$0!#><$44!{X$AQ1Af1!u[,!ue-45!uM$!y0+128f0Q13fGO1fCO2i297__arith!t@$9i2:6__sat3!s6$:i2;7heq_!#?m&;!#w6&:Q1;g015GS46g016^S47Q46Q47fDg0189S48!w[%9FS49!#68$3fDO1g01:`S4:Q1bf!}&%O1O4O2S4!#Ws$3Q4;O!uE-O2S4<Q!st$Q49Q4<!sp$!s-%4:Q1gf!uh%hO1S4=!st,>!st'>!st1!#:v$1nO2!}H&S4?eQ4?eQ3OeO4!#=q%f0O6i2<1H!um$<Q1dQ3AO1S4@g01;kS4A!#D0%4BO6!sD$9O1S4CQ4A!#E{%4DO6!#FR9!#4E$!#Ee64E!#Al%4!#>d&!tz&S4F!sk9!#EG54!#pL&4!#pL1!#?/'4F!ur&O2e!ys$!x]%4i2=1!s7%=f0!wq$=KQ3!tY$!#E=-1=dS4H!#E=94!#ps,4I!#E=:Q3<O1S4J!#EA6Q1@Q3H!#IY/DO1O1S4K!#IY&4!x2$gQ4K!#IV$4MO2S4N!#Aj+S4O!sv1KQ!sZ$!sO%P!v?'P!v?;OO!#BH0S4!#Co&4CQ4Q!#GU0!s6-Q3BO1S4R!uN54N!z8,S4S!s<'P!#Cn54S!tL4T!tL'@Q!s2+!#Eb%4TQ3PQ!#E_E!u~$R!vv0E!vv%U!vv+V!vv&U!vv&WO2Q!#E~+4X!ss1UQ!sW$!sL%!u=5X!u=2!wu$2Q33fE!tZ/f0!tM+YO2S4Z!t&'!s4$[Q1gf0!t]&\!sc%3R!sF%f2O5!#U4$!sw$4ZQ4\O2!s1$[!s1$O3Q!#GD$F!u/01@fFf4O2!tN&!$+:'4]!uu$f!$+5%4^O2S4_!#I-%F!yB&S4`O2S4a!v1&b!t$3E!t$$!sq$!sg%cQ!sX%d!v=2b!#4/'eQ3XfFQ4aQ!sK$Q3YfFQ4_Q!sa$Q4`f!#^f&4`!#Hb&Q!#H]$4_O1S4fO1S4gO!#H],4`O1Q4gO3S4heQ4h!#H]%Q3^Q!sT%i!sT,^!sT&iO3S4jeQ4j!#HX/c!us&O1S4k!s\'f1Q4kO3S4leQ4l!#I'5!~~%!#@;4S4!#f?,4!#f?,4n!t&+5Q4nO3S4oeQ4oQ!#Fd-!s|$!#CV:!sB$!#CVGH!#CV,!s\$!#CV7!#}j&!#CV7!sC,!#CVX4p!#Fd$4p!v>3q!#Fd-4qO2Q!#FY7!v%@J!v%LJ!v%-J!v%<J!v%?J!v%cr!v%&r!#FVFQ3kQ3lO1Q!#FG%Q3nQ!#F6%Q3p!#DN8zQ!#DpFQ!#Dk/!s+/~Q!#Dg'!s'-40Q!#D^,Q42Q4!#<6$5!#CT$!#CK$!#CC+!#C6,!s%&45!#C=6!s09!#CN7JO1fFO2!#CC&>!#CC$4!s6$>!#C8$i2?5heq_a!s5$?!#CG-!#C7$!s+AfF!#BZ'!#5X$3!s,$!#CF$4!#CF/s!#BP&sO!#CF1t!#CF,t!sk$!s-%!#CF$4Q!#C>-u!sl'u!sl3v!sl-v!sl&v!tZ'Q4]!t[0w!sm'w!sm3x!sm-x!sm&x!t['Q4]!t\0y!sm'y!sm3z!sm-z!sm&z!t\,^!t\0{!sm'{!sm3|!sm-|!sm&|!t\,^!t\0}!sm'}!sm1!#8f$!#FR/~eQ!s&$eeO4i2@2W!zY%@i2A1!xy%A!#Fi,!#Fd%4@Q4BO6Q4RQ4AQ!#cc%!#F^%CO1!s;$!#cp$O6Q4CQ4DO6Q4J!s>$9!sS/>!sS&<!sS'!#G/9!#8t$!#G/550!#C%%50O!#G/051!sk9!#G/55!#mZ&5!#mZ:51O!#G/9B1n!s7$Bf0O1i2C1bi2D1rn10212C12D01021112=1112Bf2O1!sa$C!s+$D!s+$!ss&Q!#ti$!w--!#~B$!s7/Rf8!s71Gf7!s718f6!s71dQ1@f5!#<c/!#nP$5O!#uJ&!#8n;!sI$!#8nG5!#8n,!s\$!#8n75O!#8n=!sC,!#8nX53!#8n$53!#;q154!#?1+54!#?1+55O2S56O1S57Q4Af5Q55!zD%vQ4Af6Q1s!s5%8Q!sL%8g01>DS59!sQ-uQ59!sQ-!z~$6Q1z!z<31>Q58!$NP056!#H3+57O1S5:!#vO/5:!#vO&56!uI3!$Fg&5!$Fg:1z!zq,!te'g01?hS5<f6O1Q5<!w{$!{I+!s<$!sZ,i2E2E!zd%Ei2F2W0!s2$Fi2G2Hp!{Z$Gi2H2I!#Vu$Hi2I1D!s1$Ii2J2s!#IB$Ji2K2s!sI%Ko").
Qed.

Lemma put_byte_level s c : ds_level (put_byte s c) = ds_level s. Proof. reflexivity. Qed.
Lemma put_byte_strategy s c : ds_strategy (put_byte s c) = ds_strategy s. Proof. reflexivity. Qed.

Lemma set_strm_level s v : ds_level (set_strm s v) = ds_level s. Proof. reflexivity. Qed.
Lemma set_strm_strategy s v : ds_strategy (set_strm s v) = ds_strategy s. Proof. reflexivity. Qed.
Lemma set_strm_pending s v : ds_pending (set_strm s v) = ds_pending s. Proof. reflexivity. Qed.
Lemma set_status_pending s v : ds_pending (set_status s v) = ds_pending s. Proof. reflexivity. Qed.

Lemma cset_adler_avail_in c v : cs_avail_in (cset_adler c v) = cs_avail_in c. Proof. reflexivity. Qed.
Lemma cset_adler_avail_out c v : cs_avail_out (cset_adler c v) = cs_avail_out c. Proof. reflexivity. Qed.

Lemma gzhdr_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (gzhdr_st s1) (gzhdr_st s2) /\ ds_pending (gzhdr_st s1) <= 10.
Proof.
  intros D I1 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as W0. pose proof (DREL_clean _ _ D) as EC.
  unfold gzhdr_st. cbv zeta. rewrite !put_byte_level, !put_byte_strategy, !set_strm_level, !set_strm_strategy. eqc_fields EC.
  split; [|rewrite set_status_pending, !put_byte_pending, set_strm_pending; lia].
  apply WRUN_set_status. repeat apply WRUN_put_byte.
  eapply WRUN_set_strm; [exact W0|reflexivity|rewrite cset_adler_avail_in; reflexivity|rewrite cset_adler_avail_out; reflexivity].
Qed.

Lemma trailer_WRUN s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
  WRUN s1 (trailer_st s1) (trailer_st s2) /\ ds_pending (trailer_st s1) <= 8.
Proof.
  intros D I1 Hp. pose proof (WRUN_start s1 s2 D I1 Hp) as W0. pose proof (DREL_clean _ _ D) as EC.
  unfold trailer_st. cbv zeta. eqc_fields EC.
  destruct (ds_wrap s1 =? 2).
  - split; [|rewrite !put_byte_pending; lia]. repeat apply WRUN_put_byte. exact W0.
  - split; [|rewrite !putShortMSB_pending; lia]. apply WRUN_putShortMSB, WRUN_putShortMSB. exact W0.
Qed.

Lemma INV_zhdr s : INV s -> INV (zhdr_st s).
Proof.
  intros I. unfold zhdr_st. cbv zeta. rewrite !putShortMSB_strstart, !putShortMSB_strm. apply INV_set_status.
  destruct (negb _); rewrite ?putShortMSB_strm;
    (apply INV_set_strm; [rewrite cset_adler_avail_in; exact (iv_ain s I) | rewrite cset_adler_avail_out; exact (iv_aout s I) |]);
    repeat apply INV_putShortMSB; exact I.
Qed.
Lemma INV_gzhdr s : INV s -> INV (gzhdr_st s).
Proof.
  intros I. unfold gzhdr_st. cbv zeta. apply INV_set_status. repeat apply INV_put_byte.
  apply INV_set_strm; [rewrite cset_adler_avail_in; exact (iv_ain s I)|rewrite cset_adler_avail_out; exact (iv_aout s I)|exact I].
Qed.
Lemma INV_trailer s : INV s -> INV (trailer_st s).
Proof. intros I. unfold trailer_st. cbv zeta. destruct (_ =? 2); [repeat apply INV_put_byte | repeat apply INV_putShortMSB]; exact I. Qed.

Local Notation Hst := stored_bf_spec.
Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

Ltac eqc_goal EC :=
  lazymatch type of EC with clean ?s1 = clean ?s2 =>
  repeat match goal with
  | |- context [?f s2] =>
        lazymatch f with
        | ds_status => idtac | ds_pending_buf_size => idtac | ds_pending_out => idtac | ds_pending => idtac
        | ds_wrap => idtac | ds_gzhead => idtac | ds_method => idtac | ds_last_flush => idtac
        | ds_w_size => idtac | ds_w_bits => idtac | ds_w_mask => idtac | ds_window_size => idtac
        | ds_ins_h => idtac | ds_hash_size => idtac | ds_hash_bits => idtac | ds_hash_mask => idtac | ds_hash_shift => idtac
        | ds_block_start => idtac | ds_match_length => idtac | ds_match_available => idtac | ds_strstart => idtac
        | ds_lookahead => idtac | ds_prev_length => idtac | ds_max_chain_length => idtac | ds_max_lazy_match => idtac
        | ds_level => idtac | ds_strategy => idtac | ds_good_match => idtac | ds_nice_match => idtac
        | ds_lit_bufsize => idtac | ds_sym_next => idtac | ds_sym_end => idtac | ds_opt_len => idtac | ds_static_len => idtac
        | ds_matches => idtac | ds_insert => idtac | ds_bi_buf => idtac | ds_bi_valid => idtac | ds_high_water => idtac
        | ds_self_blk => idtac | ds_window_blk => idtac | ds_prev_blk => idtac | ds_head_blk => idtac | ds_pending_buf_blk => idtac
        | ds_strm => idtac
        end;
        let H := fresh in
        assert (H : f s2 = f s1) by (symmetry; apply (clean_eq_fieldT f s1 s2 EC); intros; reflexivity);
        rewrite H; clear H
  end end.

Lemma dmode_clean s1 s2 : clean s1 = clean s2 -> dmode s2 = dmode s1.
Proof. intros EC. unfold dmode. eqc_fields EC. reflexivity. Qed.

Section Core.
  Variable c0 : cstrm.
Variable s01 : deflate_state.
Variable s02 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs01 : ds_strm s01 = c0.
  Hypothesis Hs02 : ds_strm s02 = c0.
  Hypothesis D01 : dwf s01.
  Hypothesis D02 : dwf s02.

  Local Notation ST1 := (ST c0 s01).
  Local Notation ST2 := (ST c0 s02).

  (* gzio: INV allows every strategy, so dmode 1 (deflate_huff, Z.DeflateTaintHuff) and dmode 2 (deflate_rle,
     Z.DeflateTaintRle) are cases here too *)
  Lemma rcf_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 <> FINISH_STATE -> 0 <= flush <= 5 ->
    snd (run_compress_func s1 flush) = snd (run_compress_func s2 flush)
    /\ DREL (fst (run_compress_func s1 flush)) (fst (run_compress_func s2 flush))
    /\ INV (fst (run_compress_func s1 flush)) /\ INV (fst (run_compress_func s2 flush)).
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hst0 Hfl. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    assert (PRE1 : BFPRE c0 s1 flush) by (split; [exact HC0|]; split; [exact H1|]; split; [exact Hp|]; split; [exact Hst0|exact Hfl]).
    assert (PRE2 : BFPRE c0 s2 flush) by (split; [exact HC0|]; split; [exact H2|]; split; [exact Hp2|]; split; [exact Hst2|exact Hfl]).
    pose proof (dmode_clean _ _ EC) as Em.
    rewrite !run_compress_func_dmode, Em.
    pose proof (dmode_range s1) as Hm.
    destruct (Z.eq_dec (dmode s1) 0) as [E0|E0].
    { rewrite E0. pose proof (SI_intro c0 s1 flush PRE1 E0) as G1. pose proof (SI_intro c0 s2 flush PRE2 ltac:(rewrite Em; exact E0)) as G2.
      pose proof (deflate_stored_rel c0 s1 s2 flush HC0 G1 G2 (DREL_FREL0 _ _ D (dmode0_level _ E0)) I1 I2) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL0_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 1) as [E1|E1].
    { rewrite E1.
      assert (G1 : HTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E1|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : HTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E1|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_huff_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode1_level _ E1)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 2) as [E2|E2].
    { rewrite E2.
      assert (G1 : RTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E2|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : RTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E2|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_rle_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode2_level _ E2)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    destruct (Z.eq_dec (dmode s1) 3) as [E3|E3].
    { rewrite E3.
      assert (G1 : FTI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E3|]; split; [exact Hst0|apply OUTLE_refl]).
      assert (G2 : FTI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E3|]; split; [exact Hst2|apply OUTLE_refl]).
      pose proof (deflate_fast_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode3_level _ E3)) I1 I2 Hfl) as (E & R & J1 & J2).
      split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2]. }
    assert (E4 : dmode s1 = 4) by lia. rewrite E4.
    assert (G1 : STI c0 s1 s1) by (split; [exact H1|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact E4|]; split; [exact Hst0|apply OUTLE_refl]).
    assert (G2 : STI c0 s2 s2) by (split; [exact H2|]; split; [reflexivity|]; split; [exact Hp2|]; split; [rewrite Em; exact E4|]; split; [exact Hst2|apply OUTLE_refl]).
    pose proof (deflate_slow_rel c0 s1 s2 flush HC0 FB_CALL_ok flush_block_rel_blk G1 G2 (DREL_FREL _ _ D (dmode4_level _ E4)) I1 I2 Hfl) as (E & R & J1 & J2).
    split; [exact E|]. split; [exact (FREL_DREL _ _ R)|]. split; [exact J1|exact J2].
  Qed.

  Lemma bdone_st_0 s : bdone_st s 0 = tr_stored_block s None 0 0.
  Proof. reflexivity. Qed.

  Lemma tsb0_pending_range s : 0 <= ds_pending s -> ds_pending s <= ds_pending (tr_stored_block s None 0 0) <= ds_pending s + 8.
  Proof.
    intros Hp. rewrite tr_stored_block_pending. pose proof (bi_windup_pending_mono (send_bits s (Z.shiftl STORED_BLOCK 1 + 0) 3)) as A.
    pose proof (send_bits_pending_mono s (Z.shiftl STORED_BLOCK 1 + 0) 3) as B0. lia.
  Qed.

  Lemma WRUN_tsb0 s1 s2 : DREL s1 s2 -> INV s1 -> ds_pending s1 = 0 ->
    WRUN s1 (tr_stored_block s1 None 0 0) (tr_stored_block s2 None 0 0).
  Proof.
    intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) I1 Hp. pose proof (iv_po s1 I1 Hp) as Hpo.
    pose proof (tr_stored_block_rel0 W C bnd ms pm B s1 s2 None 0 0 R ltac:(lia) ltac:(intros _; reflexivity) ltac:(intros off HH0; discriminate HH0)) as R1.
    rewrite Hp in R1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L.
    pose proof (k_tr_stored_block ds_sym_next true false keeps_sym_next eq_refl s1 None 0 0) as Esn.
    pose proof (k_tr_stored_block ds_strm true true keeps_strm eq_refl s1 None 0 0) as Est.
    pose proof (tsb0_pending_range s1 (iv_pend s1 I1)) as PR.
    pose proof (lzv_fields _ _ L) as F. destruct F as (_ & _ & Epo & _).
    exists W, C, B, bnd, ms, pm. split; [exact R1|].
    split; [exact HW|]. split; [exact Hb|]. split; [exact HS|]. split; [exact HH|].
    split; [exact (lzm_of_lzv _ _ L)|]. split; [exact Esn|]. split; [rewrite Epo; exact Hpo|]. split; [lia|]. rewrite Est. split; reflexivity.
  Qed.

  Lemma bdone0_rel s1 s2 :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    let t1 := flush_pending (tr_stored_block s1 None 0 0) in let t2 := flush_pending (tr_stored_block s2 None 0 0) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] [H2 K2] D I1 I2 Hp Hma. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hma2 : ds_match_available s2 = 0) by (rewrite <- (clean_eq_fieldT ds_match_available _ _ EC ltac:(reflexivity)); exact Hma).
    pose proof (bdone_facts c0 s1 0 H1 Hp Hma) as X1. pose proof (bdone_facts c0 s2 0 H2 Hp2 Hma2) as X2.
    cbv zeta in X1, X2. rewrite !bdone_st_0 in X1, X2.
    destruct X1 as (G1 & _ & _ & P1 & _). destruct X2 as (G2 & _).
    pose proof (WRUN_tsb0 s1 s2 D I1 Hp) as WR.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s1 None 0 0) as L1.
    pose proof (k_tr_stored_block lzv true true keeps_lzv eq_refl s2 None 0 0) as L2.
    assert (J1 : INV (tr_stored_block s1 None 0 0)) by (apply (INV_of_DC c0); [exact G1|apply (CFG_lzv s1); [exact L1|exact (CFG_of_INV _ I1)]]).
    assert (J2 : INV (tr_stored_block s2 None 0 0)) by (apply (INV_of_DC c0); [exact G2|apply (CFG_lzv s2); [exact L2|exact (CFG_of_INV _ I2)]]).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR J1 J2 BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Lemma blocks_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    snd (deflate_blocks s1 flush) = snd (deflate_blocks s2 flush)
    /\ DQ (fst (deflate_blocks s1 flush)) (fst (deflate_blocks s2 flush))
    /\ INV (fst (deflate_blocks s1 flush)) /\ INV (fst (deflate_blocks s2 flush)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#-@zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10Q10g004LS11g01A:S12p,2c0p,3s01f2O3Q!s8/2f2O3g001KS13f4f3O2S14g002^S15f5O1Q!s,%g0042S16Q1!s1$jS17f7!s=$6@S18O3g01BIS19Q!sJ$f6Q18O3S1:!s6'g00H?S1;g00H]S1<Q1<g00IBS1=O1O1S1>O1S1?O3O2!sY%g01BcS1@f9O1g01D8S1AO3!sB'0djS1Bg00TYS1Cf:O1O1!tA$pB1000f7!u]01f:!u]$=oS1Dg01EPS1E!sE$f;!t>$g01F_S1FQ!s%&1Q11O2!s'&!s<+Fg01G?S1Gg01HGS1HQ1GO!sI$!s0?O2S1Ig01HiS1Jf;O1Q1J!td%O1O3Q1D!uJ$HQ11!u_$J8S1KQ10!s9/US1Lf<f:O2S1MO3Q!sG0Q1Lf;!sB%NO3!sx$g01KjS1Og01M<S1P!sT0MO3S1QQ!s<2NO3S1RO2!t^$5Q1Q!xi$Q1R!u9%O2f0Q!vR'=!wj&IQ1Jf>!uG2f;!yx2>!u[&!sc&?O2S1S!sf,?!sf,2!v/5!ua5A!sh%T!u}7@!sB%U!u}&Q1O!u]3TO3S1V!s<3UO3S1W!us,V!us&W!us6AO2S1X!u6,B!u62f6!sQ+D!sx$g01MYS1YfE!x;$NhS1Z!sF%E!t@&!ud>FfDO2S1[!ud7E!sB%\!ud=[O3S1]!s<3\O3S1^!ud,]!ud&^!ud/YfGO1!u4%P9S1_fH!u4$QKS1`fHO1Q!u;'I!u;EJfHO2S1a!u;7I!sB%b!u;=aO3S1c!s<3bO3S1d!u;,c!u;&d!u;'!~g&0Q1_fJO1Q1`fK!u,-LO2g009LS1efMfLfH!#3b%0g00:fS1ffMO1Q1ffLO1O3g00\:S1gg00ZgS1hQ1CfNO1Q1CfMO1g00\VS1iQ!s?&fMf!#7/%^4S1j!s=&0O1O2i201spB0120S1kO6O4!tD$h!sp&!s~&!t?$<:S1l!sA&OO1!s0$!w-=g00A4S1mQ1F!s<-O2S1ng00IgS1oQ1og00ATS1pg00B2S1qQ1BQ1CfP!#6=&2O1Q1pQ1qg01R\S1rfP!s?+O2g01T4S1s!sI%fNg01TRS1tO2O1S1u!s=%Q1@!s[%A!s=%vO2!#6C%0g01UbS1wQ1ng01W8S1xfPfNO2Q1mQ1n!tn$1XPS1yf0g01YhS1zO2Q!s5&[>S1{O2S1|O2S1}g01\TS1~!y+0m!s4$qg00fAS20Q1C!s:'oQ1|!sp']4S2!y<$g00>JS22f!t}%f1n010!s#$20000S23!v7+g01^JS24Q23g01_dS25Q1=O1O2Q23!s]1g01`B!#:`$`dO2S26O4S27!u['!tR%anS28O2S29!s>'qQ!u#$g01cDS2:!uC+fPg01dZS2;!tT$eoS2<Q23O1S2=!sK'p!sN'g<S2>!x5%!se/hIS2?!w-&0!wk$rg01i[S2@g01jnS2A!uO%1<S2B!vk&8Q18O4S2CO1S2D!u~,lBS2Eg01mXS2Fg01o3S2GQ2D!sF$!s'-2D!vm3HQ2C!s:-100!v[1100!sY01O1S2I!wJ+Q!x\124Q2IQ!wN-!|\$!sI1IQ!uE&O4!t601!sO33!sO,S2J!tb<101S2Ki211xi226bstaten200112100012112012!tz2fP!t,/L!t,1S2!#=j5!{w&!s%$!|e%Bf0!}[2Q1r!~x%!}V&Q1sQ!}=/O!}=+!}:,Q!}5$Q1xfO!}0$2K!u4FO!vd:0S2N!#7_;2MO3S2!s<4NO3S2P!#7_'2!ts$5Q2P!#7_&i231cpB0123Q1gQ11!u]+r!#6r$i!s:'fNf1!t&$j!s8&0O1O2!#6\$!#6Y'!s^,!sl$O3Q1l!s<&PO1!s0$!#:\>!wN6Q1CfQ!#60,S2Q!wV,Q!wV3!}Q$OQ!#5|%2R!we,Q!we0S2S!wh3QfO!#5r+}Q!#3I'!#3:3Q!#35-QQ2;O2Q!~{2QQ!~v3QQ!~q$!}KYT!}K?T!}KBT!}K<!}0CU!zkFQ!|y/V!zn3W!|y@!x8'f0!xJ+X!x6%2RQ!#:i-!wk,P!wk$!th:!~I5Y!|>=WO3S2Z!s<3YO3S2[!|>,Z!|>&[!|>,41z!{[$4!|>'!#<p%!~`&i!s:'fOf2!|>-@!|>/S2\!|A/!sa&!so$!|A,!zr&!|AYR!#?K3Q1rfR!|>-S2]!|A,P!|A+^!|A,R!|A2_!wT3RfP!|AVR!|A8R!|A4R!|A_`!|A?`!|AB`!|A\a!|AFR!#8-<b!|>=!wt%!we'f0!#Cy&2c!|67Q!w`$!t]:!}^5d!|6=bO3S2e!s<3dO3S2f!|6,e!|6&f!|6'!|1&2S!u8$jQ1mf0O2S2g!{1$mQ2_f0O3!sC$!s6$!{$5T!{$8TO!#8@6R!z}&!zz,T!zz0!t:%!|UCf1!ve3UfS!{GVU!{G8U!{G4U!{G_h!{G?h!{GBh!{G\i!{GFU!{G=j!{G9!w@5T!w@$!t=H!#;#,S2k!t@3l!{A=jO3S2m!s<3lO3S2n!{A,m!{A&n!#8Q+55HcondpB1125f1!{%<S!{%8S!{%8Q!{%4S!{%0S2og00a3S2p!#SC%1!{N-3S2qg020KS2r!s@$!tN$U!tN%!to12X!tY,V!tY8T!tY4V!tY-S2sO2Q2pO3!~B%f1Q18fKf0O1O6!v%78!#=t't!tH,U!tH8S!tH4U!u{0!tE$Q!uY&!u5&!uT2tQ!#?'&!},'!#:x&!#Hz,W!s|5!uC&0Q18g020gfVf:f1O3!uJ22tQ2tO2S2vQ!u~+!t_'!s~&!t_-2v!tW,V!tW+wQ!#7[%!tF1Af2!t;/!sb%!u+,A!u~8m!sK$wg01=dS2x!#4\%6Q1mf0!sL$i261b!t3$6f0Q2xg022:Q2w!wt-2x!sv/2x!si$mp-0f0g022ZS2yg0237S2zn01126!#46%0i271e!t&$7g023SS2{Q2pf0O6S2|Q!s\%oS2}Q2yf0O2i281HpB2128!s+$5!s+5i292Ef!sy$9g01=KS2~Q2qO1S30eQ30!w1'7!y/%!w1%1!#Do$3S31!vl&MQ17!|%%i!sU'fTf7!~F$!#Bm$7!#L,16!|a'!s^&8!xE/!y~&2~!t=,AO3O1!{g,!zg&!#D'&VfUf8Q2\!t#$!s]'!{5-3O1g024NfW!sQ$TfSfRfQ!#Db&1!s%+g025jS32g00hjS33g026JS34g0276S35!sI%7_!s-%8H!tt$!#8H&g028iS3!#l1$29RS37g02:1S38!y\$3S39Q!sE$Q38O2O3g02:PS3:O2S3;Q32Q33Q!s/[g00hJQ33O1O3S3<O3!s$/g00iVS3=!sF$g02;<S3>!tV$>!#n-$j6S3?Q11f3O2f4g02;ZS3@!#83%f!sN&Q!sI%4O2f2Q!sD+O4S3Ag00jTS3!#8e$g00k2S3Cg00kVS3D!s;'lAS3Eg00l`S3FQ3Fg00m@S3Gg02<8S3HQ!sQ&Q3EQ!sG$Q3Gg00m`S3I!sB:nDS3J!u9%noS3K!s1%O=S3L!w[+0oRS3MQ!sC$Q1>O2O4g010\S3NO7S3OO6S3PQ2BQ3FO1Q3C!t97!s=<O!s_,!tr8Q!tm$!tK&3LQ1<!tf%1S3QO2Q3Mg0109S3R!tk$8O2S3SO4Q3NO7O8S3T!tfBg02<\!tF9!t]E1=O2S3UQ3MQ!tC+S3V!saB!sV%!t~%?O2!s^+WO7S3X!t~'g02=@!tgVSg012AS3YQ3U!t%&!t^EY!t^';Q3QO1S3Z!tf+O7O8O8O8g012h!sm,GO2S3[g013Jf0f2!#GW$Q2pO!#rY$mg014<f0f!#8I&dg014h!wj%f1O3O4S3\i2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!#4s$=i2>4__x!#5g$>i2?4__x!#:;$?i2@4__x4!s4$@S3]Q!#4Q,!#5i%!#{4$2y!#lw$!s;&2f3O3S3^!s5&5Q!#y&+Q!#z['2!#6k$!s3+!#z4%Dg00ZKS3_Q18f3O2Q3_f3Q!vi$!#n+%!s+212=!s+$>!s+$?!s+$@S3`f0!#AD%X!#AD$AQ1@fXO1fVf3fNfOO7i2A7__arith!v9$AO;!#JK&w!#F+&wQ1xfWfUO2S3!#pi,!s=$V!s=%!#pd+3!#E&&wQ3aO3S3c!s7-bO3S3!#pZ+3!#pZ%3!#pZ'!tJ9XfVO2S3e!tJ2W!s=%f!tJ8eO3S3g!s7-fO3S3h!tJ,g!tJ&h!#?=%!#M9?!#Ho0YfW!#M1UY!#M17Y!#M13Y!#M1]3i!#M1=3i!#M1@3i!#M1Z3j!#Kr6S3k!#La4!vh1X!vh$!se;!#L-<3kO3S3!#L-23lO3S3!#L-+3!#L-%3!#L-'f0!yu6ZfXO2!yr2Y!s:%!yo51xf[fY!#?%$o!s=0Z!s='p!tO,o!tO&p!y{-!ss1\fZ!s\%q!t22!s=&r!ss,q!ss&r!#JW$!znM]f[!znV]!zn8]!zn4]!zn_s!zn?s!znBs!zn\t!z/9u!znC\!vh$!se;v!zn=uO3S3w!s<3vO3S3x!xP,w!xP&x!zn/!yF1^f\!zk%!s:-]!s:%!sn+!sB/_f]!sB$1!s?3^!s?'!s]8`f^!s]9_!s?,!z?Maf_!z?Va!z?8a!z?4a!z?_y!z??y!z?By!z?\z!yX9{!z?C`!vh$!se;|!z?={O3S3}!s<3|O3S3~!z?,}!z?&~!z?/!xo1bf`!y09bfa!s?%g02=dS40g02?8S41g02@QS42g02AfS43g02C;S44g02DOS45g02EjS46g02GCS47!sh$HZS48Q!s3&J2S49!s3'KKS4:!s3$!$;~,p,3HC0fdfbfaf\f?Q3]Q!#A6,e!#A6,eO1fcf@f[f\O7!#A'%B!uw$mp-!$'[%MiS4;fd!y0'41fdfb!{%$!sI+L5S4<fdO1g00JaS4=O2g02LdS4>Q44!sV$3!sV+Q!sQ'2N6S4?!sQ$OAS4@!sQ2g00JDS4AQ!tL';Q!#MU&1S4BO2Q42!tY&43!s/%!{900!s4Mg02PRS4C!$3l$dfbQ1x!sx%O4!y#&!u3+;fe!v%-efc!v%-Q4<!sD$4=O2Q!ur%efc!ur2!sG$?O2Q!uh%!sG/!uc%!sG$!uV&!t-%43!s/%!uV[Q!uQ'efcQ1x!ss%O4!#4eNffd!#4eUf!#4e7f!#4e3f!#4e]4D!#4e=4D!#4e@4D!#4eZ4E!#3~74F!#4eBe!vh$!se;G!#4e;4FO3S4H!s<3GO3S4!$=f&5Q4H!#4<$4I!#4e-!z|-g!z|-gfe!z|2g!z|1gfe!z|2g!z|1!sG/!z|%g!z|-!t-%43!s/%!z|dhffQ1xfhff!z|$40Q41Q42Q43Q44Q45Q46Q47O1Q!#6+%Q!#6#%Q!#5z32!#5z%hfgfefCfB!#5z1j!#5z,jO1fhfEf`fa!#5z8Q4;fh!vt-hfg!vt2h!vt1hfg!vt2h!vt1!sG/!vt%h!vt-!t-%43!s/%!vtfg!vt%g!#5E8i!uQ-ifh!uQ2i!uQ1ifh!uQ2i!uQ1!sG/!uQ%i!uQ-!t-%43!s/%!uQdifhQ1x!ss%!#5EPkfi!#5EUk!#5E7k!#5E3k!#5E^J!#5E>J!#5EAJ!#5E[!$9i7S4L!#5EBj!vh$!se;M!#5E<LO3S4N!s<3MO3S4O!#5E+N!#5E%O!#5E9k!z|-kfj!z|2k!z|1kfj!z|2k!z|1!sG/!z|%k!z|-!t-%43!s/%!z|dlfkQ1xflfk!z|%xfnflO!$'j+O2S4P!w5-!#T{/f0O3S4Q!#Tw/ofn!#Tw&!#MK+f1O3S4R!#F=/pfo!#M[&!#FV+f2O3O1S4S!to+sfqf3!|fMf4!|_Tt!|_8t!|_4t!|__!$;]>4!$;]A4!$;][4!$9s7S4V!|_CsfrO2S4WQ!sh;X!|b=VO3S4Y!s<3XO3S4Z!|b,Y!|b&Z!|b'i2B2P1pB112Bi2C2J!s2%Ci2D2Dr!s2$Di2E2Eb!s2$Ef0!u$'!#\O1~!z2'f0O4O3S4[!z_0rfq!z_5!s\,2f1!s\%\!sC,4W!zf3!sV,3f2O4!zs%]!zs+vft!sH,4f3O4S4^!|m%vfuO2Q!|b=!s^,7f6O4O3Q4Q!tz;8f7!sH%RO2Q!|B-{fz!|BE!{w%oQ1yf:Q!$SU&:Q1{O2S4_!zf4!{m'Q!$SC14_!s^%!$S>$Q22f;Q1AO2S4`f;!#3{0S4a!{l,24Q4a!{^-4a!#4P1!{o%!tt%!t/$8!#;s+!}}7{!}}&<Q4a!t~,p!sA&!~&2{Q!$RT2Q2@Q2A!tb$!|z%!$RE'4bO1S4c!u/+EQ2FQ2GQ4c!~-&!s'+4c!#6d2b!#3/1!u\0!#3/7d!#3/>d!#3/Ad!#3/;!sO2a!$5M:!#3G2e!#30>!#6kU}!#6k7}!wg4}!#6k^f!vb?f!vbBf!#6kY!#5~8g!#5~<eO3S4h!s<3gO3S4i!#5~+h!#5~%i!#5~+F2P2pB112Fi2G2J!s2%G!#5x$!#5rI:f9!#3@$[!#3b:;f:!sH%\O2Q!#51,~f}Q4^O4Q2rQ1wf=Q1w!sB'p+01Ap+01@!sm,6f0O4!#49M?!#49'?!#49%jO2S4k!#4<Jj!sa%!#4<$S4lQ22f@!$`R$@!#4<2m!#4<0m!#4<-m!#4<??Q28O2S4n!{Q>!v+$!{T$S4oQ2<Q4m!#4E0!sG&!{_$S4p!s_3?O2S4q!#4Q6m!#4Q4rO1S4s!#4Q4s!#4Q3s!#4Q2r!#4Q2m!|mCt!|m?t!|mBt!#4QJm!#4QJuO3S4v!yj>1!yj+1!yj&w!#:}Lw!s^%!#:}+7!#:}%xf7!yg3y!yg1!#iD-4y!yg@1!#:}@!yW&y!tw+!yE+!y89y!y85zO1S4{!y85{!y84{!y83z!y83y!y8C|!y8?|!y8B|!y8Ky!y8K}!#7'<!yS$~!s<3}O3S50!#7'+~O1S51Q15Q50!#7-&!#7$&H2b!$-H$H!#5^-@f~!#5[+5f=!#5['S!#5a&!${&-+01B!${%%g02QeS52!s:$f?O!#yo'wf>Q28O!$P&'1Q17f@!w,%3S5!s>$!$=U&p+01Ag02S7S54!#mR$!$<I%TES55!s]+O!$-_'!s|$9!t7+1{O3!tD,1O3S56O!%&^%Q1r!sg+!sc&56Q5!s2&!v;%O!#{v2!}W:!#8#H4lQ!|}657!|}057!yn-57!|}=!#7\=!|v%57!|vJ57!|v458O1S59!|v459!|v359!tq258!|v2!u;0!|v75:!|v>5:!|vA5:!|vJ!u\,!|vB5;!|v-!|c45;O3S5<!y0%!|[&<!#YG':Q1X!|$0B!|$+E!%+'&!{{%EfB!{{/A!{{5C!{{+=!{{3DQ!{v/Q55!sS+!{q:A!{q/A!{q&>!{q/C!{q2>Q5=!{q9!uN$C!uN+F!uN1FfC!uN/B!uN5D!uN+?!uN3E!uN4D!uNAB!uN/B!uN&@!uN/D!uN2@Q5?!uN/!~?2!#<m<C!#<m'C!#<m$5AO2S5B!#<pI5A!sa%!#CY%5CQ22fD!#CY$!$y>25D!~q1!#qO-5D!~q=!t/%8O2S5E!~{<!#Bx$E!#CY$5FQ2<Q5DO!#CY3E!#CY&5G!s_3?O2S5H!#3O6D!#3O4IO1S5JO!#3O3J!#3O3J!#3O2I!#3O2D!#3OBK!#3O>K!#3OAK!#3OJD!#3OJ!#fo5!w[$!yKI5CQ!#V{55M!y21M!y2/M!y2=!y$>!xs&M!tW+!xa+!xT9M!xT5NO1S5O!xT5O!xT4O!xT3N!xT3M!xTCP!xT?P!xTBP!xTKM!xTKQ!#Bu;5LO3S5R!s<3QO3S5S!#4%%5Q5RO!#9=$SO!$>m0IQ1JfEO!#6g&H!#6g0IfF!#6g-E!#6g4GO!#6g&T!#6g2H!#6g3!sS'!#6g9E!#6g-E!#6g%U!#6g-!sg'!#6g&UQ5T!#6g2!u0%JfG!u0/F!u05H!u0+V!u03I!u04H!u0AF!u0/F!u0&W!u0/H!u02WQ5V!u0,!#8oKG!#8o'G!#8o%XO2S5Y!#8oJX!sa%!#8o&ZQ22fH!#8o$H!~c3[!~c1[!~c/[!~c=!t/%8O2S5\!~m<!#86$I!#8o%]!~z$[O!#8o3I!#8o'^!s_3?O2S5_!#3A6[!#3A4`O1S5aO!#3A3a!#3A3!#e125`!#3A2[!#3ABb!#3A>b!#3AAb!#3AJ[!#3AJc!#8o:!yKH!y9%?!y9%?!y93d!y91!#eJ-5d!y9=!y/>!xz&d!t^+!xh+!x[9d!x[5eO1S5f!x[5f!x[4f!x[3e!x[3d!x[Cg!x[?g!x[Bg!x[Kd!x[Kh!#8v<cO3S5i!s<3hO3S5j!#8v+iO!#8v$j!#8v,!#6P$L!%K+-wfI!#6P4KO!#6P&k!#6P2L!#6P3!sS,l!#6S9I!#6S-I!#6S%m!#6S-!sj,n!#6V&mQ5k!#6V4wfJ!t}5L!sd+o!t}3M!t}4!sS'!tz:J!tz/J!tz&p!tz/!sg'!tw'pQ5o!tw'!#8MKK!#8M'K!#8M%qO2S5r!#8MJq!sa%!#8M&sQ22fL!~:%L!~:3t!~:1!#c3-5t!~:=!t/%8O2S5u!~D<!#7l$M!#8M%v!~Q$tO!#8M3M!#8M'w!s_3?O2S5x!~p7t!~p5yO1S5zO!~p4z!~p4z!~p3!#`N1!uq1!~p8{!~p?{!~pB{!~pKt!~pK|!#8M:!yKH!y9%C!y9%C!y93}!y91}!y9/}!y9=!y/>!xz&}!t^+!xh+!x[9}!x[5~O1S60!x[460!x[360!x[3~!x[3}!x[B61!x[>61!x[A61!x[K}!x[J62!#8M<|O3S63!s<262O3S6!$>c&5Q6!$RZ%64!#JE1wfL!#6?4N!uq%3S65!#6?2O!#6?3!sS,6!#6B9M!#6B-M!#6B$67!#6B-O!sj+8!sf&67!t],!sD,9!#6W/!t-'N!t-/N!t-&:!t-/!%Y^%!#7J&6:!t',!sA2!#7WJO!#7W'O!#7W$6;O2S6<!#7WI6;!sa%!#7W%6=Q22fP!}D%P!}D26>!}D06>!z<-6>!}D=!t/%8O2S6?!}N<!#6v$!%LD$S6@Q2<Q6>O!#7W3!%LO&S6A!s_3?O2S6B!}z66>!}z46CO1S6D!}z5!%X,36!#]@26!$%92!uq0!}z8E!}z?E!}zBE!}zJ!u\,!}zCF!#7W9!yKI!y9%G!y9%G!y93G!y91G!y9/G!y9=!y/>!xz&G!t^+!xh+!x[9G!x[5HO1S6I!x[5I!x[4I!x[3H!x[3G!x[C!$H<>6!$H<A6J!x[KG!x[KK!#7W;6FO3S6L!s<3KO3S6M!#7W+LO!#7W$M!#7W-!#5H&P!#5H-PQ21!%x$+!%O],3S6N!#5,&!sP$Q!sP$!#5R+S!sN+O!#5U,!%pn%JO!#k{0JO!#\:&U!#\:0U!sQ/wfR!#9F'!#JL4U!#94&!#J:;R!uP/R!#7r%PO2Q!#J$'6P!#J$/O!#Y\NS!#7\'S!#7\%QO2S6R!#7\JQ!sa%!#7\&SQ22fT!}I%T!}I3T!}I1!$Ev-6T!}I=!t/%8O2S6U!}S<!#6{$!%K>$S6V!}`$TO!#7\3!%KI&S6W!s_3?O2S6X!~#7T!~#5YO1S6Z!~#5Z!~#4Z!~#3Y!~#3T!~#C[!~#?[!~#B[!~#KT!~#K\!#7\:!yKH!y9%K!y9%K!y93]!y91]!y9/]!y9=!y/>!xz&]!t^+!xh+!x[9]!x[5^O1S6_!x[5_!x[4_!x[3^!x[3]!x[C!%ZU>6!%ZUA6`!x[K]!x[Ka!#7\<\O3S6b!s<3aO3S6c!#7\+bO!#7\$c!#7\'!#6O+L!#6O1MO!#6O&X!#6O0XfM!#6O-U!#6O'!#H]4X!#6O&!#HK;U!#6O-U!#6O%d!#8|-!#I7&!#6^&dQ65!#6^8!u,$N!u,+Y!u,1Y!%yc$!u,'V!u,,9!u,3Y!#Jd3!#IZ&!u<:V!u</V!u<&eO2Q!#JO+eQ!#J=+!#8cOW!#8c'W!#8c%fO2S6g!#8cJf!sa%!#8c&hQ22fX!~P%X!~P3i!~P1!%4K-6i!~P=!t/%8O2S6j!~Z<!#8&$!%6p$S6k!~g$iO!#8c3!%6{&S6l!s_3?O2S6m!#3-6i!#3-4nO1S6o!#3-4o!#3-3o!#3-2n!#3-2i!#3-Bp!#3->p!#3-Ap!#3-Ji!#3-Jq!#8c:!yKH!y9%O!y9%!#zq1S6r!y91r!y9/r!y9=!y/>!xz&r!t^+!xh+!x[9r!x[5sO1S6t!x[5t!x[4!#ax26s!x[3r!x[Cu!x[?u!x[Bu!x[Kr!x[K!%58<6qO3S6!%5826vO3S6!%58+6!%58%6xO!#}95PO!#6M&[!#6M0\fQ!#6M-Y!#ZE4!#I]+y!#6_2\!#6_3!sS'!#6_9Y!#6_-Y!#6_%zO2Q!#Ja'6zQ6y!#6_2!ty%]fR!ty/Z!#8H+O!tg3]!tg4S!tgAZ!tg/Z!tg&{!#:^-!sg'!tv'{Q!#L=&!#8UO[!#8U'[!#8U%|O2S6}!#8UJ|!sa%!#8U&~Q22f\!~B%\!~B270!~B070!{:-70!~B=!t/%8O2S71!~L<!#7t$!%@W$S72Q2<Q70O!#8U3!%@b&S73!s_3?O2S74!~x670!~x475O1S76!~x476!~x376!uO275!~x2!uq0!~x777!~x>77!~xA77!~xJ!u\,!~xB78!#8U:!yKH!y9%S!y9%S!y939!y919!y9/9!y9=!y/>!xz&9!t^+!xh+!x[99!x[5:O1S7;!x[5;!x[4!$901Q7:!x[39!x[C<!x[?<!x[B<!x[K9!x[K=!#8U;78O3S7>!s<3=O3S7!$Q3&5Q7>O1!s-$?O!#|p2_fT!#6>-]!#894!%qo%3S7@!#6P2`!#6P3!sS'!#6P9]!#6P-]!#6P$7A!#6P-!sg'!sc&7AQ7@!#6P4wf^!tw5W!tw+B!tw3a!tw4W!twA^!tw/^!tw&C!tw/W!tw2CQ7B!tw'!#8GK_!#8G'_!#8G$7DO2S7E!#8GI7D!sa%!#8G%7FQ22f`!~4%`!~43!#e~07!#e~-7!#e~=!t/%8O2S7H!~><!#7f$!%J_$S7I!~K$!#f=+!#8G'!%Jj&S7J!s_3?O2S7K!~j7!#f\47LO1S7MO!~j4M!~j4!$DG27!&6v1!uq1!~j8N!~j?N!~jBN!~jK!#f\J7O!#8G9!yKI!y9%W!y9%W!y93P!y91!$E%-7P!y9=!y/>!xz&P!t^+!xh+!x[9P!x[5QO1S7R!x[5R!x[4R!x[3Q!x[3P!x[CS!x[?S!x[BS!x[KP!x[KT!#8G<OO3S7U!s<3TO3S7V!#8G+UO!#8G$V!#Iv1wf`!#6?4Y!uq%3!#6<2c!#6<3!sP'!#6<9a!#6<-a!#6<%!$EQ/!#fP%!#6<'W!tT,!sA1!uA&!t$'b!t$/b!t$&X!t$/[!t$2X!t$,!sA2!#7KJc!#7K'c!#7K%YO2S7Z!#7KJY!sa%!#7K&[Q22fd!}8%!$?v1S7\!}81\!}8/\!}8=!t/%8O2S7]!}B<!#6j$e!#7K%^!}O$\O!#7K3e!#7K'_!s_3?O2S7`!}n7\!}n5aO1S7b!}n5b!}n4b!}n3!%&D1!uq1!}n8c!}n?c!}nBc!}nK\!}nKd!#7K:!yKH!y9%[!y9%!$LD1S7e!y91e!y9/e!y9=!y/>!xz&e!t^+!xh+!x[9e!x[5fO1S7g!x[5g!x[4g!x[3f!x[3e!x[C!&?6>7!&?6A7h!x[Ke!x[Ki!#7K<dO3S7j!s<3iO3S7k!#7K+jO!#7K$kO!#|^5d!#5H-d!#|^3]O!#5&0!sM$e!#|[1^!sK2!#4I&1yff!#5%%l!s3%!#4S&mQ22fg!z@%!wx2S7n!se$!sk-g!sk$!s0%!$|X+_!se%!#qa2!s\+h!s\+h!tF+o!s~$m!v8$!#P1%f0Q22fk!ss$S7pfk!t]3q!sN/b!sN&rf!#3\1S7s!w8,qO1!s1'sO!#:v$mf0Q2x!#;X+!uX&f1Q22fl!s|&tfl!s|1fl!w-&!sU0c!sU&uf!%8`1fcO3!#;x&!xY'g00aSS7vQ13Q22fj!sb&wQ22fa!s3&!#``+7wO1S7y!s4'xO1S7z!u7%Q2p!u8$S7{!u;,7pfk!tq+7rfb!tO,S7|O2S7}O2g02Ucfj!t=$f^O4Q7vQ7yQ7}g02WBS7~!td$ffO3!s@$zQ7|Q7~!sU%]O3Q7{!&=#&!$vn$mp-!wU$zQ2y!&<u0!&<p$Q2{Q2xf0O6Q2yQ2}!t}-t!vp-7u!vN%f0O2!&<z$i2I1X!sj$IO4O4!tx%13fjfa!v@'fj!xJ'fa!xI'Q2x!v8%8!#>4'0fkfkO3S8!sI%0fbfbO3S8!#@_'S83O2S84O2f^!t4$!t$%84ff!s5&aO1Q83f]Q80Q7vQ81Q8!&/u$0f!~;$!s0$bO2O4i2J2_H!u-$J!u-%!v4&1!#3J$!uS$6!{[%f1f0O2S85!u;&1!uE+0!uE+7o!zi1f2!%PB$!s2$1fa!y{3!t$&2f1!vD+2!s}+1!s}+!}M%i!}M+i!~'+!t;03!yh,f2!yg/O!#czNj!#B4'j!t?$O2S86!#;d?f3!#;@-f3!#87+S87f3!#;A<!t2$28O2S88!s9'!#AT9l!#AT$89Q2<f3O!#AS3l!#AS&8!s^4?O2S8;!u&,!#;v&f3!#;u38<O1S8=O!#;u28=!#;u28=!uM28<!#3X1!un2!#;t38>!#;t=8>!#;t@8>!#;tHf!&p4-8?!#;v;001S8@!#AS9!xmC2!u?+S8AQ24f2!xp/Bf2!xp=!xf>!xY%!%ES+!xG+!x:82!x:5CO1S8!$DF48!$DF38!$DF28!$Qs1f2!x:C!$DE>8!$DEA8!$DEI!uZ,O4S8F!x:A!%ma<8@O3S8!%ma28GO3S8!%ma+8!%ma%8!%ma/!%6%$!'8u%!s0$4O!#4S0l!#4S'l!#4S86fn!#4S'5fe!#4S55f6!t,+5!t,2m!t,+m!t,97fo!t,+6ff!t,/!#5XKn!#5X'n!#5X'J!{iA!%5I/f!#n4,f7!#5U?n!#5U%K!{m<1qp+020!#5U%LQ2<f!%5]+!#5U&20!#5U'M!s^3?O2S8N!|A6!%5{48OO1S8P!|A5P!|A4!#\d28!$$B1!un3!|A5Q!|A?Q!|ABQ!|AJ!%5yF!|>$R!#5R:!xgB6!xg06!xg-6!#5L=!x]=!xP%6!t7+!x>+!x186!x15SO1S8T!x15T!x14!$D_28!#sv1!u83!x15U!x1?U!x1BU!x1J6!x1KV!#5I<RO3S8W!s<3VO3S8X!#5I+WO!#5I$X!#5I-5f8O!#4<&!s0$!#4<,p!#4<'p!#4<8:fr!#4<'9fi!#4<35f9!sy2q!sy+q!sy9;fs!sy+:fj!sy,!#55Kr!#55'r!#55'!$x,@f;!{L0;!{L-;!#55?r!#55%Z!{V<!#4U$4!#55%[Q2<!'GW$!#5504!#55'\!s^3?O2S8]!|&6;!|&5^O1S8!$E]48!$E]38!#Rz28^!|&2;!|&C!$E\>8!$E\A8!$E\I!uZ,!|&Ca!#55:!xgB:!xg0!%F8,f:!#55=!x]=!xP%:!t7+!x>+!x18:!x15bO1S8!%fr48!%fr38!%fr28!#Vv1!u83!x15!%fq>8!%fqA8!%fqIf:!x1Ke!#55<aO3S8f!s<3eO3S8g!#55+fO!#55$g!#550!|}$!#40,t!#40't!#408>fv!#40'=fm!#40-ef>f=f9!sE'Q1f!'P<$ff=O1!&j+%hQ1C!%Sf$h!#4aKw!#4a'w!#4a'h!zxA@!zx0@!zx-@!#4a?w!#4a%i!{&<!#4%$9!#4a%jQ2<!%S}$!#4a09!#4a'k!s^3?O2S8l!{V6@!{V5mO1S8n!{V5n!{V4n!{V3!%dY1!un3!{V5o!{V?o!{VBo!{VJ@!{VKp!#4a:!xg>!'Ag'S8qQ24f?!xe-?!#4_=!x[=!xN%?!t5+!x<+!x/8?!x/5rO1S8!%g$48!%g$38!%g$28!$Hh1!u83!x/5!%g#>8!%g#A8!%g#I!uZ,!x/Cu!#4_<pO3S8v!s<3uO3S8w!#4_+vO!#4_$w!#4_&pB!'DR$!~r$v!~r+v!~r&Q1mQ!'2;'8h!'2;4yfy!s[+y!s[&!'1ML!#3t>C!#XQ,xQ24fC!#XQ-y!%%D2!#3z1z!#3z%z!zE<!#3B$<!#3z%{Q2<!%WW$!#3z0<!#3z'|!s^3?O2S8}!zq6C!zq5~O1S9!%%K49!%%K390!zq3~!zq2C!zqB91!zq>9!%%JA9!%%JI!uZ,!zqB92!#3z8!xl:!xX%B!xX-93fB!#3m=!xN=!xA%B!t%,!x/'!wz8B!wz494O1S95!wz55!wz45!to294!wz2B!wzC6!wz?6!wzB6!wzJB!wzK7!#3m;92O3S98!s<37O3S99!#3m'98!#3m$99!#3m&i2K3EnmpB112K!'6Y/yfx!#3G'x!#?p&9:!'-y$7v!#3K-26Q26O3S9;!tj'!#380B!#38+9<Q!yO5S9!&&i&9<Q24fA!#:i,A!sQ3>!uD,=!uD&>!uD%Q1j!ta-O2S9?Q9<!t$$m!tg/f0Q24f!%_~,!%`R39@!sP+!#5#4S9A!tQ,@!tQ&A!tQ%f0!v9$OQ8yQ9!&e3+8yO1S9B!sP$3O1S9CO2g02X_S9D!sQ%g02Z6S9EfC!|s,f>O4!w2%9BQ9Cg02[YS9F!#6n+f:O3Q9F!sX-6O3!#t@'OfC!%hu'!%h2%5!wQ$2Q9DfCfBf>!x8&!sD/f:f6!#r{,!zG&!#r{$O!&%zA!{d1=!{z$S9G!#3o4!sO1>!sO&H!{D=GO3S9I!s<3HO3S9J!wS,I!wS&J!{D'!'6'$K!{<&9:!#IT%yfyQ!%{2&!#<3+z!#<31yf|!sL$!#;|L!#:o??!#:o$9KQ2<fFO!#:o3?!#:o&9L!s^3?O2S9!#cs+!#5s+F!#5s4NO1S9!%`[49!%`[39!%`[29N!#5s1F!#5sB!%`Z>9!%`ZA9!%`ZI!uZ,!#5s2S9Q!#:a<!wQ:!wD%E!wD+!w2+!v}8E!v}5RO1S9S!v}5S!v}4!#b@1Q9!$C`1fE!v}C!&H>>9!&H>A9T!v}J!#qG,S9U!w$3!#bF<9QO3S9!#bF29VO3S9!#bF+9!#bF%9!#bF'i2L3Eb!'IB$L!#9g+yf{!#DG$9Y!#9X$!&8G&f0Q28O3S9Z!}:'1Q17p+01!%~>&Q!$Cp02@!$Cp2!sS/!#:d$[!#Ts&!$4O&1Q!$4O,1!$4O%S9\!t?'rp+01A!sj&S9]!$4X/2!$CI$9^!tm0B!sT+_!sT03!uF&`!uF/fy!uC:C!$F53y!u@0a!u@34!u@/4!u@+b!u@+fz!tg+c!tg05!u=&d!td,{!sQ+e!sQ-!#>^&6!#Y4'6!#Y4-S9f!uQ'0fMp+01F!t_&0fLf|!t^%g!sv67!#?V'7!#LT&!sv%h!sM'yf8!#7_$2pO3S9i!u0&9!vq$!yi%!#@X$i2M2Eu!s2$Mi2N4Pfd2!s4$Ni2O5Pfin!s5%Oi2P4Pb!sC&Pi2Q4Pfd!&Nt$Qi2R!sQ$!s5%Ri2S4Pb!sC&Sf|!tK%Q1z!x?&j!x?0~!x?:?!x?4~!x?0k!x?2Q1z!x@-!t<$!wl$lO2S9m!xD+!{J/S9!%7R&9l!t_+!{#1!%Xp%Q!u'2x!u':B!u'4x!u'0p!su'!t_,!zf+S9q!t\5!zC-r!xx5!uj&2S9s!s4&!#`'7Lp+01E!yr+Kf{!yr%t!sx:zO2Q9s!sm+!yi&!x/&!'OJ&|!$7t%9j!$7X+pB0!yp$012K!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!+1|$wQ28!y6&uQ!xK528!xK/28!xK&vO2S9wQ!x6,vQ!wy,uQ!w6,wQ!v|,vQ!vj8!t1%2S9x!s4&!}a0yQ!vM828!vM&x!sP+z!vP,2!}<0{Q1j!u4%O2S9|!vK`1{!vK&}!vK61{!{p0{!vK&~O2S:0!vK-~!vK-}!vK,:0!vK-~!vK9!t1%2S:1!s4&!z7/!yo9{!vH%:1!yo5{!yo8}!yok1!vJ%:2!yo7!#:p-!sQ$1O3S:3O2S:4!vJ,:3!vJ,:2!vJ-4!vJ,:3!yo:!&E`%:5!s4&!vJD2!&FD%:5!vJ4!uC%!vJ3:2!vJc!$@2'401!s$%f_f[fZfKfGfFf7f3f0O!#<&&|!vo$Q1l!}Q'wQ!#?]$9!%i?22A!#?K6A!#5k,!z#'!#?%0!#>S&!sD'!#>q0!&7,1!#>a$9r!tJ3!&8O4z!tG6!#>0,{!s~2!#=x,|!sA2!#=Q,Np+01G!#6]'Mf}!#oe,9hQ9iQ!#M+C!#L|;!%z@%:6Q2<f!$e0+!#L|'!%z?':7!s^3?O2S:8!s<+!#H}+!$eN4:9O1S::!uZ%!#H},::Q!#H}1:!#ux1S:;Q:!$xv1!%[`2!#I$3:!$vq>:!$vqA:!$vq;S:=O3!v|J!vo%O!vo+!v]+!vP8O!vP5>O1S:?!vP5?!vP4!#m{2:!%^J1!%6Y2!vM5@!vM?@!vMB@!vM=A!#K|;:=O3S:B!s<3AO3S:!&@I&5Q:!}]$5Q:C!#K|&!#E2-!#E+$!#D|$!#Ds$!#Dk$!#Dc$!#DZ$!#DR$i2T2b!'UG$TQ9uQ!#K>'9wQ!#Jb'9vQ!#J@'9uQ!#IH'9wQ!#Ho'9vQ!#HP'9yQ!#Gd'9zQ9{f8Q9!}}$!#M50!&/?&!#3D2H!#4h6!&0U-!so3I!so:I!so7!sS'O2!~{^J!~{&DQ2<!+&s$!~{1J!~{+E!s^3!~{$F!{Q6Q!{Q5GO1S:H!{Q5H!{Q4!&191Q:!$yb1fQ!{QC!+=>>:!+=>A:!+=>;S:J!~xMD!#6i0!vZ+:FQ!#5CW!&BN>:!&BNA:!&BN;S:L!}t=JO3S:M!s<3LO3S:N!}t,MO!}t%NO!$+',!{7-K!{7:L!{77L!{70!sU/M!sU7M!t&-!{dZN!{d&OQ2<!'o#$!{d1N!{d+P!s^3!{d$Q!{d6U!{d5RO1S:!#]`4:!#]`3:!#]`2:!#]`2U!yAC!#]`>:!#]`A:!#]`;S:U!{dM!vl$!%`2+!vZ+!vM8!%_j4:VO1S:W!vM5W!vM4!%#x1Q:V!vM2T!vMCX!vM?X!vMBX!vM=!+<M<:UO3S:!+<M2:YO3S:!+<M+:!+<M%:[!|h-!{y/O!{y7!%x0&f;!'k-&xO!$`H&6Q10fXp+01Q!#E?'W!#:/$!#99,0fYp+01R!sI+!sX$I!|t`S!|t&\Q2<!$}E$!|t1S!|t+]!s^3!|t$^!yM6Z!yM5_O1S:`!yM5`!yM4!%4Z1Q:!$B61fZ!yMCa!yM?a!yMBa!yM=b!|tM!vl$Y!|t,!vZ'!vM8Y!vM5cO1S:d!vM5d!vM4!&@T2:!$nd2Y!vMCe!vM?e!vMBe!vM=f!|t=bO3S:g!s<3fO3S:!'m<+:!'m<%:h!#:^10f[p+0!+f[$lQ10p+01U!sp$3f0f\O2!$j$&!$m8-3p+01Y!|H+_!}H%3S:i!$?q+!$?f&!}p$ff_O!$vw&0f`!}R+!|x\[!|x&jQ2<!$];$!|x1[!|x+k!s^3!|x$!$9365!yQ5mO1S:!$><4:!$><3:!$><2:!$><25!yQC!$><>:!$><A:!$><;S:p!|xM!vl$!'2C+!vZ+!vM8!'2/4:qO1S:r!vM5r!vM4!%^32:q!vM2a!vMC!'k7>:!'k7A:!'k7;S:t!|x=pO3S:u!s<3tO3S:v!|x,u!|x&v!#ON,000i2U3EC!#mU$U!#OU$i2V3Ku!#lj$Vi2W2D!sE%Wi2X2u!#OJ$XQ1!||$U!'oa$5p+01V!}E1p+01X!s'$!|p+^p+01O!$J8-!}E&!sM%!}H$^!}H$:i!~V,Q!sJ$!t=$[f0!~Y,!sc/]!sc%2!sc$!tS2!~f$_!tS+4!tz%!$XoO!~M:_!~M&wQ2<!t3%!~P4_!~P+x!sa3!~P$y!{%5!sp$!{+5zO1S:!&~P4:!&~P3:!&~P2:!&E$1!t/$!{/C!&~R>:!&~RA:!&~R;S:}!~VMwQ2<!$m`$!s6%!v`'!vS7f4!vP5~O1S;!$@?4;!$@?3;0!vP3!$@?24!vMB;1!vM>;!$@?A;!$@?;S;!&B+<:}O3S;!&B+2;2O3S;!&B++;3!~V%;4!#Z~/!#Zr$Ui2Y3Ku!s9%Y!~C'Z2u!$Gy$Z!}+&Z!}<$!~F+R!}22\!}2$p+01S!}57!~S$^!}5'p+01U!s'$!}8/!+1j,!+=<%4Q35!s5$6!s+$7!s%-8O1!s$&2Q39O3Q3:O2S;5!sa&!s/+!+>:4!sJ5!s\>!sA0!+>d1!s$'Q!+>g%Q3AQ!+=i%!+;F;!+=K7Q3WO6Q!+<@B!+<bD!+;DBQ!+9f+Q3V!+87$O8Q3[Q3\!+7;$!+7/$!+6~$!xl$=!s+$>!s+$?!s+$@!wo016!+EF%?O3S;6!+6_+3^!+6k23f4O3Q1:!s;'9!s>'Q!#V>$!s3'!,1l,f4Q!#kr+!s+8!+6S7!'eD&p+02!#JB%AQ1@!s5&p+02_f?p+02<p+02Wp+02XO!+Ii$A!tG%p+02^!tf&!+cs$8!s+$9Q31Q;!'/|&!#rE$!+SY/p+02!%Em+O!+S\+!s?&!s=&O!+Og,1!+Pb2!sQ+!+Me19u!|a'!#Zw&!sw&!#Zw/f3!#QJ6!sP'!#p?-!su4[!su74!su&S;7!sx0[!sx5;7!#<5Yf5!#<2$;8!#<2%!%El+!vB%5!#</&;9!s[0?O2S;:!#<+8!%F/4;;O1S;<O!#8Z3<!#8Z3!%1#1Q;;!#<+4e!#8]B=!#8]>=!#8]A=!#8]<>!#<+K!vo+!%OY+!v`+!vV;!%O<4;?O1S;@!vV5@!vV4!$dn2;?!vV5\!vVCA!vV?A!vVBA!vV=B!#<5;;>O3S;C!s<3BO3S;D!#<5+!$Il$Q;D!#<5&i2[3HnfpB112[!s+$!#o|$S!s+$5i2\3Hfl!s3$\i2]5flushpB012]!#5W'!w,&3!s4-!#5Y+!#3i9b!#3i:!%T%&!#3i/!sz$!#3j4!sR$!#3jC!sx&!~s0Q18!~t+E!~t0!sT'!#3n?Z!sy-!sf2Z!sf5;EQ7v!&:3&p+01!&8[&I!&$V%dO!,>r0p+01RQ1l!sH+2fO1!s3$6Q1If0!sS0i2^1p!wX$^p+02W!sz,p+01N!+u\$!,D'-!sD%3!tb2\!tb2\O!,=^1~!t_F!sP$!tZ,S!sr,fz!tW4!&':$O3g02]:p+0!#Lq%f1f0f;f?f:fJfEO9Q2:!~6&f!~63O1Q10!sF,^!sF5S;!'[>$DQ!%Ep05!+]3$O2i2_2t!$--$_i2`2t!%FT$!$C1$3!t&,g!t&7GQ;F!|j,G!t#$Q;F!zy%!#9>O!t3%h!t37H!#3R>H!#3RAH!#3R7000S;I!#7&E:zO1S;!&U?>;!&U?A;J!tP=!&T`<;IO3S;!&T`2;KO3S;!&T`+;!&T`%;!&T`/!w{-i!yG6!sC+`!sC5!t$+!sK+j!sK61!sH0a!sH7!so5k!soDb!sH9!y]Vl!y]7!%rn>;!%rnA;N!x3=O!y]F!te%c!te7!$VO>;!$VOA;P!te=!'7L<;OO3S;!'7L2;QO3S;!'7L+;!'7L%;!'7L/!wu-m!x?>;!%2p$!sR+o!zF610Q;GQ10!$~t+!sF$!$~tF8A!v#28B!v=$S;TQ8!$Za1S;!#vp:8q!w84f!#U8,S;V!s{&W!sN1f!#U=,S;!&H>2;!#t`<;UO3S;!#t`2;YO3S;!#t`+;!#t`%;!#t`'pB!$un$!yg&f!#WJ-!$fg'!$`8@0!vO37!yf%8!'0U2;!&V{9f0Q!v{8]!ud=\O3S;^!s<3]O3S;_!ud,^!ud&_!y}-7vQ!$jv'8BQ;VO2S;!#:0$5Q8BO1S;a!s[$VO1S;bO2S;cO2Q9?Q7vQ;`Q;cQ9D!s`%Q9Ef2!xE,f8!$h-&;aQ;bQ9F!%QD+f4!$h%$!sS,3!$h%$O!$g&@;!,Vy4;W!v5=TO3S;d!s<3WO3S;e!v5,d!v5&e!v5'e!$n?2B!s-0O3S;!$@W$O!%[v$S;g!sr%!%S&$5!yL$2S;hO!$mK0!se&2S;i!v5$gQ;hQ9Df2f1f8!$jK'!sj,!'{^$!v3D8!&n94;!+#c<8FO3S;!%k72;XO3S;!%k7+;!%k7%;!%k7'e!%_v8C!%+W$!,T-&1f0Q1ef1f0f7O3Q1kO6O6i2a2f!#A-$ai2b2f!sd%bi2c3Kf!}&%ci2d3Kf!#jI$d!%`p$n20!{i%10!'s<$!%dL&8i2e2D!+yO$e!sR?!%d?$f3S!#BU%fi2g3S!#BV%g!#5UE!#P342x!#P3%!':J+!%fQ%0!+|[&!#P33!':L4;lO1S;m!#3b&!#P3+mQ!#P32!'pv2;l!#P34d!#P3Bn!#;A>n!#;AAn!#;A7101S;oO3!vVS[!vVM!'CY4;pO1S;q!vV5q!vV4!#t61Q;p!vV5[!vVCr!vV?r!vVBr!vV=s!#4c<oO3S;t!s<3sO3S;u!}V,t!}V&u!}V+!{t$[!s+$!$Q`$S!s+$5!s+$\!#`V$0p+02Xp+02=fOfLf?O;i2h2F!|9%!#Sr$!$RW$U!s+$Y!s+$Wf`f0f4fTf1f2O:!}9%!sL-!sX%V!sR&\f0fWfSf?fM!sR'!}Y=i2i1a!tK$ii2j4Hma!~`%j!uD%!~fEk4Hpt!sZ%k!~hBi!sL$!$U:Sf}f0f`f\f[fLfHfGf8f4f1O?i2l2E!#3P$l!t$%Q16Q1mQ9Y!$V|$7vQ!#8v'!,gV$;v!#8v%E!#82$D!#8\$wO2Q!#8a%vQ;wQ9DfEfDf@!#8a'!sU,f<f8!#8aE9!#Bg5!#B6/!'\V,S;x!zK<9UO3S;y!zK3xO3S;z!zK,y!zK&z!zK1L!#9%0f0O!vM%L!#93$!wO%!sJ:K!#9W+>O!#9W,?f>f0!#9N%!sI$!zA/Y!yFC!s+$V!sLHW!zs?m2HU!tL$m!s+$Z!s+$X!#9FFoQ!&#8$zO2Q7lO2S;{!#3=1!#5`'!#6?$7!#7a,24Q7!#7S-7!$-&2!#44$!t8%yff!$dc$;|!#7;;1qp!#Ua$;O2S;}Q2<!t>$!sD'p!sG,!#gw%~!s_3?O2S<0!#7e4!tw$!#7c1<1O1S<2!#7c3<2!#7c2<!%ng2<!,gE-100!uq1!&/%6<3!#7a=<3!#7a@<3!#7a:!sO27!#;b:0!#8@1<4!#;p9!xnC!s5%!&,D$^!&+]$!%XP1S<5!y90<5!uS-<5!y9=!y/>!xz%<!$6N+!xh+!x[8<!$604<6O1S<7!x[57!x[4!%k_2<6!x[2<5!x[C8!x[?8!x[B8!x[J!u\,!x[C9!#6P;<4O3S<:!s<39O3S<;!#6P'<:O1!s-$;!#6P0!#:I%!#4oGP!sLHJ!sL+1!sL9i2n3Kt!#Hs$n!sSEo3H!sS&o!sSB!#<S%!ttHS!uBkp3K!#>l%p!sSEq3H!sS&q!sSBFf4f3f0O7!s4%!s+$G!s+$D!s+$E!s+$!&-]$_!sr%i2r1d!+@`%^!sw%12r126!sq$Df:O4pB212^!s[$B!s+$C!sy4T!s+$`!v=-!st3Df@f<f6!st0!to%J!#AfGB!sRN!ui%C!wsHD!sLHE!tFB8i2s4Hs!#OE%si2t3Hp!s3%ti2u4Hst!sO%u!su$5!#C%%2o!#C%4TfSO2S<<!#C%%T!}8$fSO1O2S<=!#C%'<<Q<=Q9DfTfSfO!#C%'!sU,fNfM!#C%E2k!#C%A!&RI,S<>!#3W;2kO3S<?!#3W2>O3S<@!#3W+?!#3W%@!#3W05!#B]95!#B]&@fPO1f0!#BK%8!'NM%!s7/CfN!s71!#A;>LfNfLO2S<A!ut5LfM!sB%!#yp<<AO3S<!#yp2<BO3S<!#yp+<!#yp%<!#yp'ei2v2EC!tp$vi2w2V!~6%wi2x2X!s2%xi2y3DW!s3%y!z\C!zVEz2K!#5_$zi2{2H!s2%{!s^E|2K!tR%|i2}2H!s2%}!s^E~4Hfin!sT$~!s+$\i302HppB0130i312I!tR$31i322I!s~$32i331D!s1$3i343HS!sJ%4i353HS!sK%!#PQ$]i362s!sE%6i372s!sD%7o").
Qed.

  Lemma zhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = INIT_STATE ->
    let t1 := flush_pending (zhdr_st s1) in let t2 := flush_pending (zhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (zhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (zhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_zhdr _ I1) (INV_zhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma gzhdr_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> ds_status s1 = GZIP_STATE ->
    let t1 := flush_pending (gzhdr_st s1) in let t2 := flush_pending (gzhdr_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp Hst. pose proof (gzhdr_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (gzhdr_facts c0 s1 H1 Hp Hst) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_gzhdr _ I1) (INV_gzhdr _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.
  Lemma trailer_rel0 s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    let t1 := flush_pending (trailer_st s1) in let t2 := flush_pending (trailer_st s2) in
    DREL t1 t2 /\ INV t1 /\ INV t2.
  Proof.
    intros [H1 K1] D I1 I2 Hp. pose proof (trailer_WRUN s1 s2 D I1 Hp) as [WR PL].
    pose proof (trailer_facts c0 s1 H1 Hp) as X1. cbv zeta in X1. destruct X1 as ((G1 & _ & _) & _).
    pose proof (dx_biv _ (proj2 (proj1 G1))) as BV.
    pose proof (WRUN_flush s1 _ _ WR (INV_trailer _ I1) (INV_trailer _ I2) BV ltac:(lia)) as (DR & Q1 & Q2 & _).
    cbv zeta. split; [exact DR|]. split; [exact Q1|exact Q2].
  Qed.

  Definition RQ {A} (r1 r2 : deflate_state * A) : Prop := snd r1 = snd r2 /\ DQ (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2).
  Lemma RQ_I {A} a1 a2 (x : A) : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (a1, x) (a2, x).
  Proof. intros D I1 I2. split; [reflexivity|]. split; [exact D|]. split; [exact I1|exact I2]. Qed.
  Lemma RQ_err a1 a2 e : DQ a1 a2 -> INV a1 -> INV a2 -> RQ (err_return a1 e) (err_return a2 e).
  Proof.
    intros D I1 I2. destruct (DQ_err_return a1 a2 e D) as [E D']. split; [exact E|]. split; [exact D'|]. split; apply INV_err_return; assumption.
  Qed.

  Lemma trailer_rel s1 s2 :
    ST1 s1 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 ->
    RQ (deflate_trailer s1) (deflate_trailer s2).
  Proof.
    intros HS1 D I1 I2 Hp. rewrite !deflate_trailer_eq. cbv zeta.
    pose proof (trailer_rel0 s1 s2 HS1 D I1 I2 Hp) as (Df & J1 & J2). cbv zeta in Df, J1, J2.
    set (f1 := flush_pending (trailer_st s1)) in *. set (f2 := flush_pending (trailer_st s2)) in *. clearbody f1 f2.
    pose proof (DREL_clean _ _ Df) as EC. eqc_fields EC.
    destruct (0 <? ds_wrap f1).
    - pose proof (DREL_set_wrap _ _ (- ds_wrap f1) Df) as Dw. pose proof (DREL_clean _ _ Dw) as ECw.
      split; [cbn [snd]; dsr; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Dw|]. split; apply INV_set_wrap; assumption.
    - split; [cbn [snd]; eqc_fields EC; reflexivity|]. cbn [fst]. split; [apply DREL_DQ; exact Df|]. split; assumption.
  Qed.

  Definition core_fin (s : deflate_state) (flush : Z) : deflate_state * Z :=
    let '(s, r) := deflate_blocks s flush in
    match r with Some rc => (s, rc) | None =>
    if negb (Z.eqb flush Z_FINISH) then (s, Z_OK)
    else if Z.leb (ds_wrap s) 0 then (s, Z_STREAM_END)
    else deflate_trailer s
    end.

  Lemma fin_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    (ds_status s1 = FINISH_STATE -> cs_avail_in (ds_strm s1) = 0) ->
    RQ (core_fin s1 flush) (core_fin s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hfin2 : ds_status s2 = FINISH_STATE -> cs_avail_in (ds_strm s2) = 0).
    { rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)), <- (clean_eq_fieldT ds_strm _ _ EC ltac:(reflexivity)). exact Hfin. }
    pose proof (blocks_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hfl Hfin) as (Eb & Db & Jb1 & Jb2).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 Hs01 D01 s1 flush HS1 Hp ltac:(lia) Hfin) as (_ & HSr1 & Hr1).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 Hs02 D02 s2 flush HS2 Hp2 ltac:(lia) Hfin2) as (_ & HSr2 & Hr2).
    unfold core_fin.
    destruct (deflate_blocks s1 flush) as [b1 r1]. destruct (deflate_blocks s2 flush) as [b2 r2]. cbn [fst snd] in Eb, Db, Jb1, Jb2, HSr1, Hr1, HSr2, Hr2. subst r2.
    destruct r1 as [rc|]; [apply RQ_I; assumption|].
    destruct (Hr1 eq_refl) as [Hpb1 _].
    pose proof (DQ_clean _ _ Db) as ECb. eqc_fields ECb.
    destruct (negb (flush =? Z_FINISH)); [apply RQ_I; assumption|].
    destruct (ds_wrap b1 <=? 0); [apply RQ_I; assumption|].
    pose proof HSr1 as [[[_ Xb1] _] _].
    apply trailer_rel; [exact HSr1|apply DQ_DREL; [exact Db|exact Hpb1|exact (dx_pout0 _ Xb1 Hpb1)]|exact Jb1|exact Jb2|exact Hpb1].
  Qed.

  Definition core_tail (s : deflate_state) (flush : Z) : deflate_state * Z :=
    if Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb (cs_avail_in (ds_strm s)) 0)
    then err_return s Z_BUF_ERROR
    else
    let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
    let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header s else (s, None) in
    match r with Some rc => (s, rc) | None =>
    core_fin s flush
    end end.

  Lemma core_tail_rel s1 s2 flush :
    ST1 s1 -> ST2 s2 -> DREL s1 s2 -> INV s1 -> INV s2 -> ds_pending s1 = 0 -> (flush = 0 \/ flush = 4) ->
    RQ (core_tail s1 flush) (core_tail s2 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hp Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof (DREL_clean _ _ D) as EC.
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    unfold core_tail. eqc_fields EC.
    destruct ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Efa; [apply RQ_err; [apply DREL_DQ; exact D|exact I1|exact I2]|].
    assert (Hnf : ~ (ds_status s1 = FINISH_STATE /\ cs_avail_in (ds_strm s1) <> 0)).
    { intros [A1 A2]. rewrite A1 in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0); [exact (A2 ltac:(assumption))|discriminate Efa]. }
    cbv zeta.
    set (v1 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s1 BUSY_STATE else s1).
    set (v2 := if (ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HV : ST1 v1 /\ ST2 v2 /\ DREL v1 v2 /\ INV v1 /\ INV v2 /\ ds_pending v1 = 0
                 /\ cs_avail_in (ds_strm v1) = cs_avail_in (ds_strm s1) /\ (ds_status v1 = FINISH_STATE -> ds_status s1 = FINISH_STATE)).
    { subst v1 v2. destruct ((ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
        assert (E1' : ds_status s2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact E1).
        assert (E2' : ds_wrap s2 = 0) by (rewrite <- (clean_eq_fieldT ds_wrap _ _ EC ltac:(reflexivity)); exact E2).
        destruct (DC_set_status c0 s1 BUSY_STATE H1 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G1 & KG1 & _).
        destruct (DC_set_status c0 s2 BUSY_STATE H2 ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia) ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (G2 & KG2 & _).
        split; [split; [exact G1|rewrite KG1; exact K1]|]. split; [split; [exact G2|rewrite KG2; exact K2]|].
        split; [apply DREL_set_status; exact D|]. split; [apply INV_set_status; exact I1|]. split; [apply INV_set_status; exact I2|].
        dsr. split; [exact Hp|]. split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS1|]. split; [exact HS2|]. split; [exact D|]. split; [exact I1|]. split; [exact I2|]. split; [exact Hp|]. split; [reflexivity|]. intros X; exact X. }
    clearbody v1 v2. destruct HV as (HSv1 & HSv2 & Dv & Iv1 & Iv2 & Hpv & Aiv & Finv).
    pose proof (DREL_clean _ _ Dv) as ECv. eqc_fields ECv.
    assert (Hpv2 : ds_pending v2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ ECv ltac:(reflexivity)); exact Hpv).

    destruct (Z.eqb_spec (ds_status v1) INIT_STATE) as [Ei|Ei].
    - assert (Ei2 : ds_status v2 = INIT_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Ei).
      rewrite !deflate_zlib_header_eq. cbv zeta.
      pose proof (zhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Ei) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
      destruct (hdr_zlib c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Ei) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
      destruct (hdr_zlib c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Ei2) as (_ & HSz2 & _).
      set (z1 := flush_pending (zhdr_st v1)) in *. set (z2 := flush_pending (zhdr_st v2)) in *. clearbody z1 z2.
      pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
      destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
      + rewrite Stz1. change (BUSY_STATE =? GZIP_STATE) with false. cbn [negb].
        apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
        rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
    - cbn [negb]. eqc_fields ECv.

      destruct (Z.eqb_spec (ds_status v1) GZIP_STATE) as [Eg|Eg].
      + assert (Eg2 : ds_status v2 = GZIP_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ ECv ltac:(reflexivity)); exact Eg).
        rewrite !deflate_gzip_header_eq. cbv zeta.
        pose proof (gzhdr_rel v1 v2 HSv1 Dv Iv1 Iv2 Hpv Eg) as (Dz & Kz1 & Kz2). cbv zeta in Dz, Kz1, Kz2.
        destruct (hdr_gzip c0 s01 HC0 Hs01 D01 v1 HSv1 Hpv Eg) as (_ & HSz1 & Stz1 & Horz1 & Aiz1 & _).
        destruct (hdr_gzip c0 s02 HC0 Hs02 D02 v2 HSv2 Hpv2 Eg2) as (_ & HSz2 & _).
        set (z1 := flush_pending (gzhdr_st v1)) in *. set (z2 := flush_pending (gzhdr_st v2)) in *. clearbody z1 z2.
        pose proof (DREL_clean _ _ Dz) as ECz. eqc_fields ECz.
        destruct (Z.eqb_spec (ds_pending z1) 0) as [Pz|Pz]; cbn [negb]; eqc_fields ECz.
        * apply fin_rel; [exact HSz1|exact HSz2|exact Dz|exact Kz1|exact Kz2|exact Pz|exact Hfl|].
          rewrite Stz1. unfold BUSY_STATE, FINISH_STATE. intros; lia.
        * apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Dz|apply INV_set_last_flush; exact Kz1|apply INV_set_last_flush; exact Kz2].
      + cbn [negb]. apply fin_rel; [exact HSv1|exact HSv2|exact Dv|exact Iv1|exact Iv2|exact Hpv|exact Hfl|].
        intros Ef. rewrite Aiv. destruct (Z.eq_dec (cs_avail_in (ds_strm s1)) 0) as [A|A]; [exact A|]. exfalso. apply Hnf. split; [exact (Finv Ef)|exact A].
  Qed.

  Lemma core_rel flush :
    ST1 s01 -> ST2 s02 -> DQ s01 s02 -> INV s01 -> INV s02 -> (flush = 0 \/ flush = 4) ->
    RQ (deflate_core s01 flush) (deflate_core s02 flush).
  Proof.
    intros HS1 HS2 D I1 I2 Hfl. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2].
    pose proof (DQ_clean _ _ D) as EC.
    unfold deflate_core. rewrite <- (clean_eq_fieldT deflateStateCheck _ _ EC ltac:(intros; reflexivity)). eqc_goal EC.
    destruct (deflateStateCheck s01 || (Z_BLOCK <? flush) || (flush <? 0)) eqn:Echk; [apply RQ_I; assumption|].
    destruct ((ds_status s01 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply RQ_err; assumption|].
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s01)) 0) as [Hao|Hao]; [apply RQ_err; assumption|].
    cbv zeta.
    pose proof (ST_set_last_flush c0 s01 s01 flush HS1 ltac:(lia)) as HSu1.
    pose proof (ST_set_last_flush c0 s02 s02 flush HS2 ltac:(lia)) as HSu2.
    pose proof (DQ_set_last_flush _ _ flush D) as Du. pose proof (INV_set_last_flush s01 flush I1) as Iu1. pose proof (INV_set_last_flush s02 flush I2) as Iu2.
    set (u1 := set_last_flush s01 flush) in *. set (u2 := set_last_flush s02 flush) in *. clearbody u1 u2.
    pose proof HSu1 as [Hu1 Ku1]. pose proof Hu1 as [[DWu1 Xu1] Vu1].
    pose proof (DQ_clean _ _ Du) as ECu. eqc_fields ECu.
    destruct (Z.eqb_spec (ds_pending u1) 0) as [Ep|Ep]; cbn [negb].
    -
      destruct ((cs_avail_in (ds_strm u1) =? 0) && (RANK flush <=? RANK (ds_last_flush s01)) && negb (flush =? Z_FINISH)).
      + unfold err_return. cbn [negb]. apply RQ_err; assumption.
      + apply core_tail_rel; [exact HSu1|exact HSu2|apply DQ_DREL; [exact Du|exact Ep|exact (dx_pout0 _ Xu1 Ep)]|exact Iu1|exact Iu2|exact Ep|exact Hfl].
    -
      destruct Du as (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
      pose proof (df_pend _ DWu1) as (PO0 & _ & PLE). rewrite (iv_lbs _ Iu1) in PLE.
      pose proof (bi_flush_noop u1 (dx_biv _ Xu1)) as NB.
      pose proof (flush_pending_DREL W C B bnd ms pm u1 u2 R Iu1 Iu2 HW Hb HS HH PO0 HP (or_intror NB) ltac:(rewrite NB; lia)) as (Df & Jf1 & Jf2 & _).
      destruct (ST_flush_pending c0 s01 HC0 u1 HSu1) as (HSf1 & _ & Hor1 & _).
      destruct (ST_flush_pending c0 s02 HC0 u2 HSu2) as (HSf2 & _).
      set (f1 := flush_pending u1) in *. set (f2 := flush_pending u2) in *. clearbody f1 f2.
      pose proof (DREL_clean _ _ Df) as ECf. eqc_fields ECf.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm f1)) 0) as [Ea|Ea]; cbn [negb].
      + apply RQ_I; [apply DREL_DQ, DREL_set_last_flush; exact Df|apply INV_set_last_flush; exact Jf1|apply INV_set_last_flush; exact Jf2].
      + assert (Hpf : ds_pending f1 = 0) by (destruct Hor1 as [X|X]; [exact X|exfalso; exact (Ea X)]).
        apply core_tail_rel; [exact HSf1|exact HSf2|exact Df|exact Jf1|exact Jf2|exact Hpf|exact Hfl].
  Qed.
End Core.

Lemma cstrm_of_call_avail_in zc : cs_avail_in (cstrm_of_call zc) = zlength (zc_input zc).
Proof. reflexivity. Qed.
Lemma cstrm_of_call_avail_out zc : cs_avail_out (cstrm_of_call zc) = zc_avail_out zc.
Proof. reflexivity. Qed.

Theorem deflate_m_rel : DEFLATE_M_REL.
Proof.
  intros s1 s2 zc flush (D & I1 & I2 & R1 & R2) Hzc Hfl.
  assert (Hfl' : flush = 0 \/ flush = 4) by (unfold Z_NO_FLUSH, Z_FINISH in Hfl; exact Hfl).
  pose proof (DR_deflate s1 zc flush (fst (deflate_m s1 zc flush)) (snd (deflate_m s1 zc flush)) R1 Hzc ltac:(lia) (surjective_pairing _)) as R1'.
  pose proof (DR_deflate s2 zc flush (fst (deflate_m s2 zc flush)) (snd (deflate_m s2 zc flush)) R2 Hzc ltac:(lia) (surjective_pairing _)) as R2'.
  revert R1' R2'. unfold deflate_m.
  set (c0 := cstrm_of_call zc).
  pose proof (C0OK'_of_call zc Hzc) as HC0. fold c0 in HC0.
  pose proof (dreach_DD _ R1) as DD1. pose proof (dreach_DD _ R2) as DD2.
  assert (G1 : DC c0 (set_strm s1 c0)) by (split; [apply DD_set_strm; exact DD1 | subst c0; apply SV_entry; exact Hzc]).
  assert (G2 : DC c0 (set_strm s2 c0)) by (split; [apply DD_set_strm; exact DD2 | subst c0; apply SV_entry; exact Hzc]).
  assert (HS1 : ST c0 (set_strm s1 c0) (set_strm s1 c0)) by (split; [exact G1|reflexivity]).
  assert (HS2 : ST c0 (set_strm s2 c0) (set_strm s2 c0)) by (split; [exact G2|reflexivity]).
  pose proof (DQ_set_strm s1 s2 c0 D) as Du.
  assert (Ain : 0 <= cs_avail_in c0) by (subst c0; rewrite cstrm_of_call_avail_in; unfold zlength; lia).
  assert (Aout : 0 <= cs_avail_out c0) by (subst c0; rewrite cstrm_of_call_avail_out; destruct Hzc as (_ & Hao & _); lia).
  pose proof (INV_set_strm s1 c0 Ain Aout I1) as Iu1. pose proof (INV_set_strm s2 c0 Ain Aout I2) as Iu2.
  pose proof (core_rel c0 (set_strm s1 c0) (set_strm s2 c0) HC0 eq_refl eq_refl (proj1 (proj1 G1)) (proj1 (proj1 G2)) flush HS1 HS2 Du Iu1 Iu2 Hfl') as (E & Dq & J1 & J2).
  destruct (deflate_core (set_strm s1 c0) flush) as [t1 rc1]. destruct (deflate_core (set_strm s2 c0) flush) as [t2 rc2].
  cbn [fst snd] in E, Dq, J1, J2 |- *. subst rc2. intros R1' R2'.
  split; [rewrite (clean_eq_fieldT ds_strm _ _ (DQ_clean _ _ Dq) ltac:(reflexivity)); reflexivity|].
  split; [exact Dq|]. split; [exact J1|]. split; [exact J2|]. split; [exact R1'|exact R2'].
Qed.
