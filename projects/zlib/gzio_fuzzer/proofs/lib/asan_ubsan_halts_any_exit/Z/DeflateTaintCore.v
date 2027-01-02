(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 16 of its 625 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeG.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSlow6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeI6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintTally.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintSlow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintStored.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintHuff.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateTaintRle.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DeflateTaintCore () := KReplay.lz_vm "##ypI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t/f?!t/&TaintBlk4DRELI!t#sRel3INV00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z!uai!vj0:ds_pendingK!tH?1!tHg@!v&/Core:WRUN_start!t-x4WRUN!u0yDREL_cleanC!y<v5!t$%!y<78eq_ind_r!xzt;ds_str!wU$!z_83and!zBwset!~&$us!t&t8!t&%rm!uG29Datatypes4bool00C!sF<negbC56Stdlib6ZArith6BinInt1Z3eqb!u'g9!u'&Lz;putShortMSB!tE=add!sC=lor!sC<6shiftl!u&g6ZIface:Z_DEFLATED!ta=sub!xJt9ds_w_bits!#4i?2!sD=8positive!sKI3!y;<3or!y:>leb!w6n>Z_HUFFMAN_ONLY!~e{ategy!uJ>t!x?u8ds_level!wSG1!uouPRESET_DICT!|N=modulo!x>n6wrap32!}hB!#8=t8cs_adle!t$u7!yX%m!uI<4land!#9>tcset!uIm!#79+<!sz$32_init!u,uBUSY_STATE!vO<2le!#Gms5cstrm!#;@3!#>%$6eq_sym!ucg!#@j2?clean_eq_fieldTK!#G2:!#EJx@WRUN_!#<SF8eqb_spec!#>z;7reflect00K!#?E@1K!#B-;!u\y?!#H$$!#B7o!t34=!t3-rm!#76tcs_avail_in!t't<!t'+outC4!xq&9micromega9SatDivModCZ_mod_nonneg!s,&!x]=list01I!sw5:ZM!s1';!z#%!u=$!#Or3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op2!spG1K!urA!sF=6option!tZ8!t323!t}I3!wm<8B!v;&C!z^@CZ!sT$Checker_sound!sXA=!sX0C!zR<4fi!#>7u;set!#Wl&!t't?!t'-_buf!#D$m7arr_se!#?9t>!#Zt+!u%r5wrap8!#=/x!#=&,!#9G$!#;z7not!#<[A2!tmxD!tm2!#]Lk;!x$'afe7zhdr_s!y$u8put_byte!t$g!#G@+:crc!#G>z7OS_CODE!#@I}!v3o!t14C!#KU+!#@Uo!zX5!t74ou!#d~x@!#Cr&!#6ln!t40Bits@!w]'!t4|CoreB!#GC+!t6~reA!vR+!#YK'!t5w>!t5+level!uAy!w_+!uA~re>!t5+!uAl!#6b-8g!#6cm!#R;2>INV!#N5q!t13<!t1,r!#TOw6iv_ai!#o>w7iv_a!#4LvBits?INV!#U/-".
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$`#p%1p%2p%3p%4p%5p'2g0000S10Q10g001Qf1f0O2g002jf2O1g004DS1!s-$^S12g005<S13f3!sB$6XS14O3g0076f4f3f2!sf$5g008VS15f4f4f3!sG$:0f5!s3%Q11!t<%;PS16f5O1Q16f4O1!sN$<jS17Q!t8$=HS18f6O1!s5%>eS19Q15f7g00?@S1:g00@\S1;g00B6S1<!s}%BVS1=g00C4S1>f0Q14O2O1S1?g00CQS1@Q!s%$!sm$DkS1AQ1<Q12Q1=Q1>Q18f7O1!s[+Bg00EHS1CQ1Cg00EeS1DQ1Ag00FES1EQ1Dg00G[S1Fg00H8S1Gf7!v9$ISS1Hg00J1S1IQ!s%$g00JVS1JO1O1S1KO1S1LO1S1MO2Q1HQ!s8%NO2O2Q!s:%D!th%g00K;S1Og00KXS1Pg00L5S1Qg00MOS1Rf7O1!wz$NlS1Sg00OIS1T!u=%H!tI$!tA&U!t&%4!ug'SQ!sM/g00PcS1V!sU&O1S1W!th&JO1!sZ'>!sZ+!sC$U!sF$!sZ'S1Xn010!s#$20000!s4?!sh$O2S1Yg00QHS1ZO2S1[Q1Y!sN-101S1\Q1F!t6'!s%+!ts&O1S1]O1S1^g00ReS1_Q1\Q1^O2!s$%S1`g00SES1ag00TWS1bg00U7S1cg00VQS1dQ1`!sn%e!vN'L!s6%fO2!vx&WjS1gQ!sG&V!s%C]!tg'h!tr'!s$,S1i!te%jQ1`!u_3kg00XHS1lQ1dQ1k!y_$YdS1mO2!tU$[?S1nO2S1oQ1:Q1;!w[$0!zx+Q1@f6Q!{756!{7-pQ!{2$!ys$AQ!{$$!v|$G!sL%!z6$!zB6Q1OQ1PQ1QQ1Rf6O1O!yU'!s\$!yo86!y;+!yX66!yX/!yKWqQ1ZO2Q1q!vb3r!uE$^Q1_Q1r!xw+S1sO2S1tO1S1u!v'&!~f%Q1tQ1aQ1bQ1c!w=$!sJ$vO1S1wQ!xq'Q1gQ1wQ!x&'xQ1t!tF3yQ!w}&yO1Q!wx%Q!ws%zO3g00\[S1{Q13Q1o!ur&O2i201zpB0120Q17!v<$8!#5g$2Q!#5B%!xW1BQ!yN8|!tJ'|!tJ3}!sf1?Q!u28~!sf'~!sf1O3Q!u&&}!u&+!t}+g00]7S20Q1d!x=$20!u&<!w-%`!w-+f0O1!vz&S2!v}'!s<&iO2S2!tO$!u]323!tu&23!u]224!tA1p!u]825!sf'5!u]:24!wa-11c!ub$1Q17!uS$d!wa$!u]NQ1df7!~S$26!ue+7!ue%26!ua&8!ua89!ty'9!ua3:!ua4!{+'!vh$!vY%!uq4;!sv';!uq;:!xP11g00^PS2!}j%!#3J%!z[$g00^lS2=!s?'f5f!#>}%`PS2>!s=&0O1O2i221s!su$2O6O4Q11!{J/!s{$O3!{`,7!{`/8!#597f8O!#4z'2?!ur'@f8!#5M+2?!#59;!sc$!#59G8!#59,!s\$!#5978O!#59=!sC,!#59US2@O2S2A!#5<$2A!x>3B!#5<+2B!#;5-2C!z=08!z=%D!z=+E!z=&D!z=&FO2Q2C!t,3G!yE'G!z=3H!#3W3!#B-'!#9p,?Q!#=_62I!u+-I!u+0JQ!|#$!{t$2J!s^3K!t]'K!z|;H!z|10Q!zw&G!yk%!#:|$!zr&Gf7f6f1Q10Q!zm&G!zm%!zh5!#;\%!sl$!zh,!y_&!zh'9!zh99!zh-L!vE,9!zh-L!zh<9!zhL9!zh-9!zh&S2M!zk59!zk?9!zkLS2N!zn6O2S2O!zk&O!x,3P!xe-P!xe0Q!zk09!zk%R!zk+S!zk&R!zk&TO2Q2Q!t,3U!y4'U!zk3V!w`0!wL/8!wLDf0!wG5!}K%W!u^&W!tW3X!u^-X!u^0YQ!}/$!||%!{}4Z!u7'Z!{E;V!{E:R!zH%R!{L$!{E&Rf8f7f2!{E-R!{E;!s^%!#5E%!{E+!yj$!{E,:!{E9:!{E-[!vw,:!vw-[!{E<:!{E6S2\!{H9:!{H-:O!#72::!{E?:O!#EE`2]!xb&]!x&3^!xb-^!xb0_!{B0:!{B%`!{B+a!{B&`!{B&bO2Q2_!t,3c!y1'c!{B3d!{B1[!#3h8!wI'!vz7f0O2Q!#30&!~4<e!up&e!ti3f!up-f!up0gQ!}p$!}e%g!s^3h!uI'h!{T;d!{T:!#4U%!#<I$!{T&Tf9f8f3!{T-T!{T;!#=%%!sl$!{T,!y3&!{T';!{T9;!{T-i!w1,;!w1-i!{T<;!{T8j!{T9;O1O2S2k!{=&;!{W<;!{W?;!{Wcl!xe&l!x,3m!xe-m!#Mv+2!zS$o!{Z0;!{Z%p!#M]/2p!#M]%Q2o!t&3q!y1'q!{T3r!{T1i!#3w8!wI'!vz2!vk$f0!vf6f0!va9!s>+!v\Zs!v\&s!uX3t!v\-t!|C0uQ!~q$!~f%u!s^3v!v8'v!|C;r!|C6!#K|$!{F$d!|J$2=!s:'f9f4!|C&!s8%!|C-S2w!|F'!sB%!},$!#4r$3!#L|+;!#L|-<!|F9<!|F-x!w{,<!w{-x!|F<<O!#A;J<!#8q,<!|@<<!|@?<!|@cy!xb&y!x&3z!xb-z!|@-{O2S2|!|@0<!|@%}!|@1}!|@+|!t&3!#Th&2!#Th1S30!|@1!wC-;Q!tI$31!#P@,31!t$232!t$&32!z0:30!z011Q2n!#c4$`jS33f<f<f;f0f7O5!y7&@f<f0O2!tR$f0O2O3g00bPQ18f=!y>&g00c2S3!#P9,!s@&3!yg&!sO'O!w~%8f>!s7&Q1<Q!s^/?!s^+!#^N+f1O1!z+<A!z+LA!z+-A!z+<A!z+?A!z+b35!z+$S36Q35!x%37!z/,37!z/+!tK$5fBQ1@fB!wN'A!wN%S38!}~&C!}~2f3O!#^g'@fCf1O2S39!zs0C!zs$3:!#@i&3;O2S3<Q1gQ3:!#@l$3=O2S3>Q39!tz00S3?!y}'?!{#3@!tX@B!tX%AQ!t<%BQ!t1%CQ3A!t13D!t1'D!{0;@!{0+i232W1pB1123i243hdrpB2124f1!yq,@!yq&S3E!yt/g00cUS3FO1Q!w]8G!w]-G!w]038!#6T+C!#6T-D!uz'@fDf!xf$HQ1lf0!u=$S3I!vK+J!sO,C!sO%!#S:&3!#S::3JO!}v2!tR+B!tR7!tI$Q1df!ve'S3LO2S3M!tQ&N!sN'KQ!tg+!t;,N!t;&S3O!#36+<!uj-!tE'!#:@&CfBf=Q!#:$$S3P!#:'+B!sS%CO1O3S3Q!u+,D!u+/E!v/,Ef3O2S3R!u5&E!u5+S!v]+T!w-/!sT$U!u;7T!vP2g00d5S3V!vE%!ux0!v9$W!sf'3Og00dPS3XfDQ3MQ!s@$g00f5S3YfDQ3H!s[%Q3Lf1!#=&%3LO2!#FR$g00gXS3Z!x=$HO1S3[O1S3\O2!zR&3ZQ3LO1Q3\O3S3]eQ3]e!sa+i5S3^Q!sY%_!sY,^!sY&_O3S3`eQ3`eO9O5!#Gl&!#m[,!{8$!#64:!x{$!#64GD!#64,!s\$!#647DO!#64=!sC,!#64Ya!#=:$3a!}R3b!}R-b!#=:+3c!vO'f2Q3cO3S3deQ3dg00jSS3e!vCJE!vCLE!vC-E!vC<E!vC?E!vCcf!vC&f!vC3g!v7$!{s$4Q3g!s1+1^O2S3h!s4'_!v4JG!v4LG!v4-G!v4<G!v4?G!v4ci!#<_%jQ3i!v71!yE&pB1000!s+%!}0%kDS3kg00kdS3lO1g00lPS3mQ!s3&m0Q12!#:e$ng00mNS3oQ1!$&T$mlS3pg00nPS3q!s;'o;S3rg00oZS3sQ3sg010:S3tg010ZS3uQ!sQ&Q3rQ!sG$Q!sB$1>S3v!t`$11i!v0$JO2S3wg012Lg0133S3x!s>$4O2O4g013VS3yO7S3zg0146S3{Q3sO1Q!t19Q!t+'4XS3|Q12Q!s+&wQ!s~&!wV%O2S3}O3Q3}O3S3~g015;S40!sK'WO2S41O4Q3yO7O8g015b!t=,tO2S42g016Df0f!#5o$<Q3FO!}V%<g0176f0f2O2Q3FO3dg017b!uL%f1O3O4S43i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128!sr$!~i$0!#><$44!{X$AQ1Af1!u[,!ue-45!uM$!y0+128f0Q13fGO1fCO2i297__arith!t@$9i2:6__sat3!s6$:i2;7heq_!#?m&;!#w6&:Q1;g018AS46g019^S47Q46Q47fDg01;?S48!w[%<RS49!#68$3fDO1g01>2S4:Q1bf!}&%O1O4O2S4!#Ws$3Q4;O!uE-O2S4<Q!st$Q49Q4<!sp$!s-%4:Q1gf!uh%hO1S4=!st,>!st'>!st1!#:v$1nO2!}H&S4?eQ4?eQ3OeO4!#=q%f0O6i2<1H!um$<Q1dQ3AO1S4@g01?CS4A!#D0%4BO6!sD$9O1S4CQ4A!#E{%4DO6!#FR9!#4E$!#Ee64E!#Al%4!#>d&!tz&S4F!sk9!#EG54!#pL&4!#pL1!#?/'4F!ur&O2e!ys$!x]%4i2=1!s7%=f0!wq$@iQ3!tY$!#E=-1ABS4H!#E=94!#ps,4I!#E=:Q3<O1S4J!#EA6Q1@Q3H!#IY/DO1O1S4K!#IY&4!x2$gQ4K!#IV$4MO2S4N!#Aj+S4O!sv1KQ!sZ$!sO%P!v?'P!v?;OO!#BH0S4!#Co&4CQ4Q!#GU0!s6-Q3BO1S4R!uN54N!z8,S4S!s<'P!#Cn54S!tL4T!tL'@Q!s2+!#Eb%4TQ3PQ!#E_E!u~$R!vv0E!vv%U!vv+V!vv&U!vv&WO2Q!#E~+4X!ss1UQ!sW$!sL%!u=5X!u=2!wu$2Q33fE!tZ/f0!tM+YO2S4Z!t&'!s4$[Q1gf0!t]&\!sc%3R!sF%f2O5!#U4$!sw$4ZQ4\O2!s1$[!s1$O3Q!#GD$F!u/01@fFf4O2!tN&!$+:'4]!uu$f!$+5%4^O2S4_!#I-%F!yB&S4`O2S4a!v1&b!t$3E!t$$!sq$!sg%cQ!sX%d!v=2b!#4/'eQ3XfFQ4aQ!sK$Q3YfFQ4_Q!sa$Q4`f!#^f&4`!#Hb&Q!#H]$4_O1S4fO1S4gO!#H],4`O1Q4gO3S4heQ4h!#H]%Q3^Q!sT%i!sT,^!sT&iO3S4jeQ4j!#HX/c!us&O1S4k!s\'f1Q4kO3S4leQ4l!#I'5!~~%!#@;4S4!#f?,4!#f?,4n!t&+5Q4nO3S4oeQ4oQ!#Fd-!s|$!#CV:!sB$!#CVGH!#CV,!s\$!#CV7!#}j&!#CV7!sC,!#CVX4p!#Fd$4p!v>3q!#Fd-4qO2Q!#FY7!v%@J!v%LJ!v%-J!v%<J!v%?J!v%cr!v%&r!#FVFQ3kQ3lO1Q!#FG%Q3nQ!#F6%Q3p!#DN8zQ!#DpFQ!#Dk/!s+/~Q!#Dg'!s'-40Q!#D^,Q42Q4!#<6$5!#CT$!#CK$!#CC+!#C6,!s%&45!#C=6!s09!#CN7JO1fFO2!#CC&>!#CC$4!s6$>!#C8$i2?5heq_a!s5$?!#CG-!#C7$!s+AfF!#BZ'!#5X$3!s,$!#CF$4!#CF/s!#BP&sO!#CF1t!#CF,t!sk$!s-%!#CF$4Q!#C>-u!sl'u!sl3v!sl-v!sl&v!tZ'Q4]!t[0w!sm'w!sm3x!sm-x!sm&x!t['Q4]!t\0y!sm'y!sm3z!sm-z!sm&z!t\,^!t\0{!sm'{!sm3|!sm-|!sm&|!t\,^!t\0}!sm'}!sm1!#8f$!#FR/~eQ!s&$eeO4i2@2W!zY%@i2A1!xy%A!#Fi,!#Fd%4@Q4BO6Q4RQ4AQ!#cc%!#F^%CO1!s;$!#cp$O6Q4CQ4DO6Q4J!s>$9!sS/>!sS&<!sS'!#G/9!#8t$!#G/550!#C%%50O!#G/051!sk9!#G/55!#mZ&5!#mZ:51O!#G/9B1n!s7$Bf0O1i2C1bi2D1rn10212C12D01021112=1112Bf2O1!sa$C!s+$D!s+$!ss&Q!#ti$!w--!#~B$!s7/Rf8!s71Gf7!s718f6!s71dQ1@f5!#<c/!#nP$5O!#uJ&!#8n;!sI$!#8nG5!#8n,!s\$!#8n75O!#8n=!sC,!#8nX53!#8n$53!#;q154!#?1+54!#?1+55O2S56O1S57Q4Af5Q55!zD%vQ4Af6Q1s!s5%8Q!sL%8g01AbS59!sQ-uQ59!sQ-!z~$6Q1z!z<31>Q58!$NP056!#H3+57O1S5:!#vO/5:!#vO&56!uI3!$Fg&5!$Fg:1z!zq,!te'g01CLS5<f6O1Q5<!w{$!{I+!s<$!sZ,i2E2E!zd%Ei2F2W0!s2$Fi2G2Hp!{Z$Gi2H2I!#Vu$Hi2I1D!s1$Ii2J2s!#IB$Ji2K2s!sI%Ko").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "#$%kp%1p%2p%3p'2g0000S10Q10g001Qf1f0O2g002jf2O1g004DS1!s-$^S12g005<S13f3!sB$6XS14O3g0076f4f3f2!sf$5g008VS15f4f4f3!sG$:0f5!s3%Q11!t<%;PS16f5O1Q16f4O1!sN$<jS17Q!t8$OIS18g01DdS19Q!s%4g00@\S1:f6g00XHS1;g00VQS1<f6O1g01F>S1=O2S1>O2S1?g00ISS1@g00PcS1AQ!s%'g00JVS1BO1!s$'S1CO2S1DQ1@!sI,1S1E!s4$E!s%'!sX$S1FO1S1G!sd/HO2S1I!sd$GO1S1JO2S1KQ14O2S1L!s-&M!s-&N!s-&OO1S1P!uq%>eS1QQ15f7g00?@S1RQ!uy7!s%-:f7Q1;Q1<f7O1Q1=O2O2S1SQ1CO2Q1HO2Q1JO2!t9$!s'7S1Tg00B6S1U!tP%C4S1Vf0!ux'F!uO%WO2S1X!s;$!uv,YQ!s['K;S1Zg00KXS1[g00L5S1\g00MOS1]Q1TO1O2S1^g00NlS1_f0Q1YO2S1`O2!sz$!vh$aQ14n010!s#$20000!s401O2g01GWS1b!zg$[?S1cO2S1dQ!vD0O!uN&e!tl%Q1VQ18Q1eO1S1fQ1WO2Q!u0'Q1ZQ1[Q1\Q1]!sH&gO2S1hQ1_Q1f!ts$O2Q!thFQ1bO2Q!t^%i!{6$\[S1jQ13Q1dO1!vW'A!v],!va%kO2O2i201zpB0120S1lQ!{m$!u&$NO1S1mQ!s:0MO1S1n!s:1LO1S1o!s:1KO1S1p!s:1IO1S1q!s:1DO1S1r!s:1?O1S1s!s:1!z;:5!z;&5!z;&S1tO2S1u!z>$S1v!zA$S1w!zD$S1x!wc&y!s-&z!s-&{!s-&|O1S1}!tB$!{m%!xJ-T!x?1SO1S1~!x?$S20!xB1^!x/$~!y|%21!x2T22!tF-!y_+X!t31hQ!z~%!t$OO3Q!y+%22O1Q!xm%!xh&23!w4-{O1S24Q!s:0zO1S25!s:1yO1S26!s:1xO1S27!s:1wO1S28!s:1vO1S29!s:1uO1S2:!s:-]Q1OO1S2;!wZA!wG3[Q1\f0O2S2<Q!wFH0!wF1=!wF7VQ1s!x^&>!wQ4_!sC$!x^$?!w\]=!w\4@!v$-NO1S2AQ!s:0MO1S2B!s:1LO1S2C!s:1KO1S2D!s:1IO1S2E!s:1DO1S2F!s:1?O1S2G!s:1|O1S2H!w\U!sc$SO1O2S2I!wbXJ!wb6!wW22<Q!wLH0!wL9J!wL4K!up-!|&$LQ!s:0!|&$M!s:1!|&$N!s:1!|&$O!s:1!|&$P!s:1!|&$Q!s:1!|&$R!s:-8f6O1!wHA!#3:12I!#3:H!w82S!w8E!xJ%2GO2S2T!wC`S!wC2!ud,5!udDVQ18!#?n$!}\$U!us4_!sG+!}`$V!v&UW!#7@D2T!w+V!uw,W!uw:]!x]E!uh3<Q!uYWX!#5S9!z-&!vy$Y!uh4_!sG+!vy$Z!uw]X!uw<5!uwR!#3x&f7O1O2!v'JS2[!v-1\!{e7Y!w04!uh^\!uh2g00^PS2]g00]7S2^Q!#Jz$!#@w%g00^lS2_Q!s?&f5f!#M^%`PS2`!s=&0O1O2i211s!sz$1O6O4Q11!sD&!vh$!s{$O3Q17!s<&7O!sF%!v~$8Q!#ItF8!#B_%8O!#It&!#IqJ!yp08!yp&!x,98!#8~$a!y|&8!y|&!w7SS2b!uJH7Q1;f0!uES!yM1!xK,b!xK+i221c!wT$2Q2]!u[$!#4<%!|H%2_!s:'f6f1Q10Q2`!s8&!x<$!x711!#8Q+!sl$O!#B#+!v@%!|7'9!ukH9!x7&9!x7&S2!vP$d!#Gp$2e!#Gp$2f!#Gp$2g!#GX$2h!s-&i!s-&j!s-&k!s-&l!xU09!xU@9!}\$!xR%9!xRNS2mO2S2n!wD$S2o!x[&p!{#J!u_%q!u_&r!u_&s!u_&t!u?&u!s-&v!s-&w!s-&!#Jq%2y!#8[9a!#8[_pO1S2z!yV$S2{!#5h'!yT&!|$$!#56%!yT']f8f7f2!yT-]!yT;!s^%!|n&!#HA+!wB%!yT':!vdH:!yT&:!yT+|O!~hY:!y9&S2}!y<9:!y<-:!y<&S2~!w&SS30!{~J!uAV!u222<Q!toU!xs+30O!#8m3d5!~8%!{K/2yQ!{o$31!{o%3!sn+2{g00dPf9Q2oQ!s=$g01I0S33f9Q2nQ!sX$Q!s4%l!sn%!s4&kQ!{G$!s4&jQ!{]$!s4&iQ!{s$!s4&hQ!|1$!s4&gQ!|G$!s4&fQ!|]$!s4&eQ!|s$!s4&dQ!}1$g00f5f9f9!}G$Q2cf4Q!#:j$2cO2!zZ%g00gXS34!#4U%O1S35!w$$1Q12f0Q!s@%:O1O1O3!|8'!{j$35O2Q34Q2cO1g01JS!#5@-O6!t,+i5S36!t,-7!t,06!t,<7O2Q36!t,'L<!t,1O9O5!s$7!}$'3Q2oO1S38!s4$jf0!x\$!#KB%39!tl+DkS3:!sU$nO1S3;Q1@!#Zl$2Q!sL'Q!sG&lO1S3<!sG-!t$$Q3:!#_A%!s;$S3=!t8-!sg1kO1S3>!sg6Q3=!sh/?!sh<jO1S3@!sh8?!sh/A!sh<iO1S3B!sh8A!sh/C!sh<hO1S3D!sh8C!sh/E!sh<gO1S3F!sh8E!sh/G!sh<fO1S3H!sh8G!sh/I!sh<eO1S3J!sh8I!sh/K!sh<dO1S3L!sh8K!sh/M!sh513!#8^'!sW%M!sm/!sT-2g00kDg00kdS3NO1g00lPQ!s0&m0Q12f1O2g00mNQ1!#lR$mlg00nPS3O!s8'o;S3Pg00oZS3QQ3Qg010:S3Rg010ZS3SQ!sQ&Q3PQ!sG$Q!sB$1>S3T!tQ$11i!tz$BO2S3Ug012Lg0133S3V!s>$4O2O4g013VS3WO7g0146Q3QO1Q!t'9Q!s~'4XS3X!vq$!s+YUQ!tP&!w4,YO3Q!s'Og015;!sm'kO2O4Q3WO7O8g015b!u4,RO2g016Df0f2Q2`Q1Ug00cUS3ZO!#4|$Ug0176f0f2O2Q3ZO3dg017b!v?%f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x{$6!so$!#64%14!#:g$3:!s%>f1!yk/!s0}!zm$1000pB1126f0Q13f:O1f6O2i277__arith!uJ$7Q3Lg01Mff9Q2cO2O6Q3Jg01OLS3[Q!#G?%O6Q3HQ3[Q!#GG%O6Q3F!s6$!#GO$O6Q3D!s6$!#GW$O6Q3B!s6$h!s6+@!s6$i!s6+>!s6$j!s6+<!s6$k!s6+;!s6$lQ2m!s6%8!s6$!#F|$O6Q2zg01Q2Q!#G-%!#Cw$]f8O1f0O6i281H!uV$8!#JV%f0O6!s7'<f6!s702Rg01RZS3\f5Q1t!t-%GQ3\f6Q1>!s5%:g01TAS3]!sI,1sQ3]!sI-Qg01UeS3^Q!#k`%O6Q2PQ3^Q!#kh%O6Q2O!s6$w!vU'2N!s6$x!um'2M!s6$y!s6+L!s6$z!s6+H!s6${!s6'1]Q19Q1|!s6$S3_O1S3`!sI$|!sY+F!s6$?!ta+E!s6$D!ta+D!s6$I!ta+C!s6$K!sf+B!s6$L!s6+A!s6$M!s6+;!s6$N!ta+g!s6$O!sF+9g01WLS3a!v6/8Q3a!v6/7!s6$!v6,6!s6$!v6,5!s6$!v6,4!s6$!v6+1}!s6$!v6,8Q!v'%b!s>$!v'+1r!s6$!v'+1q!s6$!v'+1p!s6$!v'+1o!s6$!v'+1n!s6$!v'+1m!s6$!v'+1P!s6$!v',f!s6$!v'+!#K4$6Q1i!#FP+3_!#J9+3b!#PH:3`O2Q1_!sH$!#v0U!#H6'1i!#H6'e!t]'g01Y0S3cf6O1Q3cf5!#M@$!#Hf$!s<$!sZ,i292EC!|H$9i2:2W0!s2$:i2;2HppB012;i2<2I!#5|$<i2=1D!s1$=i2>2s!#<8$>i2?2s!sI%?o").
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
  ltac2:(KReplay.run1z (kr_t_DeflateTaintCore ()) [] "##EQp%1p%2p'2g0000S10g002jS11f0O1g00<jS12g004^S13g00=HS14f1O1Q13Q11g00?@S15g00@\S16g00B6S17Q!so$BVS18g00C4S19f0g006XS1:O2!t%$CQS1;Q!s%$f2g00DkS1<Q17!t$$8Q19Q14f2O1Q!sX%S1=g00EHS1>Q1>g00EeS1?Q1<g00FES1@Q1?g00G[S1Ag00H8S1Bf!t8%ISS1Cg00J1S1DQ!s%$g00JVS1EO1O1S1FO1S1GO1S1HO2Q1CQ!s8%IO2O2Q!s:%?!th%g00K;S1Jg00KXS1Kg00L5S1Lg00MOS1Mf2O1O2g00NlS1Ng00OIS1O!u=%C!tI$!tA&P!t&%:!ug'NQ!sM/g00PcS1Q!sU&O1S1R!th&EO1!sZ'9!sZ+!sC$P!sF$!sZ'S1Sn010!s#$20000!s4?!sh$O2S1Tg00QHS1UO2S1VQ1T!sN-101S1WQ1A!t6'!s%+!ts&O1S1XO1S1Yg00ReS1ZQ1WQ1YO2!s$%S1[g00SES1\g00TWS1]g00U7S1^g00VQS1_Q1[!sn%`!vN'G!s6%aO!vx'WjS1bQ!sG&Q!s%CX!ti'!s$3S1c!wI%[!uY3dg00XHS1eQ1_Q1d!yY$YdS1fO2!tO$[?S1gO2O1i201zpB0120Q!|4$]7S1hQ1_!|/%hQ11Q15Q16!ww$0Q1=!{U%Q1[Q1\Q1]Q1^f0O1Q!uT'Q1b!s9+!tl;iQ!tg&iO1Q!tb%Q!t]'11c!t]$1g01ZI!tG-!|]'1!|]-j!t[';f1Q!}0,jQ!|o$!{X$<Q!|e$!xa$B!sc%!{s$!|#6Q1JQ1KQ1LQ1Mf1!uC%!{:$!s\$!{T81!zx+!{=61!{=/!{0WkQ1UO2Q1k!v_3l!uE$YQ1ZQ1l!z\+S1mO2S1n!w_+!x5&O1S1o!wg1o!wc+n!t&3p!wc'p!wc/!vs$7!s%$1!w[+f0!wF,3!wF+f0!wE<3!wEL3!wE-3!wE<3!wE?3!wEcq!wE$S1rQ1q!vD3s!wH-s!~~0t!wE03!wE%u!wE&S1v!wH&u!wH$S1wO2Q1t!t,3x!wK'x!wK+O1f0Q12!}J$_!#9j&!w#$V!tZ-V!x|-yO2S1z!t]02!t]%{!t]+|O2S1}O1S1~!~L'6!xC3r!t--r!ub-Q!uC%!u8$ef0!tv$S20O2O1!}y%S21!u$-zO1S22Q!s:-f2O1Q!~H$[lS23!tC$}!v<${!v<%24O2S25!v'%!#8u$!t2$6!si$3g00gXS27!uP+!s:%\[Q1:f0O2!#5-$S28g01]Mf2f1O2Q27Q26O1g01JS!s|/O6S29!s~+i5S2:!s~,!si$^h!si':!si'L<!si3;g01`DS2<Q1}Q24Q2<Q1zQ1|Q2<f2Q1yf1O3!s$$5Q22g01?CS2=!s@$O2O6Q1~Q2=!sX%!s6%_Q25O1!s;$}Q24!s;%!v^/!w|-!wv&q!wv-q!wv/!wb/Q!w6$!yX&T!sX-T!yX,2>O2S2?Q26Q29Q2;!u:%2>!u:$5!tj$?!tj$!s<$O2O6i221bn0112201!{3%pB2122O3!xr$nO1S2@Q2=f1Q1m!uC%4!s=&Ag01Ab!s?-!#9p18Q19Q2A!#8K%!zc'!#5D,2@O1S2B!#5@/2B!#5@;2C!|s&2CO!#9}1eQ11g01CL!#6=$ei231I!vV$3i241s!s1$4o").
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
    intros HS1 HS2 D I1 I2 Hp Hfl Hfin. pose proof HS1 as [H1 K1]. pose proof HS2 as [H2 K2]. pose proof H1 as [[DW1 X1] V1].
    pose proof (DREL_clean _ _ D) as EC.
    unfold deflate_blocks. eqc_fields EC.
    match goal with |- context [if ?c then _ else (s1, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact (DREL_DQ _ _ D)|]. split; [exact I1|exact I2]. }
    assert (Hst0 : ds_status s1 <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X1 Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (Hp2 : ds_pending s2 = 0) by (rewrite <- (clean_eq_fieldT ds_pending _ _ EC ltac:(reflexivity)); exact Hp).
    assert (Hst2 : ds_status s2 <> FINISH_STATE) by (rewrite <- (clean_eq_fieldT ds_status _ _ EC ltac:(reflexivity)); exact Hst0).
    pose proof (rcf_rel s1 s2 flush HS1 HS2 D I1 I2 Hp Hst0 ltac:(lia)) as (Eb & Dr & J1 & J2).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s01 HC0 s1 flush HS1 Hp Hst0 ltac:(lia)) as [_ P1].
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s02 HC0 s2 flush HS2 Hp2 Hst2 ltac:(lia)) as [_ P2].
    destruct (run_compress_func s1 flush) as [t1 b1]. destruct (run_compress_func s2 flush) as [t2 b2]. cbn [fst snd] in Eb, Dr, J1, J2, P1, P2. subst b2.
    unfold BFPOST in P1, P2. cbn [fst snd] in P1, P2. destruct P1 as (Ht1 & Kt1 & _ & Pbd1 & Pfin1 & Pfd1). destruct P2 as (Ht2 & Kt2 & _ & Pbd2 & Pfin2 & Pfd2).
    cbv zeta.
    set (u1 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t1 FINISH_STATE else t1).
    set (u2 := if block_state_eqb b1 finish_started || block_state_eqb b1 finish_done then set_status t2 FINISH_STATE else t2).
    assert (HU : DREL u1 u2 /\ INV u1 /\ INV u2 /\ (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done = false -> u1 = t1 /\ u2 = t2)).
    { subst u1 u2. destruct (block_state_eqb b1 finish_started || block_state_eqb b1 finish_done).
      - split; [apply DREL_set_status; exact Dr|]. split; [apply INV_set_status; exact J1|]. split; [apply INV_set_status; exact J2|]. intros X; discriminate X.
      - split; [exact Dr|]. split; [exact J1|]. split; [exact J2|]. intros _; split; reflexivity. }
    clearbody u1 u2. destruct HU as (Du & Ku1 & Ku2 & Eu). pose proof (DREL_clean _ _ Du) as ECu.
    rewrite <- (clean_eq_fieldT ds_strm _ _ ECu ltac:(reflexivity)).
    destruct (block_state_eqb b1 need_more || block_state_eqb b1 finish_started) eqn:Enm.
    { cbn [fst snd]. split; [reflexivity|]. destruct (cs_avail_out (ds_strm u1) =? 0).
      - split; [apply DREL_DQ, DREL_set_last_flush; exact Du|]. split; apply INV_set_last_flush; assumption.
      - split; [apply DREL_DQ; exact Du|]. split; assumption. }
    destruct (block_state_eqb b1 block_done) eqn:Ebd.
    - assert (E1 : b1 = block_done) by (destruct b1; cbn in Ebd; try discriminate Ebd; reflexivity). subst b1.
      destruct (Pbd1 eq_refl) as (Hpt1 & Hnf & Hma1). cbn in Eu. destruct (Eu eq_refl) as [-> ->].
      assert (F0 : flush = 0) by (unfold Z_FINISH in Hnf; lia). subst flush.
      change (0 =? Z_PARTIAL_FLUSH) with false. change (negb (0 =? Z_BLOCK)) with true. change (0 =? Z_FULL_FLUSH) with false. cbv iota.
      assert (St1 : ST1 t1) by (split; [exact Ht1|rewrite Kt1; exact K1]). assert (St2 : ST2 t2) by (split; [exact Ht2|rewrite Kt2; exact K2]).
      pose proof (bdone0_rel t1 t2 St1 St2 Du Ku1 Ku2 Hpt1 Hma1) as (Df & Kf1 & Kf2). cbv zeta in Df, Kf1, Kf2.
      set (f1 := flush_pending (tr_stored_block t1 None 0 0)) in *. set (f2 := flush_pending (tr_stored_block t2 None 0 0)) in *. clearbody f1 f2.
      rewrite <- (clean_eq_fieldT ds_strm _ _ (DREL_clean _ _ Df) ltac:(reflexivity)).
      destruct (cs_avail_out (ds_strm f1) =? 0); cbn [fst snd].
      + split; [reflexivity|]. split; [apply DREL_DQ, DREL_set_last_flush; exact Df|]. split; apply INV_set_last_flush; assumption.
      + split; [reflexivity|]. split; [apply DREL_DQ; exact Df|]. split; assumption.
    - cbn [fst snd]. split; [reflexivity|]. split; [apply DREL_DQ; exact Du|]. split; assumption.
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
