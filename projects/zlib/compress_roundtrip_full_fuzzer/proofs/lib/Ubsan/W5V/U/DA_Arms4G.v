(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.DA_Arms4G - the U twin (UBSan round-trip image RtImageU) of plain live                   (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * ZL2D6.DA_Arms4G — geometry unit (mmap-port's template r2) of live ZL2D6.DA_Arms4 (md5                                 ), drafted by
                       (                       ,           s4); the window / hash / lit_bufsize sizes are
    the section's WS HS LB.  NEW; live DA_Arms4 unchanged. *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/DA_Arms4.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
(*              D3 port (                     ) of live GzDA/DA_Arms4.v md5                                  onto rt292 *)
(** * GzDA.DA_Arms4: deflate()'s finish test and its avail_in == 0 block test for any flush 0..5

    - [defl_fin_ne4G]: at         a flush other than Z_FINISH returns Z_OK at once;
    - [defl_fing4G]: t1-uncompress's [GzW.DeflGzTrl.defl_fing3] (flush 0, 4, 5, both trailers) with flush 1, 2, 3
      added through [defl_fin_ne4G];
    - [defl_blk98g4G]: [P.Zg_defl_blocks.defl_blk98g] for any flush 0..5 (its proof, the premise widened). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_blocks.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
(* D6 (wrap any): the finish arm at Z_FINISH is live gzio's again, [ZL2D6.DeflGzTrl.defl_fing3] (both trailers) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_fin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.D6_models.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.DeflGzTrlG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_kitG3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_flushpendG.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section ARMS4.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_fin_ne4G : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> flush <> 4 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using All.
  intros Q X HFL F4 KOK. unfold DKSG3. intros until m'. intros DI.
  unfold deflR3.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [exfalso; lia|].
  zs. zstep. eapply KOK. exact DI.
Qed.

(** D6 (wrap any): live gzio's [defl_fing4G], text for text at rt292: [DeflGzTrl.defl_fing3] (flush 0 / 4 / 5, the
    zlib and the gzip trailer) with flush 1, 2, 3 added through [defl_fin_ne4G] *)
Lemma defl_fing4G : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush = 4 -> ds_wrap X = 2 ->
   0 <= ds_pending X /\ ds_pending X + 8 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64
   /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_gztrl X)
   /\ ds_wrap (flush_pending (put_gztrl X)) = 2 /\ 0 <= ds_pending (flush_pending (put_gztrl X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_gztrl X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) = 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  (flush = 4 -> ds_wrap X = 2 -> ds_pending (flush_pending (put_gztrl X)) <> 0 ->
   DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_gztrl X)) (- ds_wrap (flush_pending (put_gztrl X))))) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X.
Proof using All.
  intros Q X HFL RW TRL1 TRL2 KOK KEND K11 K10 K21 K20.
  destruct (Z.eq_dec flush 4) as [F4|F4].
  - exact (defl_fing3G L WS HS LB flush inp rest0 lo r F fc me CTX HTFB Q X ltac:(lia) RW TRL1 TRL2 KOK KEND K11 K10 K21 K20).
  - exact (defl_fin_ne4G Q X HFL F4 (KOK F4)).
Qed.

Lemma defl_blk98g4G : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= flush <= 5 -> cs_avail_in (ds_strm X) = 0 -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_status X < 1000 ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = true -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe44)%Z) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush = 0 -> DKEG3 L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (negb (ds_lookahead X =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (ds_status X =? FINISH_STATE)) = false -> flush <> 0 -> DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xfec)%Z) X) ->
  DKSG3 L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate + 0xe3c)%Z) X.
Proof using All.
  intros Q X HFL AI0 RLA RST KRUN KOK KFIN. unfold DKSG3. intros until m'. intros DI.
  pose proof DI as DI0. destruct DI as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA.
  unfold deflR3. unfold Z_NO_FLUSH, FINISH_STATE in *.
  assert (RSTs : - 2^31 <= ds_status X < 2^31) by lia.
  zs. zstep. if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  - replace (ds_lookahead X =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb orb] in *.
    zstep. if_cases KF0; zify_cond KF0; rewrite ?unsigned_lit in KF0 by lia.
    + assert (F0 : flush = 0) by lia. replace (flush =? 0) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb andb] in *.
      zs. zstep. unfold DKEG3 in KOK. eapply (KOK eq_refl F0). exact DI0.
    + assert (F4 : flush <> 0) by lia. replace (flush =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb andb] in *.
      zs. zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
      * replace (ds_status X =? 666) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in *.
        unfold DKSG3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
      * replace (ds_status X =? 666) with true in * by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in *.
        zstep. unfold DKSG3, deflR3 in KFIN. eapply (KFIN eq_refl F4). exact DI0.
  - replace (ds_lookahead X =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia). cbn [negb orb] in *.
    unfold DKSG3, deflR3 in KRUN. eapply (KRUN eq_refl). exact DI0.
Qed.
End ARMS4.
