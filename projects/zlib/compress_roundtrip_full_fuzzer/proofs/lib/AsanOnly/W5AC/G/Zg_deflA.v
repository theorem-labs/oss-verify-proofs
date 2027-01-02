(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* unit-d            wrap: cut_slowG takes and passes - 2 <= ds_wrap X <= 2 (deflate_slow_cpsG        ); source md5                                  *)
(* unit-d            a14 deflate top 1.4: frame 336, call_fpG generic in the callee-saved registers, the 1.4 call posts (fast / slow / stored / memcpy / flush_pending), deflate_stored's return         (the stage had left 1.3.1        ); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_deflA.v md5                                  *)
(* w5a-carry (            ): A/Zg_deflA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 2a5eaff2599c4f4096a9a86a956d5f2d *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path
  Core.P.Zg_defl_path Core.P.Z_flushpend ubsan_halts.W5U.U.Z_slow_model Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model
  Core.P.Zg_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflSafeL0
  ubsan_halts.Z.DeflateTaintStored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_entryA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_pendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_pend2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdr2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdr3A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_finA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_slowA_ledger.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg := P.Zg_defl_path.body_pathg.
Notation blocks_pathg := P.Zg_defl_path.blocks_pathg.
Notation dblk := P.Zg_defl_path.dblk.
Notation fin_path := P.Z_defl_path.fin_path.
Notation ole := P.Z_defl_path.ole.
Notation blk_cond := P.Z_defl_path.blk_cond.

Lemma zhdr_lbsg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_lit_bufsize (zhdr_st X) = ds_lit_bufsize X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma zhdr_avail_outg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> cs_avail_out (ds_strm (zhdr_st X)) = cs_avail_out (ds_strm X).
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma put_adler_lbs : forall X, ds_lit_bufsize (put_adler X) = ds_lit_bufsize X.
Proof. intros X. reflexivity. Qed.

Lemma put_adler_strm : forall X, ds_strm (put_adler X) = ds_strm X.
Proof. intros X. reflexivity. Qed.

Lemma sym_end_flush_pending : forall s, ds_sym_end (flush_pending s) = ds_sym_end s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & _ & _ & _ & (_ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma sym_end_zhdrg : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> ds_sym_end (zhdr_st X) = ds_sym_end X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); reflexivity. Qed.

Lemma lookahead_flush_pending : forall s, ds_lookahead (flush_pending s) = ds_lookahead s.
Proof.
  intros s. destruct (RefDeflSafeL0.SF_fields s (flush_pending s) (DeflateTaintStored.SF_flush_pending s)) as (_ & (_ & _ & _ & _ & _ & _ & E & _) & _). exact E.
Qed.
Lemma avail_in_flush_pending : forall s, cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s).
Proof.
  intros s. pose proof (flush_pending_eq s) as E. cbv zeta in E. rewrite E. clear E.
  destruct (fp_len (tr_flush_bits s) =? 0).
  - rewrite ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm'. reflexivity.
  - unfold fp_tail. cbv zeta. destruct (_ =? 0); cbn [ds_strm set_strm set_pending set_pending_out cs_avail_in cset_total_out cset_avail_out cs_emit cset_out_rev];
      rewrite ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm'; reflexivity.
Qed.
(* W along deflate()'s prefix and suffix: set_last_flush, flush_pending, the zlib header, the trailer and err_return
   change none of its four parts *)
Lemma W_set_last_flush : forall s f, za_W (set_last_flush s f) = za_W s.
Proof. intros s f. apply za_W_same; reflexivity. Qed.
Lemma W_set_status : forall s v, za_W (set_status s v) = za_W s.
Proof. intros s v. apply za_W_same; reflexivity. Qed.
Lemma W_set_wrap : forall s v, za_W (set_wrap s v) = za_W s.
Proof. intros s v. apply za_W_same; reflexivity. Qed.
Lemma W_put_adler : forall s, za_W (put_adler s) = za_W s.
Proof. intros s. apply za_W_same; reflexivity. Qed.
Lemma W_err_return : forall s e, za_W (fst (err_return s e)) = za_W s.
Proof. intros s e. apply za_W_same; reflexivity. Qed.
Lemma W_zhdr : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> za_W (zhdr_st X) = za_W X.
Proof. intros X WB SG. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); apply za_W_same; reflexivity. Qed.

(* the nonnegative parts of W that the strategies' statements take *)
Definition WN (X : deflate_state) : Prop := 0 <= ds_sym_next X /\ 0 <= ds_match_available X.
Lemma WN_set_last_flush : forall s f, WN s -> WN (set_last_flush s f).
Proof. intros s f H. exact H. Qed.
Lemma WN_flush_pending : forall s, WN s -> WN (flush_pending s).
Proof. intros s [H1 H2]. destruct (SNMA_flush_pending s) as [E1 E2]. split; [rewrite E1; exact H1| rewrite E2; exact H2]. Qed.
Lemma WN_zhdr : forall X, ds_w_bits X = 15 -> 0 <= ds_strategy X <= 1 -> WN X -> WN (zhdr_st X).
Proof. intros X WB SG H. rewrite (zhdr_eqg X WB SG). cbv zeta. destruct (ds_strstart X =? 0); exact H. Qed.

(* deflate()'s forced flag (Zg_defl_ifaceA.defl_forced_core) along deflate_core's path to deflate_blocks *)
Lemma dsc_false : forall d, ds_status d = 42 \/ ds_status d = 113 \/ ds_status d = 666 -> deflateStateCheck d = false.
Proof. intros d [E|[E|E]]; unfold deflateStateCheck; rewrite E; reflexivity. Qed.

Lemma dfc_entry : forall d flush, deflateStateCheck d = false -> 0 <= flush <= 5 -> ~ (ds_status d = 666 /\ flush <> 4) ->
  cs_avail_out (ds_strm d) <> 0 ->
  defl_forced_core d flush = (let '(s2, r) := P.Z_defl_path.dc_pend d flush in match r with Some _ => 0 | None => fc_body s2 flush end).
Proof.
  intros d flush DS HF NE AO. unfold defl_forced_core. rewrite DS.
  assert (E1 : (Z_BLOCK <? flush) = false) by (apply Z.ltb_ge; unfold Z_BLOCK; lia).
  assert (E2 : (flush <? 0) = false) by (apply Z.ltb_ge; lia).
  assert (E3 : ((ds_status d =? FINISH_STATE) && negb (flush =? Z_FINISH)) = false).
  { unfold FINISH_STATE, Z_FINISH. destruct (Z.eqb_spec (ds_status d) 666); destruct (Z.eqb_spec flush 4); cbn [andb negb]; try reflexivity.
    exfalso. apply NE. split; assumption. }
  assert (E4 : (cs_avail_out (ds_strm d) =? 0) = false) by (apply Z.eqb_neq; exact AO).
  rewrite E1, E2, E3, E4. reflexivity.
Qed.

Lemma dc_pend_s2 : forall d flush, ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 ->
  P.Z_defl_path.dc_pend d flush = (flush_pending (set_last_flush d flush), None).
Proof.
  intros d flush P AO. unfold P.Z_defl_path.dc_pend. cbv zeta.
  replace (ds_pending (set_last_flush d flush) =? 0) with false by (symmetry; apply Z.eqb_neq; exact P). cbn [negb].
  replace (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AO).
  reflexivity.
Qed.

Lemma dc_pend_s1 : forall d flush, ds_pending d = 0 -> ~ rank_err d flush ->
  P.Z_defl_path.dc_pend d flush = (set_last_flush d flush, None).
Proof.
  intros d flush P NR. unfold P.Z_defl_path.dc_pend. cbv zeta.
  replace (ds_pending (set_last_flush d flush) =? 0) with true by (symmetry; apply Z.eqb_eq; exact P). cbn [negb].
  replace (cs_avail_in (ds_strm (set_last_flush d flush)) =? 0) with (cs_avail_in (ds_strm d) =? 0) by reflexivity.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm d)) 0) as [A|A]; [| reflexivity].
  destruct (Z.leb_spec (RANK flush) (RANK (ds_last_flush d))) as [R|R]; [| reflexivity].
  destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [reflexivity|].
  exfalso. apply NR. split; [exact A| split; assumption].
Qed.

Lemma dzh_eq : forall X, deflate_zlib_header X =
  (let s := flush_pending (zhdr_st X) in if negb (ds_pending s =? 0) then (set_last_flush s (-1), Some Z_OK) else (s, None)).
Proof. intros X. reflexivity. Qed.

Lemma fcb_113 : forall X flush, ds_status X = 113 -> fc_body X flush = fc_blocks X flush.
Proof.
  intros X flush ST.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = false) by (rewrite ST; reflexivity).
  unfold fc_body. rewrite E1, E2. cbn [andb]. unfold fc_hdr. rewrite E2. cbv beta iota. unfold fc_gz. rewrite E3. reflexivity.
Qed.

Lemma fcb_666 : forall X flush, ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> fc_body X flush = fc_blocks X flush.
Proof.
  intros X flush ST A0.
  assert (E1 : (ds_status X =? FINISH_STATE) = true) by (rewrite ST; reflexivity).
  assert (E0 : (cs_avail_in (ds_strm X) =? 0) = true) by (rewrite A0; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = false) by (rewrite ST; reflexivity).
  assert (E3 : (ds_status X =? GZIP_STATE) = false) by (rewrite ST; reflexivity).
  unfold fc_body. rewrite E1, E0, E2. cbn [andb negb]. unfold fc_hdr. rewrite E2. cbv beta iota. unfold fc_gz. rewrite E3. reflexivity.
Qed.

Lemma fcb_42 : forall X flush, ds_status X = 42 -> ds_wrap X = 1 -> ds_pending (flush_pending (zhdr_st X)) = 0 ->
  ds_status (flush_pending (zhdr_st X)) = 113 -> fc_body X flush = fc_blocks (flush_pending (zhdr_st X)) flush.
Proof.
  intros X flush ST W1 P0 S5.
  assert (E1 : (ds_status X =? FINISH_STATE) = false) by (rewrite ST; reflexivity).
  assert (E2 : (ds_status X =? INIT_STATE) = true) by (rewrite ST; reflexivity).
  assert (E3 : (ds_wrap X =? 0) = false) by (rewrite W1; reflexivity).
  assert (E4 : (ds_pending (flush_pending (zhdr_st X)) =? 0) = true) by (rewrite P0; reflexivity).
  assert (E5 : (ds_status (flush_pending (zhdr_st X)) =? GZIP_STATE) = false) by (rewrite S5; reflexivity).
  unfold fc_body. rewrite E1, E2, E3. cbn [andb]. unfold fc_hdr. rewrite E2. cbv beta iota.
  rewrite dzh_eq. cbv zeta. rewrite E4. cbn [negb]. cbv beta iota. unfold fc_gz. rewrite E5. reflexivity.
Qed.

Lemma fcbl_true : forall X flush, P.Z_defl_path.blk_cond X flush = true -> fc_blocks X flush = strat_forced X flush.
Proof. intros X flush H. unfold fc_blocks. rewrite H. reflexivity. Qed.

Lemma sf_stored : forall X flush, ds_level X = 0 -> strat_forced X flush = 0.
Proof. intros X flush L. unfold strat_forced. rewrite L. reflexivity. Qed.

Lemma sf_fast : forall X flush, 1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  strat_forced X flush = fast_forced X flush.
Proof.
  intros X flush L S2 S3. unfold strat_forced.
  replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma sf_slow : forall X flush, 4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
  strat_forced X flush = slow_forced X flush.
Proof.
  intros X flush L S2 S3. unfold strat_forced.
  replace (ds_level X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (ds_strategy X =? Z_HUFFMAN_ONLY) with false by (symmetry; apply Z.eqb_neq; exact S2).
  replace (ds_strategy X =? Z_RLE) with false by (symmetry; apply Z.eqb_neq; exact S3).
  replace (ds_level X <=? 3) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma sf_range : forall s flush, 0 <= strat_forced s flush <= 1.
Proof.
  intros s flush. unfold strat_forced.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; first [lia| apply loop_forced_range].
Qed.

Lemma fcb_range : forall s flush, 0 <= fc_blocks s flush <= 1.
Proof. intros s flush. unfold fc_blocks. destruct (P.Z_defl_path.blk_cond s flush); [apply sf_range| lia]. Qed.

Lemma fcgz_range : forall s flush, 0 <= fc_gz s flush <= 1.
Proof.
  intros s flush. unfold fc_gz. destruct (ds_status s =? GZIP_STATE); [destruct (deflate_gzip_header s) as [s' [rc|]]|];
    cbv beta iota; first [lia| apply fcb_range].
Qed.

Lemma fchdr_range : forall s flush, 0 <= fc_hdr s flush <= 1.
Proof.
  intros s flush. unfold fc_hdr. destruct (ds_status s =? INIT_STATE); [destruct (deflate_zlib_header s) as [s' [rc|]]|];
    cbv beta iota; first [lia| apply fcgz_range].
Qed.

Lemma fcbody_range : forall s flush, 0 <= fc_body s flush <= 1.
Proof. intros s flush. unfold fc_body. destruct (_ && _); [lia| apply fchdr_range]. Qed.

Lemma dfc_range : forall d flush, 0 <= defl_forced_core d flush <= 1.
Proof.
  intros d flush. unfold defl_forced_core.
  destruct (_ || _ || _); [lia|]. destruct (_ && _); [lia|]. destruct (_ =? 0); [lia|].
  destruct (P.Z_defl_path.dc_pend d flush) as [s2 [rc|]]; cbv beta iota; [lia| apply fcbody_range].
Qed.

(* the credit a strategy call needs, and what it leaves, inside deflate()'s W budget *)
Lemma pre_fits : forall {LB} B BW FO c X fo, (LB - 1) * c + 3 * za_W X <= BW -> fo <= FO ->
  BW + 3 * (LB - 1) * FO <= (LB - 1) * B -> ds_lit_bufsize X = LB -> 2 <= LB -> c + za_wpre X fo <= B.
Proof.
  intros LB B BW FO c X fo H1 H2 H3 E HL. unfold za_wpre. rewrite E.
  pose proof (Z.mul_div_le (3 * za_W X + 3 * (LB - 1) * fo + (LB - 2)) (LB - 1) ltac:(lia)). nia.
Qed.

Lemma post_fits : forall {LB} BW FO c X X1 fo p, (LB - 1) * c + 3 * za_W X <= BW -> fo <= FO ->
  ds_lit_bufsize X = LB -> 2 <= LB ->
  (LB - 1) * (c + Z.min (za_wpost X X1 fo) p) + 3 * za_W X1 <= BW + 3 * (LB - 1) * FO.
Proof.
  intros LB BW FO c X X1 fo p H1 H2 E HL. pose proof (Z.le_min_l (za_wpost X X1 fo) p) as M. unfold za_wpost in *.
  rewrite E in M.
  pose proof (Z.mul_div_le (3 * (za_W X - za_W X1) + 3 * (LB - 1) * fo) (LB - 1) ltac:(lia)). nia.
Qed.

Lemma room_of_ole' : forall (R : deflate_state * Z) (rest0 : list byte) X,
  (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat -> ole R X -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.
Proof. intros R rest0 X RM [OL _]. apply box. lia. Qed.

Section ASMG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.

Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps asegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt asegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtK RT AF Σ PMc POST ms MST W). Qed.

Lemma HFL05 : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

(* unit-d 1.4: generic in every callee-saved register, so each call site (hdrA        , finA        , blocksA        )
   instantiates it with what the 1.4 code holds there. *)
Lemma call_fpG : forall Σ c X (ra : Z) (x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j0 j128 j136 j152 : list byte) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DI Σ c X (spF L flush j0 j128 j136 j152) m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) (spF L flush j0 j128 j136 j152) m' ->
     cps asegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 x8 x9 v b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22
                                            x23 x24 x25 x26 x27 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom asegs)))) POST) ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22
                                         x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)))) POST.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 t3 t4 t5 t6 F fc m L wsG hsG lbG X rest0 (zlength inp) lo FDO MST eq_refl TP).
  - exact DR.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
  - unfold ZA_FP_COST. lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact FPOK.
  - rewrite LBS. lia.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
    pose proof (dinvG_call (ALLOC := ALLOC) RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _
      DI0 eq_refl RA
                  ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - GRw GRh GRl GRwa GRha GRla H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma cut_fpG : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFPG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X (symaddr (Symbols.Asan.s_deflate + 0x7b4)%Z) y8 y9 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y23 y24 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma cut_fp2G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP2G. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X (symaddr (Symbols.Asan.s_deflate + 0x2b38)%Z) (wz (gsh (dl_As L + 48))) y9 (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma cut_fp3G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP3G. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X (symaddr (Symbols.Asan.s_deflate + 0x278c)%Z) y8 y9 (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L))
           F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 j136 j152 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y8 y9 v b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m' DI1).
Qed.

Lemma blkW_out : forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside (slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r) + -336)) x.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. unfold deflA_W, slow_W in Hx. unfold slow_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & Hrest). split; [clear - GRw GRh GRl GRwa GRha GRla H1; lia| exact Hrest].
Qed.
Lemma blkW_frame : forall x, bv_unsigned (r_sp r) + -336 <= x < bv_unsigned (r_sp r) -> outside (slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r) + -336)) x.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO.
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold slow_W. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bw Bp Bh Bb BS IOo. repeat split; lia.
Qed.

Lemma cut_slowG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> slow_safe X flush ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG -> ds_sym_end X = (lbG - 1) * 3 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow X flush)))) <= length rest0)%nat -> c + ZA_SLOW_COSTG X flush <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* [14] wrap's range, for deflate_slow_cpsG's last premise (                  ) *)
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush))
                (CK Σ') (fst (deflate_slow X flush)) (snd (deflate_slow X flush))) ->
  DKSLG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SAFE WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC WRP KR. unfold DKSLG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HSLOW Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_SLOW) y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_SLOW_STACK, RT_STACK. lia.
  - lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SAFE.
  - exact HFL05.
  - exact WS.
  - exact HS.
  - exact LBS.
  - exact SYE.
  - exact SN0.
  - exact MA0.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact WRP.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) in Hc1' by lia.
    pose proof (dinvG_call (ALLOC := ALLOC) RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush))
                  X _ m m1 (fst (deflate_slow X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz (symaddr (Symbols.Asan.s_deflate + 0x2200)%Z)) u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_stoG : forall Σ c X,
  P.Z_defl_iface.din_tie inp X -> st_entry X ->
  ds_w_size X = wsG -> ds_lit_bufsize X = lbG -> ds_pending_buf_size X = 4 * lbG ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (fst (deflate_stored X flush)) (snd (deflate_stored X flush))) ->
  DKSTG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SEN WS LBS PBS RAI RAO ROOM HC KR. unfold DKSTG. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HSTO Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x2194)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           (wz SHB) y19 y20 (wz (dl_As L + 76)) y22 y23 y24 y25 (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
           FDO MST eq_refl eq_refl TP).
  - exact DR.
  - exact (defl_dinG RT Σ0 L flush inp rest0 lo r me CTX m PR).
  - exact TIE.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_STO_STACK, RT_STACK. lia.
  - unfold ZA_STO_COST. lia.
  - rewrite EU. unfold dlay_belowAG in BEL |- *. lia.
  - eapply dio_sepAG_lower; [| exact IO]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - eapply ino_same; [exact ZS| | exact INC]. first [rewrite EU; lia| rewrite EU'; lia| lia].
  - rewrite LVe. exact OUC.
  - exact SEN.
  - exact HFL05.
  - exact WS.
  - exact LBS.
  - exact PBS.
  - exact RAI.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x2194)%Z)) in Hc1' by lia.
    pose proof (dinvG_call (ALLOC := ALLOC) RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c ZA_STO_COST X _ m m1 (fst
      (deflate_stored X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    unfold ZA_STO_COST in DI2. rewrite Z.add_0_r in DI2.
    pose proof (defl_storedretG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y8 y9 b1 b2 b3 b4 b5 b6 b7 y19 y20 y22 y23 y24 y25 u3 u4 u5 u6 j0 j128 j136 j152 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_mcpyG : forall Σ c d (X1 : deflate_state) (flen : Z),
  X1 = tr_flush_bits (set_last_flush d flush) -> flen = fp_len X1 -> 0 < flen ->
  fp_ok (set_last_flush d flush) -> ds_lit_bufsize d = lbG -> 0 <= cs_avail_out (ds_strm d) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK Σ) (wz 0) (set_last_flush (flush_pending (set_last_flush d flush)) (-1))) ->
  (cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) (flush_pending (set_last_flush d flush))) ->
  DKMG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X1 flen.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c d X1 flen EX1 Eflen FP FPOK LBS RAO ROOM KLF KB. unfold DKMG. intros F fc. intros until m1. intros DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk. unfold pendM_stG in Hc.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof ENV as [ART1 MI1 ST1 LOWf TOPf ALf SP0f LVf HOME ZSH1 FRSf LIB1].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  pose proof (shome_range RT AF Σ m1 _ _ ART1 HOME) as (FR0 & FRr1).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  set (sp := bv_unsigned (r_sp r)) in *.

  remember (set_last_flush d flush) as s1 eqn:Es1.
  assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
  pose proof (ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm' s1) as ES. rewrite <- EX1 in ES. rewrite ESS in ES.
    rewrite ES in Hc.
  assert (EF : flush_pending s1 = fp_tail X1 flen).
  { pose proof (flush_pending_eq s1) as E. cbv zeta in E. rewrite <- EX1, <- Eflen in E. rewrite E.
    replace (flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  pose proof FPOK as [BI FPK]. assert (LBS1 : ds_lit_bufsize s1 = lbG) by (rewrite Es1; exact LBS).
  rewrite LBS1 in BI, FPK. try rewrite (Z.mul_comm lbG 4) in BI. try rewrite (Z.mul_comm lbG 4) in FPK. cbv zeta in FPK. rewrite <- ?EX1 in FPK. rewrite <- ?Eflen in FPK.
  destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  assert (FL : 0 <= flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending X1).
  { rewrite Eflen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending X1)); lia. }

  pose proof DR as [ZSg DST1]. destruct ZSg as (zp1 & zp2 & zp3 & zresv & ZS1). rewrite ES in ZS1.
  destruct (stg_A _ _ _ _ _ _ _ _ _ DST1) as (h1 & h2 & h3 & h4 & h5 & GA1).
  set (kk := length (cs_out_rev (ds_strm d))) in *.
  set (sl := arr_slice (ds_pending_buf X1) (ds_pending_out X1) flen).
  pose proof (stg_pend _ _ _ _ _ _ _ _ _ DST1) as Gpend. unfold dpendGs in Gpend.
  pose proof (u8arr_sub_bytes asegs m1 (dl_Ab L) _ (Z.to_nat (ds_pending_out X1)) (Z.to_nat flen) Gpend ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia. fold sl in SRC. fold (zb8 sl) in SRC.
  assert (LBSl : length (zb8 sl) = Z.to_nat flen) by (unfold zb8; rewrite length_map; subst sl; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 sl)) = flen) by (rewrite LBSl; lia).
  unfold dout in DOUT. rewrite ES in DOUT.
  assert (OL0 : (kk <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite EF in RM. unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending X1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  assert (KL : (kk + Z.to_nat flen <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite EF in RM. unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending X1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev, P.Z_dkit.arr_slice_length' in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  destruct (u8arr_split3 asegs m1 (dl_NO L) _ kk (Z.to_nat flen) DOUT ltac:(rewrite OL; exact KL)) as (O1 & _ & O3).
  pose proof (proj2 DOUT) as WR1. rewrite OL in WR1.
  assert (NE : rest0 <> []) by (intros E; rewrite E in KL; cbn in KL; lia).
  destruct OUC as [E|(p & pk & INp & P1 & P2)]; [exact (False_ind _ (NE E))|]. rewrite <- LVe in INp.
  pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo.
  unfold apart, sh_apart in SEPob, SEPos, SEPoS, SEPzo.
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  apply (MCPY Σ PMc (wz (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) fbw (r_gp r) (r_tp r) y5 y6 y7 y8 (wz flen)
           (wz (dl_NO L + Z.of_nat kk)) (wz (dl_Ab L + ds_pending_out X1)) (wz flen) (wz (dl_S L)) y14 y15 y16 y17
           (wz SHB) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40))
           (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31 F fc m1
           (dl_NO L + Z.of_nat kk) (dl_Ab L + ds_pending_out X1) (zb8 sl) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - lia.
  - lia.
  - lia.
  - exact SRC.
  - rewrite LBZ. exact (checked_src_live RT AF Σ m1 fbw lo (dl_Ab L) (4 * lbG) (dl_Ab L + ds_pending_out X1) flen ART1 INb ltac:(lia) ltac:(lia) LOWf).
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m1 fbw p pk (dl_NO L + Z.of_nat kk) flen ART1 INp ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. lia.
  - exact ART1.
  - exact MI1.
  - unfold call_ok. rewrite EU. split; [exact ST1|]. split; [exact LOWf|]. unfold RT_STACK, USTACK_TOP. split; [lia|]. split; [lia| exact ALf].
  - exact Hc.
  - intros c3 Hc3. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS3 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2) & Hc3'). clear Hc3.
    destruct RS3 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & ->).
    rewrite EU in ST2, PRES2. rewrite LBZ in PRES2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) in Hc3' by lia.
    set (dd := dl_NO L + Z.of_nat kk) in *.
    assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (sp + -336) x /\ ~ (dd <= x < dd + flen)) (bv_unsigned a) -> m2 a = m1 a)
      by (intros a [H1 H2]; exact (PRES2 a H1 H2)).
    assert (FR2 : rw_cells asegs m2 (sp + -336) (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208 ++ deflA_saved r)).
    { apply (rw_cells_agree asegs m1 m2 _ _ FR). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold spP, deflA_saved. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold spP, deflA_saved in Hx. cbn [cells_size csize Nat.add app] in Hx. split; [left; unfold USTACK_TOP in *; lia| lia]. }
    assert (ZS2 : rw_cells asegs m2 (dl_S L) (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv)).
    { apply (rw_cells_agree asegs m1 m2 _ _ ZS1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app]. lia.
      - intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app] in Hx.
        split; [home_ac| lia]. }
    assert (GA2 : rw_cells asegs m2 (dl_As L) (dsA_cells L X1 h1 h2 h3 h4 h5)).
    { apply (rw_cells_agree asegs m1 m2 _ _ GA1). apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| |].
      - unfold dsA_cells. cbn [cells_size csize Nat.add]. lia.
      - intros x Hx. unfold dsA_cells in Hx. cbn [cells_size csize Nat.add] in Hx.
        split; [right; right; left; exists (dl_As L), 5968; split; [exact INs| lia]| lia]. }
    assert (DST2 : DSTAGs haG asegs m2 L X1 wsG hsG lbG).
    { apply (DSTAGs_agree haG asegs m1 m2 L X1 DST1). apply (ag_blocksAGs_of_pw haG _ m1 m2 L LAY PW).
      intros x Hx. destruct (in_dchunksAG L wsG hsG lbG x Hx) as (q & qn & INq & Rq). split.
      - right; right; left. exists q, qn. split; [apply LVf; exact INq| exact Rq].
      - pose proof (iog_ow _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_op _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_oh _ _ _ _ _ _ _ _ _ IO) as S3.
        unfold apart in S1, S2, S3. unfold in_dblocksAG in Hx. lia. }
    assert (O1' : u8arr asegs m2 (dl_NO L) (firstn kk (outv rest0 (ds_strm d)))).
    { apply (u8arr_agree asegs m1 m2 _ _ O1). rewrite length_firstn, OL, Nat.min_l by lia.
      apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
    assert (O3' : u8arr asegs m2 (dd + flen) (skipn (kk + Z.to_nat flen) (outv rest0 (ds_strm d)))).
    { replace (dd + flen) with (dl_NO L + Z.of_nat kk + Z.of_nat (Z.to_nat flen)) by lia.
      apply (u8arr_agree asegs m1 m2 _ _ O3). rewrite length_skipn, OL.
      apply (agree_iv_of_pw _ m1 m2 _ _ PW); [lia| lia|]. intros x Hx. split; [right; right; left; exists p, pk; split; [exact INp| lia]| lia]. }
    assert (NEW : u8arr asegs m2 dd (zb8 sl)).
    { split; [exact BS2|]. rewrite LBZ. apply (wr_at_transport asegs m1 m2); [| exact WM2].
      apply (wr_at_sub m1 (dl_NO L) (Z.of_nat (length rest0))); [exact WR1| lia| lia| lia]. }
    assert (OUT2 : dout asegs m2 L rest0 (cs_emit (ds_strm d) sl)).
    { unfold dout. rewrite outv_emit by (subst sl kk; rewrite P.Z_dkit.arr_slice_length'; exact KL).
      apply u8arr_app. split; [exact O1'|]. rewrite length_firstn, OL, Nat.min_l by lia.
      apply u8arr_app. split; [exact NEW|]. rewrite LBZ. subst sl. rewrite P.Z_dkit.arr_slice_length'. exact O3'. }
    clear O1 O3 O1' O3' NEW WR1.

    assert (ENV2 : denvAG RT Σ m2 L wsG hsG lbG (sp + -336) lo).
    { apply (denvAG_icpt RT AF Σ m1 m2 L (sp + -336) lo dd flen ENV ltac:(lia) (conj ART2 (conj MI2 (conj WM2 ST2))) PRES2).
      - intros x Hx. pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. lia.
      - intros x Hx. pose proof (deflG_W_lib RT Σ0 L flush inp rest0 lo r me CTX x Hx) as Ho. unfold deflA_W, slow_W in Ho. cbn [outside] in Ho.
        destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - GRw GRh GRl GRwa GRha GRla HNO KL FP. lia. }
    assert (PR2 : rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp (deflA_W L wsG hsG lbG rest0 lo r) me m2).
    { intros a Ha Ho. rewrite (PRES2 a); [exact (PR a Ha Ho)| |].
      - rewrite LVe, FRe. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp); [exact Ha| auto| auto| lia].
      - unfold deflA_W, slow_W in Ho. cbn [outside] in Ho. destruct Ho as (_ & _ & _ & _ & _ & _ & _ & HNO & _). clear - GRw GRh GRl GRwa GRha GRla HNO KL FP. lia. }
    subst s1.
    pose proof (defl_pend2G (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ c (CK Σ) d X1 flen sl F3 fc
                  u0 u1 u2 y8 (wz dd) b1 b2 b3 b4 b5 b6 b7 y23 u3 u4 u5 u6 j0 j120 j128 j136 j144 j152 j192 j200 j208 m2 zp1 zp2 zp3 zresv h1 h2 h3 h4 h5
                  EX1 Eflen FP eq_refl FPOK LBS RAO MI2 ENV2 PR2 (wmono_trans _ _ _ _ WM0 WM2) ZS FR2 ZS2 GA2 DST2 OUT2
                  ltac:(apply box; exact ROOM) KLF KB) as W.
    exact (cps_of_evtK RT AF Σ PMc POST _ MST W T c3 Hc3' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

End DEFLG.
