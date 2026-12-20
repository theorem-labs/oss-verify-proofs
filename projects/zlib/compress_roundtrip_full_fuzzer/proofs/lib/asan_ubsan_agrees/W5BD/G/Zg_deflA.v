(* W5BD clone (                         ,                       ): W5BR/G/Zg_deflA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_deflA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_deflA.v from live:BOBB/Zg_deflA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 601b4c8ff379b650ec1954e1ed2de388 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_flushpend.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_defl_hdr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSlow6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeL0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateTaintStored.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_armsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_entryA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pendA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_hdrA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_pshortA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_hdr2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_blocksA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_finA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation body_pathg := W5B.BOBB.Zg_defl_path.body_pathg.
Notation blocks_pathg := W5B.BOBB.Zg_defl_path.blocks_pathg.
Notation dblk := W5B.BOBB.Zg_defl_path.dblk.
Notation fin_path := W5B.BOBB.Z_defl_path.fin_path.
Notation ole := W5B.BOBB.Z_defl_path.ole.
Notation blk_cond := W5B.BOBB.Z_defl_path.blk_cond.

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
  - rewrite P.Z_slow_model.tr_flush_bits_strm'. reflexivity.
  - unfold fp_tail. cbv zeta. destruct (_ =? 0); cbn [ds_strm set_strm set_pending set_pending_out cs_avail_in cset_total_out cset_avail_out cs_emit cset_out_rev];
      rewrite P.Z_slow_model.tr_flush_bits_strm'; reflexivity.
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

Lemma fp_avail_out : forall s, 0 <= cs_avail_out (ds_strm s) ->
  0 <= cs_avail_out (ds_strm (flush_pending s)) <= cs_avail_out (ds_strm s).
Proof.
  intros s RA. rewrite flush_pending_eq. cbv zeta. pose proof (P.Z_slow_model.tr_flush_bits_strm' s) as ES.
  assert (EL : 0 <= fp_len (tr_flush_bits s) <= cs_avail_out (ds_strm s)).
  { unfold fp_len. rewrite ES. pose proof (wrap32_range (ds_pending (tr_flush_bits s))).
    destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (wrap32 (ds_pending (tr_flush_bits s)))); lia. }
  destruct (fp_len (tr_flush_bits s) =? 0); [rewrite ES; lia|].
  unfold fp_tail. cbv zeta.
  assert (EA : forall c l v w, cs_avail_out (cset_total_out (cset_avail_out (cs_emit c l) v) w) = v) by (intros [] l v w; reflexivity).
  destruct (_ - _ =? 0); dsred; rewrite ?EA, ?ES; lia.
Qed.

Section ASMG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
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
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).

Definition CK (Σ : rts RT) : machine_state -> Prop := fun ms => cps bosegs (ASTA RT Σ PMc (eq ms)) POST.

Lemma CK_evt : forall Σ ms, evt bosegs (CK Σ) ms -> CK Σ ms.
Proof. intros Σ ms W. unfold CK. exact (cps_of_evtK RT AF Σ PMc POST ms MST W). Qed.

Lemma HFL05 : 0 <= flush <= 5.
Proof. pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL. lia. Qed.

Lemma call_fpG : forall Σ c X (ra : Z) (x9 x18 x20 x22 x23 x24 x25 x26 x27 : word) (spc : list cell) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) spc m' ->
     cps bosegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L + 40)) x9 v b1 b2 b3 b4 b5 b6 b7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                            x23 x24 x25 x26 x27 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bosegs)))) POST) ->
  cps bosegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                         x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bosegs)))) POST.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 SZ K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22 x23 x24 x25 x26 x27
           t3 t4 t5 t6 F fc m L wsG hsG lbG X rest0 (zlength inp) lo FDO MST eq_refl TP).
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
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _ DI0 SZ RA
                  ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - GRw GRh GRl GRwa GRha GRla H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma cut_p1G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', cs_avail_out (ds_strm (flush_pending X)) <> 0 -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  (forall Σ', cs_avail_out (ds_strm (flush_pending X)) = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ' c (CK Σ') (wz 0) (set_last_flush (flush_pending X) (-1))) ->
  DKP1G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KB KLF. unfold DKP1G. intros F fc. intros until j128. intros m1 DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8a85c y9 y18 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spP L flush j0 j88 j128) F fc
           y5 y6 y7 (wz flush) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m1 ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  pose proof (fp_avail_out X ltac:(lia)) as RAO2.
  apply (defl_pend2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ' c (CK Σ') (flush_pending X) F' fc' (wz 0x8a85c) u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j88 j128 m' DI1 ltac:(lia)).
  - intros AN. exact (KB Σ' AN).
  - intros A0. exact (KLF Σ' A0).
Qed.

Lemma cut_fpG : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFPG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8ac44 y9 y18 y20 y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma cut_fp2G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP2G. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8d1f8 y9 (wz (dl_As L + 48)) y20 y22 (wz (gsh (dl_As L + 48))) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma cut_fp3G : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFR3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (flush_pending X)) ->
  DKFP3G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFP3G. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG Σ c X 0x8cd78 y9 y18 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17
           y28 y29 y30 y31 m ltac:(lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply CK_evt.
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.

Lemma blkW_out : forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside (slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r) + -256)) x.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. unfold deflA_W, slow_W in Hx. unfold slow_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & Hrest). split; [clear - GRw GRh GRl GRwa GRha GRla H1; lia| exact Hrest].
Qed.
Lemma blkW_frame : forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside (slow_W L wsG hsG lbG rest0 lo (bv_unsigned (r_sp r) + -256)) x.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO.
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold slow_W. cbn [outside]. clear - GRw GRh GRl GRwa GRha GRla Hx LO Bs Bw Bp Bh Bb BS IOo. repeat split; lia.
Qed.

Lemma cut_slowG : forall Σ c X,
  din_tie inp X -> slow_safe X flush -> sbs_ok (lz_fuel X) X flush -> slow_fe X flush ->
  ds_w_size X = wsG -> ds_hash_size X = hsG -> ds_lit_bufsize X = lbG -> ds_sym_end X = (lbG - 1) * 3 ->
  0 <= ds_sym_next X -> 0 <= ds_match_available X ->
  0 <= cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_slow X flush)))) <= length rest0)%nat -> c + ZA_SLOW_COSTG X flush <= B ->
  - 2 <= ds_wrap X <= 2 ->  (* [14]         B port of unit-d's ASan          wrap's range, for deflate_slow_cpsG's last premise *)
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ'
                (c + Z.min (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush))
                (CK Σ') (fst (deflate_slow X flush)) (snd (deflate_slow X flush))) ->
  DKSLG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SAFE SBS SFE WS HS LBS SYE SN0 MA0 RAI RAO ROOM HC WRP KR. unfold DKSLG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HSLOW Σ PMc (wz 0x8cb5c) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) (wz ZA_DEFLATE_SLOW) y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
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
  - exact SBS.
  - exact SFE.
  - exact WRP.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & Returned) & Hc1'). clear Hc1.
    ReturnFrame.shadow_return Returned.
    destruct Returned as (RA & PRES & EV & Block).
    unfold ReturnFrame.status in EV. subst v.
    ReturnFrame.read_block Block. destruct Block as [DR1 DOUT1].
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8cb5c) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c
                  (Z.min (za_wpost X (fst (deflate_slow X flush)) (slow_forced X flush)) (ZA_SLOW_COSTG X flush))
                  X _ m m1 (fst (deflate_slow X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    pose proof (KR Σ' F1 fc1 (wz 0x8cb5c) u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Lemma cut_stoG : forall Σ c X,
  din_tie inp X -> st_entry X ->
  ds_w_size X = wsG -> ds_lit_bufsize X = lbG -> ds_pending_buf_size X = 4 * lbG ->
  cs_avail_in (ds_strm X) < 2^31 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKSRG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK Σ') (fst (deflate_stored X flush)) (snd (deflate_stored X flush))) ->
  DKSTG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK Σ) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X TIE SEN WS LBS PBS RAI RAO ROOM HC KR. unfold DKSTG. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HSTO Σ PMc (wz 0x8cad8) fbw (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_As L)) (wz flush) y12 y13 y14 y15 y16 y17
           y18 (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31 F fc m L wsG hsG lbG X flush inp rest0 lo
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
    rewrite EU in RA, PRES. rewrite (ret_pc_even 0x8cad8) in Hc1' by lia.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c ZA_STO_COST X _ m m1 (fst (deflate_stored X flush)) _ DI0 eq_refl RA ZS' PRES
                  blkW_out blkW_frame DR1 DOUT1 ltac:(apply box; exact ROOM)) as DI2.
    unfold ZA_STO_COST in DI2. rewrite Z.add_0_r in DI2.
    pose proof (defl_storedretG RT Σ0 L flush rest0 lo r me Σ' c (CK Σ') _ _ (KR Σ')
                  F1 fc1 u0 u1 u2 y9 b1 b2 b3 b4 b5 b6 b7 y18 y25 y26 y27 u3 u4 u5 u6 j0 j128 m1 DI2) as W.
    exact (cps_of_evtK RT AF Σ' PMc POST _ MST W T c1 Hc1' Hk).
Qed.

Variables (R : deflate_state * Z).
Hypothesis EXIT : forall Σ c X rc, c <= B -> R = (X, rc) -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (CK Σ) (wz rc) X.
Hypothesis ROOMR : (length (cs_out_rev (ds_strm (fst R))) <= length rest0)%nat.

End ASMG.

Section DEFLG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Hypothesis HSTO : deflate_stored_cpsA RT.
Hypothesis HSLOW : deflate_slow_cpsG RT.

End DEFLG.
