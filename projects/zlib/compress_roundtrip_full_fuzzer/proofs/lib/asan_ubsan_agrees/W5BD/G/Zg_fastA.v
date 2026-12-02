(* W5BD clone (                         ,                       ): W5BR/G/Zg_fastA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fastA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fastA.v from live:BOBb/Zg_fastA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_fast_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFastM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflFast6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.LmatchModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateOverlay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeFB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_rlkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kitR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_slowA_ledger.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_fast_fe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_pro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_kit3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_fill.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_hash.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_lm.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_stages.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_fbA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_tail.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_fbC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_fbD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_fastA_epi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_wrapB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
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
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)





























(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Lemma fst_prf : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_prf : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma st_bflush_trueA : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

(* B 1.4 (       ): FLUSH_BLOCK(s, 1)'s 1.4 answer, the form of P.Z_slow.deflate_tail_finish_eq at 1.4 (finish_started
   only if pending or wrap is non-zero), which fastA_fbC's KRET now takes *)
Lemma deflate_tail_finish_eqA : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1,
    if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0
    then (if negb (ds_pending (flush_block_only t 1) =? 0) || negb (ds_wrap (flush_block_only t 1) =? 0)
          then finish_started else finish_done)
    else finish_done).
Proof.
  intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta.
  destruct (_ =? 0); [destruct (_ || _)|]; reflexivity.
Qed.

(* B 1.4 (       , the ASan 1.4 W5AR fast top's lemmas): wrap's range (          s6): the fast loop keeps ds_wrap. SF
   holds ds_wrap; fill_window keeps it (fw_rest), flush_block_only keeps it (PF). *)
Lemma wrapF_SF : forall a b, SF b = SF a -> ds_wrap b = ds_wrap a.
Proof. intros a b E. unfold SF in E. congruence. Qed.

Lemma wrapF_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof.
  intros X last.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeLF.PF_fields _ _ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_frame.PF_fbo X last))
    as (_ & (_ & _ & _ & _ & _ & _ & _ & E) & _).
  exact E.
Qed.

Lemma wrapF_fill : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma wrapF_fillst : forall s flush, ds_wrap (fst (st_fill s flush)) = ds_wrap s.
Proof.
  intros s flush. unfold st_fill. destruct (Z.ltb (ds_lookahead s) MIN_LOOKAHEAD); [|reflexivity]. cbv zeta.
  destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; apply wrapF_fill.
Qed.

Lemma wrapF_body : forall X flush, ds_wrap (fst (st_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite st_body_eq2. destruct (snd (st_fill X flush)); cbn [fst]; [apply wrapF_fillst|].
  unfold st_rest. rewrite st_bflush_fst. destruct (snd (st_tally _)); [rewrite wrapF_fbo|];
    rewrite (wrapF_SF _ _ (SF_st_tally _)), (wrapF_SF _ _ (SF_st_match _ _)), (wrapF_SF _ _ (SF_st_hash _)); apply wrapF_fillst.
Qed.

Lemma st_tally_hiA : forall s, 3 <= ds_match_length s -> st_tally s = st_dist s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [reflexivity| lia]. Qed.

Lemma st_tally_loA : forall s, ds_match_length s < 3 -> st_tally s = st_lit s.
Proof. intros s H. unfold st_tally, MIN_MATCH. destruct (Z.leb_spec 3 (ds_match_length s)); [lia| reflexivity]. Qed.

Lemma SNE_ins_strF : forall X str, ds_sym_next (ins_str X str) = ds_sym_next X /\ ds_sym_end (ins_str X str) = ds_sym_end X.
Proof. intros X str. split; reflexivity. Qed.

Lemma SNE_st_match : forall s hh, ds_sym_next (st_match s hh) = ds_sym_next s /\ ds_sym_end (st_match s hh) = ds_sym_end s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| split; reflexivity].
  destruct (longest_match_ms s hh) as (ms & E). destruct (longest_match s hh) as [s' ml] eqn:EL. cbn [fst] in E. subst s'. split; reflexivity.
Qed.

Lemma SNE_fast_insert : forall n s, ds_sym_next (deflate_fast_insert n s) = ds_sym_next s /\ ds_sym_end (deflate_fast_insert n s) = ds_sym_end s.
Proof.
  induction n as [|n IH]; intros s; [split; reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [| split; reflexivity].
  destruct (IH (insl_st s)) as [A B]. rewrite A, B. split; reflexivity.
Qed.

Lemma SNE_st_tally : forall s, ds_sym_next (fst (st_tally s)) = ds_sym_next s + 3 /\ ds_sym_end (fst (st_tally s)) = ds_sym_end s.
Proof.
  intros s. unfold st_tally. destruct (MIN_MATCH <=? ds_match_length s).
  - rewrite (proj1 (tally_dist_eq s)). cbv zeta. destruct (ins_cond _).
    + rewrite st_ins_eq. cbv zeta.
      destruct (SNE_fast_insert (Z.to_nat (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))
                                (set_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))) as [A B].
      cbn [ds_sym_next ds_sym_end set_strstart]. rewrite A, B. split; reflexivity.
    + rewrite noins_eq. split; reflexivity.
  - rewrite tally_lit_eq. cbn [fst]. split; reflexivity.
Qed.

(* W of the fast walk's steps (Zg_slowA_ledger has the shared ones) *)
Lemma W_ins_str : forall X str, za_W (ins_str X str) = za_W X.
Proof. intros X str. apply za_W_same; reflexivity. Qed.

Lemma W_st_match : forall s hh, za_W (st_match s hh) = za_W s /\ ds_match_available (st_match s hh) = ds_match_available s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| split; reflexivity].
  destruct (longest_match_ms s hh) as (ms & E). destruct (longest_match s hh) as [s' ml] eqn:EL. cbn [fst] in E. subst s'.
  split; [apply za_W_same; reflexivity| reflexivity].
Qed.

Lemma LAMA_fast_insert : forall n s, ds_lookahead (deflate_fast_insert n s) = ds_lookahead s
  /\ ds_match_available (deflate_fast_insert n s) = ds_match_available s.
Proof.
  induction n as [|n IH]; intros s; [split; reflexivity|].
  rewrite deflate_fast_insert_step. cbv zeta. destruct (negb _); [| split; reflexivity].
  destruct (IH (insl_st s)) as [A B]. rewrite A, B. split; reflexivity.
Qed.

Lemma LAMA_st_tally : forall s,
  ds_lookahead (fst (st_tally s)) = ds_lookahead s - (if MIN_MATCH <=? ds_match_length s then ds_match_length s else 1)
  /\ ds_match_available (fst (st_tally s)) = ds_match_available s.
Proof.
  intros s. unfold st_tally. destruct (MIN_MATCH <=? ds_match_length s).
  - rewrite (proj1 (tally_dist_eq s)). cbv zeta. destruct (ins_cond _).
    + rewrite st_ins_eq. cbv zeta.
      destruct (LAMA_fast_insert (Z.to_nat (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))
                                 (set_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) (ds_match_length (tdist2 (tdist1 s) (d_code (tdist_D s))) - 1))) as [A B].
      cbn [ds_lookahead ds_match_available set_strstart]. rewrite A, B. split; reflexivity.
    + rewrite noins_eq. split; reflexivity.
  - rewrite tally_lit_eq. cbn [fst]. split; reflexivity.
Qed.

Lemma W_st_tally : forall s, za_W (fst (st_tally s)) = za_W s + 1 - (if MIN_MATCH <=? ds_match_length s then ds_match_length s else 1).
Proof.
  intros s. destruct (SNE_st_tally s) as [ESN _]. destruct (LAMA_st_tally s) as [EL EM].
  rewrite (za_W_sym3 s _ ESN), EL, EM, (AI_SF _ _ (SF_st_tally s)). lia.
Qed.

(* The walk keeps the W ledger (Zg_slowA_ledger): BUD is the credit at the call's entry, BW = 3 * W d and FO the
   call's forced flag (fast_forced), with BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * BUD. *)
Section FASTG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem) (BUD BW FO : Z).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.
Hypothesis CB : BW + (3 * (lbG - 1)) * FO <= (lbG - 1) * BUD.
Hypothesis FO0 : 0 <= FO.
(* r54: the credit within the budget, from CB (nonlinear in lbG) *)
Lemma CBW : BW <= (lbG - 1) * BUD.
Proof. clear - CB FO0 GR. destruct GR. nia. Qed.

Local Notation FKHQ' := (FKHQ RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKMT' := (FKMT RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKDI' := (FKDI RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKLI' := (FKLI RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKTL' := (FKTL RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKA' := (FKA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKAret' := (FKAret RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSA' := (FKSA RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSC' := (FKSC RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FKSD' := (FKSD RT Σ0 PMc L wsG hsG lbG flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).

Local Notation stage_hash' := (stage_hash RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_mtest' := (stage_mtest RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_dist' := (stage_dist RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation stage_lit' := (stage_lit RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO AL ONO).
Local Notation stage_tail' := (stage_tail RT AF Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me MST LO LOS SPH LAY BEL IO ONO).
Local Notation fastA_fill' := (fastA_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL).
Local Notation fastA_fbA' := (fastA_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation fastA_fbC' := (fastA_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).
Local Notation fastA_fbD' := (fastA_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO).

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma FKSA_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSA' T Σc k X) -> FKSA' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold FKSA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKSC_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSC' T Σc k X) -> FKSC' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold FKSC. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKSD_za : forall T Σc k X, (za_same RT Σ0 Σc k -> FKSD' T Σc k X) -> FKSD' T Σc k X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k X H. unfold FKSD. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.
Lemma FKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> FKA' T Σc k pc X) -> FKA' T Σc k pc X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. intros T Σc k pc X H. unfold FKA. intros until c. intros SINV Hc. eapply (H (proj1 SINV)); [exact SINV| exact Hc]. Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flush : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW lbG BW k X -> (lbG - 1) <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + (lbG - 1) <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW lbG BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [exact CBW| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

Lemma fastA_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGgG inp wsG hsG lbG X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = (lbG - 1) * 3 -> 0 <= ds_lookahead X7 -> ledgerW lbG BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW lbG BW FO k' (flush_block_only X7 0) -> FKAret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW lbG BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> FKA' T Σ' k' FA_HEAD (flush_block_only X7 0)) ->
  FKSA' T Σc k X7.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = lbG - 1) by (rewrite SN; apply Z.div_mul; lia).
  assert (WX : (lbG - 1) <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + (lbG - 1) <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply FKSA_za. intros SAME. destruct (cred_flush Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (fastA_fbA' T Σc k X7 FOK FE (gg_lbs _ _ _ _ _ C) (gg_ws _ _ _ _ _ C) (gg_aout _ _ _ _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

Lemma fastA_tally : forall (T : TSet) (Σc : rts RT) (k : Z) (sC : deflate_state),
  SCFGgG inp wsG hsG lbG sC -> ds_sym_end sC = (lbG - 1) * 3 -> tally_ok wsG sC -> ftally_fe sC -> ROOM (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
  ledgerW lbG BW k sC ->
  (forall Σ' k', snd (st_bflush (fst (st_tally sC)) (snd (st_tally sC))) = LCont ->
                 ledgerW lbG BW k' (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
                 ds_sym_end (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) = (lbG - 1) * 3 ->
                 FKA' T Σ' k' FA_HEAD (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC))))) ->
  (forall Σ' k' bs, snd (st_bflush (fst (st_tally sC)) (snd (st_tally sC))) = LRet bs ->
                    retW lbG BW FO k' (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC)))) ->
                    FKAret' T Σ' k' (bs_code bs) (fst (st_bflush (fst (st_tally sC)) (snd (st_tally sC))))) ->
  (3 <= ds_match_length sC -> FKDI' T Σc k sC) /\ (ds_match_length sC < 3 -> FKLI' T Σc k sC).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k sC C SYE (SV & RLA & DOK & RLA7 & FOK) FE3 RM LED KC KR. unfold ftally_fe in FE3.
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_st_tally sC) as [ESN ESE]. pose proof (st_tally_snd sC) as EB. pose proof (ti_sn _ SV) as Rsn. rewrite Clbs in Rsn.
  assert (LED7 : ledgerW lbG BW k (fst (st_tally sC))).
  { apply (ledgerW_step _ _ _ _ LED).
    - rewrite (AI_SF _ _ (SF_st_tally sC)). exact (ledgerW_ai _ _ _ LED).
    - rewrite (proj2 (LAMA_st_tally sC)). exact (ledgerW_ma _ _ _ LED).
    - rewrite W_st_tally. destruct (Z.leb_spec MIN_MATCH (ds_match_length sC)) as [H3|H3]; cbv iota; unfold MIN_MATCH in *; lia. }

  assert (BF : forall X7, fst (st_tally sC) = X7 -> SCFGgG inp wsG hsG lbG X7 ->
    (snd (st_tally sC) = false -> FKA' T Σc k FA_HEAD X7) /\ (snd (st_tally sC) = true -> FKSA' T Σc k X7)).
  { intros X7 E7 C7. rewrite E7 in RM, KC, KR, FOK, FE3, ESN, ESE, LED7, RLA7. split.
    - intros B. rewrite B, st_bflush_false, fst_prf, snd_prf in KC. apply (KC Σc k eq_refl); [exact LED7| rewrite ESE; exact SYE].
    - intros B. specialize (FOK B). specialize (FE3 B). rewrite B, st_bflush_trueA in RM, KC, KR. rewrite fst_prf in RM, KC, KR. rewrite snd_prf in KC, KR.
      assert (SN7 : ds_sym_next X7 = (lbG - 1) * 3) by (rewrite EB in B; apply Z.eqb_eq in B; lia).
      apply (fastA_siteA T Σc k X7 C7 FOK FE3 RM SN7 (proj1 RLA7) LED7).
      + intros Σ' k' A0 LK. rewrite A0 in KR. exact (KR Σ' k' need_more eq_refl LK).
      + intros Σ' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only X7 0)) =? 0) with false in KC by (symmetry; apply Z.eqb_neq; exact A0).
        apply (KC Σ' k' eq_refl LED'). rewrite SE', ESE. exact SYE. }
  split.
  -
    intros ML3. rewrite (st_tally_hiA sC ML3) in BF.
    destruct (BF (fst (st_dist sC)) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_st_dist sC) C)) as [B0 B1].
    apply (stage_dist' T Σc k sC SV ML3 (DOK ltac:(unfold MIN_MATCH; lia)) ltac:(clear - RLA GR; destruct GR; lia) Cws Chs Clbs).
    + intros B. exact (B0 B).
    + intros B. exact (B1 B).
  -
    intros ML2. rewrite (st_tally_loA sC ML2), tally_lit_eq in BF.
    destruct (BF (tlit1 sC) eq_refl (SCFGgG_SF _ _ _ _ _ _ (SF_tlit1 sC) C)) as [B0 B1]. rewrite snd_prf in B0, B1.
    pose proof SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn2 Rse Rwb Rhb Rpb Rlfc Rdfc]. rewrite Cws in Rsl.
    apply (stage_lit' T Σc k sC SV ltac:(lia) ltac:(lia) Cws Clbs).
    + intros NE. apply B0. apply Z.eqb_neq. exact NE.
    + intros EQ. apply B1. apply Z.eqb_eq. exact EQ.
Qed.

Lemma fastA_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> trip_ok wsG hsG X flush -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> ftrip_fe X flush ->
  ROOM (fst (st_body X flush)) -> ledgerW lbG BW k X ->
  (forall Σ' k', snd (st_body X flush) = LCont -> ledgerW lbG BW k' (fst (st_body X flush)) -> ds_sym_end (fst (st_body X flush)) = (lbG - 1) * 3 ->
                 FKA' T Σ' k' FA_HEAD (fst (st_body X flush))) ->
  (forall Σ' k', snd (st_body X flush) = LBreak -> ledgerW lbG BW k' (fst (st_body X flush)) -> ds_sym_end (fst (st_body X flush)) = (lbG - 1) * 3 ->
                 FKTL' T Σ' k' (fst (st_body X flush))) ->
  (forall Σ' k' bs, snd (st_body X flush) = LRet bs -> retW lbG BW FO k' (fst (st_body X flush)) -> FKAret' T Σ' k' (bs_code bs) (fst (st_body X flush))) ->
  FKA' T Σc k FA_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X C SYE TOK RBS TFE RM LED KC KB KR. pose proof TOK as (_ & FW & _ & HOK). unfold ftrip_fe in TFE.
  destruct (fill_framegG inp wsG hsG lbG X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_fill X flush) as (F1 & F2 & _).
  assert (LED1 : ledgerW lbG BW k (fst (st_fill X flush))).
  { apply (ledgerW_step _ _ _ _ LED); [exact (AI_fill (lbG := lbG) X flush FW (ledgerW_ai _ _ _ LED))| rewrite MA_fill; exact (ledgerW_ma _ _ _ LED)| rewrite W_fill; lia]. }
  apply FKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED CBW). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  apply (fastA_fill' T Σc k X TOK Cain Ctie RBS CRc).
  -
    intros Σ' X1 EF.
    assert (ES : st_body X flush = (X1, LRet need_more)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KR. rewrite fst_prf, snd_prf in KR. rewrite EF, fst_prf in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  -
    intros Σ' X1 EF.
    assert (ES : st_body X flush = (X1, LBreak)) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite ES in KB. rewrite fst_prf, snd_prf in KB. rewrite EF in F1, F2, LED1. rewrite fst_prf in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_hi X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, TFE, LED1. rewrite fst_prf in CF1, F1, F2, LED1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE.
    specialize (TFE eq_refl). cbv zeta in TFE. rewrite (st_hash_hi X1 LA3) in TFE. rewrite fst_prf, snd_prf in TFE.
    destruct (hash_ok_hi _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & LMOK & TOK7).
    pose proof SV1 as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_ins_str X1 (ds_strstart X1)) CF1) as C2.
    assert (LED2 : ledgerW lbG BW k (ins_str X1 (ds_strstart X1)))
      by (apply (ledgerW_step _ _ _ _ LED1); [exact (ledgerW_ai _ _ _ LED1)| exact (ledgerW_ma _ _ _ LED1)| rewrite W_ins_str; lia]).
    set (sH := ins_str X1 (ds_strstart X1)) in *. set (hh := hash_hh X1) in *.
    pose proof (SCFGgG_SF _ _ _ _ _ _ (SF_st_match sH hh) C2) as C3.
    destruct (SNE_ins_strF X1 (ds_strstart X1)) as [G1 G2]. fold sH in G1, G2. destruct (SNE_st_match sH hh) as [G3 G4].
    assert (SYE3 : ds_sym_end (st_match sH hh) = (lbG - 1) * 3) by (rewrite G4, G2, F2; exact SYE).
    assert (LED3 : ledgerW lbG BW k (st_match sH hh)).
    { destruct (W_st_match sH hh) as [WM MM]. apply (ledgerW_step _ _ _ _ LED2).
      - rewrite (AI_SF _ _ (SF_st_match sH hh)). exact (ledgerW_ai _ _ _ LED2).
      - rewrite MM. exact (ledgerW_ma _ _ _ LED2).
      - rewrite WM. lia. }
    fold sH hh in TFE.
    destruct (fastA_tally T Σ' k (st_match sH hh) C3 SYE3 TOK7 TFE RM LED3 KC KR) as [KD KL].
    apply (stage_hash' T Σ' k X1 SV1 LA3 (gg_ws _ _ _ _ _ CF1) (gg_hs _ _ _ _ _ CF1)).
    + fold sH hh. split; [exact (gg_ws _ _ _ _ _ C2)|].
      split; [subst sH; unfold ins_str; cbv zeta; dsred; rewrite (gg_ws _ _ _ _ _ CF1) in Rsl; lia|].
      split; [subst sH; unfold ins_str; cbv zeta; dsred; exact Rml|].
      split; [subst hh; unfold hash_hh; rewrite (gg_hs _ _ _ _ _ CF1) in Rhb, Rhm;
              pose proof (update_hash_range X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2)) ltac:(lia)) as RH;
              pose proof (Rhb (update_hash X1 (ds_ins_h X1) (arr_get (ds_window X1) (ds_strstart X1 + 2))) ltac:(lia)) as RHH; lia|].
      split; [exact LMOK|]. destruct TOK7 as (SV3 & _). exact (ti_ml _ SV3).
    + exact KD.
    + exact KL.
  -
    intros Σ' X1 EF LA3.
    assert (ES : st_body X flush = st_rest X1) by (rewrite st_body_eq2, EF; reflexivity).
    rewrite (st_rest_lo X1 LA3) in ES. rewrite ES in RM, KC, KR. clear ES KB.
    rewrite EF in HOK, CF1, F1, F2, TFE, LED1. rewrite fst_prf in CF1, F1, F2, LED1. rewrite fst_prf, snd_prf in HOK. rewrite fst_prf, snd_prf in TFE.
    specialize (TFE eq_refl). cbv zeta in TFE. rewrite (st_hash_lo X1 LA3) in TFE. rewrite fst_prf, snd_prf in TFE. rewrite st_match_nil in TFE.
    destruct (hash_ok_lo _ _ (HOK eq_refl) LA3) as (SV1 & RLA1 & TOK7).
    assert (SYE1 : ds_sym_end X1 = (lbG - 1) * 3) by (rewrite F2; exact SYE).
    destruct (fastA_tally T Σ' k X1 CF1 SYE1 TOK7 TFE RM LED1 KC KR) as [KD KL].
    apply (stage_mtest' T Σ' k X1 (ti_ml _ SV1) KD KL).
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma fastA_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGgG inp wsG hsG lbG X1 -> ds_sym_end X1 = (lbG - 1) * 3 -> - 2 <= ds_wrap X1 <= 2 -> tail_ok wsG X1 flush -> ftail_fe1 X1 flush -> ROOM (fst (fast_tailres X1 flush)) ->
  ledgerW lbG BW k X1 -> tail_forced (tail_st X1) flush <= FO ->
  (forall Σ' k', retW lbG BW FO k' (fst (fast_tailres X1 flush)) -> FKAret' T Σ' k' (bs_code (snd (fast_tailres X1 flush))) (fst (fast_tailres X1 flush))) ->
  FKTL' T Σc k X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros T Σc k X1 C SYE WRX (RSS & RSN & FOK & FOKD) [FEC FED] RM LED TF KR.
  assert (WRT : - 2 <= ds_wrap (tail_st X1) <= 2) by (change (ds_wrap (tail_st X1)) with (ds_wrap X1); exact WRX).
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  pose proof (SCFGgG_tail_st inp wsG hsG lbG X1 C) as CT.
  assert (CT3 : ds_lit_bufsize (tail_st X1) = lbG /\ ds_w_size (tail_st X1) = wsG /\ 0 <= cs_avail_out (ds_strm (tail_st X1)) < 2^31)
    by (split; [exact (gg_lbs _ _ _ _ _ CT)| split; [exact (gg_ws _ _ _ _ _ CT)| exact (gg_aout _ _ _ _ _ CT)]]).
  destruct CT3 as (CT1 & CT2 & CT3).
  assert (WT : forall last, za_W (flush_block_only (tail_st X1) last) <= za_W X1).
  { intros last. rewrite W_fbo, W_tail_st. change (ds_sym_next (tail_st X1)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  unfold fast_tailres in RM, KR. unfold Z_FINISH in FOK, FOKD, FEC, FED.
  apply (stage_tail' T Σc k X1 HFL ltac:(lia) Cws Clbs RSN FOK FOKD).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (tail_forced_one (tail_st X1) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (tail_st X1) flush) with (deflate_tail (tail_st X1) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite deflate_tail_finish_eqA in RM, KR. rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply FKSC_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (fastA_fbC' T Σc k (tail_st X1) FOK FEC CT1 CT2 CT3 WRT (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
  -
    intros NF S0.
    rewrite (deflate_tail_nf_eq (tail_st X1) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st X1) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next tail_st set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite fst_prf in RM, KR. rewrite snd_prf in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerW_ret; [| exact FO0].
    apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact (ledgerW_ma _ _ _ LED)| rewrite W_tail_st; lia].
  -
    intros NF S1. specialize (FOKD NF S1). specialize (FED NF S1).
    rewrite (tail_forced_one (tail_st X1) flush (or_intror ltac:(cbn [ds_sym_next tail_st set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (tail_st X1) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (tail_st X1) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next tail_st set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite fst_prf in RM, KR. rewrite snd_prf in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply FKSD_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (fastA_fbD' T Σc k (tail_st X1) FOKD FED CT1 CT2 CT3 (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (tail_st X1) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma fastA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGgG inp wsG hsG lbG X -> ds_sym_end X = (lbG - 1) * 3 -> - 2 <= ds_wrap X <= 2 -> loop_ok wsG hsG f X flush -> ftail_safeG wsG flush f X -> fbs_ok f X flush -> floop_fe f X flush -> ftail_fe flush f X ->
  ROOM (fst (fast_res flush f X)) ->
  ledgerW lbG BW k X -> loop_forced (deflate_fast_loop f X flush) tail_st flush <= FO ->
  (forall Σ' k', retW lbG BW FO k' (fst (fast_res flush f X)) -> FKAret' T Σ' k' (bs_code (snd (fast_res flush f X))) (fst (fast_res flush f X))) ->
  FKA' T Σc k FA_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros T Σc k X C SYE WRX LOK TS FBS LFE TFE RM LED TF HRET; [destruct LOK|].
  assert (WR' : - 2 <= ds_wrap (fst (st_body X flush)) <= 2) by (rewrite wrapF_body; exact WRX).
  rewrite loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite ftail_safe_SG in TS.
  rewrite fbs_ok_S in FBS. destruct FBS as [RBS FBS]. rewrite floop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite ftail_fe_S in TFE.
  destruct (fbody_framegG inp wsG hsG lbG X flush C TOK) as [C' O'].
  rewrite fast_res_S in RM, HRET. rewrite floop_step' in TF.
  remember (snd (st_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_fresG inp wsG hsG lbG flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'. exact (IH T Σ' k' _ C' SYE' WR' LOK TS FBS LFE TFE RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_ftailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'. exact (fastA_tailall T Σ' k' _ C' SYE' WR' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite fst_prf, snd_prf in HRET. rewrite fst_prf in RM.
    apply (fastA_trip T Σc k X C SYE TOK RBS TRFE RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End FASTG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_fast_proofG : deflate_fast_cpsG RT.
Proof.
  unfold deflate_fast_cpsG.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE FBS0 [LFE0 TFE0] HFL WS HS LBS SYE SN0 MA0 AIN RAO ROOM WRP.
  intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_FAST_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openAG BEL'.

  destruct (fast_safe_openG wsG hsG d flush SAFE WS HS) as (DW & LOK & TSAFE).
  assert (C0 : SCFGgG inp wsG hsG lbG d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_fast_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_fresG inp wsG hsG lbG flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (fastA_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & j32 & j176 & j192 & y1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y21 & y23 & y24 & y28 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1'). clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : FINVA RT Σ L wsG hsG lbG flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m Σ 0 d m1 j32 j176 j192 zp1 zp2 zp3 zresv).
  { split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bosegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact FR1|]. split.
    { apply (DSTAGs_agree haI bosegs m m1 L d ST). eapply (ag_blocksAGs_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bosegs m _ _ ZS) as ZB. apply (rw_cells_agree bosegs m m1 _ _ ZS). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (bytes_at_agree bosegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW lbG (3 * za_W d) 0 d)
    by (apply ledgerW_init; [pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia| exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget lbG d (fast_forced d flush) LBS ltac:(pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ ST) as [? ? ? ? ? ?]; lia)) as CB0.
  pose proof (loop_forced_range (deflate_fast_loop (lz_fuel d) d flush) tail_st flush) as FOR.
  refine (fastA_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m
            (ZA_FAST_COSTG d flush) (3 * za_W d) (fast_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 SYE WRP LOK TSAFE FBS0 LFE0 TFE0 (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y23 y24 y28 y29 y30 y31 F fc m1 j32 j176 j192 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (fastA_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (fast_res flush (lz_fuel d) d)) (fast_forced d flush)) (ZA_FAST_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK LBS)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold fastRA. unfold FA_HEAD, fastRA in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
