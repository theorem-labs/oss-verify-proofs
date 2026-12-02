(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.
Local Open Scope Z_scope.
Lemma nog_zin_rhn : forall s, ds_level (zin (ZdRdiDefU.r_hn s)) = ds_level s /\ ds_block_start (zin (ZdRdiDefU.r_hn s)) = ds_block_start s /\ ds_match_available (zin (ZdRdiDefU.r_hn s)) = ds_match_available s /\ ds_strstart (zin (ZdRdiDefU.r_hn s)) = ds_strstart s. Proof. intros s. unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg. destruct (ZdRdiDefU.r_hz s); repeat split. Qed.
 
Lemma rdi_window_facts : forall ds z, ZdRdiDefU.dsk_rdi ds z ->
  (ds_level ds = 0 -> 0 <= ds_block_start ds)
  /\ (ds_match_available ds = 0 \/ ds_match_available ds = 1)
  /\ (ds_match_available ds = 1 -> ds_level ds <> 0 -> 1 <= ds_strstart ds)
  /\ ds_strstart ds + ds_lookahead ds <= ds_high_water ds.
Proof.
  intros ds z (_ & D0 & DG & HW & _).
  destruct HW as [HW1 _].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [_ I].
    pose proof (di_bs0 _ _ _ _ I) as B0. pose proof (di_ma _ _ _ _ I) as MA. pose proof (di_ma1 _ _ _ _ I) as M1.
    unfold zin in B0, MA, M1. dsr in B0. dsr in MA. dsr in M1.
    split; [exact B0|]. split; [exact MA|]. split; [exact M1 | exact HW1].
  - destruct (DG G1) as ([[_ I] _] & _).
    pose proof (di_bs0 _ _ _ _ I) as B0. pose proof (di_ma _ _ _ _ I) as MA. pose proof (di_ma1 _ _ _ _ I) as M1.
    destruct (nog_zin_rhn ds) as (Fl & Fb & Fm & Fs).
    rewrite Fl, Fb in B0. rewrite Fm in MA. rewrite Fm, Fl, Fs in M1.
    split; [exact B0|]. split; [exact MA|]. split; [exact M1 | exact HW1].
Qed.

 
Theorem rdi_win13_false : forall ds z, ZdRdiDefU.dsk_rdi ds z -> DslZlibDS.dslp_win13 ds = false.
Proof.
  intros ds z H. destruct (rdi_window_facts ds z H) as (_ & _ & _ & HW).
  unfold DslZlibDS.dslp_win13. apply Z.ltb_ge. exact HW.
Qed.

 
Theorem rdi_window_bad_false : forall ds z, ZdRdiDefU.dsk_rdi ds z -> ZArmsD.dslp_window_bad ds = false.
Proof.
  intros ds z H. destruct (rdi_window_facts ds z H) as (B0 & MA & M1 & HW).
  unfold ZArmsD.dslp_window_bad.
  destruct (Z.eqb_spec (ds_level ds) 0) as [L0 | L1].
  - apply Z.ltb_ge. exact (B0 L0).
  - apply Bool.orb_false_iff. split; [apply Z.ltb_ge; exact HW|].
    destruct MA as [E | E].
    + rewrite E. change (negb (0 =? 0)) with false. rewrite Bool.andb_false_r. reflexivity.
    + assert (S0 : (ds_strstart ds =? 0) = false).
      { apply Z.eqb_neq. pose proof (M1 E L1) as S1. intros X. rewrite X in S1. exact (Zle_not_lt _ _ S1 Z.lt_0_1). }
      rewrite S0. apply Bool.andb_false_r.
Qed.

 
Theorem rdi_deflate_bad_false : forall gzh ds z ai ao flush, ZdRdiDefU.dsk_rdi ds z ->
  ZArmsD.dslp_deflate_bad gzh ds ai ao flush = false.
Proof.
  intros gzh ds z ai ao flush H. unfold ZArmsD.dslp_deflate_bad.
  rewrite (rdi_window_bad_false ds z H). reflexivity.
Qed.

 
Corollary rdi_params_flush_ok : forall gzh ds z level strategy out_cap, ZdRdiDefU.dsk_rdi ds z ->
  ZArmsD.dslp_params_flush ds level strategy = false
  \/ ZArmsD.dslp_deflate_bad gzh ds 0 out_cap Z_BLOCK = false.
Proof. intros gzh ds z level strategy out_cap H. right. exact (rdi_deflate_bad_false gzh ds z 0 out_cap Z_BLOCK H). Qed.



Lemma rdi_lit_bufsize : forall ds z, ZdRdiDefU.dsk_rdi ds z -> 128 <= ds_lit_bufsize ds <= 32768.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [C _]. destruct (dcfg_sizes _ C) as (_ & _ & S & _). exact S.
  - destruct (DG G1) as ([[C _] _] & _). destruct (dcfg_sizes _ C) as (_ & _ & S & _).
    unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in S.
    destruct (ZdRdiDefU.r_hz ds); dsr in S; exact S.
Qed.

Theorem rdi_lit_bufsize_nonzero : forall ds z, ZdRdiDefU.dsk_rdi ds z -> (ds_lit_bufsize ds =? 0) = false.
Proof. intros ds z H. pose proof (rdi_lit_bufsize ds z H) as R. apply Z.eqb_neq. lia. Qed.

 
Theorem rdi_guard17_narrow : forall ds z (full : bool), ZdRdiDefU.dsk_rdi ds z ->
  negb full && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0)
  = negb full && negb (ds_lookahead ds =? 0).
Proof. intros ds z full H. rewrite (rdi_lit_bufsize_nonzero ds z H). cbn [negb]. apply Bool.andb_true_r. Qed.

 
Corollary rdi_guard17_keep_la0 : forall ds z, ZdRdiDefU.dsk_rdi ds z ->
  negb false && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0) = false -> ds_lookahead ds = 0.
Proof.
  intros ds z H G. rewrite (rdi_guard17_narrow ds z false H) in G. cbn [negb andb] in G.
  apply Bool.negb_false_iff in G. apply Z.eqb_eq in G. exact G.
Qed.
