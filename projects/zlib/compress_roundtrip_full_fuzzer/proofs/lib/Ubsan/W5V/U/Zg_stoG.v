(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Zg_stoG — U G copy of                at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* gp-strip (                  ): live W5V/U/Zg_sto.v md5                                 , record proofs -> DEV STUB (record-base) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_fw_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fast_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_fw_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_headG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_copyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_rdoG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_sto_loopG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_usedG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_fillG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_read2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_sto_finG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Zg_sto.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflStored9 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation OL s := (length (cs_out_rev (ds_strm s))).

Definition sto_s2G (ai0 : Z) (sL : deflate_state) : deflate_state :=
  hw_st (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))).

Definition sto_condG (flush : Z) (s2 : deflate_state) : bool :=
  negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0) && (ds_strstart s2 =? ds_block_start s2).

Definition sto_s4G (s2 : deflate_state) : deflate_state :=
  hw_st (st_fillw (fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2)))
                  (fmin (snd (st_slide3 s2 (ds_window_size s2 - ds_strstart s2)))
                        (cs_avail_in (ds_strm (fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))))))).

Definition sto_tailG (flush ai0 : Z) (sL : deflate_state) (last : Z) : deflate_state * block_state :=
  if negb (last =? 0) then (sto_s2G ai0 sL, finish_done)
  else if sto_condG flush (sto_s2G ai0 sL) then (sto_s2G ai0 sL, block_done)
  else st_final (sto_s4G (sto_s2G ai0 sL)) flush.

Lemma tail_fdG : forall flush ai0 sL last, last = 1 -> sto_tailG flush ai0 sL last = (sto_s2G ai0 sL, finish_done).
Proof. intros flush ai0 sL last ->. unfold sto_tailG. exact eq_refl. Qed.

Lemma tail_bdG : forall flush ai0 sL last s2, s2 = sto_s2G ai0 sL -> last = 0 ->
  flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm s2) = 0 -> ds_strstart s2 = ds_block_start s2 ->
  sto_tailG flush ai0 sL last = (s2, block_done).
Proof.
  intros flush ai0 sL last s2 E L0 N1 N2 A S. subst last. unfold sto_tailG. rewrite <- E.
  assert (C : sto_condG flush s2 = true).
  { unfold sto_condG. rewrite A, S, !Z.eqb_refl, (proj2 (Z.eqb_neq _ _) N1), (proj2 (Z.eqb_neq _ _) N2). exact eq_refl. }
  rewrite C. exact eq_refl.
Qed.

Lemma tail_fillG : forall flush ai0 sL last s2, s2 = sto_s2G ai0 sL -> last = 0 -> sto_condG flush s2 = false ->
  sto_tailG flush ai0 sL last = st_final (sto_s4G s2) flush.
Proof.
  intros flush ai0 sL last s2 E L0 HC. subst last. unfold sto_tailG. rewrite <- E. rewrite HC. exact eq_refl.
Qed.

Lemma wrap_st_wupdG : forall s u, ds_wrap (st_wupd s u) = ds_wrap s.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_wupd | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_wupd; eassumption | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_wupd; eauto]. Qed. (*         G: ident *)

Lemma wrap_hw_stG : forall s, ds_wrap (hw_st s) = ds_wrap s.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_hw_st | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_hw_st; eassumption | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_hw_st; eauto]. Qed. (*         G: ident *)

Lemma wrap_st_slide3G : forall s h, ds_wrap (fst (st_slide3 s h)) = ds_wrap s.
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_slide3 | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_slide3; eassumption | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.wrap_st_slide3; eauto]. Qed. (*         G: ident *)

Lemma ai_hw_fillwG : forall s n, 0 <= n <= cs_avail_in (ds_strm s) ->
  cs_avail_in (ds_strm (hw_st (st_fillw s n))) <= cs_avail_in (ds_strm s).
Proof. first [exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.ai_hw_fillw | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.ai_hw_fillw; eassumption | intros; eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto.ai_hw_fillw; eauto]. Qed. (*         G: ident *)

Lemma ole_s2G : forall ai0 sL, OL (sto_s2G ai0 sL) = OL sL.
Proof. intros ai0 sL. unfold sto_s2G. exact (eq_trans (ole_hw _) (ole_wupd _ _)). Qed.

Lemma ole_s4G : forall s2, OL (sto_s4G s2) = OL s2.
Proof. intros s2. unfold sto_s4G. exact (eq_trans (ole_hw _) (eq_trans (ole_fillw _ _) (ole_slide3 _ _))). Qed.

Lemma ole_tailG : forall flush ai0 sL last, (OL sL <= OL (fst (sto_tailG flush ai0 sL last)))%nat.
Proof.
  intros flush ai0 sL last. unfold sto_tailG.
  destruct (negb (last =? 0)); [| destruct (sto_condG flush (sto_s2G ai0 sL))].
  - exact (Nat.eq_le_incl _ _ (eq_sym (ole_s2G ai0 sL))).
  - exact (Nat.eq_le_incl _ _ (eq_sym (ole_s2G ai0 sL))).
  - exact (Nat.le_trans _ _ _ (Nat.eq_le_incl _ _ (eq_sym (eq_trans (ole_s4G _) (ole_s2G _ _)))) (ole_final _ _)).
Qed.

(*         G pass (plain W5G/P/Zg_stoG): the first min_block at the geometry *)
Lemma mb_mbG : forall X WS LB, st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB ->
  wrap32 (MIN (ds_pending_buf_size X - 5) (ds_w_size X)) = mbG WS LB.
Proof. intros X WS LB SE WSX LBX. rewrite (se_pbs _ SE), LBX, WSX. reflexivity. Qed.

(*         G pass: the base's pins (ds_w_size X = 32768, ds_pending_buf_size X = 65536) become the geometry's sizes,
   as plain W5G/P/Zg_stoG's deflate_stored_tailG *)
Lemma deflate_stored_tailG : forall X flush WS LB, st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB -> WS <= 32768 ->
  deflate_stored X flush
  = sto_tailG flush (cs_avail_in (ds_strm X))
      (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB)))
      (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))).
Proof.
  intros X flush WS LB SE WSX LBX HWS. pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  rewrite deflate_stored_eq. cbv zeta.
  rewrite (mb_mbG X WS LB SE WSX LBX).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB) SE ltac:(lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  revert R.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL]. pose proof SL as (W1 & W2 & W3 & W4 & _). dsred in W4.
  replace (wrap32 (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) with (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; lia).
  unfold sto_tailG, sto_s2G, sto_condG, sto_s4G.
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV2 WS2. generalize (hw_st (st_wupd sL (cs_avail_in (ds_strm X) - cs_avail_in (ds_strm sL)))). intros s2 HV2 WS2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  replace (wrap32 (ds_window_size s2 - ds_strstart s2)) with (ds_window_size s2 - ds_strstart s2)
    by (rewrite wrap32_mod; symmetry; apply Z.mod_small; rewrite Vwsz2; rewrite WS2, WS1, W4 in *; lia).
  reflexivity.
Qed.

Section BODY.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HADL : adler32_stmt.
Hypothesis HGEO : 512 <= WS <= 32768 /\ 128 <= LB <= 32768.
Lemma sto_bodyG : forall (X : deflate_state),
  st_entry X -> ds_w_size X = WS -> ds_lit_bufsize X = LB -> ds_wrap X <> 2 ->
  din_tie inp X -> cs_avail_in (ds_strm X) < 2^31 -> cs_avail_out (ds_strm X) < 2^31 -> ai0 = cs_avail_in (ds_strm X) ->
  Box (length (cs_out_rev (ds_strm (fst (deflate_stored X flush)))) <= length rest0)%nat ->
  forall lz, TKG L WS HS LB flush ai0 lz rest0 lo r F fc me
     (slow_post_genG r F fc L WS HS LB (fst (deflate_stored X flush)) (bs_code (snd (deflate_stored X flush))) inp rest0 lo me) Z_STO_HEAD X.
Proof using All.

  intros X SE WSX LBX WRX [INP TIEB] AI AO Eai RM lz.
  rewrite (deflate_stored_tailG X flush WS LB SE WSX LBX ltac:(lia)) in RM |- *. rewrite <- Eai in RM |- *.
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_ni _ HV) as Vni.
  assert (TSX : TSG WS LB inp X) by (constructor; [exact SE| exact WSX| exact LBX| exact WRX| exact INP| exact AI| exact AO]).
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB) SE ltac:(lia) ltac:(lia)) as [_ R]. cbv zeta in R.
  refine (sto_loopG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB HADL TIEB HGEO (Z.to_nat (cs_avail_out (ds_strm X) + 1)) _ X TSX ltac:(lia) _ _ lz).
  { constructor. eapply Nat.le_trans; [apply ole_tailG| exact (unbox _ RM)]. }
  revert R RM.
  generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm X) + 1)) X flush (mbG WS LB))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL) RM.
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W2. dsred in W3. dsred in W4. dsred in W11.
  pose proof (vi_ai _ HVL) as VaiL.
  assert (WSL : ds_w_size sL = WS) by (rewrite W4; exact WSX).
  assert (INPL : cs_input (ds_strm sL) = arr_of_list inp) by (rewrite INL; exact INP).
  assert (RAI0 : 0 <= ai0 < 2^31) by (rewrite Eai; clear - Vai AI; lia).
  assert (RAIL : 0 <= cs_avail_in (ds_strm sL) <= ai0) by (rewrite Eai; exact AIL).
  assert (RUNI : ai0 - cs_avail_in (ds_strm sL) <= cs_next_in (ds_strm sL)) by (rewrite Eai; clear - ANL Vni; lia).
  refine (sto_usedG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX _ (1 - last) sL HVL WSL INPL RAI0 RAIL RUNI _).

  destruct (wupd_so_inv sL (ai0 - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite WSL; lia) ltac:(clear - RAIL RUNI; lia)) as (HV1 & B1 & ST1 & WS1).
  pose proof (wrap_st_wupdG sL (ai0 - cs_avail_in (ds_strm sL))) as WR1.
  destruct (hw_st_so_inv (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, WSL; lia)) as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  pose proof (wrap_hw_stG (st_wupd sL (ai0 - cs_avail_in (ds_strm sL)))) as WR2.
  assert (HX2 : exists s2, s2 = sto_s2G ai0 sL) by (eexists; reflexivity). destruct HX2 as [s2 E2]. unfold sto_s2G in E2.
  rewrite <- E2 in HV2, B2, ST2, STR2, BS2, WSZ2, WS2, WR2.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2. pose proof (vi_ai _ HV2) as Vai2.
  assert (WS2' : ds_w_size s2 = WS) by (rewrite WS2, WS1; exact WSL).
  assert (ST2' : ds_strm s2 = ds_strm sL) by (rewrite ST2; exact ST1).
  assert (RAI2 : 0 <= cs_avail_in (ds_strm s2) < 2^31) by (rewrite ST2'; clear - RAIL RAI0; lia).
  pose proof (vi_hw _ HV1) as Vhw1.
  assert (STR1 : ds_strstart (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) = ds_strstart s2) by (rewrite STR2; reflexivity).
  assert (BS1 : ds_block_start (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) = ds_block_start s2) by (rewrite BS2; reflexivity).
  assert (AI1 : cs_avail_in (ds_strm (st_wupd sL (ai0 - cs_avail_in (ds_strm sL)))) = cs_avail_in (ds_strm s2)) by (rewrite ST1, ST2'; reflexivity).
  refine (sto_lasttG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL _ (1 - last) last (st_wupd sL (ai0 - cs_avail_in (ds_strm sL))) eq_refl Hlast
            ltac:(rewrite STR1; clear - Vstr2 Vbs2 WS2' HGEO; lia) Vhw1 ltac:(rewrite AI1; exact RAI2) ltac:(rewrite BS1; clear - Vstr2 Vbs2 WS2' HGEO; lia) _ _ _); rewrite <- E2.
  -
    intros Hl1. rewrite (tail_fdG flush ai0 sL last Hl1). rewrite fst_pr, snd_pr. unfold sto_s2G. rewrite <- E2.
    (* mmap-port           , 1.4 (as the 1.4 base W5V/U/Zg_sto): the finish_done return first sets bi_used = 8 *)
    change (bs_code finish_done) with 3. exact (sto_epibuG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX (1 - last) s2 3).
  -
    intros Hl0 NF1 NF2 HAI HSB. rewrite (tail_bdG flush ai0 sL last s2 E2 Hl0 NF1 NF2 HAI HSB). rewrite fst_pr, snd_pr.
    change (bs_code block_done) with 1. exact (sto_epiG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX (1 - last) s2 1).
  -
    intros Hl0 HC. change ((negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm s2) =? 0) && (ds_strstart s2 =? ds_block_start s2)) = false)
      with (sto_condG flush s2 = false) in HC.
    rewrite (tail_fillG flush ai0 sL last s2 E2 Hl0 HC) in RM |- *.
    refine (sto_slide2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL _ s2 HV2 WS2' RAI2 _).

    destruct (slide3_so_inv s2 (ds_window_size s2 - ds_strstart s2) HV2 ltac:(rewrite WS2'; lia) ltac:(rewrite Vwsz2; reflexivity)) as (HV3 & B3 & ST3 & WS3 & Eh3 & Hh3).
    pose proof (wrap_st_slide3G s2 (ds_window_size s2 - ds_strstart s2)) as WR3.
    assert (HX3 : exists s3, s3 = fst (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))) by (eexists; reflexivity). destruct HX3 as [s3 E3].
    assert (HXh : exists hv, hv = snd (st_slide3 s2 (ds_window_size s2 - ds_strstart s2))) by (eexists; reflexivity). destruct HXh as [hv Eh].
    unfold sto_s4G in RM |- *.
    rewrite <- E3 in HV3, B3, ST3, WS3, Eh3, WR3, RM |- *. rewrite <- Eh in Eh3, Hh3, RM |- *.
    pose proof (vi_ai _ HV3) as Vai3.
    assert (WS3' : ds_w_size s3 = WS) by (rewrite WS3; exact WS2').
    assert (TIE3 : din_tie inp s3) by (split; [rewrite ST3, ST2'; exact INPL| exact TIEB]).
    assert (RAI3 : cs_avail_in (ds_strm s3) < 2^31) by (rewrite ST3; clear - RAI2; lia).
    assert (RHV3 : 0 <= hv /\ ds_strstart s3 + hv <= 2 * WS) by (clear - Eh3 Hh3 WS3'; lia).
    assert (WRAP3 : ds_wrap s3 <> 2) by (rewrite WR3, WR2, WR1, W11; exact WRX).
    refine (sto_read2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HADL _ s3 hv HV3 TIE3 WS3' WRAP3 RAI3 RHV3 _).

    assert (Hfm : 0 <= fmin hv (cs_avail_in (ds_strm s3)) <= hv /\ fmin hv (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)).
    { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) hv); clear - Hh3 Vai3 H; lia. }
    destruct (fillw_so_inv s3 (fmin hv (cs_avail_in (ds_strm s3))) HV3 ltac:(rewrite WS3'; lia) ltac:(clear - Hfm; lia) ltac:(clear - Hfm Eh3 WS3; lia)) as (HV4 & B4 & WS4).
    destruct (hw_st_so_inv (st_fillw s3 (fmin hv (cs_avail_in (ds_strm s3)))) HV4 ltac:(rewrite WS4, WS3'; lia)) as (HV5 & B5 & ST5 & _).
    assert (HX5 : exists s5, s5 = hw_st (st_fillw s3 (fmin hv (cs_avail_in (ds_strm s3))))) by (eexists; reflexivity). destruct HX5 as [s5 E5].
    rewrite <- E5 in HV5, B5, ST5, RM |- *.
    destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
    destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PBS2 & _ & AO2 & _).
    destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PBS3 & _ & AO3 & _).
    destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PBS4 & _ & AO4 & _).
    destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PB5 & WZ5 & AO5 & _).
    assert (LBS5 : ds_lit_bufsize s5 = LB) by (rewrite LB5, LB4, LB3, LB2, LB1, W2; exact LBX).
    assert (PBS5 : ds_pending_buf_size s5 = LB * 4) by (rewrite PB5, PBS4, PBS3, PBS2, PBS1, W3, Hpbs, LBX; reflexivity).
    assert (WS5 : ds_w_size s5 = WS) by (rewrite WZ5, WS4; exact WS3').
    assert (AO5' : cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm sL)) by (rewrite AO5, AO4, AO3, AO2, AO1; reflexivity).
    assert (RAO5 : 0 <= cs_avail_out (ds_strm s5) < 2^31) by (rewrite AO5'; clear - AOL AO HaoL; lia).
    assert (RAI5 : cs_avail_in (ds_strm s5) < 2^31) by (rewrite E5; pose proof (ai_hw_fillwG s3 (fmin hv (cs_avail_in (ds_strm s3))) ltac:(clear - Hfm; lia)); clear - RAI3 H; lia).
    assert (FOK5 : so_final_ok s5 flush).
    { apply final_ok_intro; [exact HV5| rewrite LBS5; lia| | | | |].
      - rewrite P5, P4, P3, P2, P1. exact HpL.
      - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
      - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
      - rewrite PBS5, LBS5. reflexivity.
      - clear - RAO5; lia. }
    exact (sto_finalG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB s5 HV5 WS5 PBS5 LBS5 RAI5 RAO5 FOK5 RM).
Qed.
End BODY.

Lemma land7_modG : forall a, Z.land a 7 = a mod 8.
Proof. intros a. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Ltac stepU :=
  (let symaddr_p1 := constr:(symaddr (Symbols.Ubsan.s_deflate_stored + 0xa8)%Z) in lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 symaddr_p1) _ _ _ _) => fail (* mmap-port 1.4: Z_STO_HEAD         (1.3.1:        ) *)
  | |- evt _ _ (MS _ _ (if ?c then ?t else ?e) _ _ _ _) => rewrite ?land7_modG; first [br_false | br_true | let K := fresh "KB" in br_cases K; try solve [exfalso; lia]]
  | _ => first [zs | lazymatch goal with |- evt _ _ (MS _ _ ?pc _ _ _ _) => fail 1 "ZSFAIL" pc end]
  end).

Theorem deflate_stored_specG : tr_stored_block_stmtG -> tr_flush_bits_stmtG -> adler32_stmt -> deflate_stored_stmtG.
Proof.
  intros HTSB HTFB HADL. unfold deflate_stored_stmtG.
  intros until m. intros DR SZ DIN TIE DOUT MI STK LO SP16 BEL IO SE HFL PBS WRAP AIN RAO ROOM -> ->.
  unfold Z_DEFLATE_STORED.
  set (r := mkSR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  pose proof SZ as (SZw & SZh & SZl).
  pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw & Rgh & Rgl).
  assert (LAY : dlay_okG L WS HS LB) by (rewrite <- SZw, <- SZh, <- SZl; exact (stg_lay _ _ _ _ (proj2 DR))).
  assert (BKs : blk_ok (dl_As L) DS_SIZE) by (destruct LAY; assumption). unfold blk_ok in BKs.
  assert (BKs16 : dl_As L mod 16 = 0) by apply BKs.
  assert (BKS : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63) by (destruct LAY; assumption).
  assert (BKw : blk_ok (dl_Aw L) (2 * WS)) by (destruct LAY; assumption). unfold blk_ok in BKw.
  assert (BKp : blk_ok (dl_Ap L) (2 * WS)) by (destruct LAY; assumption). unfold blk_ok in BKp.
  assert (BKh : blk_ok (dl_Ah L) (2 * HS)) by (destruct LAY; assumption). unfold blk_ok in BKh.
  assert (BKb : blk_ok (dl_Ab L) (4 * LB)) by (destruct LAY; assumption). unfold blk_ok in BKb.
  assert (HGEO : 512 <= WS <= 32768 /\ 128 <= LB <= 32768) by lia.
  assert (CTX : sto_ctxG L WS HS LB inp rest0 lo r m) by (constructor; assumption).
  pose proof SE as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai.

  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. pose proof ROOM as R0. rewrite (deflate_stored_tailG d flush WS LB SE SZw SZl ltac:(lia)) in R0.
    eapply Nat.le_trans; [| exact R0]. eapply Nat.le_trans. 2: apply ole_tailG. apply ole_loop. }

  lay_openG LAY. pose proof BEL as BEL0. below_openG BEL0. pose proof IO as I0. io_openG I0. unfold Z_STORED_STACK in LO.
  pose proof (munch_refl (slow_WG L WS HS LB rest0 lo r) m) as MU. unfold slow_WG in MU. cbn [r_sp r] in MU.
  pose proof (wmono_refl RtImageU.rtu_psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUf. pose proof (wmono_refl RtImageU.rtu_psegs m) as WMf.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof DR as [ZS ST]. open_DSTG ST. clear LAY0. open_A GA. open_zs ZS.
  carve_frame 112%nat STK.
  repeat stepU.
  all: name_mem mP.
  (* mmap-port 1.4: the kit's sto_c26 is now the pair (s9 = flush != 0, s6 = flush == 4), as the 1.4 base W5V/U/Zg_sto *)
  all: destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Zg_sto_kit.sto_c26 flush HFL) as [C26a C26b]; rewrite ?C26a, ?C26b.
  all: lazymatch type of KB with
       | _ < _ => replace (wz (ds_pending_buf_size d + -5)) with (wz (mbG WS LB))
           by (f_equal; unfold mbG, MIN; rewrite wrap32_mod; destruct (Z.ltb_spec WS (LB * 4 - 5)); rewrite Z.mod_small by lia; lia)
       | _ <= _ => replace (wz (ds_w_size d)) with (wz (mbG WS LB))
           by (f_equal; unfold mbG, MIN; rewrite wrap32_mod; destruct (Z.ltb_spec WS (LB * 4 - 5)); rewrite Z.mod_small by lia; lia)
       end.
  all: assert (SI : STOINVG L WS HS LB flush rest0 lo r m d mP)
    by (split;
        [ apply (DREPG_agree m mP L d DR);
          [ eapply ag_blocksG_munch; [exact (stg_lay _ _ _ _ (proj2 DR))| lia| lia| lia| exact MUf| exact WMf| | | | |]; cbn [disjoint_from]; slia
          | apply (agree_on_of_munch [(lo, bv_unsigned sp)]); [exact MUf| exact WMf| lia| lia| cbn [disjoint_from]; slia] ]
        | split; [exact SZ|];
          split; [apply (dout_munch _ m mP L rest0 _ DOUT RMd MUf WMf); cbn [disjoint_from]; slia|];
          split; [exact RMd|]; split; [exact FR|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| eassumption] ]).
  all: pose proof (sto_bodyG L WS HS LB flush (cs_avail_in (ds_strm d)) inp rest0 lo r F fc m CTX HFL HTSB HTFB HADL HGEO d SE SZw SZl WRAP TIE AIN (proj2 RAO) eq_refl
                ltac:(constructor; exact ROOM)) as BODY.
  all: unfold TKG in BODY.
  (* mmap-port 1.4 (as the 1.4 base W5V/U/Zg_sto): s9 = flush != 0 is computed as sltu without the mod *)
  all: try replace (Z.b2z (0 <? flush)) with (if flush =? 0 then 0 else 1)
         by (destruct (Z.eqb_spec flush 0) as [E0|E0]; [subst flush; reflexivity| destruct (Z.ltb_spec 0 flush); [reflexivity| lia]]).
  all: rewrite <- (Z_to_bv_bv_unsigned s3).
  all: eapply evt_mono; [eapply BODY; exact SI|].
  all: intros ms' P; rewrite Z_to_bv_bv_unsigned; exact P.
Qed.
