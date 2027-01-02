(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq Deflate Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU DAUSImg ShadowA LayoutA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_iendStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA A_drkStmtS ZdEndStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation ab3_addr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr.
#[local] Abbreviation ab3_size := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size.
#[local] Abbreviation shz0 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0.
#[local] Abbreviation drk_status_ok := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.drk_status_ok.
#[local] Abbreviation srep_defA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA.
#[local] Abbreviation srep_infA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA.
#[local] Abbreviation bmapA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA.
#[local] Abbreviation ade_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndStmtAS.ade_cellsA.
#[local] Abbreviation aie_strm := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iendStmtS.aie_strm.
#[local] Abbreviation IE_HEAD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iendStmtS.IE_HEAD.
#[local] Abbreviation IE_SYNC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_iendStmtS.IE_SYNC.

 
 
 

Lemma wr_subCE : forall segs (m : mem) a n b k, Mem.wr_at segs m a n -> a <= b -> 0 <= k -> b + k <= a + n ->
  Mem.wr_at segs m b k.
Proof.
  intros segs m a n b k (H0 & H1 & H2) Hab Hk Hbk. split; [lia|]. split; [lia|].
  intros i Hi. replace (b + i) with (a + (b - a + i)) by lia. apply H2. lia.
Qed.

Lemma rw_C8CE : forall (m : mem) a v, MemRel.cell psegsAUS m a 8 v -> Mem.wr_at psegsAUS m a 8 ->
  rw_cells psegsAUS m a [C8 (wz v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _). split.
  - exact (CellBridge.cell_ro_cells_C8 psegsAUS m a v C W0 W1).
  - exact W.
Qed.

Lemma rw_C4CE : forall (m : mem) a v, MemRel.cell psegsAUS m a 4 v -> Mem.wr_at psegsAUS m a 4 ->
  rw_cells psegsAUS m a [C4 (wz v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _). split.
  - exact (CellBridge.cell_ro_cells_C4 psegsAUS m a v C W0 W1).
  - exact W.
Qed.

Lemma rw84_joinCE : forall segs (m : mem) A a b, rw_cells segs m A [C8 a] -> rw_cells segs m (A + 8) [C4 b] ->
  rw_cells segs m A [C8 a; C4 b].
Proof.
  intros segs m A a b Ha Hb. apply (proj2 (ABytes.rw_cells_app segs m A [C8 a] [C4 b])).
  split; [exact Ha| exact Hb].
Qed.

Lemma rw4_joinCE : forall segs (m : mem) A a b c d,
  rw_cells segs m A [C8 a] -> rw_cells segs m (A + 8) [C8 b] -> rw_cells segs m (A + 16) [C8 c] ->
  rw_cells segs m (A + 24) [C8 d] -> rw_cells segs m A [C8 a; C8 b; C8 c; C8 d].
Proof.
  intros segs m A a b c d Ha Hb Hc Hd.
  apply (proj2 (ABytes.rw_cells_app segs m A [C8 a] [C8 b; C8 c; C8 d])). split; [exact Ha|].
  change (Z.of_nat (cells_size [C8 a])) with 8.
  apply (proj2 (ABytes.rw_cells_app segs m (A + 8) [C8 b] [C8 c; C8 d])). split; [exact Hb|].
  change (Z.of_nat (cells_size [C8 b])) with 8.
  apply (proj2 (ABytes.rw_cells_app segs m (A + 8 + 8) [C8 c] [C8 d])). split.
  - replace (A + 8 + 8) with (A + 16) by lia. exact Hc.
  - change (Z.of_nat (cells_size [C8 c])) with 8. replace (A + 8 + 8 + 8) with (A + 24) by lia. exact Hd.
Qed.

 
Lemma zsrep_cellsCE : forall mok za zf (m : mem) pv S z, ZRepA.zsrepA mok za zf m pv S z ->
  rw_cells psegsAUS m (pv + 56) [C8 (wz S); C8 (wz za); C8 (wz zf); C8 (wz 0)] /\ 0 < pv /\ pv mod 8 = 0.
Proof.
  intros mok za zf m pv S z H. unfold ZRepA.zsrepA in H.
  destruct H as (C1 & C2 & C3 & C4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & _).
  split; [|split; [exact P0| exact P8]].
  apply rw4_joinCE; [exact C1| | | ].
  - replace (pv + 56 + 8) with (pv + 64) by lia. exact C2.
  - replace (pv + 56 + 16) with (pv + 72) by lia. exact C3.
  - replace (pv + 56 + 24) with (pv + 80) by lia. exact C4.
Qed.

 
Lemma grant_neqCE : forall hdr L b1 b2 p1 n1 p2 n2, ZRepA.grant_atA hdr L b1 p1 n1 -> ZRepA.grant_atA hdr L b2 p2 n2 ->
  0 < n1 -> 0 < n2 -> (p1 + n1 <= p2 \/ p2 + n2 <= p1) -> b1 <> b2.
Proof.
  intros hdr L b1 b2 p1 n1 p2 n2 (k1 & L1 & E1 & _) (k2 & L2 & E2 & _) N1 N2 AP Eb. subst b2.
  rewrite L1 in L2. injection L2 as <-. lia.
Qed.

 
Lemma nodup5CE : forall (a b c d e : N), a <> b -> a <> c -> a <> d -> a <> e -> b <> c -> b <> d -> b <> e -> c <> d ->
  c <> e -> d <> e -> List.NoDup [a; b; c; d; e].
Proof.
  intros a b c d e H1 H2 H3 H4 H5 H6 H7 H8 H9 H10.
  apply NoDup_cons; [intros Hin; simpl in Hin;
    repeat match type of Hin with _ \/ _ => destruct Hin as [Hin|Hin] end; try contradiction; congruence|].
  apply NoDup_cons; [intros Hin; simpl in Hin;
    repeat match type of Hin with _ \/ _ => destruct Hin as [Hin|Hin] end; try contradiction; congruence|].
  apply NoDup_cons; [intros Hin; simpl in Hin;
    repeat match type of Hin with _ \/ _ => destruct Hin as [Hin|Hin] end; try contradiction; congruence|].
  apply NoDup_cons; [intros Hin; simpl in Hin;
    repeat match type of Hin with _ \/ _ => destruct Hin as [Hin|Hin] end; try contradiction; congruence|].
  apply NoDup_cons; [intros Hin; simpl in Hin; contradiction| apply NoDup_nil].
Qed.

 
Lemma status_okCE : forall ds, Deflate.deflateStateCheck ds = false -> drk_status_ok (ds_status ds).
Proof.
  intros ds H. unfold Deflate.deflateStateCheck in H. cbv zeta in H. apply negb_false_iff in H.
  rewrite !orb_true_iff in H. unfold A_drkStmtS.drk_status_ok.
  destruct H as [[[[[[[H|H]|H]|H]|H]|H]|H]|H]; apply Z.eqb_eq in H; rewrite H;
    unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE;
    cbn [In]; repeat first [left; reflexivity | right].
Qed.

 
Lemma seq_coreCE : forall s s', ZiSeqR.SEQr s s' ->
  is_mode s' = is_mode s /\ is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s.
Proof.
  intros s s' ((E & _) & _). unfold InflateIeq.icoreq in E. injection E. intros.
  split; [congruence| split; congruence].
Qed.

Lemma hka_fa_hdrCE : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA.
Proof. change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32. lia. Qed.

 
 
 

Lemma srep_defA_hz_cellsA : forall (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z)
    (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (ds : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state),
  0 <= hdr ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds ->
  exists (iP iH iR iW : N) (kS kP kH kR kW : ablk3),
    ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
    /\ L (ds_self_blk ds) = Some kS /\ L iP = Some kP /\ L iH = Some kH /\ L iR = Some kR /\ L iW = Some kW
    /\ List.NoDup [iP; iH; iR; iW; ds_self_blk ds]
    /\ ab3_addr kS + hdr + 128 <= ab3_addr kS + ab3_size kS
    /\ rw_cells psegsAUS m (pv + 56) [C8 (wz (ab3_addr kS + hdr)); C8 (wz za); C8 (wz zf); C8 (wz 0)]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr) [C8 (wz pv); C4 (wz (ds_status ds))]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr + 16) [C8 (wz (ab3_addr kP + hdr))]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr + 96) [C8 (wz (ab3_addr kW + hdr))]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr + 112) [C8 (wz (ab3_addr kR + hdr))]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr + 120) [C8 (wz (ab3_addr kH + hdr))]
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false /\ drk_status_ok (ds_status ds)
    /\ pv mod 8 = 0 /\ shz0 psegsAUS m pv 112.
Proof.
  intros za zf hdr m L HA pv z ds H0 (ds' & DQ & (S & p & gh & SAt) & R4 & LG & SY & RD).
  unfold ZdRepA.srep_defA_at_hz in SAt.
  destruct SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & DR & DZ & DB & WA & PA & HD & PB & BLK & WR & AP & IV & SHD).
  assert (Est : ds_status ds' = ds_status ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  assert (Esf : ds_self_blk ds' = ds_self_blk ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  assert (Ewn : ds_window_blk ds' = ds_window_blk ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  assert (Epv : ds_prev_blk ds' = ds_prev_blk ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  assert (Ehd : ds_head_blk ds' = ds_head_blk ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  assert (Epb : ds_pending_buf_blk ds' = ds_pending_buf_blk ds) by (pose proof (ZdTwinU.DEQs_f _ _ DQ); tauto).
  destruct BLK as (GS & GW & GP & GH & GB & _).
  destruct GW as (iW & EiW & GWg). destruct GP as (iR & EiR & GPg). destruct GH as (iH & EiH & GHg).
  destruct GB as (iP & EiP & GBg).
  pose proof GS as (kS & LS & ES & ZS2). pose proof GWg as (kW & LW & EW & _). pose proof GPg as (kR & LR & ER & _).
  pose proof GHg as (kH & LH & EH & _). pose proof GBg as (kP & LP & EP & _).
  destruct DZ as (WBt & HBt & WSz & _ & HSz & _ & _ & LBz & _ & LWl & LPl & LHl & LPBl & _).
  assert (Pw : 0 < 2 ^ ds_w_bits ds') by (apply Z.pow_pos_nonneg; lia).
  assert (Ph : 0 < 2 ^ ds_hash_bits ds') by (apply Z.pow_pos_nonneg; lia).
  assert (Pl : 0 < 2 ^ (ds_hash_bits ds' - 1)) by (apply Z.pow_pos_nonneg; lia).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *.
  assert (Lw0 : 0 < arr_len (ds_window ds')) by (clear - LWl WSz Pw; lia).
  assert (Lp0 : 0 < 2 * arr_len (ds_prev ds')) by (clear - LPl WSz Pw; lia).
  assert (Lh0 : 0 < 2 * arr_len (ds_head ds')) by (clear - LHl HSz Ph; lia).
  assert (Lb0 : 0 < arr_len (ds_pending_buf ds')) by (clear - LPBl LBz Pl; lia).
  assert (Ls0 : 0 < 5968) by lia.
  unfold ZdRepA.dsk_apartA in AP. cbn [ZdRepA.all_apartA] in AP.
  destruct AP as (F1 & F2 & F3 & F4 & F5 & _).
  rewrite !Forall_cons_iff in F1. rewrite !Forall_cons_iff in F2. rewrite !Forall_cons_iff in F3.
  rewrite !Forall_cons_iff in F4. rewrite !Forall_cons_iff in F5.
  cbn [fst snd] in F1, F2, F3, F4, F5.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in F1, F2.
  

  assert (nPH : iP <> iH)
    by (apply (grant_neqCE hdr L iP iH _ _ _ _ GBg GHg); [exact Lb0| exact Lh0| clear - F5; lia]).
  assert (nPR : iP <> iR)
    by (apply (grant_neqCE hdr L iP iR _ _ _ _ GBg GPg); [exact Lb0| exact Lp0| clear - F4; lia]).
  assert (nPW : iP <> iW)
    by (apply (grant_neqCE hdr L iP iW _ _ _ _ GBg GWg); [exact Lb0| exact Lw0| clear - F3; lia]).
  assert (nPS : iP <> ds_self_blk ds')
    by (apply (grant_neqCE hdr L iP _ _ _ _ _ GBg GS); [exact Lb0| exact Ls0| clear - F2; lia]).
  assert (nHR : iH <> iR)
    by (apply (grant_neqCE hdr L iH iR _ _ _ _ GHg GPg); [exact Lh0| exact Lp0| clear - F4; lia]).
  assert (nHW : iH <> iW)
    by (apply (grant_neqCE hdr L iH iW _ _ _ _ GHg GWg); [exact Lh0| exact Lw0| clear - F3; lia]).
  assert (nHS : iH <> ds_self_blk ds')
    by (apply (grant_neqCE hdr L iH _ _ _ _ _ GHg GS); [exact Lh0| exact Ls0| clear - F2; lia]).
  assert (nRW : iR <> iW)
    by (apply (grant_neqCE hdr L iR iW _ _ _ _ GPg GWg); [exact Lp0| exact Lw0| clear - F3; lia]).
  assert (nRS : iR <> ds_self_blk ds')
    by (apply (grant_neqCE hdr L iR _ _ _ _ _ GPg GS); [exact Lp0| exact Ls0| clear - F2; lia]).
  assert (nWS : iW <> ds_self_blk ds')
    by (apply (grant_neqCE hdr L iW _ _ _ _ _ GWg GS); [exact Lw0| exact Ls0| clear - F2; lia]).
  clear F1 F2 F3 F4 F5.
  destruct WR as (WS & _ & _ & _ & _ & _).
  destruct (zsrep_cellsCE _ _ _ _ _ _ _ ZS) as (CSt0 & P0 & P8).
  assert (AS : ab3_addr kS + hdr = S) by (unfold ArmStmtSAU.ab3_addr; clear - ES; lia).
  assert (AP' : ab3_addr kP + hdr = DSLayout.p_pending_buf p) by (unfold ArmStmtSAU.ab3_addr; clear - EP; lia).
  assert (AW' : ab3_addr kW + hdr = DSLayout.p_window p) by (unfold ArmStmtSAU.ab3_addr; clear - EW; lia).
  assert (AR' : ab3_addr kR + hdr = DSLayout.p_prev p) by (unfold ArmStmtSAU.ab3_addr; clear - ER; lia).
  assert (AH' : ab3_addr kH + hdr = DSLayout.p_head p) by (unfold ArmStmtSAU.ab3_addr; clear - EH; lia).
  assert (A1 : ds_pending_buf_blk ds = Some iP) by (rewrite <- Epb; exact EiP).
  assert (A2 : ds_head_blk ds = Some iH) by (rewrite <- Ehd; exact EiH).
  assert (A3 : ds_prev_blk ds = Some iR) by (rewrite <- Epv; exact EiR).
  assert (A4 : ds_window_blk ds = Some iW) by (rewrite <- Ewn; exact EiW).
  assert (A5 : L (ds_self_blk ds) = Some kS) by (rewrite <- Esf; exact LS).
  assert (ND : List.NoDup [iP; iH; iR; iW; ds_self_blk ds])
    by (rewrite <- Esf; exact (nodup5CE _ _ _ _ _ nPH nPR nPW nPS nHR nHW nHS nRW nRS nWS)).
  assert (SZ : ab3_addr kS + hdr + 128 <= ab3_addr kS + ab3_size kS)
    by (unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size; clear - ES ZS2; lia).
  assert (CSt : rw_cells psegsAUS m (pv + 56) [C8 (wz (ab3_addr kS + hdr)); C8 (wz za); C8 (wz zf); C8 (wz 0)])
    by (rewrite AS; exact CSt0).
  assert (CS0 : rw_cells psegsAUS m (ab3_addr kS + hdr) [C8 (wz pv); C4 (wz (ds_status ds))]).
  { rewrite AS. apply rw84_joinCE.
    - apply rw_C8CE.
      + pose proof SC as c. apply DS6a.ds6a_strm in c. rewrite Z.add_0_r, PS in c. exact c.
      + apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia].
    - apply rw_C4CE.
      + pose proof SC as c. apply DS6a.ds6a_status in c. rewrite <- Est. exact c.
      + apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia]. }
  assert (CP : rw_cells psegsAUS m (ab3_addr kS + hdr + 16) [C8 (wz (ab3_addr kP + hdr))]).
  { rewrite AS, AP'. apply rw_C8CE.
    - pose proof SC as c. apply DS6a.ds6a_pending_buf in c. exact c.
    - apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia]. }
  assert (CW : rw_cells psegsAUS m (ab3_addr kS + hdr + 96) [C8 (wz (ab3_addr kW + hdr))]).
  { rewrite AS, AW'. apply rw_C8CE.
    - pose proof SC as c. apply DS6a.ds6a_window in c. exact c.
    - apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia]. }
  assert (CR : rw_cells psegsAUS m (ab3_addr kS + hdr + 112) [C8 (wz (ab3_addr kR + hdr))]).
  { rewrite AS, AR'. apply rw_C8CE.
    - pose proof SC as c. apply DS6a.ds6a_prev in c. exact c.
    - apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia]. }
  assert (CH : rw_cells psegsAUS m (ab3_addr kS + hdr + 120) [C8 (wz (ab3_addr kH + hdr))]).
  { rewrite AS, AH'. apply rw_C8CE.
    - pose proof SC as c. apply DS6a.ds6a_head in c. exact c.
    - apply (wr_subCE _ _ S 5968); [exact WS| lia| lia| lia]. }
  destruct LG as (DC & _).
  pose proof (status_okCE ds DC) as DO.
  destruct SHD as (SH1 & _). rewrite PS in SH1.
  exists iP, iH, iR, iW, kS, kP, kH, kR, kW.
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj LP (conj LH (conj LR (conj LW (conj ND (conj SZ
         (conj CSt (conj CS0 (conj CP (conj CW (conj CR (conj CH (conj DC (conj DO (conj P8 SH1)))))))))))))))))))).
Qed.

 
 
 

Lemma srep_infA_hz_cellsA : forall (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z)
    (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state),
  0 <= hdr ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_hz za zf hdr m L HA pv z st ->
  exists (kS : ablk3) (W : Z),
    pv mod 8 = 0
    /\ L (is_self_blk st) = Some kS
    /\ ab3_addr kS + hdr + 128 <= ab3_addr kS + ab3_size kS
    /\ (forall iW, is_window_blk st = Some iW -> exists kW, L iW = Some kW /\ W = ab3_addr kW + hdr /\ iW <> is_self_blk st)
    /\ (is_window_blk st = None -> W = 0)
    /\ rw_cells psegsAUS m (pv + 56) [C8 (wz (ab3_addr kS + hdr)); C8 (wz za); C8 (wz zf); C8 (wz 0)]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr) [C8 (wz pv); C4 (wz (is_mode st))]
    /\ rw_cells psegsAUS m (ab3_addr kS + hdr + 88) [C8 (wz W)]
    /\ HEAD <= is_mode st <= SYNC /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateStateCheck st = false
    /\ shz0 psegsAUS m pv 112.
Proof.
  intros za zf hdr m L HA pv z st H0 (s' & SQ & S & W & h & SAt).
  unfold ZiRepA.srep_infA_at_hz in SAt.
  destruct SAt as (ZS & GZ & SC & LN & WK & CD & WN & RG & BLK & WRb & APt & IV & SHD).
  destruct (seq_coreCE _ _ SQ) as (Emd & Esf & Ewn).
  destruct BLK as (GS & GW).
  pose proof GS as (kS & LS & ES & ZS2).
  destruct IV as (_ & SLO & SHI & _ & _ & _ & WP & WNZ & _).
  destruct WRb as (WS & _ & _).
  destruct APt as (AP1 & AP2).
  destruct SHD as (SH1 & _).
  destruct RG as (MR & _).
  destruct (zsrep_cellsCE _ _ _ _ _ _ _ ZS) as (CSt0 & P0 & P8).
  unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in *.
  assert (AS : ab3_addr kS + hdr = S) by (unfold ArmStmtSAU.ab3_addr; clear - ES; lia).
  assert (B1 : L (is_self_blk st) = Some kS) by (rewrite <- Esf; exact LS).
  assert (B2 : ab3_addr kS + hdr + 128 <= ab3_addr kS + ab3_size kS)
    by (unfold ArmStmtSAU.ab3_addr, ArmStmtSAU.ab3_size; clear - ES ZS2; lia).
  assert (B3 : forall iW, is_window_blk st = Some iW ->
                 exists kW, L iW = Some kW /\ W = ab3_addr kW + hdr /\ iW <> is_self_blk st).
  { intros iW EiW. rewrite <- Ewn in EiW.
    assert (WN0 : W <> 0) by (intros E0; apply WP in E0; congruence).
    unfold ZRepA.ogrant_atA in GW. rewrite EiW in GW. cbv beta iota in GW.
    pose proof GW as (kW & LW & EW & _).
    destruct (WNZ WN0) as (WB & LWin & _).
    assert (Pw : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; lia).
    pose proof (AP2 WN0) as (_ & AP3).
    exists kW. split; [exact LW|]. split; [unfold ArmStmtSAU.ab3_addr; lia|].
    rewrite <- Esf. apply (grant_neqCE hdr L iW (is_self_blk s') W (arr_len (is_window s')) S 7176 GW GS);
      [clear - LWin Pw; lia| lia| clear - AP3; lia]. }
  assert (B4 : is_window_blk st = None -> W = 0).
  { intros EN. apply WP. rewrite Ewn. exact EN. }
  assert (B5 : rw_cells psegsAUS m (pv + 56) [C8 (wz (ab3_addr kS + hdr)); C8 (wz za); C8 (wz zf); C8 (wz 0)])
    by (rewrite AS; exact CSt0).
  assert (B6 : rw_cells psegsAUS m (ab3_addr kS + hdr) [C8 (wz pv); C4 (wz (is_mode st))]).
  { rewrite AS. apply rw84_joinCE.
    - apply rw_C8CE.
      + pose proof SC as c. apply ISLayout.isl_strm in c. rewrite Z.add_0_r in c. exact c.
      + apply (wr_subCE _ _ S 7176); [exact WS| lia| lia| lia].
    - apply rw_C4CE.
      + pose proof SC as c. apply ISLayout.isl_mode in c. rewrite <- Emd. exact c.
      + apply (wr_subCE _ _ S 7176); [exact WS| lia| lia| lia]. }
  assert (B7 : rw_cells psegsAUS m (ab3_addr kS + hdr + 88) [C8 (wz W)]).
  { rewrite AS. apply rw_C8CE.
    - pose proof SC as c. apply ISLayout.isl_window in c. exact c.
    - apply (wr_subCE _ _ S 7176); [exact WS| lia| lia| lia]. }
  assert (B8 : HEAD <= is_mode st <= SYNC) by (rewrite <- Emd; exact MR).
  assert (B9 : Inflate.inflateStateCheck st = false).
  { unfold Inflate.inflateStateCheck. apply orb_false_iff. split; apply Z.ltb_ge; lia. }
  exists kS, W.
  exact (conj P8 (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj B8 (conj B9 SH1)))))))))).
Qed.

 
 
 

Lemma srep_defA_entryA : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
      (z : zstrm) (ds : deflate_state),
    srep_defA m (bmapA bl LBL) HA pv z ds ->
    exists (kP kH kR kW kS : ablk3) (iP iH iR iW : N),
      ds_pending_buf_blk ds = Some iP /\ ds_head_blk ds = Some iH /\ ds_prev_blk ds = Some iR /\ ds_window_blk ds = Some iW
      /\ bmapA bl LBL (ds_self_blk ds) = Some kS /\ bmapA bl LBL iP = Some kP /\ bmapA bl LBL iH = Some kH
      /\ bmapA bl LBL iR = Some kR /\ bmapA bl LBL iW = Some kW
      /\ ab3_addr kS + 32 + 128 <= ab3_addr kS + ab3_size kS
      /\ ade_cellsA m pv (ab3_addr kS + 32) 0 (ds_status ds) (ab3_addr kP + 32) (ab3_addr kH + 32) (ab3_addr kR + 32)
                    (ab3_addr kW + 32)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.deflateStateCheck ds = false /\ drk_status_ok (ds_status ds) /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z ds H.
  destruct (srep_defA_hz_cellsA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA)
              m (bmapA bl LBL) HA pv z ds hka_fa_hdrCE H)
    as (iP & iH & iR & iW & kS & kP & kH & kR & kW & A1 & A2 & A3 & A4 & A5 & B1 & B2 & B3 & B4 & _ & SZ
        & CSt & CS0 & CP & CW & CR & CH & DC & DO & P8 & _).
  exists kP, kH, kR, kW, kS, iP, iH, iR, iW.
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj B1 (conj B2 (conj B3 (conj B4 (conj SZ
         (conj (conj CSt (conj CS0 (conj CP (conj CW (conj CR CH))))) (conj DC (conj DO P8))))))))))))).
Qed.

Lemma srep_infA_entryA : forall (m : mem) (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (HA : Z -> option Z) (pv : Z)
      (z : zstrm) (st : inflate_state),
    srep_infA m (bmapA bl LBL) HA pv z st ->
    exists (kS : ablk3) (W : Z),
      bmapA bl LBL (is_self_blk st) = Some kS /\ ab3_addr kS + 32 + 96 <= ab3_addr kS + ab3_size kS
      /\ match is_window_blk st with
         | Some iW => exists kW, bmapA bl LBL iW = Some kW /\ W = ab3_addr kW + 32
         | None => W = 0
         end
      /\ rw_cells psegsAUS m (pv + 56) (aie_strm (ab3_addr kS + 32) AddrAUS.f_fa_zalloc_hook AddrAUS.f_fa_zfree_hook 0)
      /\ rw_cells psegsAUS m (ab3_addr kS + 32) [C8 (wz pv); C4 (wz (is_mode st))]
      /\ rw_cells psegsAUS m (ab3_addr kS + 32 + 88) [C8 (wz W)]
      /\ IE_HEAD <= is_mode st <= IE_SYNC /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateStateCheck st = false /\ pv mod 8 = 0.
Proof.
  intros m bl LBL HA pv z st H.
  destruct (srep_infA_hz_cellsA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA)
              m (bmapA bl LBL) HA pv z st hka_fa_hdrCE H)
    as (kS & W & P8 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & _).
  change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32 in B2, B3.
  exists kS, W.
  split; [exact B1|]. split; [lia|].
  split.
  { destruct (is_window_blk st) as [iW|] eqn:EW.
    - destruct (B3 iW eq_refl) as (kW & LW & EWa & _). exists kW. split; [exact LW| exact EWa].
    - exact (B4 eq_refl). }
  split; [exact B5|]. split; [exact B6|]. split; [exact B7|].
  split; [exact B8|]. split; [exact B9| exact P8].
Qed.
