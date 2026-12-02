(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame InitMem.
Open Scope Z_scope.

 
Lemma bytes_at_det_r : forall (m : mem) a bs1 bs2,
  bytes_at psegsS m a bs1 -> bytes_at psegsS m a bs2 -> length bs1 = length bs2 -> bs1 = bs2.
Proof.
  intros m a bs1 bs2 (_ & _ & H1) (_ & _ & H2) EL. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length bs1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi). exact (H2 i ltac:(lia)).
  - rewrite (proj2 (nth_error_None bs1 i) Hi), (proj2 (nth_error_None bs2 i) ltac:(lia)). reflexivity.
Qed.

Lemma rw_cells_recast_m_r : forall (m m' : mem) A cs cs',
  rw_cells psegsS m A cs -> rw_cells psegsS m A cs' -> cells_size cs = cells_size cs' ->
  rw_cells psegsS m' A cs' -> rw_cells psegsS m' A cs.
Proof.
  intros m m' A cs cs' [[W1 B1] _] [[W2 B2] _] ES H'.
  eapply rw_cells_recast; [exact H' | exact W1 | | exact ES].
  apply (bytes_at_det_r m A); [exact B1 | exact B2 |].
  rewrite (cells_bytes_length cs W1), (cells_bytes_length cs' W2). lia.
Qed.

Lemma rw_cells_cons_r : forall (m : mem) A c cs,
  rw_cells psegsS m A [c] -> rw_cells psegsS m (A + Z.of_nat (csize c)) cs -> rw_cells psegsS m A (c :: cs).
Proof.
  intros m A c cs H1 H2. change (c :: cs) with ([c] ++ cs). apply GzDeflBridgeP.rw_cells_app_d; [exact H1|].
  cbn [cells_size]. rewrite Nat.add_0_r. exact H2.
Qed.

Lemma buf_ok_move_r : forall (m m' : mem) L o a lo hi W,
  GzStateP.buf_ok psegsS m L o a lo hi -> munch W m m' -> wmono psegsS m m' ->
  (forall b s k, o = Some (b, s) -> L b = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  GzStateP.buf_ok psegsS m' L o a lo hi.
Proof.
  intros m m' L o a lo hi W H MU WM DJ.
  destruct o as [[b s]|]; [|exact I].
  destruct H as ((k & Lk & Ak & Nk) & R0 & R1 & j1 & j2 & RC).
  split; [exists k; auto|]. split; [exact R0|]. split; [exact R1|]. exists j1, j2.
  eapply rw_cells_transport; [exact RC | exact MU | exact WM |].
  eapply GzDeflBridgeP.disjoint_from_sub_d; [exact (DJ b s k eq_refl Lk) | lia | | lia].
  cbn [cells_size csize]. lia.
Qed.

Lemma msg_ok_move_r : forall (m m' : mem) L g ma W,
  GzStateP.msg_ok psegsS m L g ma -> munch W m m' -> wmono psegsS m m' ->
  (forall bm sm k, gz_msg g = GzMsg bm sm -> L bm = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  GzStateP.msg_ok psegsS m' L g ma.
Proof.
  intros m m' L g ma W HMSG MU WM DJM.
  unfold GzStateP.msg_ok in *.
  destruct (gz_msg g) as [|bm sm] eqn:EM; [exact HMSG|].
  destruct HMSG as (HE & HBm & HR). pose proof HBm as (km & Lkm & Akm & Nkm).
  split; [exact HE|]. split; [exact HBm|].
  eapply rw_cells_transport; [exact HR | exact MU | exact WM |].
  pose proof (DJM bm sm km eq_refl Lkm) as D.
  eapply GzDeflBridgeP.disjoint_from_sub_d; [exact D | lia | | lia]. cbn [cells_size csize]. lia.
Qed.

 
Lemma gz_cells_set_strm_r : forall g z ds z' ds' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_strm g = GzDef z ds ->
  GzStateP.gz_cells (gz_set_strm (GzDef z' ds') g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2.
Proof.
  intros g z ds z' ds' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 ES.
  unfold GzStateP.gz_cells.
  replace (GzStateP.gz_has_def g) with true by (unfold GzStateP.gz_has_def; rewrite ES; reflexivity).
  reflexivity.
Qed.

Lemma gz_blks_set_strm_r : forall g z ds z' ds',
  gz_strm g = GzDef z ds -> gz_def_blks ds' = gz_def_blks ds ->
  gz_blks (gz_set_strm (GzDef z' ds') g) = gz_blks g.
Proof.
  intros g z ds z' ds' ES ED. unfold gz_blks. rewrite ES.
  change (gz_strm (gz_set_strm (GzDef z' ds') g)) with (GzDef z' ds'). cbn [gz_strm_blks]. rewrite ED. reflexivity.
Qed.

Lemma gz_out_live_set_strm_r : forall g z ds z' ds',
  gz_strm g = GzDef z ds -> gz_out_live (gz_set_strm (GzDef z' ds') g) = gz_out_live g.
Proof. intros g z ds z' ds' ES. unfold gz_out_live. rewrite ES. reflexivity. Qed.



Lemma gzrep_drst_d : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (z : ZIface.zstrm)
    (ds : DeflateState.deflate_state) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (W : list (Z * Z))
    (ni ai no ao : Z),
  GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> gz_mode g = GZ_WRITE -> gz_strm g = GzDef z ds ->
  gz_def_blks ds' = gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
  munch W m m' -> wmono psegsS m m' -> (p + 248 <= AddrPS.img_lo \/ AddrPS.img_hi <= p) ->
  disjoint_from W p 136 ->
  (forall k, L (gz_path_blk g) = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  (forall bi si k, gz_in g = Some (bi, si) -> L bi = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  (forall bm sm k, gz_msg g = GzMsg bm sm -> L bm = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  (forall bo so k, gz_out g = Some (bo, so) -> L bo = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m (p + 136) ni ai no ao ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors m' (p + 136) ni ai no ao ->
  GzRepsC.gz_defrepC m' L (p + 136) z' ds' ->
  GzStateP.gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' L p (gz_set_strm (GzDef z' ds') g).
Proof.
  intros m m' L p g z ds z' ds' W ni ai no ao GR GW ES ED DB MU WM HP DJS DJP DJI DJM DJO ZC ZC' DR.
  destruct GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni0 & no0 & ao0 & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & Hr & (HPB & HPC & HMSG & HBUF & HSTRM) & Hb & Hm & Hap).
   
  assert (Hc' : exists zr1' zr2', length zr1' = 12%nat /\ length zr2' = 76%nat /\
            rw_cells psegsS m' p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni0 no0 ao0 pad1 pad2 zr1' zr2')).
  { rewrite GzDeflBridgeP.gz_cells_split_d in Hc. destruct (GzDeflBridgeP.rw_cells_split_d m p _ _ Hc) as [HPRE HSUF].
    rewrite (GzDeflBridgeP.gzc_pre_size_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 L1 L2) in HSUF.
    change (Z.of_nat 136) with 136 in HSUF.
    assert (PRE' : rw_cells psegsS m' p (GzDeflBridgeP.gzc_pre_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2)).
    { eapply rw_cells_transport; [exact HPRE | exact MU | exact WM |].
      rewrite (GzDeflBridgeP.gzc_pre_size_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 L1 L2). exact DJS. }
    unfold GzDeflBridgeP.gzc_suf_d in HSUF.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [] _ _ HSUF) as S0.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [_] _ _ HSUF) as S1.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [_; _] _ _ HSUF) as Z1.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [_; _; _] _ _ HSUF) as S3.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [_; _; _; _] _ _ HSUF) as S4.
    pose proof (GzDeflBridgeP.rw_cells_mid_d m (p + 136) [_; _; _; _; _] _ [] HSUF) as Z2.
    cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S0, S1, Z1, S3, S4, Z2.
    match type of S0 with rw_cells _ _ ?a _ => replace a with (p + 136) in S0 by (cbn; lia) end.
    match type of S1 with rw_cells _ _ ?a _ => replace a with (p + 144) in S1 by (cbn; lia) end.
    match type of Z1 with rw_cells _ _ ?a _ => replace a with (p + 148) in Z1 by (cbn; lia) end.
    match type of S3 with rw_cells _ _ ?a _ => replace a with (p + 160) in S3 by (cbn; lia) end.
    match type of S4 with rw_cells _ _ ?a _ => replace a with (p + 168) in S4 by (cbn; lia) end.
    match type of Z2 with rw_cells _ _ ?a _ => replace a with (p + 172) in Z2 by (cbn; lia) end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZdStmt2DP.zs_cursors in ZC, ZC'.
    destruct ZC as (C0 & C1 & C3 & C4). destruct ZC' as (C0' & C1' & C3' & C4').
    match type of C0 with rw_cells _ _ ?a _ => replace a with (p + 136) in C0 by (cbn; lia) end.
    match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 144) in C1 by (cbn; lia) end.
    match type of C3 with rw_cells _ _ ?a _ => replace a with (p + 160) in C3 by (cbn; lia) end.
    match type of C4 with rw_cells _ _ ?a _ => replace a with (p + 168) in C4 by (cbn; lia) end.
    match type of C0' with rw_cells _ _ ?a _ => replace a with (p + 136) in C0' by (cbn; lia) end.
    match type of C1' with rw_cells _ _ ?a _ => replace a with (p + 144) in C1' by (cbn; lia) end.
    match type of C3' with rw_cells _ _ ?a _ => replace a with (p + 160) in C3' by (cbn; lia) end.
    match type of C4' with rw_cells _ _ ?a _ => replace a with (p + 168) in C4' by (cbn; lia) end.
    pose proof (rw_cells_recast_m_r m m' (p + 136) _ _ S0 C0 eq_refl C0') as S0'.
    pose proof (rw_cells_recast_m_r m m' (p + 144) _ _ S1 C1 eq_refl C1') as S1'.
    pose proof (rw_cells_recast_m_r m m' (p + 160) _ _ S3 C3 eq_refl C3') as S3'.
    pose proof (rw_cells_recast_m_r m m' (p + 168) _ _ S4 C4 eq_refl C4') as S4'.
    destruct (GzDeflBridgeP.rw_cells_CB_regain_d m m' (p + 148) 12 zr1 Z1 WM ltac:(change (Z.of_nat 12) with 12; lia))
      as (zr1' & Z1').
    destruct (GzDeflBridgeP.rw_cells_CB_regain_d m m' (p + 172) 76 zr2 Z2 WM ltac:(change (Z.of_nat 76) with 76; lia))
      as (zr2' & Z2').
    assert (L3' : length zr1' = 12%nat) by (destruct Z1' as [[Hw _] _]; cbn in Hw; exact (proj1 Hw)).
    assert (L4' : length zr2' = 76%nat) by (destruct Z2' as [[Hw _] _]; cbn in Hw; exact (proj1 Hw)).
    exists zr1', zr2'. split; [exact L3'|]. split; [exact L4'|].
    rewrite GzDeflBridgeP.gz_cells_split_d.
    apply GzDeflBridgeP.rw_cells_app_d; [exact PRE'|].
    rewrite (GzDeflBridgeP.gzc_pre_size_d g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 L1 L2). change (Z.of_nat 136) with 136.
    unfold GzDeflBridgeP.gzc_suf_d.
    apply rw_cells_cons_r; [exact S0'|]. cbn [csize GzStateP.c8].
    match goal with |- rw_cells _ _ ?a _ => replace a with (p + 144) by (cbn; lia) end.
    apply rw_cells_cons_r; [exact S1'|]. cbn [csize GzStateP.c4].
    match goal with |- rw_cells _ _ ?a _ => replace a with (p + 148) by (cbn; lia) end.
    apply rw_cells_cons_r; [exact Z1'|]. cbn [csize].
    match goal with |- rw_cells _ _ ?a _ => replace a with (p + 160) by (cbn; lia) end.
    apply rw_cells_cons_r; [exact S3'|]. cbn [csize GzStateP.c8].
    match goal with |- rw_cells _ _ ?a _ => replace a with (p + 168) by (cbn; lia) end.
    apply rw_cells_cons_r; [exact S4'|]. cbn [csize GzStateP.c4].
    match goal with |- rw_cells _ _ ?a _ => replace a with (p + 172) by (cbn; lia) end.
    exact Z2'. }
  destruct Hc' as (zr1' & zr2' & L3' & L4' & Hc').
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni0, no0, ao0, pad1, pad2, zr1', zr2'.
  split; [exact Hs|].
  split; [rewrite (gz_cells_set_strm_r g z ds z' ds' pa ma ia oa nx st jk hw ef rs fn ni0 no0 ao0 pad1 pad2 zr1' zr2' ES);
          exact Hc'|].
  split; [exact L1|]. split; [exact L2|]. split; [exact L3'|]. split; [exact L4'|].
  split; [exact Hr|].
  split.
  { split; [exact HPB|]. split.
    { pose proof HPB as (kp & Lkp & Akp & Nkp).
      change (gz_path (gz_set_strm (GzDef z' ds') g)) with (gz_path g).
      eapply rw_cells_transport; [exact HPC | exact MU | exact WM |].
      eapply GzDeflBridgeP.disjoint_from_sub_d; [exact (DJP kp Lkp) | lia | | lia]. cbn [cells_size csize]. lia. }
    split; [exact (msg_ok_move_r m m' L g ma W HMSG MU WM DJM)|].
    split.
    { intros BU. destruct (HBUF BU) as [BIN BOUT]. split.
      - exact (buf_ok_move_r m m' L (gz_in g) ia _ _ W BIN MU WM DJI).
      - rewrite (gz_out_live_set_strm_r g z ds z' ds' ES).
        exact (buf_ok_move_r m m' L (gz_out g) oa _ _ W BOUT MU WM DJO). }
    unfold GzStateP.gz_strm_ok. split; [exact DR | exact DB]. }
  split; [exact Hb|].
  split; [exact Hm|].
  unfold GzStateP.gz_apart, GzStateP.gz_owned. rewrite (gz_blks_set_strm_r g z ds z' ds' ES ED). exact Hap.
Qed.
