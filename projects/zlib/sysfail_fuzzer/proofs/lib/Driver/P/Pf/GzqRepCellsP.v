(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
Import ListNotations.
Open Scope Z_scope.

Section RepCells.
  Variable segs : list Segment.
  #[local] Abbreviation mem := (word -> option byte).

   
  Lemma rw_cells_slice : forall m A cs i j,
    rw_cells segs m A cs -> rw_cells segs m (A + Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs)).
  Proof.
    intros m A cs i j [[Hwf Hb] Hw].
    pose proof (firstn_skipn i cs) as E1. pose proof (firstn_skipn j (skipn i cs)) as E2.
    set (pre := firstn i cs) in *. set (mid := firstn j (skipn i cs)) in *. set (post := skipn j (skipn i cs)) in *.
    assert (EC : cs = pre ++ mid ++ post) by (rewrite E2; exact (eq_sym E1)).
    rewrite EC in Hwf, Hb, Hw.
    apply cells_wf_app in Hwf as [Wpre Hwf2]. apply cells_wf_app in Hwf2 as [Wmid Wpost].
    rewrite !cells_bytes_app in Hb. apply bytes_at_app in Hb as [_ Hb]. apply bytes_at_app in Hb as [Hb _].
    rewrite cells_bytes_length in Hb by exact Wpre.
    split; [split; [exact Wmid| exact Hb]|].
    rewrite !cells_size_app in Hw.
    eapply (InitMem.wr_at_sub segs m A); [exact Hw| lia| lia].
  Qed.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Abbreviation gzrep := (GzStateP.gzrep segs gz_defrep gz_infrep).

   
  Lemma gzrep_bounds : forall m L p g, gzrep m L p g -> 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     Hs & Hc & L1 & L2 & L3 & L4 & Hr & _).
    pose proof (rw_cells_bound segs _ _ _ Hc) as [B0 B1]. cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    split; [lia| split; [lia| exact Hr]].
  Qed.

  Lemma gzrep_gzeof_cells : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gzeof_cells segs m p (gz_mode g) (gz_past g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_bounds m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges in Hr. unfold GzqLeaf.gzeof_cells.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
    split.
    - pose proof (rw_cells_slice m p _ 4 1 Hc) as X. cbn in X. exact X.
    - pose proof (rw_cells_slice m p _ 17 1 Hc) as X. cbn in X. exact X.
  Qed.

  Lemma gzrep_gztell_cells : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gztell_cells segs m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_bounds m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_s64 in Hr. unfold GzqLeaf.gztell_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (rw_cells_slice m p _ 3 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (rw_cells_slice m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (rw_cells_slice m p _ 17 1 Hc) as X; cbn in X; exact X|].
    pose proof (rw_cells_slice m p _ 22 1 Hc) as X; cbn in X; exact X.
  Qed.

  Lemma gzrep_gzoffset_cells : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gzoffset_cells segs m p (gz_mode g) (gz_fd g) (gz_avail_in g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_bounds m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_u32 in Hr. unfold GzqLeaf.gzoffset_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (rw_cells_slice m p _ 4 2 Hc) as X; cbn in X; exact X|].
    pose proof (rw_cells_slice m p _ 27 1 Hc) as X; cbn in X; exact X.
  Qed.

End RepCells.
