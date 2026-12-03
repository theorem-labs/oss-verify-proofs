(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase AImg AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA ShadowA DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).

Local Lemma bytes_of_known : forall segs (m : mem) (k : nat) a, 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall i, (i < k)%nat -> exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd segs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (a + Z.of_nat i)) = Some b) ->
  exists bs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at segs m a bs /\ length bs = k.
Proof.
  intros segs m k. induction k as [|k IH]; intros a H0 H1 H.
  - exists []. split; [| reflexivity]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. cbn [length] in Hi. lia.
  - destruct (H 0%nat ltac:(lia)) as (b & Hb). rewrite Z.add_0_r in Hb.
    assert (H' : forall i, (i < k)%nat -> exists b', mrd segs m (wa (a + 1 + Z.of_nat i)) = Some b').
    { intros i Hi. destruct (H (S i) ltac:(lia)) as (b' & E). exists b'.
      replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. exact E. }
    destruct (IH (a + 1) ltac:(lia) ltac:(lia) H') as (bs & (B0 & B1 & B2) & L).
    exists (b :: bs). split; [| cbn [length]; lia].
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact Hb.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. cbn [length] in Hi. lia.
Qed.

Local Lemma heap_byte : forall (m : mem) x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= x < 2 ^ 64 -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) <> None ->
  exists b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = Some b.
Proof.
  intros m x Hx W. unfold AIMG_HI in Hx. unfold mrd. destruct (m (wa x)) as [b|] eqn:E; [exists b; reflexivity|].
  exfalso. apply W. unfold wview. rewrite E. rewrite wa_unsigned by lia.
  rewrite ref_find_segment_none by lia. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
Section GzRepInputs.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.

  #[local] Abbreviation gzrep := (GzStateA.gzrepA gz_defrep gz_infrep).

  Lemma gzrep_boundsSA : forall m L p g, gzrep m L p g -> 0 <= p /\ p + 248 <= 2^64 /\ gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     Hs & Hc & L1 & L2 & L3 & L4 & Hr & _).
    pose proof (rw_cells_bound asegs _ _ _ Hc) as [B0 B1]. cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8] in B1.
    split; [lia| split; [lia| exact Hr]].
  Qed.

  Lemma gzrep_gzeof_cellsSA : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gzeof_cells asegs m p (gz_mode g) (gz_past g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_boundsSA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges in Hr. unfold GzqLeaf.gzeof_cells.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
    split.
    - pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X. cbn in X. exact X.
    - pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 17 1 Hc) as X. cbn in X. exact X.
  Qed.

  Lemma gzrep_gztell_cellsSA : forall m L p g, gzrep m L p g -> 0 < p ->
    GzqLeaf.gztell_cells asegs m p (gz_mode g) (gz_past g) (gz_pos g) (gz_skip g).
  Proof.
    intros m L p g HR P0. pose proof (gzrep_boundsSA m L p g HR) as (B0 & B1 & Hr).
    destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                    Hs & Hc & L1 & L2 & L3 & L4 & _).
    unfold gz_ranges, gz_s32, gz_s64 in Hr. unfold GzqLeaf.gztell_cells, gz_s32.
    split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 3 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X; cbn in X; exact X|].
    split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 17 1 Hc) as X; cbn in X; exact X|].
    pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 22 1 Hc) as X; cbn in X; exact X.
  Qed.

Lemma gzrep_gzerror_cellsSA : forall m L p g,
  gzrep m L p g -> 0 < p ->
  exists ma, GzStateA.msg_okA m L g ma
    /\ (0 <= ma < 2 ^ 64 -> GzqLeaf.gzerror_cells asegs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) ma).
Proof.
  intros m L p g HR P0.
  pose proof (gzrep_boundsSA m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _ & (Hpb & Hpc & Hsh & Hmsg & _) & _).
  exists ma. split; [exact Hmsg|]. intros MR.
  unfold GzStateS.gz_ranges, GzStateS.gz_s32, GzStateS.gz_s64 in Hr. unfold GzqLeaf.gzerror_cells, GzStateS.gz_s32.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|]. split; [exact MR|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice asegs m p _ 25 1 Hc) as X; cbn in X; exact X.
Qed.

End GzRepInputs.
