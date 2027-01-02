(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require G_gzrep_fieldsU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.
Local Notation wz z := (Z_to_bv 64 z).

Lemma c8_same : forall (m : mem) A (v w : word), rw_cells psegsUS m A [C8 v] -> rw_cells psegsUS m A [C8 w] -> v = w.
Proof.
  intros m A v w [H1 _] [H2 _].
  pose proof (cells_at_read psegsUS m A [C8 v] 0 (C8 v) H1 eq_refl) as R1.
  pose proof (cells_at_read psegsUS m A [C8 w] 0 (C8 w) H2 eq_refl) as R2.
  cbn [csize cbytes] in R1, R2. rewrite R1 in R2.
  assert (E : le8 v = le8 w) by congruence.
  apply (f_equal le_bytes_to_word) in E. rewrite !le_bytes_to_word_le8 in E. exact E.
Qed.

Lemma wz_shift : forall x y q, wz x = wz y -> wz (x + q) = wz (y + q).
Proof.
  intros x y q E. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  assert (E2 : bv_unsigned (wz x) = bv_unsigned (wz y)) by (rewrite E; reflexivity).
  rewrite !Z_to_bv_unsigned in E2. unfold bv_wrap in E2.
  rewrite (Zplus_mod x q), (Zplus_mod y q), E2. reflexivity.
Qed.

Section PutPost.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  Lemma gzrep_ia : forall m L p g b s, gzrep psegsUS gz_defrep gz_infrep m L p g -> gz_size g <> 0 -> gz_in g = Some (b, s) ->
    exists ia k, rw_cells psegsUS m (p + 48) [c8 ia] /\ L b = Some k /\ blk_addr k = ia.
  Proof using Type.
    intros m L p g b s H SZ IN.
    destruct H as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                   BI & RW & L1 & L2 & L3 & L4 & RG & REST & _).
    destruct REST as (_ & _ & _ & BUF & _).
    assert (BT : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact SZ).
    destruct (BUF BT) as (BIN & _). rewrite IN in BIN. destruct BIN as ((k & Lk & Ak & _) & _).
    exists ia, k. split; [exact (G_gzrep_fieldsU.rw_cells_nth1 _ _ _ _ 9 _ RW eq_refl) |]. split; [exact Lk | exact Ak].
  Qed.

  Lemma whinv_keep : forall (m m2 : mem) L L1 p g g1,
    GzCallP.gz_whinv psegsUS m L p g -> gzrep psegsUS gz_defrep gz_infrep m L p g ->
    gzrep psegsUS gz_defrep gz_infrep m2 L1 p g1 ->
    gz_in g1 = gz_in g -> gz_next_in g1 = gz_next_in g -> gz_size g1 = gz_size g -> GzWriteRun.gz_wokw g1 ->
    magree psegsUS (fun a => p + 48 <= a < p + 56 \/ p + 136 <= a < p + 144) m m2 ->
    GzCallP.gz_whinv psegsUS m2 L1 p g1.
  Proof using Type.
    intros m m2 L L1 p g g1 (_ & HN) R0 R1 EIN ENI ESZ W1 KP.
    split; [exact W1 |]. intros SZ1. rewrite ESZ in SZ1.
    destruct (HN SZ1) as (b & s & k0 & IN & Lk0 & C136).
    destruct (gzrep_ia m L p g b s R0 SZ1 IN) as (ia0 & k0' & C48 & Lk0' & A0).
    rewrite Lk0 in Lk0'. injection Lk0' as <-.
    assert (IN1 : gz_in g1 = Some (b, s)) by (rewrite EIN; exact IN).
    assert (SZ1' : gz_size g1 <> 0) by (rewrite ESZ; exact SZ1).
    destruct (gzrep_ia m2 L1 p g1 b s R1 SZ1' IN1) as (ia1 & k1 & C48' & Lk1 & A1).
    exists b, s, k1. split; [exact IN1 |]. split; [exact Lk1 |].
    assert (C48k : rw_cells psegsUS m2 (p + 48) [c8 ia0]).
    { eapply rw_cells_magree; [exact KP | exact C48 |]. intros a Ha. cbn [cells_size csize c8] in Ha. left; lia. }
    pose proof (c8_same m2 (p + 48) _ _ C48k C48') as EW.
    assert (C136k : rw_cells psegsUS m2 (p + 136) [c8 (gz_ptr_val (blk_addr k0) (gz_next_in g))]).
    { eapply rw_cells_magree; [exact KP | exact C136 |]. intros a Ha. cbn [cells_size csize c8] in Ha. right; lia. }
    rewrite ENI. unfold c8 in *.
    assert (EQV : wz (gz_ptr_val (blk_addr k1) (gz_next_in g)) = wz (gz_ptr_val (blk_addr k0) (gz_next_in g))).
    { rewrite A1, A0. destruct (gz_next_in g); cbn [gz_ptr_val];
        first [reflexivity | (apply wz_shift; symmetry; exact EW)]. }
    rewrite EQV. exact C136k.
  Qed.
End PutPost.

Section KeepLaws.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Hypothesis RCL : forall (LB : list block) (sp : Z) (X : Z -> Prop) (m m' : mem) (a : Z),
      rpresS LB sp X m m' -> 0 <= a < 2^64 -> rclientS LB sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsUS m (Mem.wa a) <> None -> wview psegsUS m' (Mem.wa a) <> None).
  Hypothesis RCA : forall (LB : list block) (sp a : Z), sp <= a -> rclientS LB sp a.
  Hypothesis RBLK : GzCallP.GZ_RPRES_BLK psegsUS rpresS.

  Lemma above_magree : forall LB spz (XX : Z -> Prop) (m m' : mem) (P : Z -> Prop),
    rpresS LB spz XX m m' -> (forall a, P a -> spz <= a /\ ~ XX a) -> magree psegsUS P m m'.
  Proof.
    intros LB spz XX m m' P RP HP a Ha Pa. destruct (HP a Pa) as (S & NX).
    exact (RCL LB spz XX m m' a RP Ha (RCA LB spz a S) NX).
  Qed.

  Lemma blk_magree : forall LB spz (XX : Z -> Prop) (m m' : mem) (P : Z -> Prop),
    rpresS LB spz XX m m' -> (forall a, P a -> GzCallP.gz_in_blks LB a /\ ~ XX a) -> magree psegsUS P m m'.
  Proof.
    intros LB spz XX m m' P RP HP a Ha Pa. destruct (HP a Pa) as (IB & NX).
    exact (RBLK LB spz XX m m' a RP Ha IB NX).
  Qed.
End KeepLaws.
