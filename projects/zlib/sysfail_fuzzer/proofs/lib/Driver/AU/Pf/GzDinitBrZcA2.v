(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma blk_lookup_in_mapA : forall {ptr} (x : N) (l : list (N * (ptr * Z))) e,
  ZHooksD.blk_lookup x l = Some e -> In x (map fst l).
Proof.
  intros ptr x l. induction l as [|[b' pq] l IH]; intros e H; cbn in H |- *; [discriminate|].
  destruct (N.eqb b' x) eqn:E.
  - apply N.eqb_eq in E. left. exact E.
  - right. exact (IH e H).
Qed.

Lemma blk_lookup_app_lA : forall {ptr} (x : N) (l1 l2 : list (N * (ptr * Z))) e,
  ZHooksD.blk_lookup x l1 = Some e -> ZHooksD.blk_lookup x (l1 ++ l2) = Some e.
Proof.
  intros ptr x l1 l2. induction l1 as [|[b' pq] l1 IH]; intros e H; cbn in H |- *; [discriminate|].
  destruct (N.eqb b' x); [exact H| exact (IH e H)].
Qed.

Lemma blk_lookup_app_rA : forall {ptr} (x : N) (l1 l2 : list (N * (ptr * Z))),
  ~ In x (map fst l1) -> ZHooksD.blk_lookup x (l1 ++ l2) = ZHooksD.blk_lookup x l2.
Proof.
  intros ptr x l1 l2. induction l1 as [|[b' pq] l1 IH]; intros H; cbn in H |- *; [reflexivity|].
  destruct (N.eqb b' x) eqn:E.
  - apply N.eqb_eq in E. exfalso. apply H. left. exact E.
  - apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma blk_lookup_of_inA : forall {ptr} (x : N) (l : list (N * (ptr * Z))),
  In x (map fst l) -> exists e, ZHooksD.blk_lookup x l = Some e.
Proof.
  intros ptr x l. induction l as [|[b' pq] l IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb b' x) eqn:E; [exists pq; reflexivity|].
  destruct H as [H|H]; [apply N.eqb_neq in E; contradiction| exact (IH H)].
Qed.

Lemma nodup_app_disjA : forall {A} (l1 l2 : list A),
  List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 H1 H2 HD; cbn; [exact H2|].
  inversion H1 as [|? ? Hx H1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (Hx Hin)| exact (HD x (or_introl eq_refl) Hin)].
  - apply IH; [exact H1'| exact H2|]. intros y Hy. apply HD. right. exact Hy.
Qed.

 
 
Lemma bytes_of_mrdA : forall (segs : list Segment) (m : mem) (n : nat) (a : Z), 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> Mem.mrd segs m (Mem.wa (a + Z.of_nat i)) <> None) ->
  exists bs, length bs = n /\ Mem.bytes_at segs m a bs.
Proof.
  intros segs m n. induction n as [|n IH]; intros a H0 H1 H.
  - exists []. split; [reflexivity|]. unfold Mem.bytes_at. cbn [length]. split; [lia|]. split; [lia|].
    intros i Hi. lia.
  - destruct (Mem.mrd segs m (Mem.wa a)) as [b|] eqn:E.
    + destruct (IH (a + 1)) as (bs & L & Bs); [lia| lia| |].
      { intros i Hi. replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. apply H. lia. }
      exists (b :: bs). split; [cbn [length]; lia|].
      destruct Bs as (B0 & B1 & B2). unfold Mem.bytes_at. cbn [length]. split; [lia|]. split; [lia|].
      intros [|i] Hi; cbn [nth_error].
      * rewrite Z.add_0_r. exact E.
      * replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. lia.
    + exfalso. apply (H 0%nat); [lia|]. rewrite Z.add_0_r. exact E.
Qed.

 
Lemma window_cellsA : forall (m : mem) (a : Z) (n : nat),
  0 <= a -> a + Z.of_nat n <= 2^64 -> Mem.wr_at DAUSImg.psegsAUS m a (Z.of_nat n) ->
  (forall x, a <= x < a + Z.of_nat n -> x + 1 <= AddrAUS.img_lo \/ AddrAUS.img_hi <= x) ->
  exists bs, rw_cells DAUSImg.psegsAUS m a [CB n bs].
Proof.
  intros m a n H0 H1 W HO.
  destruct (bytes_of_mrdA DAUSImg.psegsAUS m n a H0 H1) as (bs & L & Bs).
  { intros i Hi. pose proof W as (_ & _ & W3). pose proof (W3 (Z.of_nat i) ltac:(lia)) as Wi.
    assert (R : 0 <= a + Z.of_nat i < 2^64) by lia.
    assert (Ov : bv_unsigned (Mem.wa (a + Z.of_nat i)) + 1 <= AddrAUS.img_lo
                 \/ AddrAUS.img_hi <= bv_unsigned (Mem.wa (a + Z.of_nat i))).
    { rewrite Mem.wa_unsigned by exact R. apply HO. lia. }
    rewrite (DAUSImg.ref_mrd_overlay m _ Ov). rewrite (DAUSImg.ref_wview_overlay m _ Ov) in Wi. exact Wi. }
  exists bs. apply InitMem.rw_cells_of_parts.
  - cbn. split; [exact L| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Bs.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.
