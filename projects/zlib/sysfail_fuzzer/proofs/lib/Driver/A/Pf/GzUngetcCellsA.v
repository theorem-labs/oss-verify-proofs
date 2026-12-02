(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma gzua_cells_rebytes : forall (segs : list Segment) (m : mem) (A : Z) (cs cs' : list cell),
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

Lemma gzua_cells_flat : forall (segs : list Segment) (m : mem) (A : Z) (cs : list cell),
  rw_cells segs m A cs -> rw_cells segs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros segs m A cs C. pose proof C as [[Hw _] _]. eapply gzua_cells_rebytes; [exact C| |].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact Hw| exact I].
  - cbn [cells_bytes cbytes]. apply app_nil_r.
Qed.

Lemma gzua_skipn_nth_cons : forall {X} (l : list X) (i : nat) (d : X), (i < length l)%nat ->
  skipn i l = nth i l d :: skipn (S i) l.
Proof.
  intros X l. induction l as [|h t IH]; intros i d Hi; cbn in Hi; [lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. lia.
Qed.

Lemma gzua_cells_cut1 : forall (segs : list Segment) (m : mem) (A : Z) (n : nat) (bs : list byte) (i : nat),
  rw_cells segs m A [CB n bs] -> (i < n)%nat ->
  rw_cells segs m A [CB i (firstn i bs); C1 (nth i bs (Z_to_bv 8 0)); CB (n - i - 1) (skipn (S i) bs)].
Proof.
  intros segs m A n bs i C Hi. pose proof C as [[Hw _] _]. cbn [cells_wf cell_wf] in Hw. destruct Hw as [Hl _].
  eapply gzua_cells_rebytes; [exact C| |].
  - cbn [cells_wf cell_wf]. rewrite length_firstn, length_skipn. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. cbn [app].
    rewrite <- (gzua_skipn_nth_cons bs i (Z_to_bv 8 0)) by lia. apply firstn_skipn.
Qed.

Lemma gzua_cells_three : forall (segs : list Segment) (m : mem) (A : Z) (n : nat) (bs : list byte) (i : nat),
  rw_cells segs m A [CB n bs] -> (i < n)%nat ->
  rw_cells segs m A [CB i (firstn i bs)]
  /\ rw_cells segs m (A + Z.of_nat i) [C1 (nth i bs (Z_to_bv 8 0))]
  /\ rw_cells segs m (A + Z.of_nat i + 1) [CB (n - i - 1) (skipn (S i) bs)].
Proof.
  intros segs m A n bs i C Hi. pose proof (gzua_cells_cut1 segs m A n bs i C Hi) as C3.
  pose proof (gzua_cells_take segs m A [CB i (firstn i bs)] _ C3) as P1.
  pose proof (gzua_cells_drop segs m A [CB i (firstn i bs)] _ C3) as P23.
  cbn [cells_size csize] in P23. rewrite Nat.add_0_r in P23.
  pose proof (gzua_cells_take segs m _ [C1 (nth i bs (Z_to_bv 8 0))] _ P23) as P2.
  pose proof (gzua_cells_drop segs m _ [C1 (nth i bs (Z_to_bv 8 0))] _ P23) as P3.
  cbn [cells_size csize] in P3. split; [exact P1|]. split; [exact P2|]. exact P3.
Qed.

Lemma gzua_cells_glue3 : forall (segs : list Segment) (m : mem) (A : Z) (n : nat) (l1 : list byte) (b : byte)
    (l2 : list byte) (i : nat), (i < n)%nat ->
  rw_cells segs m A [CB i l1] -> rw_cells segs m (A + Z.of_nat i) [C1 b] ->
  rw_cells segs m (A + Z.of_nat i + 1) [CB (n - i - 1) l2] ->
  rw_cells segs m A [CB n (l1 ++ b :: l2)].
Proof.
  intros segs m A n l1 b l2 i Hi P1 P2 P3.
  pose proof P1 as [[W1 _] _]. pose proof P3 as [[W3 _] _]. cbn [cells_wf cell_wf] in W1, W3.
  destruct W1 as [L1 _]. destruct W3 as [L3 _].
  assert (P23 : rw_cells segs m (A + Z.of_nat i) ([C1 b] ++ [CB (n - i - 1) l2]))
    by (apply gzua_cells_join; [exact P2| cbn [cells_size csize]; exact P3]).
  assert (P123 : rw_cells segs m A ([CB i l1] ++ ([C1 b] ++ [CB (n - i - 1) l2])))
    by (apply gzua_cells_join; [exact P1| cbn [cells_size csize]; rewrite Nat.add_0_r; exact P23]).
  eapply gzua_cells_rebytes; [exact P123| |].
  - cbn [cells_wf cell_wf]. rewrite length_app. cbn [length]. split; [lia| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
Qed.
