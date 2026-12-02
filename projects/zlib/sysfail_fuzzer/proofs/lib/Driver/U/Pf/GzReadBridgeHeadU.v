(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadBridgeU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
#[local] Notation mem := (word -> option byte) (only parsing).

 
Lemma rw_cells_nth : forall m A (L : list cell) k c, rw_cells psegsUS m A L -> nth_error L k = Some c ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn k L))) [c].
Proof.
  intros m A L k c H E. destruct (nth_error_split L k c E) as (l1 & l2 & -> & Hl).
  subst k. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [_ H2]. change (c :: l2) with ([c] ++ l2) in H2.
  exact (proj1 (GzReadBridgeU.rw_cells_split2 _ _ _ _ H2)).
Qed.

 
Section HeadFields.
  Variables (m : mem) (p have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip
             seek err msg : Z) (pad0 pad1 : list byte).
  Hypothesis H : rw_cells psegsUS m p (RehostTac.gz_head have nxt pos mode fd path size want inp outp direct how start eof
                                        past level strategy reset skip seek err msg pad0 pad1).
  Local Ltac gzh k off :=
    let R := fresh "R" in
    pose proof (rw_cells_nth _ _ _ k _ H eq_refl) as R;
    match type of R with rw_cells _ _ ?A _ => replace A with (p + off) in R by (cbn; lia) end; exact R.
  Lemma gzh_have : rw_cells psegsUS m (p + 0) [C4 (wz have)].  Proof. gzh 0%nat 0. Qed.
  Lemma gzh_next : rw_cells psegsUS m (p + 8) [C8 (wz nxt)].   Proof. gzh 2%nat 8. Qed.
  Lemma gzh_size : rw_cells psegsUS m (p + 40) [C4 (wz size)]. Proof. gzh 7%nat 40. Qed.
  Lemma gzh_how : rw_cells psegsUS m (p + 72) [C4 (wz how)].   Proof. gzh 13%nat 72. Qed.
  Lemma gzh_eof : rw_cells psegsUS m (p + 88) [C4 (wz eof)].   Proof. gzh 16%nat 88. Qed.
  Lemma gzh_past : rw_cells psegsUS m (p + 92) [C4 (wz past)]. Proof. gzh 17%nat 92. Qed.
  Lemma gzh_skip : rw_cells psegsUS m (p + 112) [C8 (wz skip)]. Proof. gzh 22%nat 112. Qed.
  Lemma gzh_err : rw_cells psegsUS m (p + 120) [C4 (wz err)].  Proof. gzh 23%nat 120. Qed.
End HeadFields.

 
Section HeadPos.
  Variables (m : mem) (p have nxt mode fd path size want inp outp direct how start eof past level strategy reset skip
             seek err msg : Z) (pad0 pad1 : list byte).
  Local Notation HD x := (RehostTac.gz_head have nxt x mode fd path size want inp outp direct how start eof past level
                            strategy reset skip seek err msg pad0 pad1).
  Local Notation HD3 := [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt)].
  Lemma gz_head_pos_eq : forall x, HD x = HD3 ++ [C8 (wz x)] ++ skipn 4 (HD 0).
  Proof. intros x. reflexivity. Qed.
  Lemma gz_head_pos_split : forall x, rw_cells psegsUS m p (HD x) ->
    rw_cells psegsUS m p HD3 /\ rw_cells psegsUS m (p + 16) [C8 (wz x)] /\ rw_cells psegsUS m (p + 24) (skipn 4 (HD 0)).
  Proof.
    intros x H. rewrite gz_head_pos_eq in H.
    destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H) as [H1 H2].
    destruct (GzReadBridgeU.rw_cells_split2 _ _ _ _ H2) as [H3 H4].
    split; [exact H1|]. split.
    - replace (p + 16) with (p + Z.of_nat (cells_size HD3)) by (cbn; lia). exact H3.
    - replace (p + 24) with (p + Z.of_nat (cells_size HD3) + Z.of_nat (cells_size [C8 (wz x)])) by (cbn; lia). exact H4.
  Qed.
  Lemma gz_head_pos_join : forall x, rw_cells psegsUS m p HD3 -> rw_cells psegsUS m (p + 16) [C8 (wz x)] ->
    rw_cells psegsUS m (p + 24) (skipn 4 (HD 0)) -> rw_cells psegsUS m p (HD x).
  Proof.
    intros x H1 H3 H4. rewrite gz_head_pos_eq. apply GzReadBridgeU.rw_cells_join2; [exact H1|].
    replace (p + Z.of_nat (cells_size HD3)) with (p + 16) by (cbn; lia). apply GzReadBridgeU.rw_cells_join2; [exact H3|].
    replace (p + 16 + Z.of_nat (cells_size [C8 (wz x)])) with (p + 24) by (cbn; lia). exact H4.
  Qed.
  Lemma gzh_pos : forall x, rw_cells psegsUS m p (HD x) -> rw_cells psegsUS m (p + 16) [C8 (wz x)].
  Proof. intros x H. exact (proj1 (proj2 (gz_head_pos_split x H))). Qed.
End HeadPos.

 
Section CurFields.
  Variables (m : mem) (A ni ai ti no ao to : Z) (pad1 pad2 : list byte).
  Hypothesis H : rw_cells psegsUS m A (RehostTac.zs_head ni ai ti no ao to pad1 pad2).
  Lemma zsh_next_in : rw_cells psegsUS m (A + 0) [C8 (wz ni)].
  Proof. pose proof (rw_cells_nth _ _ _ 0 _ H eq_refl) as R. exact R. Qed.
  Lemma zsh_avail_in : rw_cells psegsUS m (A + 8) [C4 (wz ai)].
  Proof. pose proof (rw_cells_nth _ _ _ 1 _ H eq_refl) as R. exact R. Qed.
End CurFields.
