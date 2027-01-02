(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZHooksS GzOpenM GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzdopen_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad MSafe MSafeP PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.    
Import ListNotations.
Open Scope Z_scope.

Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.

 
Lemma mbind_ret_inv36 : forall (A B : Type) (m : Prog.M A) (f : A -> Prog.M B) (b : B),
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof. intros A B m f b H. destruct m; cbn in H; try discriminate. exists a. split; [reflexivity| exact H]. Qed.

Lemma sbind_ret_inv36 : forall (St A B : Type) (m : ZIface.SM St A) (f : A -> ZIface.SM St B) (s : St) (b : B) (s' : St),
  ZIface.sbind m f s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ f a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold ZIface.sbind in H.
  destruct (mbind_ret_inv36 _ _ _ _ _ H) as ([a s1] & E1 & E2). exists a, s1. split; [exact E1| exact E2].
Qed.

 
Ltac rc36 H := cbv beta iota in H; unfold ZIface.sret in H; cbv beta iota in H; congruence.

 
Definition rw_rel36 (md rw : Z) : Prop :=
  (md = GS.GZ_NONE /\ rw = 0) \/ (md = GS.GZ_READ /\ rw = DslZlibS.GZ_R)
  \/ ((md = GS.GZ_WRITE \/ md = GS.GZ_APPEND) /\ rw = DslZlibS.GZ_W).

Definition rw_step36 (rw ch : Z) : Z :=
  if ch =? 114 then DslZlibS.GZ_R else if (ch =? 119) || (ch =? 97) then DslZlibS.GZ_W else rw.

Lemma gz_rw_fold36 : forall s, ZArmsD.gz_rw s = fold_left rw_step36 s 0.
Proof. intros s. reflexivity. Qed.

Lemma rw_step36_other : forall rw c, c <> 114 -> c <> 119 -> c <> 97 -> rw_step36 rw c = rw.
Proof.
  intros rw c N1 N2 N3. unfold rw_step36.
  rewrite (proj2 (Z.eqb_neq c 114) N1), (proj2 (Z.eqb_neq c 119) N2), (proj2 (Z.eqb_neq c 97) N3). reflexivity.
Qed.

Lemma scan_rw36 : forall s g g' rw, rw_rel36 (GS.gm_mode g) rw -> GS.gz_scan s g = Some g' ->
  rw_rel36 (GS.gm_mode g') (fold_left rw_step36 s rw).
Proof.
  induction s as [|c s IH]; intros g g' rw R H.
  - cbn in H. injection H as <-. exact R.
  - cbn [GS.gz_scan fold_left] in H |- *.
    destruct (Z.eqb_spec c 114) as [->|N1].
    + cbn in H. change (rw_step36 rw 114) with DslZlibS.GZ_R.
      eapply IH; [| exact H]. cbn [GS.gm_mode]. right; left; split; reflexivity.
    + destruct (Z.eqb_spec c 119) as [->|N2].
      * cbn in H. change (rw_step36 rw 119) with DslZlibS.GZ_W.
        eapply IH; [| exact H]. cbn [GS.gm_mode]. right; right; split; [left; reflexivity| reflexivity].
      * destruct (Z.eqb_spec c 97) as [->|N3].
        -- cbn in H. change (rw_step36 rw 97) with DslZlibS.GZ_W.
           eapply IH; [| exact H]. cbn [GS.gm_mode]. right; right; split; [right; reflexivity| reflexivity].
        -- rewrite (rw_step36_other rw c N1 N2 N3).
           try rewrite (proj2 (Z.eqb_neq c 114) N1) in H. try rewrite (proj2 (Z.eqb_neq c 119) N2) in H.
           try rewrite (proj2 (Z.eqb_neq c 97) N3) in H.
           revert H.
           repeat match goal with |- context [if ?b then _ else _] => destruct b end;
             intros H; try congruence; (eapply IH; [| exact H]; exact R).
Qed.

Lemma gz_mode_of_rw36 : forall s gm, GS.gz_mode_of s = Some gm ->
  (GS.gm_mode gm = GS.GZ_READ /\ ZArmsD.gz_rw s = DslZlibS.GZ_R)
  \/ ((GS.gm_mode gm = GS.GZ_WRITE \/ GS.gm_mode gm = GS.GZ_APPEND) /\ ZArmsD.gz_rw s = DslZlibS.GZ_W).
Proof.
  intros s gm H. unfold GS.gz_mode_of in H. revert H.
  destruct (GS.gz_scan s GS.gm_init) as [g|] eqn:SC; intros H; [| congruence].
  pose proof (scan_rw36 s GS.gm_init g 0 ltac:(left; split; reflexivity) SC) as R.
  rewrite <- gz_rw_fold36 in R.
  revert H.
  destruct (Z.eqb_spec (GS.gm_mode g) GS.GZ_NONE) as [EN|NN]; intros H; [congruence|].
  revert H.
  destruct (Z.eqb_spec (GS.gm_mode g) GS.GZ_READ) as [ER|NR]; intros H.
  - assert (RR : ZArmsD.gz_rw s = DslZlibS.GZ_R).
    { destruct R as [[R1 _]|[[_ R2]|[[R1|R1] _]]]; [congruence| exact R2| |];
        rewrite ER in R1; vm_compute in R1; discriminate R1. }
    revert H. destruct (GS.gm_direct g =? 1); intros H; [congruence|].
    revert H. destruct (GS.gm_direct g =? 0); intros H.
    + injection H as <-. left. split; [reflexivity| exact RR].
    + injection H as <-. left. split; [exact ER| exact RR].
  - revert H. destruct (GS.gm_direct g =? -1); intros H; [congruence|]. injection H as <-.
    destruct R as [[R1 _]|[[R1 _]|R]]; [congruence| congruence| right; exact R].
Qed.

 
Lemma gz_opened_mode36 : forall self pblk path gm fd st,
  GS.gz_mode (GS.gz_opened self pblk path gm fd st) = (if GS.gm_mode gm =? GS.GZ_READ then GS.GZ_READ else GS.GZ_WRITE).
Proof. intros. unfold GS.gz_opened. destruct (GS.gm_mode gm =? GS.GZ_READ); reflexivity. Qed.

Lemma gz_open_tail_ret36 : forall (G : Type) (hk : ZHooksS.gzhooks G) self pblk path gm fd s g s',
  GzOpenM.gz_open_tail hk self pblk path gm fd s = Prog.MRet (Some g, s') ->
  GS.gz_mode g = (if GS.gm_mode gm =? GS.GZ_READ then GS.GZ_READ else GS.GZ_WRITE).
Proof.
  intros G hk self pblk path gm fd s g s' H. unfold GzOpenM.gz_open_tail in H. revert H.
  destruct (GS.gm_mode gm =? GS.GZ_APPEND); intros H.
  - destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H) as (a & s1 & _ & E2). cbn in E2. injection E2 as <- _.
    apply gz_opened_mode36.
  - revert H. destruct (GS.gm_mode gm =? GS.GZ_READ) eqn:RD; intros H.
    + destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H) as (a & s1 & _ & E2). cbn in E2. injection E2 as <- _.
      rewrite gz_opened_mode36, RD. reflexivity.
    + cbn in H. injection H as <- _. rewrite gz_opened_mode36, RD. reflexivity.
Qed.

Lemma gz_open_ret36 : forall (G : Type) (hk : ZHooksS.gzhooks G) path fd mode s g s',
  GzOpenM.gz_open_m hk path fd mode s = Prog.MRet (Some g, s') ->
  exists gm, GS.gz_mode_of mode = Some gm /\ GS.gz_mode g = (if GS.gm_mode gm =? GS.GZ_READ then GS.GZ_READ else GS.GZ_WRITE).
Proof.
  intros G hk path fd mode s g s' H. unfold GzOpenM.gz_open_m in H.
  destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H) as (r & s1 & _ & H1). clear H. cbv beta in H1.
  destruct r as [[self ?]|]; [| rc36 H1].
  revert H1. destruct (GS.gz_mode_of mode) as [gm|] eqn:GM; intros H1.
  2:{ destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H1) as (a & s2 & _ & E2). rc36 E2. }
  exists gm. split; [reflexivity|].
  destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H1) as (r2 & s2 & _ & H2). clear H1. cbv beta in H2.
  destruct r2 as [[pblk ?]|].
  2:{ destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H2) as (a & s3 & _ & E3). rc36 E3. }
  revert H2. destruct (fd =? -1); intros H2.
  - destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H2) as (fd' & s3 & _ & H3). clear H2. cbv beta in H3.
    revert H3. destruct (fd' =? -1); intros H3.
    + destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H3) as (a & s4 & _ & H4). cbv beta in H4.
      destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H4) as (a' & s5 & _ & H5). rc36 H5.
    + exact (gz_open_tail_ret36 _ _ _ _ _ _ _ _ _ _ H3).
  - destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H2) as (u & s3 & _ & H3). cbv beta in H3.
    exact (gz_open_tail_ret36 _ _ _ _ _ _ _ _ _ _ H3).
Qed.

Lemma gzdopen_ret36 : forall (G : Type) (hk : ZHooksS.gzhooks G) fd mode s g s',
  GzDopenM.gzdopen_m hk fd mode s = Prog.MRet (Some g, s') ->
  exists gm, GS.gz_mode_of mode = Some gm /\ GS.gz_mode g = (if GS.gm_mode gm =? GS.GZ_READ then GS.GZ_READ else GS.GZ_WRITE).
Proof.
  intros G hk fd mode s g s' H. unfold GzDopenM.gzdopen_m in H. revert H.
  destruct (fd <? 0); intros H; [rc36 H|].
  destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H) as (r & s1 & _ & H1). clear H. cbv beta in H1.
  destruct r as [[pb ?]|]; [| rc36 H1].
  destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H1) as (g0 & s2 & H2 & H3). clear H1. cbv beta in H3.
  destruct (sbind_ret_inv36 _ _ _ _ _ _ _ _ H3) as (u & s3 & _ & H4). cbn in H4. injection H4 as -> _.
  exact (gz_open_ret36 _ _ _ _ _ _ _ _ H2).
Qed.

 
Lemma gzdopen_slot_n36 : forall (G : Type) (hk : ZHooksS.gzhooks G) fd mode s g s',
  GzDopenM.gzdopen_m hk fd mode s = Prog.MRet (Some g, s') ->
  gzdopen_siteOSU.gz_slot_n_ok g (if ZArmsD.gz_rw mode =? 0 then DslZlibS.GZ_R else ZArmsD.gz_rw mode).
Proof.
  intros G hk fd mode s g s' H.
  destruct (gzdopen_ret36 _ _ _ _ _ _ _ H) as (gm & GM & MG).
  unfold gzdopen_siteOSU.gz_slot_n_ok.
  destruct (gz_mode_of_rw36 _ _ GM) as [[R1 R2]|[[R1|R1] R2]]; rewrite R2; rewrite R1 in MG.
  - left. split; [exact MG| reflexivity].
  - right. split; [exact MG| reflexivity].
  - right. split; [exact MG| reflexivity].
Qed.

 
Lemma zlift_gzdopen_slot36 : forall fd mode d (st : PState),
  tall (fun p : (option GS.gzst * _) * PState => forall g, fst (fst p) = Some g ->
          gzdopen_siteOSU.gz_slot_n_ok g (if ZArmsD.gz_rw mode =? 0 then DslZlibS.GZ_R else ZArmsD.gz_rw mode))
       (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDopenM.gzdopen_m hk fd mode) d st).
Proof.
  intros fd mode d st. unfold ZHooksS.zliftS. unfold bindD at 1. unfold getD.
  eapply DriverDFacts.tall_mbind with (P := fun p => fst p = (d, d)); [apply DriverDFacts.tall_mret; reflexivity|].
  intros [d0 d1] st1 E. cbn in E. injection E as -> ->. cbv beta. cbn [fst snd].
  destruct (GzDopenM.gzdopen_m (ZHooksS.hooksS ZHooksD.G0) fd mode (ZHooksS.gs0 d))
    as [[a g0]|bs k|code|k] eqn:EM.
  - unfold bindD. apply DriverDFacts.tall_mbind_any. intros u s2. apply DriverDFacts.tall_mbind_any. intros u' s3.
    apply DriverDFacts.tall_mret. cbn [fst]. intros g Eg. subst a.
    exact (gzdopen_slot_n36 _ _ _ _ _ _ _ EM).
  - unfold unrD, munr. cbn. exact I.
  - unfold unrD, munr. cbn. exact I.
  - unfold unrD, munr. cbn. exact I.
Qed.
