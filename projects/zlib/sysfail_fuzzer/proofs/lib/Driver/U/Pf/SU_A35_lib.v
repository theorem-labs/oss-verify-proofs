(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZHooksS GzOpenM SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzdopen_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_lib.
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

 
Lemma gzopen_slot_n35 : forall (G : Type) (hk : ZHooksS.gzhooks G) path mode s g s',
  GzOpenM.gzopen_m hk path mode s = Prog.MRet (Some g, s') ->
  gzdopen_siteOSU.gz_slot_n_ok g (if ZArmsD.gz_rw mode =? 0 then DslZlibS.GZ_R else ZArmsD.gz_rw mode).
Proof.
  intros G hk path mode s g s' H. unfold GzOpenM.gzopen_m in H.
  destruct (SU_A36_lib.gz_open_ret36 _ _ _ _ _ _ _ _ H) as (gm & GM & MG).
  unfold gzdopen_siteOSU.gz_slot_n_ok.
  destruct (SU_A36_lib.gz_mode_of_rw36 _ _ GM) as [[R1 R2]|[[R1|R1] R2]]; rewrite R2; rewrite R1 in MG.
  - left. split; [exact MG| reflexivity].
  - right. split; [exact MG| reflexivity].
  - right. split; [exact MG| reflexivity].
Qed.

Lemma zlift_gzopen_slot35 : forall path mode d (st : PState),
  tall (fun p : (option GS.gzst * _) * PState => forall g, fst (fst p) = Some g ->
          gzdopen_siteOSU.gz_slot_n_ok g (if ZArmsD.gz_rw mode =? 0 then DslZlibS.GZ_R else ZArmsD.gz_rw mode))
       (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode) d st).
Proof.
  intros path mode d st. unfold ZHooksS.zliftS. unfold bindD at 1. unfold getD.
  eapply DriverDFacts.tall_mbind with (P := fun p => fst p = (d, d)); [apply DriverDFacts.tall_mret; reflexivity|].
  intros [d0 d1] st1 E. cbn in E. injection E as -> ->. cbv beta. cbn [fst snd].
  destruct (GzOpenM.gzopen_m (ZHooksS.hooksS ZHooksD.G0) path mode (ZHooksS.gs0 d))
    as [[a g0]|bs k|code|k] eqn:EM.
  - unfold bindD. apply DriverDFacts.tall_mbind_any. intros u s2. apply DriverDFacts.tall_mbind_any. intros u' s3.
    apply DriverDFacts.tall_mret. cbn [fst]. intros g Eg. subst a.
    exact (gzopen_slot_n35 _ _ _ _ _ _ _ EM).
  - unfold unrD, munr. cbn. exact I.
  - unfold unrD, munr. cbn. exact I.
  - unfold unrD, munr. cbn. exact I.
Qed.

 
Lemma filter_len35 : forall {A : Type} (f : A -> bool) (l : list A), (length (filter f l) <= length l)%nat.
Proof. intros A f l. induction l as [|x l IH]; cbn; [lia|]. destruct (f x); cbn; lia. Qed.

Lemma nfds_range35 : forall s, 0 <= SysState.sysm_nfds s <= SysState.NFD.
Proof.
  intros s. unfold SysState.sysm_nfds, SysState.nfds_open.
  pose proof (filter_len35 (fun d => negb (SysState.d_used d =? 0)) (firstn (Z.to_nat SysState.NFD) (SysState.s_fds s))) as H.
  rewrite length_firstn in H. unfold SysState.NFD in *. change (Z.to_nat 64) with 64%nat in *. split; lia.
Qed.

 
Lemma zstrlen_le35 : forall l, (DeflateApi2.zstrlen l <= length l)%nat.
Proof. intros l. induction l as [|c r IH]; cbn; [lia|]. destruct (c =? 0); cbn; lia. Qed.

Lemma zstrlen_split35 : forall l, In 0 l -> l = firstn (DeflateApi2.zstrlen l) l ++ 0 :: skipn (S (DeflateApi2.zstrlen l)) l.
Proof.
  intros l. induction l as [|c r IH]; intros H; [destruct H|]. cbn [DeflateApi2.zstrlen].
  destruct (Z.eqb_spec c 0) as [->|N].
  - cbn. reflexivity.
  - destruct H as [H|H]; [congruence|]. cbn [firstn skipn app]. f_equal. exact (IH H).
Qed.

Lemma zstrlen_bytes35 : forall l, Forall (fun v => 0 <= v < 256) l ->
  Forall (fun v => 0 < v < 256) (firstn (DeflateApi2.zstrlen l) l).
Proof.
  intros l. induction l as [|c r IH]; intros F; cbn [DeflateApi2.zstrlen]; [constructor|].
  inversion F as [|c' r' Fc Fr]; subst.
  destruct (Z.eqb_spec c 0) as [->|N]; cbn [firstn]; [constructor|].
  constructor; [lia| exact (IH Fr)].
Qed.

Lemma zstrlen_length35 : forall l, length (firstn (DeflateApi2.zstrlen l) l) = DeflateApi2.zstrlen l.
Proof. intros l. rewrite length_firstn. pose proof (zstrlen_le35 l). lia. Qed.
