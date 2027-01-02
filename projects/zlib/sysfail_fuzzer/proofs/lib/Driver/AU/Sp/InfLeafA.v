(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate InfLeafA to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Drv_facts.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.   Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Fixpoint tleafA {R} (t : itree node R) (r : R) : Prop :=
  match t with
  | ITree.Ret r' => r' = r
  | ITree.Vis n k => exists rsp, tleafA (k rsp) r
  end.

Lemma tleafA_bind : forall {A B} (t : itree node A) (f : A -> itree node B) r,
  tleafA (ITree.bind node t f) r -> exists x, tleafA t x /\ tleafA (f x) r.
Proof.
  intros A B t. induction t as [x|n k IH]; intros f r H; cbn [ITree.bind tleafA] in H.
  - exists x. split; [reflexivity| exact H].
  - destruct H as (rsp & H). destruct (IH rsp f r H) as (x & H1 & H2). exists x. split; [| exact H2]. exists rsp. exact H1.
Qed.
Lemma tleafA_ebind : forall {A B} (t : itree node (exc A)) (f : A -> itree node (exc B)) y,
  tleafA (ebind t f) (Ok y) -> exists x, tleafA t (Ok x) /\ tleafA (f x) (Ok y).
Proof.
  intros A B t f y H. unfold ebind in H. destruct (tleafA_bind _ _ _ H) as ([|x] & H1 & H2); cbn in H2; [discriminate H2|].
  exists x. split; assumption.
Qed.

Lemma zliftD_leafA : forall {St ptr T H A : Type} (dmalloc : Z -> Monad.M St (option ptr)) (dfree : ptr -> Monad.M St unit)
    (req garb : Z -> Z -> Z) (mz : zhooks ZHooksD.zghost -> SM ZHooksD.zghost A) (d : dstate ptr T H) s r s',
  tleafA (ZHooksD.zliftD dmalloc dfree req garb mz d s) (Ok (r, s')) ->
  exists g, mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (fst r, g).
Proof.
  intros St ptr T H A dmalloc dfree req garb mz d s r s' HL. unfold ZHooksD.zliftD, bindD, getD, mbind, mret in HL. cbn [ebind ITree.bind fst snd] in HL.
  destruct (mz (ZHooksD.hooksD req garb) (ZHooksD.mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])) as [[a g]| | | ] eqn:E;
    try (unfold unrD, munr in HL; cbn in HL; discriminate HL).
  exists g. unfold bindD, mbind in HL.
  destruct (tleafA_ebind _ _ _ HL) as ([[u1 d1] s1] & _ & H2). cbn [fst snd] in H2.
  destruct (tleafA_ebind _ _ _ H2) as ([[u2 d2] s2] & _ & H3). cbn [fst snd] in H3.
  unfold retD, mret in H3. cbn in H3. injection H3 as <- _. reflexivity.
Qed.

Section LeafA. Context {rc : runConstT}.

Lemma implS_leaves : forall {R} (t : itree node R) RNG (Q : R -> footprint -> machine_state -> Prop) ms,
  implS psegsAUS RNG t Q ms -> implS psegsAUS RNG t (fun r RNG' ms' => Q r RNG' ms' /\ tleafA t r) ms.
Proof.
  induction t as [r|n k IH]; intros RNG Q ms H0; cbn in *.
  - eapply evtF_mono; [exact H0|]. intros ms' HQ. split; [exact HQ| reflexivity].
  - eapply evtF_mono; [exact H0|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp RNG' FS.
    eapply implF_mono; [apply IH; exact (Hk rsp RNG' FS)|]. intros r RNG'' ms' [HQ HL]. split; [exact HQ|]. exists rsp. exact HL.
Qed.

Lemma implMDA_leaves : forall {A} RNG (c : Monad.M PStateA A) (s : PStateA) (Q : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  implMDA RNG c s Q ms ->
  implMDA RNG c s (fun a s' RNG' ms' => Q a s' RNG' ms' /\ tleafA (c s) (Ok (a, s'))) ms.
Proof.
  intros A RNG c s Q ms H0. unfold implMDA in *. eapply implF_mono; [apply implS_leaves; exact H0|].
  intros [|[a s']] RNG' ms' [HQ HL]; cbn in *; [exact HQ|]. split; assumption.
Qed.

End LeafA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Lemma initialized {rc:runConstT} resv (d:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) wb s st zr d' s' :
  tleafA (ZHooksD.zliftD (amallocD resv) afreeD ZHooksD.req_fa ZHooksD.G0
      (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d s) (Ok (((Some st,zr),d'),s')) ->
  InflateCarReq.CARq st /\ InflateCarReq.CARw st.
Proof.
  intro leaf. destruct (zliftD_leafA _ _ _ _ _ _ _ _ _ leaf) as (g & eq).
  cbv beta in eq. cbn [fst] in eq. split;[eapply ZtKeepQ.iinit2_carq|eapply ZtKeepQ.iinit2_carw];exact eq.
Qed.
