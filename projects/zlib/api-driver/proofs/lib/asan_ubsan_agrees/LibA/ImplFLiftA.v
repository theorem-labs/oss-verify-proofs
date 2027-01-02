(* SPDX-License-Identifier: MIT *)
(*             (          ,              ): ITreeAU2.implF over NodesA.at_nodeA, carried from a binary's own segment
   list [segs] to [segs ++ tail] for a never-executable [tail] (the run's vDSO pair), the state's ROM becoming that
   list's.  It is the ASan-side twin of TopLevel.impl_lift (mstep_lift, evt_lift, at_node_lift), over ExecF's footprint
   steps:

   (1) [mstepF_lift] / [mstepsF_lift] / [evtF_lift_rom]: a footprint step that succeeds over [segs] succeeds the same
       way over [segs ++ tail] (AsanAcct.step_accesses_app_nx), with the same access list, and never reads the ROM
       (SrzLift.step_accesses_rom);
   (2) [at_nodeA_lift]: a node's machine facts carry (TopLevel.at_node_lift / bytes_at_app_tail; writev's ROM conjunct
       becomes the new list's ROM);
   (3) [implFA_lift]: the whole implF, by induction on the tree.

   With it, a realization built by ITreeAU2s.implF_srealizes2 over [segs] is rebuilt over the run's list: NodesA's
   node soundness and MokAstepA's allowed-set step hold at every segment list. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require ITree Nodes PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 NodesA SrzLift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require AsanAcct.
Import ListNotations.

Section Lift.
  Variables (segs tail : list Segment).
  Hypothesis NX : Forall (fun s => seg_executable s = false) tail.

  (* (1) footprint steps *)
  Lemma mstepF_lift : forall r RNG ms ms',
    ExecF.mstepF segs RNG ms ms' ->
    ExecF.mstepF (segs ++ tail) RNG (TopLevel.set_rom r ms) (TopLevel.set_rom r ms').
  Proof.
    intros r RNG ms ms' [Hp (accs & Hs & Hf)]. split; [exact Hp|].
    exists accs. split; [|exact Hf].
    rewrite SrzLift.step_accesses_rom. rewrite (AsanAcct.step_accesses_app_nx segs tail ms _ NX Hs). reflexivity.
  Qed.

  Lemma mstepsF_lift : forall r RNG ms ms',
    ExecF.mstepsF segs RNG ms ms' ->
    ExecF.mstepsF (segs ++ tail) RNG (TopLevel.set_rom r ms) (TopLevel.set_rom r ms').
  Proof.
    intros r RNG ms ms' H. induction H as [ms0|ms0 ms1 ms2 H1 H2 IH].
    - apply ExecF.mstepsF_refl.
    - eapply ExecF.mstepsF_cons; [exact (mstepF_lift r RNG _ _ H1)| exact IH].
  Qed.

  Lemma evtF_lift_rom : forall r RNG (P : machine_state -> Prop) ms,
    ExecF.evtF segs RNG P ms ->
    ExecF.evtF (segs ++ tail) RNG (fun ms' => exists msp, ms' = TopLevel.set_rom r msp /\ P msp) (TopLevel.set_rom r ms).
  Proof.
    intros r RNG P ms (ms1 & Hm & HP). exists (TopLevel.set_rom r ms1).
    split; [exact (mstepsF_lift r RNG _ _ Hm)| exists ms1; split; [reflexivity| exact HP]].
  Qed.

  (* (2) the node facts *)
  Lemma at_nodeA_lift : forall n RNG ms,
    NodesA.at_nodeA segs n RNG ms ->
    NodesA.at_nodeA (segs ++ tail) n RNG (TopLevel.set_rom (Lib.PropExec.seg_rom (segs ++ tail)) ms).
  Proof.
    intros n RNG ms H.
    destruct n; cbn [NodesA.at_nodeA] in H |- *;
      first [ exact H
            | (destruct H as [H1 H2]; split; [apply TopLevel.at_node_lift; exact H1 | exact H2])
            | idtac ].
    (* writev: its own conjuncts; the ROM conjunct is the new list's ROM *)
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _ & H9 & iovs & H10 & H11).
    split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
    split; [exact H6|]. split; [exact H7|]. split; [reflexivity|]. split; [exact H9|].
    exists iovs. split; [apply TopLevel.bytes_at_app_tail; exact H10|].
    clear -H11. induction H11 as [|iov bs l1 l2 HP HF IH]; [constructor|].
    constructor; [|exact IH].
    destruct HP as (A & B & C & D). split; [exact A|]. split; [exact B|].
    split; [apply TopLevel.bytes_at_app_tail; exact C| exact D].
  Qed.

  (* (3) the implementation relation *)
  Lemma implFA_lift : forall (fstep : Nodes.node -> ITree.resp -> ExecF.footprint -> ExecF.footprint -> Prop)
      {R} (t : ITree.itree Nodes.node R) RNG (Q : R -> ExecF.footprint -> machine_state -> Prop) ms,
    @ITreeAU2.implF Nodes.node segs (NodesA.at_nodeA segs) fstep R RNG t Q ms ->
    @ITreeAU2.implF Nodes.node (segs ++ tail) (NodesA.at_nodeA (segs ++ tail)) fstep R RNG t
      (fun r RNG' ms' => exists msp, ms' = TopLevel.set_rom (Lib.PropExec.seg_rom (segs ++ tail)) msp /\ Q r RNG' msp)
      (TopLevel.set_rom (Lib.PropExec.seg_rom (segs ++ tail)) ms).
  Proof.
    intros fstep R t. induction t as [r|n k IH]; intros RNG Q ms H; cbn [ITreeAU2.implF] in H |- *.
    - exact (evtF_lift_rom _ RNG _ ms H).
    - eapply ExecF.evtF_mono; [exact (evtF_lift_rom (Lib.PropExec.seg_rom (segs ++ tail)) RNG _ ms H)|].
      intros ms' (msp & -> & Hat & Hk). split; [exact (at_nodeA_lift n RNG msp Hat)|].
      intros rsp RNG' HF. exact (IH rsp RNG' Q (ITree.nret msp rsp) (Hk rsp RNG' HF)).
  Qed.
End Lift.
