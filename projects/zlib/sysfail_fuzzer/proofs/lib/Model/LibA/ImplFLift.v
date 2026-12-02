(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require AsanAcct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SrzLift.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Section Lift.
  Variables segs tail : list Segment.
  Variable r : word -> option byte.
  Hypothesis NX : Forall (fun s => seg_executable s = false) tail.

  Lemma mstepF_lift : forall RNG ms ms',
    mstepF segs RNG ms ms' -> mstepF (segs ++ tail) RNG (TopLevel.set_rom r ms) (TopLevel.set_rom r ms').
  Proof.
    intros RNG ms ms' [Hp (accs & Hs & Hf)]. split; [exact Hp|].
    exists accs. split; [|exact Hf].
    rewrite SrzLift.step_accesses_rom. rewrite (AsanAcct.step_accesses_app_nx segs tail ms _ NX Hs). reflexivity.
  Qed.

  Lemma mstepsF_lift : forall RNG ms ms',
    mstepsF segs RNG ms ms' -> mstepsF (segs ++ tail) RNG (TopLevel.set_rom r ms) (TopLevel.set_rom r ms').
  Proof.
    intros RNG ms ms' H. induction H as [ms0 | ms0 ms1 ms2 H1 H2 IH].
    - apply mstepsF_refl.
    - eapply mstepsF_cons; [exact (mstepF_lift _ _ _ H1)| exact IH].
  Qed.

  Lemma evtF_lift : forall RNG (P : machine_state -> Prop) ms,
    evtF segs RNG P ms ->
    evtF (segs ++ tail) RNG (fun ms' => exists msp, ms' = TopLevel.set_rom r msp /\ P msp) (TopLevel.set_rom r ms).
  Proof.
    intros RNG P ms (ms1 & Hm & HP). exists (TopLevel.set_rom r ms1).
    split; [exact (mstepsF_lift _ _ _ Hm)| exists ms1; split; [reflexivity| exact HP]].
  Qed.

  Lemma implF_lift : forall {node : Type} (at_node at_node' : node -> footprint -> machine_state -> Prop)
      (fstep : node -> resp -> footprint -> footprint -> Prop) {R : Type} (t : itree node R) RNG
      (Q : R -> footprint -> machine_state -> Prop) ms,
    (forall n RNG0 ms0, at_node n RNG0 ms0 -> at_node' n RNG0 (TopLevel.set_rom r ms0)) ->
    implF segs at_node fstep RNG t Q ms ->
    implF (segs ++ tail) at_node' fstep RNG t
          (fun x RNG' ms' => exists msp, ms' = TopLevel.set_rom r msp /\ Q x RNG' msp) (TopLevel.set_rom r ms).
  Proof.
    intros node at_node at_node' fstep R t. induction t as [x|n k IH]; intros RNG Q ms HA H; cbn [implF] in H |- *.
    - exact (evtF_lift RNG (Q x RNG) ms H).
    - destruct (evtF_lift RNG _ ms H) as (ms2 & Hs & (msp & -> & Hat & Hk)).
      exists (TopLevel.set_rom r msp). split; [exact Hs|]. split; [apply HA; exact Hat|].
      intros rsp RNG' Hf. rewrite TopLevel.nret_set_rom. apply IH; [exact HA| apply Hk; exact Hf].
  Qed.
End Lift.
