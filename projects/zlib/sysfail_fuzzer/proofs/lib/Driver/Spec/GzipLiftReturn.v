(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
Import ListNotations.
Section Call.
Context {St ptr : Type}.
Variable image : list Segment.
Variable at_node : node -> footprint -> machine_state -> Prop.
Variable fstep : node -> resp -> footprint -> footprint -> Prop.
Variable alloc : Z -> Monad.M St (option ptr).
Variable free : ptr -> Monad.M St unit.
Local Notation DS := (dstate ptr DslZlibS.zt DslZlibS.zobj).
Local Notation impl := (ZliftSKitF.implMF image at_node fstep).
Local Notation lift := (ZHooksS.zliftS alloc free).
Local Notation gh := (ZHooksS.gzhooks ZHooksS.zgS).

Lemma returned R {A} garb (model : gh -> ZIface.SM ZHooksS.zgS A) (d:DS) a tk sy err log s
  (Q:A*DS->St->footprint->machine_state->Prop) ms :
  let result := fun l=>ZHooksS.mkGS tk (d_sched32 d) (d_cfg d) sy err l in
  model (ZHooksS.hooksS garb) (ZHooksS.gs0 d) = Prog.MRet (a,result log) ->
  impl R (lift garb model d) s Q ms ->
  impl R (lift garb model d) s
    (fun r ps Rx final => Q r ps Rx final /\ ZHooksS.gs0 (snd r) = result []) ms.
Proof.
  intros result run native.
  apply (proj1 (ZliftSKitF.zliftS_unfoldF image at_node fstep alloc free R A garb model d a _ s Q ms run)) in native.
  apply (proj2 (ZliftSKitF.zliftS_unfoldF image at_node fstep alloc free R A garb model d a _ s _ ms run)).
  eapply ZliftSKitF.implMF_bind_contP;[apply ZcLift.replayD_leaves|exact native|].
  intros u replay ps Rx final (schedule & cfg & _) tail.
  apply ZliftSKitF.implMF_modify_r in tail. apply ZliftSKitF.implMF_modify_l.
  apply (proj2 (ZliftSKitF.implMF_retD image at_node fstep Rx a (ZliftSKitP.zexit (result log) replay) ps Q final)) in tail.
  apply (proj1 (ZliftSKitF.implMF_retD image at_node fstep Rx a (ZliftSKitP.zexit (result log) replay) ps _ final)).
  eapply evtF_mono;[exact tail|]. intros state post;split;[exact post|].
  change (ZHooksS.mkGS tk (d_sched32 replay) (d_cfg replay) sy err [] = result []).
  now rewrite schedule,cfg.
Qed.
End Call.
