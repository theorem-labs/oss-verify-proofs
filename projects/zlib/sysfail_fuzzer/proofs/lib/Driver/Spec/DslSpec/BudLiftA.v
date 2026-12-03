(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudDef.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate aptrA zt zobj).

 
Lemma bud_pre_spanA : forall (d : DS) i z ds, dinv d -> bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  0 <= ds_lookahead ds -> ds_strstart ds - ds_block_start ds <= 2 ^ 30.
Proof.
  intros d i z ds DI [S1 [BP _]] E LA. specialize (BP i z ds E).
  pose proof (vw_steps _ (di_wf _ DI)) as VS. pose proof (vw_budget _ (di_wf _ DI)) as VB.
  pose proof (vw_step_max _ (di_wf _ DI)) as VM. unfold BUD_W, BUD_F in BP. lia.
Qed.

 
Lemma bud_pre_blkA : forall (d : DS) i z ds, bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof. intros d i z ds [_ [_ KD]] E. exact (dblk_slot d i z ds KD E). Qed.

 
Lemma implF_tall : forall segs at_node fstep {R} RNG (t : itree node (exc R)) (P : R -> Prop)
    (Q : R -> ExecF.footprint -> machine_state -> Prop) ms,
  @ITreeAU2.implF node segs at_node fstep (exc R) RNG t (ITreeAU2.epostF Q) ms -> tall P t ->
  @ITreeAU2.implF node segs at_node fstep (exc R) RNG t (ITreeAU2.epostF (fun r RNG' ms' => Q r RNG' ms' /\ P r)) ms.
Proof.
  intros segs at_node fstep R RNG t. revert RNG. induction t as [[|r]|n k IH]; intros RNG P Q ms H HP; cbn in *.
  - exact H.
  - eapply ExecF.evtF_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply ExecF.evtF_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp RNG' FS. apply IH; [apply Hk; exact FS| apply HP].
Qed.

Section BudLiftA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : zt -> Z -> list Z.
   
  #[local] Abbreviation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV
                                  zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Definition bud_keepSA (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PStateA) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d ->
      tall (fun p : (Z * DS) * PStateA => dbud (B + BUD_W) (snd (fst p))) (dtD_step TGT k d s).
End BudLiftA.
