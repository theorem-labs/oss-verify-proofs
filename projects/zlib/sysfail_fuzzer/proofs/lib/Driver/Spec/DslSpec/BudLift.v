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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudDef.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
Lemma bud_pre_span : forall (d : DS) i z ds, dinv d -> bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  0 <= ds_lookahead ds -> ds_strstart ds - ds_block_start ds <= 2 ^ 30.
Proof.
  intros d i z ds DI [S1 [BP _]] E LA. specialize (BP i z ds E).
  pose proof (vw_steps _ (di_wf _ DI)) as VS. pose proof (vw_budget _ (di_wf _ DI)) as VB.
  pose proof (vw_step_max _ (di_wf _ DI)) as VM. unfold BUD_W, BUD_F in BP. lia.
Qed.



Lemma bud_pre_blk : forall (d : DS) i z ds, bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof. intros d i z ds [_ [_ KD]] E. exact (dblk_slot d i z ds KD E). Qed.

 
Lemma implM_tall_and : forall segs {A} (c : @Monad.M PState A) s (Q : A -> PState -> machine_state -> Prop)
    (P : A * PState -> Prop) ms,
  implM segs c s Q ms -> tall P (c s) -> implM segs c s (fun a s' ms' => Q a s' ms' /\ P (a, s')) ms.
Proof.
  intros segs A c s Q P ms H T. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| exact T]|]. cbn. intros [a s'] ms' [HQ HP]. split; [exact HQ| exact HP].
Qed.

Section BudLift.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.                  
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : zt -> Z -> GzStateS.gzst -> list Z.                  
  Variable zser_fd : zt -> Z -> list Z.                  

  

  Definition bud_keep (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PState) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d ->
      tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p)))
           (dtD_step (zlib_targetSP zstepD zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) k d s).
End BudLift.
