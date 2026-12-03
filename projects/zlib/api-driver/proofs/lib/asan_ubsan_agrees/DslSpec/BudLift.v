(*         (C, the arm budget;                    ): the image-free half of the lifts to the B form, shared by U and P
   (ArmBudU / ArmBudP). [bud_keep PS k]: arm k's MODEL program keeps the budget, one frame up, above the floor, given the
   per-stream facts [PS] the memory relation provides; [implM_tall_and] conjoins such a model fact to a machine post;
   [bud_pre_span]: what arm 13 reads off [bud_pre] (deflateResetKeep's ss - bs <= 2^30). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export BudDef.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

(** a live def stream's span at an arm's entry, under dinv's counter ranges *)
Lemma bud_pre_span : forall (d : DS) i z ds, dinv d -> bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  0 <= ds_lookahead ds -> ds_strstart ds - ds_block_start ds <= 2 ^ 30.
Proof.
  intros d i z ds DI [S1 [BP _]] E LA. specialize (BP i z ds E).
  pose proof (vw_steps _ (di_wf _ DI)) as VS. pose proof (vw_budget _ (di_wf _ DI)) as VB.
  pose proof (vw_step_max _ (di_wf _ DI)) as VM. unfold BUD_W, BUD_F in BP. lia.
Qed.

(**                  , A LABELLED TRIAL EDITION (the dsk_blk carrier): what arm 4 reads off [bud_pre]: its slot's
    stream has dsk_blk (the reader that takes the place of the open hypothesis SD_BLK) *)
Lemma bud_pre_blk : forall (d : DS) i z ds, bud_pre d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof. intros d i z ds [_ [_ KD]] E. exact (dblk_slot d i z ds KD E). Qed.

(** the machine post carries a model-level fact about every leaf *)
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
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.

  (** arm k's MODEL program keeps the budget, one frame up, above the floor ([PS]: fun _ => True for every arm but push
      and params) *)
  Definition bud_keep (PS : DS -> Prop) (k : N) : Prop :=
    forall (d : DS) (s : PState) (B : Z), BUD_F <= B -> dinv d -> PS d -> dbud B d ->
      tall (fun p : (Z * DS) * PState => dbud (B + BUD_W) (snd (fst p)))
           (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k d s).
End BudLift.
