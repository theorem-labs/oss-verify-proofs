(*                        (api r2          ASAN+UBSAN, lps         ; for row AU_A04;                       ;     proposal
         ,            's     YES       ; relabel_au r14         2 REVIEW-VOCAB lines, both the AU ArmBudA (D17b.DUAU.Tr2 by
   full path), decided right):                          (module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.BlkSiteA) = the AU twin of          's
   placed ASan r2                         (its three lemmas, same names, statements and proofs), at the AU footprint
   machine: D17b.DUA.Tr2.D6A.ImplA -> D17b.DUAU.Tr2.D6A.ImplA, D17b.DUA.Tr2.ArmBudA.implMDA_tall_and ->
   D17b.DUAU.Tr2.ArmBudA.implMDA_tall_and; the Require block is the AU ArmBudA's plus BlkSite's model lines. Image-free.
   The ASan text's own header follows in its first comment lines:
   - [wk_someA]: WK of a present answer is dsk_blk of its stream (BlkSite.wk_some's words);
   - [want_def_site_blkA]: a footprint refinement of [want_def d] with post Q is one with post Q and (dblk of the result
     state and WK of the answer), given dblk d (BlkKeepC.dT_want_def_blk);
   - [want_def_site_blk_preA]: the same from bud_pre d (the P form's last premise, here ArmBudPA.arm_stmtAxTP). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslZlibD ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudLift.   (* LAST *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

(** WK of a present answer is dsk_blk of its stream *)
Lemma wk_someA : forall slot hn z ds,
  WK (Some (slot, hn, z, ds)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof. intros slot hn z ds H. exact H. Qed.

Section BlkSiteA.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  Variables (get_so : PStateA -> stdout_st) (set_so : stdout_st -> PStateA -> PStateA).
  #[local] Abbreviation WANT := (@ZArmsGen.want_def PStateA aptrA dmalloc dfree get_so set_so).

  (** want_def's site on the AU machine: the footprint post, conjoined with the model's fact *)
  Lemma want_def_site_blkA : forall RNG (d : DS) (s : PStateA)
      (Q : option defh * DS -> PStateA -> ExecF.footprint -> machine_state -> Prop) ms,
    dblk d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (WANT d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (WANT d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
  Proof.
    intros RNG d s Q ms KD H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmBudA.implMDA_tall_and RNG (WANT d) s Q
             (fun p => dblk (snd (fst p)) /\ WK (fst (fst p))) ms H
             (dT_want_def_blk dmalloc dfree get_so set_so d s KD)).
  Qed.

  (** the same from the P form's last premise *)
  Lemma want_def_site_blk_preA : forall RNG (d : DS) (s : PStateA)
      (Q : option defh * DS -> PStateA -> ExecF.footprint -> machine_state -> Prop) ms,
    bud_pre d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (WANT d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (WANT d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
  Proof.
    intros RNG d s Q ms BP H. destruct BP as (_ & _ & KD).
    exact (want_def_site_blkA RNG d s Q ms KD H).
  Qed.
End BlkSiteA.
