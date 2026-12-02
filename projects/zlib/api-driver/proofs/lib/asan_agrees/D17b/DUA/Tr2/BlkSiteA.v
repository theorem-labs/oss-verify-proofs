(*                      (claim                       ,             ;           ; api r2         , ASan pin         , lps         ): the r2
   port of         D17b/DslSpec/BlkSiteA.v (md5                                 , replay-free by grep -c) at D17b/DUA/Tr2 (       path rule):            tools/
                 (no literal to map) +              (the imports at their r2 paths); no other change. *)
(* seat P (           , on loan to             )             AN ORIG TWIN, A DRAFT, NEVER COMPILED: the staged form-A text                             re-pathed by tool (names moved under Orig: 22) *)
(* seat P (           ; subagent of           , on loan to             )           , edition r2 of my draft         
   (only these first lines differ). THE FORM's NAME IS PROVISIONAL: [want_def_site_blk_preA] takes [bud_pre d], the
   last premise of the patched ASan arm 13's P form (ArmBudA.arm_stmtAxP); which form with bud_pre arm 4's top takes
   on the ORIGINAL ASan image, and which lift carries it to what the spine asks, is       's and       's answer,
   not yet given. [want_def_site_blkA] (from dblk d) does not depend on that answer.
   Form A of
   the dsk_blk carrier (            's        of       ): THE ASan TWIN OF       's                 (        ), the
   bridge an ASan arm's walk uses at want_def's site. BlkSite's two lemmas are over the plain / UBSan machine's
   [implM] (SpineTall.implMD_tall); an ASan arm reaches want_def through [ImplA.implMDA] over a footprint, and
   ArmBudA.implMDA_tall_and (       ) is the lemma that conjoins a model fact about every leaf to such a post: its
   header names this very use for the budget's fact (BudKeepB.dT_want_def). Here the fact is       's
   BlkKeepC.dT_want_def_blk (want_def keeps BlkDef.dblk and its answer has dsk_blk), which is generic in the state
   and pointer types.
   - [wk_someA]: WK of a present answer is dsk_blk of its stream (BlkSite.wk_some's words);
   - [want_def_site_blkA]: a footprint refinement of [want_def d] with post Q is one with post Q and (dblk of the
     result state and WK of the answer), given dblk d;
   - [want_def_site_blk_preA]: the same from bud_pre d (the P form's last premise, ArmBudA.arm_stmtAxP).
   want_def is stated over any allocator and stdout pair of the ASan state, so the lemma names no image; the ASan
   site's instance is A_wdsiteS.want_defA (amallocD RESV, afreeD, psa_so, set_so_psa).
   The Require block is ArmBudA's, plus BlkSite's model lines. A NEW text; no existing text is touched.
   No open proof and no assumed statement. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DslMonad DslZlibD ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require Import BlkKeepC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import BudLift.   (* LAST *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).

(** WK of a present answer is dsk_blk of its stream *)
Lemma wk_someA : forall slot hn z ds,
  WK (Some (slot, hn, z, ds)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds.
Proof. intros slot hn z ds H. exact H. Qed.

Section BlkSiteA.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> Monad.M PStateA unit.
  Variables (get_so : PStateA -> stdout_st) (set_so : stdout_st -> PStateA -> PStateA).
  #[local] Abbreviation WANT := (@ZArmsGen.want_def PStateA aptrA dmalloc dfree get_so set_so).

  (** want_def's site on ASan: the footprint post, conjoined with the model's fact *)
  Lemma want_def_site_blkA : forall RNG (d : DS) (s : PStateA)
      (Q : option defh * DS -> PStateA -> ExecF.footprint -> machine_state -> Prop) ms,
    dblk d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (WANT d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (WANT d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
  Proof.
    intros RNG d s Q ms KD H.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmBudA.implMDA_tall_and RNG (WANT d) s Q
             (fun p => dblk (snd (fst p)) /\ WK (fst (fst p))) ms H
             (dT_want_def_blk dmalloc dfree get_so set_so d s KD)).
  Qed.

  (** the same from the P form's last premise *)
  Lemma want_def_site_blk_preA : forall RNG (d : DS) (s : PStateA)
      (Q : option defh * DS -> PStateA -> ExecF.footprint -> machine_state -> Prop) ms,
    bud_pre d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (WANT d) s Q ms ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (WANT d) s
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ (dblk (snd r) /\ WK (fst r))) ms.
  Proof.
    intros RNG d s Q ms BP H. destruct BP as (_ & _ & KD).
    exact (want_def_site_blkA RNG d s Q ms KD H).
  Qed.
End BlkSiteA.
