(*                              UBSan (DU) TWIN (        R3,    ,    ,    ) of                              (         , md5         ), module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepPin_r2. The text below is the plain twin's with only D17b.DP -> D17b.DU
   (vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP}; D17b/DU RMalloc*, StdioFiles, RDriver_iface), AddrP -> AddrU, DPImg -> DUImg,
   the site imports LibRepPin_r2 / HdNew_r2 from their DU twins; the image-free plain-root theme LibRepDef_r2 is imported
   unchanged (as du/deflateReset_siteO_r2 does). The plain header that follows is the source record (its offsets are the
   plain pin's). Proof owner: the plain twin's owner (   ). *)
(*                              SHARED DEFINITION FILE LibRepPin_r2 (    's word        on          's design point (1);        
   R3, R7,    ,    ,    ; module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepPin_r2). 11-15           
   D17b/DP/Sp/P_dhdrO_pin.v (rpin LA0 HA0 pre := LA = pre ++ LA0 /\ librepPx .. m d ps LA0 LBL HA0; its laws rpin_frame,
   rpin_vm, pend_close, minvp_open), over the FREE librep (R1,    , R7: no header map HA). It is the multi-grant
   generalization of       's LibRepGrant_r2.librepG (one block): the library representation held at the arena list LA0 and
   the D-state [b] of BEFORE an arm's own grants [pre] (arm 8: the gz_header struct, the extra, the name, the comment before
   the model's hd_new; arm 18 likewise before its own hd_new). The arm runs the GENERIC sites (take, cstr, zinl_grant) at
   [librepPin librep LA0 b] (lead's word (2)), and dsethdr_siteO_r2 turns it back into librep (lead's word (3)).
   DEFINITIONS AND LAWS ONLY: every law is proved here from the free librep's own laws given as PREMISES (the arm_machP field
   shapes lr_frame / lr_frame_s of Tr2/ArmStmtP); no Section hypothesis. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the arena entries (model name, total size) of granted blocks, newest first *)
Definition pin_names (pre : list block) : list (bptr * Z) := map (fun x : block => (fst (fst x), snd x)) pre.

(** THE PINNED REPRESENTATION: the library's relation held at the pre-grant arena list [LA0] and D-state [b]; the arm's own
    grants [pre] sit in front of [LA0] and of [b]'s arena; the table, the slots and the library blocks are [b]'s *)
Definition librepPin (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (LA0 : list block) (b : DS)
    (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
  exists pre : list block,
    LA = pre ++ LA0 /\ d_arena d = pin_names pre ++ d_arena b
    /\ d_h d = d_h b /\ d_t d = d_t b /\ d_blocks d = d_blocks b
    /\ librep m b ps LA0 LBL.

Lemma lib_arena_app : forall (pre LA0 : list block) a, in_block (lib_arena LA0) a -> in_block (lib_arena (pre ++ LA0)) a.
Proof.
  intros pre LA0 a (x & Hin & Hr). exists x. split; [| exact Hr].
  unfold lib_arena in *. rewrite length_app.
  destruct (Nat.le_gt_cases 3 (length LA0)) as [L3|L3].
  - replace (length pre + length LA0 - 3)%nat with (length pre + (length LA0 - 3))%nat by lia.
    rewrite firstn_app_2. apply in_or_app. right. exact Hin.
  - replace (length LA0 - 3)%nat with 0%nat in Hin by lia. cbn in Hin. contradiction.
Qed.

Lemma arena_blocks_pin : forall (pre LA0 : list block) (d b : DS),
  arena_blocks_of d (pre ++ LA0) -> d_arena d = pin_names pre ++ d_arena b -> arena_blocks_of b LA0.
Proof.
  intros pre LA0 d b H E. unfold arena_blocks_of in *. rewrite E, !map_app in H.
  assert (EP : map (fun x : block => fst (fst x)) pre = map fst (pin_names pre)).
  { unfold pin_names. rewrite map_map. reflexivity. }
  rewrite EP in H. apply app_inv_head in H. exact H.
Qed.

Section Pin.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.

  (** open: the plain relation is the pinned one with no grant yet *)
  Lemma pin_open : forall m d ps LA LBL, librep m d ps LA LBL -> librepPin librep LA d m d ps LA LBL.
  Proof. intros m d ps LA LBL H. exists []. cbn. repeat split; auto. Qed.

  Lemma pin_open_minv : forall hp F d s m c, MemInvPc librep hp F d s m c -> exists LA0, MemInvPc (librepPin librep LA0 d) hp F d s m c.
  Proof.
    intros hp F d s m c (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & REST).
    exists LA. exists LA, LBL, errv. repeat (split; [assumption|]). split; [apply pin_open; exact LR| exact REST].
  Qed.

  (** the coarse frame law (arm_machP.lr_frame's shape) *)
  Lemma pin_frame : forall LA0 b,
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    forall m m' d ps LA LBL, librepPin librep LA0 b m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepPin librep LA0 b m' d ps LA LBL.
  Proof.
    intros LA0 b LRF m m' d ps LA LBL (pre & ELA & EAR & EH & ET & EB & LR) FR AB. subst LA.
    exists pre. split; [reflexivity|]. repeat (split; [assumption|]).
    eapply LRF; [exact LR| | eapply arena_blocks_pin; eassumption].
    intros a [Ha|[Ha|Ha]]; apply FR; [left; exact Ha| right; left; apply lib_arena_app; exact Ha| right; right; exact Ha].
  Qed.

  (** the fine frame law (arm_machP.lr_frame_s's shape) *)
  Lemma pin_frame_s : forall LA0 b,
    (forall m m' d ps LA LBL, librep m d ps LA LBL ->
       (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
       arena_blocks_of d LA -> librep m' d ps LA LBL) ->
    forall m m' d ps LA LBL, librepPin librep LA0 b m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librepPin librep LA0 b m' d ps LA LBL.
  Proof.
    intros LA0 b LRF m m' d ps LA LBL (pre & ELA & EAR & EH & ET & EB & LR) FR AB. subst LA.
    exists pre. split; [reflexivity|]. repeat (split; [assumption|]).
    eapply LRF; [exact LR| | eapply arena_blocks_pin; eassumption].
    intros a [Ha|[Ha|Ha]]; apply FR; [left; exact Ha| right; left; apply lib_arena_app; exact Ha| right; right; exact Ha].
  Qed.

  (** the vm law (arm_machP.lr_vm's shape): needs no law of librep *)
  Lemma pin_vm : forall LA0 b m d d' ps LA LBL, librepPin librep LA0 b m d ps LA LBL ->
    d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librepPin librep LA0 b m d' ps LA LBL.
  Proof.
    intros LA0 b m d d' ps LA LBL (pre & ELA & EAR & EH & ET & EB & LR) H1 H2 H3 H4.
    exists pre. rewrite H1, H2, H3, H4. repeat (split; [assumption|]). exact LR.
  Qed.

  (** the arena law (arm_machP.lr_arena's shape): a fresh grant joins [pre] *)
  Lemma pin_arena : forall LA0 b m d ps LA LBL b' p A n, d_arena d = (p, n) :: d_arena b' -> d_h d = d_h b' -> d_t d = d_t b' ->
    d_blocks d = d_blocks b' -> librepPin librep LA0 b m b' ps LA LBL -> librepPin librep LA0 b m d ps ((p, A, n) :: LA) LBL.
  Proof.
    intros LA0 b m d ps LA LBL b' p A n E1 E2 E3 E4 (pre & ELA & EAR & EH & ET & EB & LR).
    exists ((p, A, n) :: pre). subst LA. cbn [app]. split; [reflexivity|].
    split; [rewrite E1, EAR; reflexivity|]. rewrite E2, E3, E4. repeat (split; [assumption|]). exact LR.
  Qed.
End Pin.
