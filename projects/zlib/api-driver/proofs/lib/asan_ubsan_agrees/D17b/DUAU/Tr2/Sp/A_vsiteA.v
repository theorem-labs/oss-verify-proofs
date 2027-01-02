(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_vsiteA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_vsiteA.v (            unreplayed edition, md5
   20e0c5325ad780d57ada41fe1f4cefe7) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* VSITE hand changes (            ,                    , over            's kfix_nsite2 rules for A_nsite): image
   values by AU name (   ); EntryKitA / ArmFrameA lb_ablk_LBa, sm_free_LBa / A_armexitA / A_entryA.A_UARGOT -> Sp/NoteKitA
   and D6A/RtCellsA (            Q2); A_nsiteS -> Sites/note_siteA_r2; the statement section -> Sites/vnote_siteA_r2; AU
   frame V = ac_fr + 480 in [ac_fr, ac_fr + 2048); LAWS : asan_lawsA_r2 (Sites/AsanLawsA_r2 ed.2) for GS_ACI / ACI_FILE /
   ACI_BUF / ACI_DSLC / ACI_ERRNO / ACI_AUXV / FFLAG; AFpkTacA fprf -> AFpZone.fpk_refl. *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                   (template md5         , as my stage tool printed it): dsl_vnote's site over my A_dvnoteA.dsl_vnote_specA and       's laid A_nsite. NUMBERS ONLY against the template: the image's end         ->         (                  l.39 img_hi =         ) and the image shadow's end            ->            (= 2147450880 +         / 8), the same two replacements       's staged draft made; the template's Local Coercion line is dropped (the filed whole-path check refuses it) *)
(* the template's head comment:        (ASan dsl_vnote site, r0           ): a call of dsl_vnote (fold 0) from a frame whose sp lies in MemInvAc's
   zero-shadow window; the twin of A_nsite.note_siteA (dsl_note, fold 1). The machine side is A_dvnoteA.dsl_vnote_specA;
   the D-level dsl_vnote is its stdout program (A_nsite.implMDA_vnote at fold false); MemInvAc is closed at the noted
   state by A_nsite.minv_noteA, with V's record and the D-state advanced without the digest fold (vnote_vmc 0,
   vnote_dA false). The spine calls it at target_run's own sp (U0's FAIL line, VOP's notes).
   Section hypotheses: A_nsite.note_siteA's. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeSnp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeFw6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import MonadF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_sitesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmReadA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require NoteKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_vnvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_dnoteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_dvnoteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_vnvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import note_siteA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import vnote_siteA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_nsite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
(*         release path *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation zc e := (ltac:(let v := eval vm_compute in e in exact v)) (only parsing).   (*              a closed constant BY NAME, elaborated to its numeral for lia *)

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.



(* ===================================================================== *)
(** ** The note without the fold: V's record and the D-state             *)
(* ===================================================================== *)
Section VmNote0.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.

  Lemma vnote_relA0 : forall PAY CFG (d : DS) c l,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG d c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp PAY CFG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc 0 c l (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l))).
  Proof.
    intros PAY CFG d c l REL.
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    unfold vnote_dA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_vmc, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.vnote_emitted, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.U_vnote.DSL_OUT_MAXZ. rewrite ET, EW.
    pose proof REL as RR. unfold vm_rel in RR |- *.
    destruct (d_terse d) eqn:TE; cbn [zb Z.eqb andb negb].
    - cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
        repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
    - destruct (Z.leb_spec (d_out_written d + zlength l) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength l) with false by (symmetry; apply Z.ltb_ge; lia).
        cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
      + replace (262144 <? d_out_written d + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
        cbn [Z.eqb]; dvcbnN_in RR; dvcbnN; vmcbn_in RR; vmcbn; rewrite ?TE;
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end; repeat split; try assumption; try reflexivity; try congruence.
  Qed.

  Lemma vnote_wfA0 : forall (d : DS) l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength l <= 239 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 239 < 2^63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA false l d).
  Proof.
    intros d l WF LL OBR.
    unfold vnote_dA. destruct (d_terse d) eqn:TE; [| destruct (Z.ltb_spec 262144 (d_out_written d + zlength l))];
      destruct WF; constructor; dvcbnN; rewrite ?TE; try assumption; try lia; cbn -[Z.add zlength]; try assumption; lia.
  Qed.
End VmNote0.

(* ===================================================================== *)
(** ** The statement                                                     *)
(* ===================================================================== *)
(*              (            ): the 11-15 Section VnoteSiteS (vnote_postA, vnote_siteA_stmt) is the placed AU site
   D17b/DUAU/Tr2/Sites/vnote_siteA_r2 (bdefc16d: that section by renames only), imported below. *)

(* ===================================================================== *)
(** ** The site                                                          *)
(* ===================================================================== *)
Section VnoteSite.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the frame laws (A_sitesA's / ArmFrameA's forms) *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI)
        \/ (exists a', (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 LBL a' \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.in_ablk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) a') /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a')) ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d -> librep m d' ps LA LBL.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.   (*             (e): the laws site, ONE hypothesis *)
  Let GS_ACI :  forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a))
       /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a)) <> None)) ->
    glob_shzA m' := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw3).
  Let ACI_DSLC :  exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw8).
  Let ACI_ERRNO :  exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw9).
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Let ACI_AUXV :  exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw12).
  Let ACI_FILE :  exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw4).
  Let ACI_BUF :  exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024 <= snd iv := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw5).
  (** the shadow byte of musl's [stdout] pointer (RELRO page) under the heap invariant (                  fix3's artcells) *)
  Hypothesis GS_SHO : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout) [Z_to_bv 8 0].
  (** the callee contracts dsl_vnote_specA takes *)
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis HSM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis VSN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.vsnprintf_run6a.
  Hypothesis FWR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFw6a.fwrite_run6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Let FFLAG :  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI := ltac:(destruct LAWS as [lw1 lw2 lw3 lw4 lw5 lw6 lw7 lw8 lw9 lw10 lw11 lw12 lw13]; exact lw2).

  Lemma vnote_siteA : vnote_siteA_r2_stmt librep hp AI glob_shzA.
  Proof.
    unfold vnote_siteA_r2_stmt.
    intros F RNG d s m c fmt line args A sp stw
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO SMF0 SMF3 SPL SPH SP16 BYS FMTS ARGS REN FPC LL BY OBR FRM0.
    apply MemInvAc_iff in MO. destruct MO as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof PEN as (PENm & PENr). pose proof PENm as (ASH & (canary & SSP) & RCL & STRS).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB).
    pose proof FP as (RSTK & RSTKS & RIMG & RIMGS & RFK & RVV & RVS & RFR & RFRS).
    pose proof RT as (SHB0 & UAR0 & UGOT & _ & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A, NOTE_STACK_A in *.
    assert (ZS : 0 <= zlength stw) by (unfold zlength; lia).
    (* the format: a table row and its NUL *)
    unfold fmt_staticA in FMTS. apply andb_prop in FMTS as [FM12 FP1]. apply andb_prop in FM12 as [FST FNUL].
    apply Z.eqb_eq in FNUL.
    assert (EF : fmt = removelast fmt ++ [0]).
    { destruct fmt as [|c0 fmt'] eqn:E0; [cbn in FNUL; discriminate|]. rewrite <- FNUL. apply app_removelast_last. discriminate. }
    set (fmt0 := removelast fmt) in *. clearbody fmt0. subst fmt.
    destruct REN as (ps & PP & RC). subst line.
    assert (FMTA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.astr_ok RNG m A fmt0)
      by (apply table_astr; [exact PEN| apply strs_hasA_in; exact FST]).
    assert (AAOK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.aargs_ok RNG m ([x12; x13; x14; x15; x16; x17] ++ stw) args)
      by (apply args_aargs; [exact PEN| exact ARGS]).
    assert (PFX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeSnp6a.pfx_ok RNG m) by (apply table_pfx; exact PEN).
    (* the note's window floor P: target_run's zero-shadow window rounded up to 64 (asan_win's aligned hull) *)
    set (P := 64 * ((ac_sp F - 131072 + 63) / 64)).
    assert (PB : ac_sp F - 131072 <= P <= ac_sp F - 131072 + 32 /\ P mod 64 = 0) by (unfold P; clear - A32; Z.div_mod_to_equations; lia).
    clearbody P.
    assert (STS : stk psegs m P sp).
    { destruct (stk_split psegs m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [_ S2].
      destruct (stk_split psegs m P sp (ac_sp F) S2 ltac:(lia)) as [S3 _]. exact S3. }
    assert (SZS : stk_shz0 psegs m sp (sp - P)).
    { unfold stk_shz0 in *. replace (sp - (sp - P)) with P by lia.
      apply (ShadowKitA.shz0_sub psegs m (ac_sp F - 131072) 131072); [lia|lia|lia|lia|lia|exact SZS0]. }
    assert (AWP : Callee6a.asan_win m (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia.
      split; [unfold amem_rng, HIGHMEM_LO in *; lia|]. split; [lia|].
      exists P, (64 * ((sp - 128 + 63) / 64)).
      split; [lia|]. split; [clear; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [clear - SP16; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold stk_shw in SW0.
      eapply ShadowKitA.shw_sub; [| | | | | exact SW0]; clear - PB SP16 SPL SPH ZS LOS ALO AL SPAB AB47; Z.div_mod_to_equations; lia. }
    assert (WSP : CalleeF6a.win_shad_rng RNG (sp - (sp - P)) (sp - P - 128)).
    { replace (sp - (sp - P)) with P by lia. clear - RSTKS PB SP16 SPL SPH ZS STOP LOS ALO AL AH SPAB AB47.
      unfold CalleeF6a.win_shad_rng. eapply ExecF.rng_sub; [exact RSTKS| |];
        unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite ?Z.shiftr_div_pow2 by lia; try change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* V, its block, its record's bounds *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VK0.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in VK0.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in VK0.
    assert (VOFF : V_A F = ac_fr F + 480) by reflexivity.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (VBLK : exists cls FA fn, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) FA fn) (LBa F LA LBL)
                                     /\ FA <= V_A F /\ V_A F + 648 <= FA + fn).
    { exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
      split; [apply In_LBa_fk; exact INF|]. unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    assert (ET : mv_terse c = zb (d_terse d)) by (unfold vm_rel in REL; tauto).
    assert (EW : mv_out_written c = d_out_written d) by (unfold vm_rel in REL; tauto).
    assert (EB : mv_out_bytes c = d_out_bytes d) by (unfold vm_rel in REL; tauto).
    pose proof (vw_out_written _ WF) as OWR. pose proof (vw_out_bytes _ WF) as OBR0.
    assert (WFC : vmc_wf c).
    { (* ASpKit.minv_wfcA over actx_siteA *)
      assert (AR : 0 <= mv_arena c < 2^64).
      { clear - CH HP AH. revert CH. generalize (d_arena d) as ar. intros ar CH.
        destruct ar as [|[b t] ar]; destruct LA as [|[[b' A0] sz] LA']; cbn in CH; try contradiction; [lia|].
        destruct CH as (_ & _ & -> & A0P & _ & _).
        assert (INA : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap b') A0 sz)
                         (LBa F ((b', A0, sz) :: LA') LBL)).
        { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (b', A0, sz). split; [reflexivity|].
          apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INA) as (_ & BS & BB).
        cbn in BS, BB. lia. }
      assert (SL : length (mv_scratch c) = 64%nat)
        by exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.VAT_lengthsA librep glob_shzA _ _ _ V)).
      pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB))
        as (BK & B1 & B2).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmReadA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF);
        try exact AR; try exact SL; unfold Prelim.zlength in *; lia. }
    assert (LKB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk (LBa F LA LBL))
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa; [exact HP| exact FKA]).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 0 SMF0) as SMF0L.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.sm_free_LBa F LA LBL 3 SMF3) as SMF3L.
    assert (N81 : nshz (V_A F) 648 = 81%nat).
    { unfold V_A, A_V_OFF in *. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((ac_fr F + 480 + 648 - 1) / 8 - (ac_fr F + 480) / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (RSV : rng RNG (shadow_of (V_A F)) 81).
    { unfold A_V_SIZE in RVS. rewrite N81 in RVS. exact RVS. }
    assert (RSO : rng RNG (shadow_of AddrAU.d_stdout) 1).
    { eapply ExecF.rng_sub; [exact RIMGS| |]; change (shadow_of AddrAU.d_stdout)
        with ltac:(let v := eval vm_compute in (shadow_of AddrAU.d_stdout) in exact v);
        unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; vm_compute; congruence. }
    pose proof (GS_SHO _ _ _ _ _ HP) as SHO.
    pose proof SPC as [SPC1 SPC2]. pose proof PENr as [PRB PSTR].
    assert (RSTP : rng RNG P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) - P))
      by (eapply ExecF.rng_sub; [exact RSTK| lia| lia]).
    (* the D-level note is dsl_vnote_specA's stdout program *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_vnote.
    apply implMDA_vnote; [unfold zlength in *; lia|].
    assert (EMQ : negb (d_terse d) && (d_out_written d + zlength (concat ps) <=? 262144) = vnote_emA c (zlength (concat ps))).
    { unfold vnote_emA. rewrite ET, EW. destruct (d_terse d); reflexivity. }
    rewrite EMQ.
    eapply implAM_mono.
    { eapply implAM_keeps.
      - eapply (A_dvnoteA.dsl_vnote_specA AI FREL RTMS HSM0 HSM VSN FWR ACI_FILE ACI_BUF FFLAG RNG (ac_L F) s (LBa F LA LBL) m
                  sp P (sp - P) (V_A F) A c fmt0 stw args ps (zlength (concat ps)) canary);
          try eassumption; try reflexivity; try lia.
      - destruct (vnote_emA c (zlength (concat ps))); [apply stdout_fwritex_kA| apply keeps_ret]. }
    intros u s' ms' [POST HEQ]. split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl|].
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & POST).
    destruct POST as (EMS & FRM' & MUN & WMN & MIN & STN & SZN & VN & SON & SSN & HAN & KPN).
    (* layout facts for the windows *)
    pose proof VK0 as VKu.
    assert (SPB : sp <= ac_sp F /\ sp <= 2^47) by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & _ & _ & _ & _ & AF1 & AF2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AF1.
    assert (SHP : (zc (AddrAU.img_hi / 8 + 2147450880)) <= shadow_of (ac_lo F) /\ shadow_of (ac_lo F) <= shadow_of P /\ shadow_of P <= shadow_of sp
                  /\ shadow_of sp <= 17594333495296).
    { clear - PB SPL SPH ZS LOS ALO AL SPAB AB47. rewrite !A_minvA.shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    assert (SAF : (zc (AddrAU.img_hi / 8 + 2147450880)) <= shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
                  /\ shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8 <= shadow_of (ac_lo F)).
    { clear - AF1 AF2 PB LOS ALO AL. rewrite !A_minvA.shadow_of_div. unfold SHB.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *. Z.div_mod_to_equations. lia. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FAKE.
    (* outside the note's window: the image but the FILE and buffer, the stack at/above sp, the image's shadow, the
       shadow of the stack at/above sp *)
    assert (OW : forall x, ((0 <= x < AddrAU.img_hi /\ ~ (RSTDOUT <= x < RSTDOUT + 232) /\ ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024))
                            \/ (sp <= x < 2^64) \/ (2147450880 <= x < (zc (AddrAU.img_hi / 8 + 2147450880))) \/ (shadow_of sp <= x < 17594333495296)) ->
                 outside (vnv_W (ac_L F) P sp (V_A F)) x).
    { intros x Hx. unfold vnv_W, vnv_entW. cbn [app outside].
      clear - Hx SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
    (* the heap blocks against V's frame *)
    assert (BVB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b).
    { intros [[p A0] n] Hb.
      assert (NE : to_ablock (p, A0, n) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)) by discriminate.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) NE) as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    unfold vnote_postA.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m'.
    split; [exact EMS|]. split; [exact FRM'|]. split; [reflexivity|].
    split.
    { (* MemInvAc at the noted state *)
      (* b6, EDITION 2 (          ;             's order (C) for the replay; the form       's       found to close, its
         form N): PROOF-ONLY against the laid edition         , made from the     's bytes. The local assert ED that
         stood here (one fact stated for every projection of the D-state at once; it made the proof term carry a
         universe level of its own, for which the replay kit keeps the proof) is dropped; its eight uses below are
         closed where they stand by unfolding vnote_dA and its two tests. Nothing outside this proof is changed. *)
      eapply (minv_noteA librep hp AI glob_shzA LR_FRAMEc LR_VM LAWS ACI_GOTSTD ACI_STDC
                F RNG d (vnote_dA false (concat ps) d) s s' m c _ LA LBL errv m' AOK MO).
      - (* every address the invariant reads, but V's output cells, the FILE and the buffer *)
        intros x Hx K NV NF NB. split; [| intros X; apply WMN; exact X].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.keepA in K.
        destruct K as [K|[K|[(b & Hb & Hr)|[K|(a' & [K|K] & ->)]]]].
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K. lia.
        + apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. clear - K SPB; lia.                               
        + apply KPN; [exact Hx| exact NV|]. left. exists (to_ablock b).
          split; [apply In_LBa_l; exact Hb| destruct b as [[p A0] k]; exact Hr].
        + apply KPN; [exact Hx| exact NV|]. left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.FKBa cf (ac_fr F)).
          split; [apply In_LBa_fk; exact INF|].
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. clear - K FS; lia.                   
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in K.
          assert (SA : 2147450880 <= shadow_of a' < (zc (AddrAU.img_hi / 8 + 2147450880)))
            by (rewrite A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; left. exact SA.
        + apply KPN; [exact Hx| exact NV|]. right. exists a'. split; [| reflexivity].
          exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf).
          split; [apply In_LBa_fk; exact INF| clear - K FS; lia].                   
      - exact MIN.
      - (* the stack: [P, sp) from the note's post, the rest untouched *)
        destruct (stk_split psegs m (ac_lo F) P (ac_sp F) STK ltac:(lia)) as [SL0 SH0].
        destruct (stk_split psegs m P sp (ac_sp F) SH0 ltac:(lia)) as [_ SH1].
        assert (SL1 : stk psegs m' (ac_lo F) P).
        { eapply stk_transport_disjoint; [exact SL0| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        assert (SH2 : stk psegs m' sp (ac_sp F)).
        { eapply stk_transport_disjoint; [exact SH1| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia. }
        eapply stk_merge; [exact SL1| eapply stk_merge; [exact STN| exact SH2| lia]| lia].
      - (* the zero-shadow window: [P, sp) from the note's post, the rest untouched *)
        unfold stk_shz0 in *. replace (sp - (sp - P)) with P in SZN by lia.
        eapply (shz0_patchA m m' (ac_sp F - ARM_STACK_A) ARM_STACK_A P (sp - P)); unfold ARM_STACK_A;
          try (clear - PB A32 SP16 LOS ALO AL SPB SPL SPAB AB47; Z.div_mod_to_equations; lia); [exact SZS0| exact SZN| exact MUN|].
        intros y Hy NY. unfold vnv_W, vnv_entW. cbn [app outside].
        clear - Hy NY SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL SPAB AB47.
        assert (ac_lo F / 8 <= (ac_sp F - 131072) / 8) by (apply Z.div_le_mono; lia).
        rewrite !A_minvA.shadow_of_div in *. unfold SHB in *.
        replace (P + (sp - P)) with sp in NY by lia. Z.div_mod_to_equations. repeat split; try exact I; lia.                   
      - unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW0| exact WMN].
      - rewrite HEQ. exact HAN.
      - exact HEQ.
      - (* penvA_m at the noted state: the runtime cells and the strings lie in the image, their shadows away from the
           note's shadow windows *)
        assert (ROW : vnv_roapart (vnv_W (ac_L F) P sp (V_A F))).
        { unfold vnv_roapart, vnv_W, vnv_entW. clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. vnv_fall. }
        split; [| split; [exists canary; exact SSN| split]].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MUN| exact WMN|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.Stdio_kit.ashsafe, vnv_W, vnv_entW. cbn [app disjoint_from].
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. repeat split; try exact I; lia.
        + eapply vnv_rclean; [exact RCL| exact MUN| exact WMN|]. unfold vnv_W, vnv_entW.
          clear - SHP SAF FAKE VKu VOFF PB LOS ALO AL SPB FS SPL. vnv_fall.
        + rewrite Forall_forall in STRS |- *. intros [a0' s0'] IN. pose proof (STRS _ IN) as (B & C & A0 & AH0 & U & AW).
          cbn [fst snd] in *.
          split; [| split; [exact C| split; [exact A0| split; [exact AH0| split]]]].
          * eapply bytes_at_transport; [exact B| exact MUN|]. apply vnv_dj_ro; [exact ROW|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_app, length_map. cbn [length].
            unfold zlength in AH0. lia.
          * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MUN|].
            apply vnv_dj_rosh; [exact ROW| |]; rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.shad_div, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB;
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF; unfold zlength in *; Z.div_mod_to_equations; lia.
          * destruct AW as (AMR & NSZ & RLO & RHI & R1 & R2 & R3 & R4 & SW).
            split; [exact AMR|]. split; [exact NSZ|]. exists RLO, RHI.
            split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
            change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *. unfold shw in *.
            eapply wr_at_transport; [exact SW| exact WMN].
      - exact VN.
      - apply vnote_relA0. exact REL.
      - apply vnote_wfA0; [exact WF| unfold zlength in *; lia| exact OBR].
      - exact SON.
      - reflexivity.
      - reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity.
      - unfold vnote_dA; destruct (d_terse d); [reflexivity|]; destruct (262144 <? _); reflexivity. }
    split.
    { (* the arm-level preservation over V's window *)
      intros a Ha HC. unfold aclientA in HC.
      destruct HC as [(H1 & NW)|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[(HI & NL)|(a' & Ha' & NW & ->)]]]].
      - split; [| intros X; apply WMN; exact X].
        apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. lia.
      - split; [| intros X; apply WMN; exact X].
        apply KPN; [exact Ha| |].
        + pose proof (BVB b (in_or_app _ _ _ (or_introl Hb))) as D. destruct b as [[p A0] k].
          unfold ab3_addr, ab3_size in *. cbn [fst snd] in *. rewrite VOFF. lia.
        + left. exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; left; exact Hb| destruct b as [[p A0] k]; exact Hr].
      - split; [| intros X; apply WMN; exact X].
        apply KPN; [exact Ha| unfold winVA, A_V_SIZE in NW; lia| left; exists b; split; [apply In_LBa_fk; exact Hb| exact Hr]].
      - split; [| intros X; apply WMN; exact X].
        apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. left.
        destruct HI as (iv & IN & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as HIM.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as HLO.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in HIM. unfold alib_w in NL.
        first [ (clear - HIM HLO Hr NL; lia) | lia ].   (*      the facts it reads first, the whole context as fallback *)
      - destruct Ha' as [H1|(b & Hb & Hr)].
        + split; [| intros X; apply WMN; exact X].
          assert (SA : shadow_of sp <= shadow_of a' < 17594333495296)
            by (clear - H1 SPB; rewrite !A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
          apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; right; right. exact SA.
        + destruct b as [[p|cl] A0 k].
          * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Hr.
            destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A0 k a' HP
                        (In_LBa_fk _ _ _ _ Hb) HAN (In_LBa_fk _ _ _ _ Hb) Hr) as [E W].
            split; [exact E| intros _; exact W].
          * split; [| intros X; apply WMN; exact X].
            pose proof (FKA _ Hb) as FB.
            cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FB, Hr.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in FB.
            assert (SA : 2147450880 <= shadow_of a' < 17594333495296)
              by (clear - FB Hr AH; rewrite !A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
            apply KPN; [lia| clear - SA VKu VOFF FS; rewrite VOFF; lia|].
            right. exists a'. split; [exists cl, A0, k; split; [apply In_LBa_fk; exact Hb| exact Hr]| reflexivity]. }
    split.
    { intros x Hx. apply MUN. unfold noteWA in Hx. unfold vnv_W, vnv_entW. cbn [app outside] in Hx |- *.
      clear - Hx SHP PB LOS. repeat split; try exact I; lia. }
    split; [exact WMN|].
    intros a Ha. apply MUN. rewrite Mem.wa_unsigned by lia. apply OW. right; left. lia.
  Qed.
End VnoteSite.
