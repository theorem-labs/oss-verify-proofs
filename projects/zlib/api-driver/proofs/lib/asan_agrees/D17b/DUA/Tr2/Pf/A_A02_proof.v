(*                      (          , row A_A02,             ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Pf/A_A02_proof.v = THE r2 PROOF of row A_A02 (ASan arm 2, uncompress, target_run+0xf50): theorem
   A_A02_proof proves      's fixed statement D17b/DUA/Tr2/Seg/A_A02.v (edition 2, RULING RA-1 ed.2: at the instance
   LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, LibRepA.hpA), through
   ArmBudAS.arm_stmtAxTSB_of0 with k = 2. PORT of         D17b/DUA/Sp/A2A.v (           relabel/e11 base, replay
   count 0) over A_A02_head / A_A02_call / A_A02_tail. Symbol plus offset only.
   RULING RA-2: the ASan library laws are ONE Section hypothesis LAWS : AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (ed.3);
   the 11-15 ACI_* hypotheses are Let-bound projections of it (al_gs_frame, al_aci_file, al_aci_buf, ...).
   Section hypotheses of A_A02_proof (About): Z2 LAWS HCI VERSU GS_INFIMG ZCL STAGE NOTE REPORT KEEP HEAPFK BK2 BKK2
   (+ Variable INF_IMG); the four site statements at the instance, the two budget-keeping hypotheses at k = 2.
   BY HAND: arm_regsA binders in r2 registers (s6 / s10 fixed by ArmStmtA.arm_regsA, not bound); RULING      the
   11-15 decimal image top in B1L / B2L replaced by AddrA.img_hi (r2's image top differs).
   The 11-15 header below describes the 11-15 code: its offsets, registers and slots are 11-15's. *)
(* seat G (           ,                 ),           ; subagent of           , on loan to              (G2, the ASan
   ORIGINAL image; arm 2 [uncompress]): Orig/DUA/Sp/A2A.v, r0,
   over Orig/DUA/Sp/A2A.v 468cd621989e855fc243f6fbf4e64fb7
   (the mover's twin of the patched text, whose proof is the patched head over a CALL hypothesis about dsl_step's
   own frame and cannot build over the no-patch rows). NOT THE ROW OWNER's EDITION; arm 2 at the original image is
   seat G's by             's word of                    Nothing here is called proved: a build in my trial tree
   F/trial/tg7/tree.
   THE TOP OF ASan ARM 2 (dsl.c OP_UNCOMPRESS inlined in target_run) AT THE NO-PATCH ASan IMAGE:
     arm2_Ax    the contract's own statement `arm_stmtAx .. 2` (Orig/DslSpec/ArmStmtA r5         ), word for word, at
                the concrete library (LibRepA.librepA over ZdRepA / ZiRepA / ZtRepA, as       's arm 1 and the kit
                A38_kitA): the model's tget and scratch test, then THE HEAD (A_A02_head.a2_headTA: the arm's entry to
                the two callee entries), THE CALL (A_A02_call.a2A_callwalkA: the library statements at callee level,
                the close at one window), THE TAIL (A_A02_tail.a2A_tailA) to the walk's post at the clamp entry, and
                      's close A_tr_closeA.arm_clampQ_closeA;
     arm2_A     `ArmStmtAS.arm_stmtAxTS .. 2` (the machine record's form) by the contract's two lifts (arm_stmtAxT_of,
                arm_stmtAxTS_of): arm 2 reads neither target_run's frame record nor the bound on s0.
   THE FORM IS       's A1A r0c (arm1_AW, a1A_atDLA): NO `CALL` HYPOTHESIS (the patched A2A's CALL and the texts
   A2_callS / A2_callOkA / A2_closeA are not rows of arm 2 at this image). NO PREMISE BEYOND THE CONTRACT's: arm 1's
   one extra premise (the header's four shadow bytes mapped) is NOT asked: arm 2's two length cells lie at ac_fr F
   + 64 and + 96, so the 64-byte windows of their slices start at ac_fr F + 32 or above and their shadow lies inside
   the locals' shadow cells, which the contract's afkA gives.
   THE KIT's CLOSES ARE CITED, NOT ASSUMED (inside A2_headA, over the kit's own Section hypotheses, which this top
   discharges by the library's laws A_libfullA.lr_frame_full, lr_vm_full, lr_arena_full and its own GS_ACI, ACI_FILE,
   ACI_BUF); the entry into the phase invariant is the kit's A_inlrdA.axL_introA (r4).
   SECTION HYPOTHESES (the top's own, for the spine): Z2 (the arm-family equation), the image ranges and laws of arm
   1's top (GS_ACI, ACI_FILE, ACI_BUF, ACI_DSLC, ACI_GOTSTD, ACI_STDC, ACI_AUXV, ACI_SSP, ACI_BUFH, ACI_RSEG), HCI,
   VERSU (uncompr.c's version string), ZCL (unit-d's one-shot contracts), the sites STAGE, NOTE, REPORT, KEEP,
   HEAPFK, and GS_INFIMG : forall m, glob_shzA m -> INF_IMG m. GS_INFIMG's CLASS AND DISCHARGE, in             's
   words (its        of            KEEP IT AS A HYPOTHESIS, AS IT IS; INF_IMG stays free): an image premise of the
   library record; discharged at the instance by the identity. It is NOT arm 20's GS_INF (another statement).
   MADE OF MY TRIAL TEXT A2_segT21                                 , which passed a local build in tg7 (the changes:
   this head; the Section's and the two theorems' names; GS_INF under its ruled name GS_INFIMG; the head, the call
   and the tail cited from the final texts A2_headA, A2_callA, A2_tailA; the kit's closes no longer asserted here,
   since A2_headA cites them).
   BUILT OVER THE CONTRACT's FIFTH EDITION (ArmStmtA r5         , ArmStmtAS), and my rows A2_segA         ,
   A2_headA dd541cca, A2_callA 6f13dabd, A2_tailA 7c2adcbb. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA FrameOccA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen DslRunD DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA A_hsiteS A_hsiteA A_zallocA A_sitesA A_nsiteS A_nsiteSo A_rsiteS A_rsiteSo A_ksiteS A_ksiteA A_stageSo ArmKitM1A RelroLawsA ASpPres AFpZoneA A_tr_closeA A8_lemA A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_inlrdV A_inlrdS.   (* the kit: the phase invariant *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdA A_inllwA A_libfullA AFrameWA.   (* the kit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A02_walk A_A02_head A_A02_call A_A02_tail.   (* r2: the arm-2 route *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A2_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS.
(* r2: the budget lift, the laws bundle and the fixed statement (edition 2) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A02.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
(* the two zlength definitions in scope (Prelim's, the model's ZIface's), both unfolded for lia *)
Ltac zl2a := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

Section Arm2A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable INF_IMG : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the arm-family equation, at the ASan allocator and stdout (the patched A2A's Z2) *)
  Hypothesis Z2 : zstepD 2%N = @ZArmsD.opD_uncompress PStateA aptrA (amallocD RESV) afreeD psa_so set_so_psa.
  (** r2 (              RA-2,       ): the ASan laws as ONE BUNDLE, not the 11-15 one-by-one laws. LAWS: the placed
      ASan site                                   ed.3 (c67d821d). The 11-15 names GS_ACI, ACI_* below are its
      PROJECTIONS (the 11-15 ACI_BUFH / ACI_RSEG constants are not used: their r2 forms are the site's al_aci_bufh /
      al_aci_rseg). RA-2's other bundle (LibRepA.rep_lawsA) is NOT a premise here: the frame / vm / arena laws this proof
      uses are the closed instance lemmas A_libfullA.lr_frame_full / lr_vm_full / lr_arena_full. *)
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Let GS_ACI := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS.
  Let ACI_FILE := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS.
  Let ACI_BUF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS.
  Let ACI_DSLC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS.
  Let ACI_GOTSTD := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_gotstd _ _ LAWS.
  Let ACI_STDC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_stdc _ _ LAWS.
  Let ACI_AUXV := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS.
  Let ACI_SSP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS.
  Let ACI_BUFH := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS.
  Let ACI_RSEG := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS.
  (** the call (A2_callA's Section hypotheses, their words): the hook's image ranges, uncompr.c's version string,
      inflate's image premise (an image premise of the library record; discharged at the instance by the identity),
      unit-d's one-shot contracts *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERSU : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.
  Hypothesis GS_INFIMG : forall m, glob_shzA m -> INF_IMG m.
  Hypothesis ZCL : ZcStmtA.zc_libDA AI RESV INF_IMG.
  (** the sites: stage_bytes (the head), the note and the report (the opened forms), keep (the tail) *)
  Hypothesis STAGE : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_stageSo.stage_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : A_rsiteSo.report_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  (** the allocator law of the tail (A2_tailA's Section hypothesis, its words) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** [arm2_Ax]: the contract's arm_stmtAx at k = 2, word for word *)
  Theorem arm2_Ax :
    @arm_stmtAx rc RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA exit_kitA 2%N.
  Proof.
    unfold arm_stmtAx.
    (* r2 (R2-HAND): arm_stmtAx's register binders are s2 .. s5 (s6 .. s11 fixed by arm_regsA); the third equation is
       s4 = wz 2 (the op index; 11-15: s5) *)
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 ARS -> -> -> FRM EXK SM2.
    (* r2: A_libfullA states these at the instance, closed (no rep-law premise) *)
    pose proof A_libfullA.lr_frame_full as LR_FRAMEc. pose proof A_libfullA.lr_vm_full as LR_VM.
    pose proof A_libfullA.lr_arena_full as LR_ARENA.
    (* ==== the split: the walk to the clamp entry (r2: + 0x5660), then the close (r2 A_tr_closeA, placed) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG 2%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)).
    2: { intros a d' s' RNG' ms' HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 2%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (LBa F LA LBL) in HP.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    destruct (A_inllwA.fk_geomA F AOK ESP) as (AMB & FSH & SHR & FBL & S1R).
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    (* ---- the model: tget, the scratch test (the scratch layer has sc_in and sc_out) ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 2%N d) with (zstepD 2%N d).
    rewrite Z2, A2_modelA.opD_uncompressA_split.
    pose proof SCR as (ZIN & ZOUT & _ & _ & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & CIN & COUT & _).
    cbv beta.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 : DS => (d_t d0, d0))); [intros sx; reflexivity|].
    cbn [fst snd]. cbv beta. rewrite ZIN, ZOUT. cbn [andb negb].
    unfold A2_modelA.s2A_bodyM.
    (* ---- sc_in's and sc_out's blocks ---- *)
    assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right. cbn; tauto. }
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP IN1) as (B1K & _ & _).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP IN2L) as (B2K & _ & _).
    unfold ab3_addr, ab3_size in B1K, B2K. cbn [fst snd] in B1K, B2K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K, B2K.
    (* r2 (   , relabel blind spot (a)): 11-15 wrote the image top as a DECIMAL literal; r2: AddrA.img_hi *)
    assert (B1L : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP) by (clear - B1K AL; lia).
    assert (B2L : AddrA.img_hi <= A2 /\ A2 + 16400 <= ATOP) by (clear - B2K AL; lia).
    pose proof (In_LBa_l F LA LBL (p1, A1, 8208) IN1) as IN1B. unfold to_ablock in IN1B. cbn [fst snd] in IN1B.
    pose proof (In_LBa_fk F LA LBL _ INF) as INVF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN1B INVF
                  ltac:(discriminate)) as D1V.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size fst snd] in D1V.
    assert (D1F : A1 + 8208 <= ac_fr F \/ ac_fr F + 1128 <= A1) by (clear - D1V FS; lia).
    assert (SIN : scr_ivsA LA [(A1 + 16, A1 + 16 + 8192)]).
    { intros iv [<-|[]]. exists (p1, A1, 8208). split; [| unfold ab3_addr, ab3_size; cbn [fst snd]; clear; lia].
      unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia.
      cbn. right; right; left; reflexivity. }
    (* ---- the phase invariant at the entry, no new block (the kit's A_inlrdA.axL_introA) ---- *)
    pose proof (A_inlrdA.axL_introA LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv T X hv sn st h2 fsv
                  AOK ESP MO FSV AF DI) as AX0.
    (* ==== THE HEAD (A_A02_head.a2_headTA): the entry to the two callee entries ==== *)
    change (A_ARM_ENTRY 2%N) with A_A02_walk.A2_ENTRY.
    eapply (A_A02_head.a2_headTA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM LR_ARENA GS_ACI ACI_FILE ACI_BUF STAGE
              F RNG m d d LA LBL LA0 (pws c) 0 d s m c errv T X hv sn st h2 fsv p1 p2 p3 p4 A1 A2 A3 A4
              (fun inb dl two =>
                 bindD (ZHooksD.zliftD (T:=zt) (H:=zobj) (amallocD RESV) afreeD ZHooksD.req_zc ZHooksD.G0
                          (fun hk => InflateHead.uncompress2_hm ivar_16 hk (Z.of_N dl) inb (zlength inb)))
                       (fun r => A2_modelA.s2A_tailM RESV two (zlength inb) r)));
      [ exact AX0 | exact AOK | exact ESP | exact FP | exact PLP | lia | exact FRM | exact AK | exact FSV | exact ELA
      | exact D1F | exact B1L | exact B2L | exact SIN | ].
    intros inb dl two d8 RNG8 m8 c8 FR8 fc8 b0 b1 z5 z6 z7 z14 z16 z17 z28 z29 z30 z31
           FPLE8 AX8 INL INR BY8 FC8 REST8 N648 N968 SB88 SB128 B0R B1R EDL.
    cbv beta.
    set (XX := AFrameWA.ascr_set424 X 2) in *.
    set (frame := aframe_cells (ac_fr F) T XX hv sn st h2 fsv) in *.
    assert (FSZ : Z.of_nat (cells_size frame) = 704)
      by (subst frame; rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV); reflexivity).
    pose proof AX8 as (MO8 & FRC8 & _ & _ & PRA8 & _ & _ & _ & _ & MF8 & DI8 & _).
    cbn [app] in MO8.
    assert (FP8 : fpA F RNG8) by exact (AFpZoneA.fpA_fpk AI F RNG RNG8 RNG _ _ m AOKs HP FPLE8 FP).
    assert (PC8 : d_pc d8 <= d_fe d8)
      by (pose proof (A_ksiteS.mfa_pc _ _ _ MF8) as X1; pose proof (A_ksiteS.mfa_fe _ _ _ MF8) as X2; clear - X1 X2; lia).
    assert (PLP8 : 0 < zlength (d_prog d8)) by (rewrite (A_ksiteS.mfa_prog _ _ _ MF8); exact PLP).
    assert (MAP16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m8 (shadow_of (ac_fr F) + 4) 16)
      by exact (A_A02_call.a2_map16A (ac_fr F) m8 _ _ ltac:(clear - SHR; lia) REST8 SB88 SB128).
    set (dlen := (b1 * 256 + b0) mod 16385) in *.
    assert (DLR : 0 <= dlen <= 16384)
      by (subst dlen; pose proof (Z.mod_pos_bound (b1 * 256 + b0) 16385 ltac:(lia)) as X1; clear - X1; lia).
    assert (EDZ : Z.of_N dl = dlen).
    { rewrite EDL. replace (b0 + 256 * b1) with (b1 * 256 + b0) by lia. fold dlen. rewrite Z2N.id by (clear - DLR; lia).
      reflexivity. }
    rewrite EDZ.
    (* ==== THE CALL (A_A02_call.a2A_callwalkA): the library statements at callee level, to the join ==== *)
    eapply (A_A02_call.a2A_callwalkA RESV AI glob_shzA INF_IMG HCI VERSU ACI_DSLC GS_ACI ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE
              ACI_BUF ACI_SSP ACI_BUFH ACI_RSEG GS_INFIMG ZCL
              F RNG8 m m8 d d8 s c8 LA LBL errv two dlen 0 inb LA0 p1 p2 p3 p4 A1 A2 A3 A4 frame);
      [ exact AOK | exact ESP | exact FP8 | exact MO8 | exact ELA | exact FRC8 | exact FSZ | exact PRA8
      | exact BY8 | exact INR | exact INL | exact DLR | exact N648 | exact N968 | exact SB88 | exact SB128 | exact MAP16
      | exact DI8 | exact ROOM | exact (A_libfullA.mf_of_mfA8 _ _ _ MF8) | lia | exact PC8 | exact ARS | exact SM2
      | exact FC8 | ].
    intros rcv out dlen' slen' d9 s9 RNG9 m9 errv9 FR9 fc9 y1 w5 w6 w7 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31
           FRM9 FPK9 MO9 FRC9 PR9 KF KFS DLC9 SLC9 SCO9 OUT9 OL OB RCR EDL9 DLR9 SLR9 DI9 MF9 OB9 Ep9 Epc9 Efe9.
    (* ---- the locals but the two cells, and the two shadow bytes, across the call (its keeps of the callers' frames) ---- *)
    assert (KX89 : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 /\ ~ (ac_fr F + 64 <= a < ac_fr F + 72)
                              /\ ~ (ac_fr F + 96 <= a < ac_fr F + 104))
                             \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 ->
                     m9 (Mem.wa a) = m8 (Mem.wa a)).
    { intros a [(Ha & N1 & N2)|Ha].
      - exact (proj1 (KF cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf) a INF
                        ltac:(clear - Ha FS; lia) N1 N2)).
      - assert (EQS : shadow_of (ac_fr F + 8 * (a - shadow_of (ac_fr F))) = a).
        { rewrite (shadow_of_div (ac_fr F + 8 * (a - shadow_of (ac_fr F)))).
          pose proof (shadow_of_div (ac_fr F)) as SHF0. clear - Ha FR32 SHF0. Z.div_mod_to_equations. lia. }
        rewrite <- EQS.
        exact (proj1 (KFS cf (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
                        (ac_fr F + 8 * (a - shadow_of (ac_fr F))) INF ltac:(clear - Ha FS; lia))). }
    assert (REST9 : A_inllwA.loc_rest2A (ac_fr F) 32 8 4 64 8 8 m9).
    { apply (A_inllwA.loc_rest2_agreeA (ac_fr F) 32 8 4 64 8 8 m8 m9 ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia)
               ltac:(lia) REST8).
      intros a Ha. apply KX89. unfold A_FK_LOC, A_FK_LOCSZ in Ha. clear - Ha. lia. }
    assert (SB89 : rw_cells psegs m9 (shadow_of (ac_fr F) + 8) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SB88|]. intros a Ha. apply KX89. right. cbn in Ha. lia. }
    assert (SB129 : rw_cells psegs m9 (shadow_of (ac_fr F) + 12) [C1 (Z_to_bv 8 0)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SB128|]. intros a Ha. apply KX89. right. cbn in Ha. lia. }
    assert (FP9 : fpA F RNG9) by exact (AFpZoneA.fpA_fpk AI F RNG8 RNG9 RNG _ _ m AOKs HP FPK9 FP8).
    (* ==== THE TAIL (A_A02_tail.a2A_tailA): from the join to the walk's post at the clamp entry ==== *)
    eapply (A_A02_tail.a2A_tailA RESV AI glob_shzA GS_ACI ACI_FILE ACI_BUF NOTE REPORT KEEP HEAPFK
              F RNG RNG9 m m9 d d9 s9 c8 LA LBL errv9 two (zlength inb) rcv dlen' slen' (0 + 5) out p2 A2
              T X hv sn st h2 fsv);
      [ exact AOK | exact ESP | exact FP9
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans; [exact FPLE8| exact FPK9]
      | exact MO9 | exact FSV | exact FRC9 | exact REST9 | exact DLC9 | exact SLC9 | exact SB89 | exact SB129 | exact PR9
      | exact IN2 | exact SCO9 | exact OUT9 | exact OB | clear - OL DLR; lia | exact RCR | exact EDL9
      | clear - DLR9 DLR; lia
      | zl2a; clear - INL; lia
      | exact SLR9
      | exact DI9 | exact MF9 | lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact OB9
      | rewrite Ep9; exact PLP8
      | rewrite Epc9, Efe9; exact PC8
      | exact ARS | exact FRM9 ].
  Qed.

  (** [arm2_A]: the machine record's form, by the contract's two lifts *)
  Theorem arm2_A :
    ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA exit_kitA 2%N.
  Proof. apply ArmStmtAS.arm_stmtAxTS_of. apply arm_stmtAxT_of. exact arm2_Ax. Qed.

  (** r2 EDITION 2 (                        ,        RA-1): the budget form at the instance, lifted by
      ArmBudAS.arm_stmtAxTSB_of0 with the     pair (the composition discharges BK2 / BKK2) *)
  Hypothesis BK2 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Hypothesis BKK2 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 2%N.
  Theorem A_A02_proof : A_A02.A_A02_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf AI glob_shzA exit_kitA.
  Proof.
    unfold A_A02.A_A02_stmt.
    exact (ArmBudAS.arm_stmtAxTSB_of0 RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB LibRepA.hpA AI glob_shzA
             exit_kitA 2%N arm2_A BK2 BKK2).
  Qed.
End Arm2A.
