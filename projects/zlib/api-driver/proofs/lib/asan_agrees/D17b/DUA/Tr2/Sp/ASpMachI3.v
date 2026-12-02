(*                      (claim            ; api r2         , ASan pin         , lps         ): DRAFT of
   D17b/DUA/Tr2/Sp/ASpMachI3.v = THE r2 PORT of         D17b/DUA/Sp/ASpMachI3.v (137 lines, replay count 0).
                  nothing mapped;               43 import lines, 14 qualified names. BY HAND: RULING      aci_any's fourteen
   11-15 rows in DECIMAL (relabel blind spot) -> the fourteen rows of r2's ADslRanges.drv_img_ranges by AddrA name (aci_row a
   Tactic Notation with constr arguments); LibRepANoWin13 -> D17b/DUA/Tr2 (repath misses it); MsgsTopA.msgs_topA ->
   MsgsTopTopA.msgs_topA (         's split,                  ); FrameFlagA.fake_flag_AI_of -> AsanLawsAI.fake_flag_AI_of
   (its r2 home); RA-2: discI also tries AsanLawsAI.asan_lawsA_r2_I and AsanLawsAI.heapfkI. Serializer design (i)
   (                  /       ,    ): the lr_defA / lr_infA layer is gone (A_lrdefA / A_lrinfA not required), and the local
   ZSDA / ZSIA are DELETED: zser_def := ZArmsModel.ZSD, zser_inf := ZArmsModel.ZSI (        ) here and in I4 / I4a / I4b / I4c
   (                   , code only). r2 SER tops (                  /       ): A_serKgdOkA.dgdW_ok DROPPED (obsolete in r2);
   discI closes the r2 SD / SI tops' own premises instead: ZP = ZdPendingA2.deflatePending_stmtA_ok, ZB = A_dbA.deflateBound_okA,
   ZG = ZdGetDictA2.deflateGetDictionary_stmtA2_ok, ERRMSGS = ErrMsgsTopA.errmsgs_topA, IMARK = A_pureA.mark_okA, IGDW =
   A_igdwA.igdw_okA2, HSM1 (any form) = SmAny6a.stack_malloc_any6a_1_I. The 11-15 headers below describe the 11-15 text. *)
(* reloc14 4892d2016b704b7104bb1d58e511db31 *)
(*        (                ),             THE NO-PATCH EDITION of the round's twin          (spec
                                          ), over the contract's fifth edition. The no-patch contract has no refusing
   serializer and the no-patch image no refusal site: the two instances of them (the lemma over the refusal site's
   statement and the one over the refusing serializer's) are gone, with the Requires of their texts and discI's two
   alternatives for them. The serializer instances SR / SZ / SN / SI / SD stand as they were, now over the no-patch
   tops; SD's top owes the no-window law of the library representation: discI closes it by seat P's
                               (its last alternative). The fourteen client-range rows of aci_any are the twin's:
   read equal to Orig/AsanW/ADslRanges.drv_img_ranges.             's header below describes the patched text. *)
(*              (          ,            block C's wiring is mine): the ASan arm machine at THE instance, part 2b.
   - [discI]: the instance's discharge tactic. It closes a Section law of an arm / site / serializer at
     librep := LIB, hp := LibRepA.hpA, AI := ASpMachI.AI_I, glob_shzA := GlobShzTopA.glob_shzTopA by a laid proof:
     LibRepA's fifteen ll_* laws (ASpMachI.lawsI), rep_lawsA (LibRepFullA), GS_ACI / GS_FRAME (gs_frameTopA), the
     client-range cells (one ADslRanges.drv_img_ranges row each), the RELRO cells (RelroCellsA), the fake-frame and
     heap facts at AI_of (SmOcc6a, FrameRelA, FrameFlagA, AMallocTailI), the callees (AsanCalleeR6a), the serializer
     laws (A_serKgdOkA, A_igdF, A_serWinTopA, A4_zerrA, MsgsTopA, A_lrdefA, A_lrinfA), the exit kit (ekit_presTopA,
     UnregA, A_stdioExitA, HnrEnvA / HnrEnvAI, A_refuseA).
   - The six serializers and the two destructors at the instance, with zser_def / zser_inf the model's (ZSDA / ZSIA,
     ZArmsModel.ZSD / ZSI's bodies) and exit_kitA := ExitA.exit_kitA UnregA.UPRE_A: ASpMachI2.arm_machI's SD .. SN,
     KD and KI, every one closed (no Section hypothesis left). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsModel.   (* r2, design (i): the one serializer model ZSD / ZSI (33751df2) *)
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface GzHeader DeflateState InflateState Deflate.
Import -(notations) ZIface GzHeader DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface AInstanceF ADslRanges AMallocTailI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameFlagA FrameRelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdKillA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA ZiKillA2 A_igdF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmOcc6a AsanCalleeR6a HnrEnvA HnrEnvAI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA GlobShzTopA RelroCellsA ASpMach ASpMachI.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serRawA A_serNoneA A_serInfA A_serDefA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serWinTopA A_killXS ExitA UnregA A4_zerrA A_stdioExitA.   (* r2: A_lrdefA / A_lrinfA dropped (                 , serializer design (i)) *)
(* r2 (                  /       ): A_serKgdOkA DROPPED (obsolete: r2 has no A_serKgdA, no DUA text names dgdW). The r2
   SD top (A_serDefA) takes ZP / ZB / ZG and ERRMSGS in its place, SI (A_serInfA) IMARK / IGDW; both HSM1 at the any form *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ErrMsgsTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPendingA2 A_dbA ZdGetDictA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_pureA A_igdwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require SmAny6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZArmsD ZArmsGen DslZlibD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepANoWin13.   (*         seat P's no-window law at the instance (no Import); r2: D17b/DUA/Tr2 (               ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* r2: the rows by AddrA name *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require MsgsTopTopA.   (* r2: msgs_topA moved here (         's MsgsTopA split,       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require AsanLawsAI.   (* r2: fake_flag_AI_of's home (r2 FrameFlagA keeps the law only) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
#[local] Abbreviation GSZ := GlobShzTopA.glob_shzTopA.
(** the model's serializers (ZArmsModel.ZSD / ZSI's bodies) and THE exit kit *)
Definition EKA : mem -> Prop := ExitA.exit_kitA UnregA.UPRE_A.

(* one drv_img_ranges row covers the cell; r2: constr arguments (AddrA's names are notations) *)
Local Tactic Notation "aci_row" constr(lo) constr(hi) :=
  exists (lo, hi); split;
    [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AInstanceF.AI_of_DRV_CI;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ADslRanges.drv_img_ranges; cbn [List.In];
      repeat (first [left; reflexivity | right])
    | cbn [fst snd]; split; apply Z.leb_le; vm_compute; reflexivity ].
(* r2 (RULING    ): the fourteen rows of r2's ADslRanges.drv_img_ranges by AddrA name, in its order (the 11-15 text had
   the fourteen 11-15 rows in decimal) *)
Ltac aci_any :=
  first [ aci_row (AddrA.img_lo) (addr! (AddrA.seg1_lo + 0x1000))
        | aci_row (AddrA.d___dso_handle) (addr! (AddrA.d___dso_handle + 8))
        | aci_row (AddrA.d___stderr_FILE) (addr! (AddrA.d___stdin_used + 8))
        | aci_row (AddrA.l___start_asan_globals) (addr! (AddrA.d____asan_globals_registered + 8))
        | aci_row (AddrA.d___do_fini____finalized) (addr! (AddrA.d___do_fini____finalized + 1))
        | aci_row (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18))
                  (addr! (AddrA.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
        | aci_row (AddrA.d__ZN6__asanL14mu_for_globalsE) (addr! (AddrA.d__ZN6__asanL14mu_for_globalsE + 8))
        | aci_row (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE)
                  (addr! (AddrA.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1))
        | aci_row (addr! (AddrA.d__ZN7__ubsan11ubsan_flagsE + 8)) (addr! (AddrA.d__ZZ8logDWARFE3log + 2))
        | aci_row (addr! (AddrA.d_builtin_tls + 0x20)) (addr! (AddrA.d_builtin_tls + 0x28))
        | aci_row (AddrA.d___stack_chk_guard) (addr! (AddrA.d___stack_chk_guard + 8))
        | aci_row (AddrA.d_finished_atexit) (addr! (AddrA.d_exit__exit_lock + 8))
        | aci_row (AddrA.d___libc) (addr! (AddrA.d___libc + 0x10))
        | aci_row (AddrA.d_ofl_lock) (addr! (AddrA.d_stdin__buf + 0x38)) ].
Ltac discI :=
  first [ exact AsanLawsAI.asan_lawsA_r2_I | exact AsanLawsAI.heapfkI   (* r2, RA-2: the LAWS bundle and the tops' HEAPFK *)
        | exact (LibRepA.ll_frameA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_frame_sA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_vmA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_arenaA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_clearA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_beginA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_emptyA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_staticsA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_fa_readyA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_bytesA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_kindsA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_hp_noneA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_hp_someA _ _ ASpMachI.lawsI) | exact (LibRepA.ll_hp_nzA _ _ ASpMachI.lawsI)
        | exact (LibRepA.ll_zstrmA _ _ ASpMachI.lawsI)
        | exact LibRepFullA.rep_lawsA_full
        | exact (GlobShzTopA.gs_frameTopA ASpMachI.AI_I ASpMachI.aci_I_eq)
        | exact RelroCellsA.got_std_lawA_ok | exact RelroCellsA.stdc_lawA_ok
        | aci_any
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_0
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_1
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_2
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_3
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmOcc6a.stack_malloc_occ6a_5
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameRelA.fake_release_AHI
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanLawsAI.fake_flag_AI_of _)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMallocTailI.AI_tail8 _)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.HnrEnvA.hnr_law_AI_of _)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.HnrEnvAI.hnr_env_AI_of _)
        (* r2: the SD / SI tops' new premises (                 ;                   ) *)
        | exact ErrMsgsTopA.errmsgs_topA                                    (* ERRMSGS *)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdPendingA2.deflatePending_stmtA_ok     (* ZP *)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbA.deflateBound_okA                  (* ZB *)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdGetDictA2.deflateGetDictionary_stmtA2_ok (* ZG *)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_pureA.mark_okA                       (* IMARK *)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdwA.igdw_okA2                      (* IGDW: its *)
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok) (* MCR premise *)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmAny6a.stack_malloc_any6a_1_I        (* HSM1 *)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.SmAny6a.stack_malloc_any6a_1_I _)
        | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_igdF.agdA_ok
        | exact A_serWinTopA.serwin_TopA
        | exact A4_zerrA.zerr_topA
        | exact MsgsTopTopA.msgs_topA
        | exact UnregA.UADDR_A_ok
        | exact UnregA.UPRE_A_frame
        | exact UnregA.unreg_specA
        | exact A_stdioExitA.stdio_exit_proofA
        | exact (GlobShzTopA.ekit_presTopA ASpMachI.AI_I ASpMachI.aci_I_eq)
        | exact LibRepANoWin13.lr_ser_nowin13_A ].

Section ASpMachI3.
  Context {rc : runConstT}.
  #[local] Abbreviation AI := (@ASpMachI.AI_I rc).

  Lemma SR_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_RAW ASpMach.ser_bytes_streamfA.
  Proof. eapply A_serRawA.ser_rawA_stmt. 1-8: discI. all: discI. Qed.   (* r2       17 premises in two sentences (was 2.0 s u as one) *)
  Lemma SZ_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_ZBUF ASpMach.ser_bytes_streamfA.
  Proof. eapply A_serRawA.ser_zbufA_stmt. 1-8: discI. all: discI. Qed.   (* r2       as SR_I *)
  Lemma SN_I : ser_none_stmtA LIB LibRepA.hpA AI GSZ.
  Proof. eapply A_serNoneA.ser_noneA_stmt; discI. Qed.
  (*         the refusal site's instance and the refusing serializer's instance stood here in the patched text *)
  Lemma SI_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_INF (ASpMach.ser_inf_streamfA ZArmsModel.ZSI).
  Proof. eapply A_serInfA.ser_infA; discI. Qed.   (* r2: no lr_infA layer (design (i)); SI by name from A_serInfA (r2 name ser_infA) *)
  Lemma SD_I : ser_stmtA LIB LibRepA.hpA AI GSZ K_DEF (ASpMach.ser_def_streamfA ZArmsModel.ZSD).
  Proof. eapply A_serDefA.ser_defA; discI. Qed.   (* r2 name ser_defA *)

  Lemma KD_I : forall RESV F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    kill_stmtA LIB LibRepA.hpA AI GSZ ASpMach.A_DEFLATE_END_M (zkillD_def (amallocD RESV) afreeD z ds) pv F i d.
  Proof.
    intros RESV F d i z ds pv H. apply A_killXS.kill_stmtA_of_x; [discI ..|].
    eapply ZdKillA6.kill_def_A; [discI .. | exact H].
  Qed.
  Lemma KI_I : forall RESV F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    kill_stmtA LIB LibRepA.hpA AI GSZ ASpMach.A_INFLATE_END_M (zkillD_inf (amallocD RESV) afreeD z st) pv F i d.
  Proof.
    intros RESV F d i z st pv H. apply A_killXS.kill_stmtA_of_x; [discI ..|].
    eapply ZiKillA2.kill_inf_A; [discI .. | exact H].
  Qed.
End ASpMachI3.
