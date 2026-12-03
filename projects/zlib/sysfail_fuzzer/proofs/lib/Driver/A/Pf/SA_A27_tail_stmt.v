(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DispatchSA kill_stmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA A_nsiteS A_rkzsiteS RuntimeInsertionA RuntimeRawBufferA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A27_s7_stmt.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation in_ablk3 L a := (exists b, In b L /\ ab3_addr b <= a < ab3_addr b + ab3_size b).
Section TailStmt27.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable GZCLOSE_STACK_SA : Z.
  Variable RESV : list (Z * Z).
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation KILLDA :=
    (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.z_killS PStateA aptrA zkill_def zkill_inf zkill_gz).

   
  Definition rel_frame27 (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) : Prop :=
    forall m m' d ps LA LBL, P m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (A_minvA.lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (A_minvA.lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    A_minvA.arena_blocks_ofA d LA -> P m' d ps LA LBL.
  Definition rel_vm27 (P : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) : Prop :=
    forall m d d' ps LA LBL, P m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> P m d' ps LA LBL.

   
   
  Definition NOTEG27 : Prop :=
    forall P, rel_frame27 P -> rel_vm27 P -> A_nsiteS.note_siteA_stmt P hp AI.
   
  Definition REPG27 : Prop :=
    forall P, rel_frame27 P -> rel_vm27 P -> A_rkzsiteS.report_siteA_stmt P hp AI.
   
  Definition HINS27 : Prop :=
    RuntimeInsertionA.hins_siteA_stmt exit_kitA zkill_def zkill_inf zkill_gz librep hp AI GZCLOSE_STACK_SA RESV.

   
  Definition tail_model27A (kf : bool) (mode sn off lenr mask newn : Z) (copy' : list Z) (d : DS) :=
    bindD (znote psa_so set_so_psa (SU_A27_H.mut_line27U kf (Z.to_N mode) sn off lenr mask)) (fun _ =>
    bindD (zreport psa_so set_so_psa (DslBytes.s "  out"%string) 0 copy') (fun _ =>
    bindD (DslPrimD.dsl_hput DslZlib.Lz KILLDA (if kf then DslZlib.K_ZBUF else DslZlib.K_RAW)
             (Some (DslZlibS.obj_of_kind (if kf then DslZlib.K_ZBUF else DslZlib.K_RAW) copy')) newn) (fun _ =>
    DslPrimD.ret DSL_OK))) d.

   
  Definition tail27A_stmt : Prop :=
    forall (F : actxA) (FB : Z) (d : DS) (m0 : mem) (sv : list word) (gp : word) (RNG0 : ExecF.footprint)
           (dM : DS) (sM : PStateA) (mM : mem) (cM : vmc) (RNG : ExecF.footprint) (LA0 LBL : list ablk3) (errv : word)
           (p : aptrA) (A k : Z) (lo mid : list byte)
           (copy' : list Z) (kf : bool) (mode sn off lenr lenS mask : Z)
           (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x22 x23 x25 x27 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
       
      actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
        (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
      length sv = 13%nat -> gp = wz (ac_gp F) ->
       
      fpA (arm_ctxA F FB) RNG -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
       
      A_minvA.MemInvAo (RuntimeRawBufferA.keep_viewA librep copy' (A + 16)) hp AI (arm_ctxA F FB) RNG dM sM mM cM
        ((p, A, k) :: LA0) LBL errv ->
      dinv dM -> ArmKitPA.mfSA 0 d dM -> arm_roomA d ->
       
      dframeA F FB lo mid sv mM -> dfkA FB mM -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 mM ->
      rw_cells psegsAS mM (ac_s1 F + 40) [C8 (wz (A + 16)); C8 (wz (zlength copy'))] ->
      rw_cells psegsAS mM (ac_s1 F + 64) [C8 (wz (Z.b2z kf))] ->
      rw_cells psegsAS mM (ac_s1 F + 72) [C8 (wz (if kf then DslZlib.K_ZBUF else DslZlib.K_RAW))] ->
      rw_cells psegsAS mM (ac_s1 F + 112) [C8 (wz sn)] ->
       
      exit_kitA m0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
       
      Forall (fun b => 0 <= b < 256) copy' -> 1 <= zlength copy' <= 65536 ->
      0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
      (mode = 2 -> lenr = lenS) -> frm0 fc ->
      ImplA.implMDA RNG (tail_model27A kf mode sn off lenr mask (zlength copy') copy' dM) sM
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
                              /\ arm_postSA librep hp AI F FB 27%N d m0 sv gp (wz RATP_A) r s' RNG' ms')
        (MS (mkR x1 (wz (ac_s1 F)) gp (wz RATP_A) x5 x6 (wz (Z.b2z kf)) (wz (ac_sp F)) (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16
                 (wz mask) (wz FB) (wz (shadow_of FB)) (wz (V_A (arm_ctxA F FB))) (wz lenS) x22 x23 (wz off) x25 (wz mode)
                 x27 x28 x29 x30 x31)
            FR (wz SA_A27_s6x_stmt.SA27_JOIN) fc None mM (seg_rom psegsAS)).
End TailStmt27.
