(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientWrapAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA.  From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtSAE. 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2EntA1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2EntA4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2EpiA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2TopA0. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2TopA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState CellBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2WrapE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcU2EpiA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.dlia.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module S6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require Import UncompressWrapWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ImgShKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressClientSigAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
Section UInner.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Local Notation CI := (AM.aci AI).
  Variable RESV : list (Z * Z).
  Variable INF_IMG : mem -> Prop.

   
  Definition uncompress2z_at (origin : mem) : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word), m = origin ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcC2WrapE.zc_preK AI RESV OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcC2WrapE.ZC_STACK_Z L RNG d s LB LBL FK m errv ra sp tp fc lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientSigAU.UNZ_MALLOCS
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientSigAU.UNZ_FREE_RAS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientSigAU.ZC_VER_U -> INF_IMG m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m src (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4 < 2^31 ->
      0 < src -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (src - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes [0; 0; 0; 0]) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m dst [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m dlc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz dlen)] -> dlc mod 8 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m slc [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.zc_clientA AI LB FK (bv_unsigned sp) (src - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.zc_clientA AI LB FK (bv_unsigned sp) dst dlen ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.zc_clientA AI LB FK (bv_unsigned sp) dlc 8 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcStmtSAE.zc_clientA AI LB FK (bv_unsigned sp) slc 8 ->
      ZcStmtSAE.in_blocksSAE LB (src - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      (ZcStmtSAE.in_blocksSAE LB dst dlen
       \/ ZcStmtSAE.in_fake_listSAE FK dst dlen) ->
      (src + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src - 4 \/ src + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= slc) ->
      (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= src - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= dst -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= dlc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= slc ->
      src + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= 2^47 -> dst + dlen <= 2^47 -> dlc + 8 <= 2^47 -> slc + 8 <= 2^47 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m (src - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m dst (Z.max 1 dlen) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientWrapAU.len_cellA RNG m dlc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientWrapAU.len_cellA RNG m slc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) 0 ->
      

      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_updatewindow + 0xf4]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
           (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHead.uncompress2_hm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 hk dlen inb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)) d) s
        (fun r s' RNG' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.UncompressClientWrapAU.zc_postuK AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcC2WrapE.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m (if ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) then wz 12 else errv) lo
             dst dlen dlc slc rcv out dlen' slen' d' s' RNG' ms')
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz dst) (wz dlc) (wz src) (wz slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcU2EpiA.pcz_u2zz) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
End UInner.
