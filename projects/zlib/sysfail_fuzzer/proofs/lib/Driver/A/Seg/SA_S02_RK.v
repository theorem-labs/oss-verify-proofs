(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require Import SA_S02_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Odr4KeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.


Section FragsRKSA.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  #[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
  #[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
  #[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk.

  #[local] Abbreviation TGT :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV zstepS zkill_def zkill_inf zkill_gz
       zser_def zser_inf zser_gz zser_fd).
   
  #[local] Abbreviation vroomA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.vroomA.
  #[local] Abbreviation l0_dA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SegBaseSA.l0_dA.
  #[local] Abbreviation MINV := (MemInvA librep hp AI).
  #[local] Abbreviation PRES F SPE := (presFA AI F (winFSA F SPE)).

  

  Definition frag_R_keep_stmtSA : Prop :=
    forall (F : actxA) (K : spconstSA) (SPE : Z) (RNG : footprint) (d : DS) (st : PStateA) (m : mem)
           (k : saconst) (s : pslotsSA) (sv : svregsSA) (rep : Z)
           (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
      spctx_okSA F K SPE -> fpA F RNG -> RepHeadSA AI F RNG d st m -> sprivSA F SPE k s sv m -> slots_invSA F K k ->
      unw_okSA F SPE sv ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      d_prog d = k_prog K -> d_cfg d = k_cfg K -> d_arena d = [] ->
      vm_wf (fresh_dstate TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K)
                          (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ->
      0 <= rep < k_repeats K -> frm0 fc ->
      implMDA RNG (rinitD TGT (k_cfg K) (k_prog K) (k_repeats K) (k_terse K) (k_step_max K) d) st
        (fun r st' RNG' ms' => fpk (ac_L F) RNG RNG'
           /\ exists (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y19 y20 y21 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                     (fc' : bv 32) (m' : mem) (s' : pslotsSA),
             ms' = MS (lregsSA F SPE y1 y5 y6 y7 (wz (zlength (k_prog K))) (wz 0) y12 y13 y14 y15 y16 y17 y19 y20 y21
                                 y28 y29 y30 y31)
                      FR' (wz (if 0 <? zlength (k_prog K) then SA_LOOP_HEAD else SA_TD_HEAD)) fc' None m'
                      (seg_rom psegsAS)
             /\ frm0 fc' /\ BegunSA hp AI F RNG' (snd r) st' m' /\ sprivSA F SPE k s' sv m' /\ slots_invSA F K k
             /\ ps_rep s' = rep /\ (forall af, flags_slotsSA s af -> flags_slotsSA s' af)
             /\ PRES F SPE m m'
             /\ (astr_okSA m -> astr_okSA m')
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.Odr4KeepSA.odr4_keepSA m m'
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m m')
        (MS (hregsSA F SPE k rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31)
            FR (wz SA_REPEAT_HEAD) fc None m (seg_rom psegsAS)).
End FragsRKSA.
