(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState PropExec FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module DSt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.

Definition SAU_INFLATEGETDICTIONARY : Z := AddrAUS.f_inflateGetDictionary.
Definition SAU_IGD_DLEN_OFF : Z := 528.
Definition SAU_IGD_DLEN_SHB : Z := 66.


Definition IGD_DEPTH_SAU : Z := 4096 + 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.

Section IgdSiteSAU.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  

  Definition igd_postOSAU (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (ist : inflate_state) (FB sdict sp : Z) (frame : list cell) (jl : word) (FR : bvmap 5 word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, dd) := InflateApi2.inflateGetDictionary_m ist in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MState.MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (MState.ret_pc x1) fc' None m'
                    (PropExec.seg_rom psegsAUS)
      /\ FP.frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvAc librep hp AI F RNG d s m' c
      /\ rw_cells psegsAUS m' (FB + SAU_IGD_DLEN_OFF) [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength dd) else jl)]
      /\ rw_cells psegsAUS m' (shadow_of FB + SAU_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)]
      /\ zlength dd <= 32768 /\ Forall (fun b => 0 <= b < 256) dd
      /\ rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (Z_to_bv 64 sdict)]
      /\ Mem.bytes_at psegsAUS m' sdict (to_bytes dd)
      /\ rw_cells psegsAUS m' sp frame
      /\ presFA AI F (fun a => FB + SAU_IGD_DLEN_OFF <= a < FB + SAU_IGD_DLEN_OFF + 4) m m'.

  

  Definition inflateGetDictionary_siteOSAU_stmt : Prop :=
    forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m : mem) (c : vmc) (slot : N) (z : zstrm) (ist : inflate_state) (hnv sdict sp : Z) (frame : list cell)
           (jl : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI F RNG d s m c ->
      In (ds_fkblkA FB) (ac_fk F) -> FB mod 32 = 0 -> FB <> ac_fr F ->
      (slot < 16)%N ->
      nthN slot (DSt.d_h d) h_empty = {| h_kind := DslZlib.K_INF; h_p := Some (DslZlibS.ZO_inf z ist); h_n := hnv |} ->
      rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (Z_to_bv 64 sdict)] -> 0 <= sdict < 2^64 ->
      rw_cells psegsAUS m (FB + SAU_IGD_DLEN_OFF) [C4 jl] ->
      rw_cells psegsAUS m (shadow_of FB + SAU_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)] ->
      ShadowWrA.shw psegsAUS m (FB + SAU_DS_LOC) (Z.of_nat SAU_DS_LOCSZ) ->
      rw_cells psegsAUS m sp frame -> sp + Z.of_nat (cells_size frame) <= ac_sp F -> sp mod 16 = 0 ->
      sp <= ac_sp F - SAU_DS_FRAME -> ac_sp F - ARM_STACK_A + IGD_DEPTH_SAU <= sp ->
      bv_unsigned x1 mod 2 = 0 -> FP.frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
        (igd_postOSAU F RNG d s m c ist FB sdict sp frame jl FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MState.MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz sdict) (wz (FB + SAU_IGD_DLEN_OFF)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz SAU_INFLATEGETDICTIONARY) fc None m (PropExec.seg_rom psegsAUS)).
End IgdSiteSAU.
