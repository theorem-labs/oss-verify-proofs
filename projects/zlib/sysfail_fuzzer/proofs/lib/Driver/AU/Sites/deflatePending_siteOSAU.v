(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState PropExec FP Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA ShadowA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition A_DEFLATEPENDING_SAU : Z := AddrAUS.f_deflatePending.

Section DpdSiteSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  

  Definition dpd_postSAU (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (frame : list cell) (ds : deflate_state) (pp pb : Z) (jp jb : word)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, pending, bits) := deflatePending14_m ds in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9
                 (wz rcv) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
              FR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc x1) fc' None m'
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc'
      /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
      /\ MemInvAc librep hp AI F RNG d s m' c
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' pp [C4 (if rcv =? Z_STREAM_ERROR then jp else wz pending)]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' pb [C4 (if rcv =? Z_STREAM_ERROR then jb else wz bits)]
      /\ presFA AI F (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4) m m'
      /\ munch [(pp, pp + 4); (pb, pb + 4); (ac_lo F, ac_s1 F)] m m' /\ wmono psegsAUS m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m' (ac_s1 F) frame.

  

  Definition deflatePending_siteOSAU_stmt : Prop :=
    forall (F : actxA) (FB : Z) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
           (m : mem) (c : vmc) (frame : list cell) (slot : N) (z : zstrm) (ds : deflate_state) (hnv pp pb : Z) (jp jb : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F RNG ->
      MemInvAc librep hp AI F RNG d s m c ->
      In (ds_fkblkA FB) (ac_fk F) -> FB mod 32 = 0 -> FB <> ac_fr F ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m (ac_s1 F) frame ->
      Z.of_nat (cells_size frame) <= SAU_DS_FRAME ->
      (slot < 16)%N ->
      nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      FB + SAU_DS_LOC <= pp -> pp + 4 <= FB + SAU_DS_FKN - 32 ->
      FB + SAU_DS_LOC <= pb -> pb + 4 <= FB + SAU_DS_FKN - 32 ->
      pp mod 4 = 0 -> pb mod 4 = 0 -> (pp + 4 <= pb \/ pb + 4 <= pp) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m pp [C4 jp] ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells psegsAUS m pb [C4 jb] ->
      shz psegsAUS m pp 4 -> shz psegsAUS m pb 4 ->
      shw psegsAUS m FB SAU_DS_FKN ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
        (dpd_postSAU F RNG d s m c frame ds pp pb jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
              (wz (nthN slot (pws c) 0)) (wz pp) (wz pb) x13 x14 x15 x16 x17
              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz A_DEFLATEPENDING_SAU) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom psegsAUS)).
End DpdSiteSAU.
