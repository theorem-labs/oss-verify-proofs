(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Definition SA_DEFLATESETDICTIONARY : Z := AddrAUS.f_deflateSetDictionary.
Definition DSD_DEPTH_SA : Z := 16384.
Section DSetDictSiteSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  

  Definition dsetdict_postSA (F : actxA) (sp : Z) (d : DS) (s : PStateA) (RNG : footprint) (m : mem) (c : vmc)
      (frame : list cell) (slot : N) (hnv : Z) (ds' : deflate_state) (zr : ZRet)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvAc librep hp AI F RNG
           (sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) s m' c
      /\ rw_cells psegsAUS m' sp frame
      /\ presFA AI F (winVA F) m m'
      /\ rw_cells psegsAUS m' (nthN slot (pws c) 0 + AddrAUS.o_z_stream__adler) [C8 (wz (zs_adler (zr_strm zr)))]
      /\ 0 <= zs_adler (zr_strm zr) < 2^64
      

      /\ 0 < nthN slot (pws c) 0 /\ nthN slot (pws c) 0 + 112 <= 2^47 /\ nthN slot (pws c) 0 mod 8 = 0
      /\ u8ro psegsAUS m' (shadow_of (nthN slot (pws c) 0 + AddrAUS.o_z_stream__adler)) [Z_to_bv 8 0]
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (nthN slot (pws c) 0 + AddrAUS.o_z_stream__adler) 8
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (shadow_of (nthN slot (pws c) 0 + AddrAUS.o_z_stream__adler)) 1.
  

  Definition deflateSetDictionary_siteSA_body : Prop :=
    forall (F : actxA) (RNG : footprint) (sp : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc) (slot : N) (hnv : Z)
           (z : zstrm) (ds : deflate_state) (dp : Z) (dc : list Z) (frame : list cell)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI F RNG d s m c ->
      rw_cells psegsAUS m sp frame -> ac_sp F - SAU_DS_FRAME <= sp + Z.of_nat (cells_size frame) <= ac_sp F ->
      sp mod 16 = 0 ->
      sp <= ac_sp F - SAU_DS_FRAME ->
      ac_sp F - ARM_STACK_A + DSD_DEPTH_SA <= sp ->
      dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz dp)] ->
      Mem.bytes_at psegsAUS m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc <= 32768 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegsAUS RNG
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc in
           dsetdict_postSA F sp d s RNG m c frame slot hnv ds' zr x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ms')
        (MS (mkR x1 (wz sp) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz dp) (wz (zlength dc))
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz SA_DEFLATESETDICTIONARY) fc None m (seg_rom psegsAUS)).
End DSetDictSiteSA.
