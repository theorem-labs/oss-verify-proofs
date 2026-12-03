(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ZGrantKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

 
Definition A_NEW_STREAM : Z := AddrAS.f_new_stream.
Definition NEW_STREAM_STACK_SA : Z := 16 + A_zallocA.ZALLOC_STACK_A.



Definition ns_streamSA : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrAS.f_fa_zalloc_hook); C8 (wz AddrAS.f_fa_zfree_hook); C8 (wz 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

Lemma ns_streamSA_size : cells_size ns_streamSA = Z.to_nat 112.
Proof. vm_compute. reflexivity. Qed.

Section NewStreamSiteSA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation zsite_commonSA := (A_zsiteSA.zsite_commonSA AI).

  

  Definition zsite_post_cellsSA (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem)
      (sp n : Z) (pay : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m' (seg_rom psegsAS)
      /\ zsite_commonSA F s s' d LA LBL sp m m' errv
      /\ vhull_okA RNG' m' (V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = wz 0 /\ VAT psegsAS m' (V_A F) c
                          /\ arena_chain psegsAS m' (mv_arena c) (d_arena d) LA /\ scratch_okA m' d LA
                          /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA LBL) m' /\ librep m' d (pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = zgrantSA d p (16 + n) /\ a0 = wz (A + 16)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock_range A (16 + n) /\ d_live d + (16 + n) <= 4194304
             /\ VAT psegsAS m' (V_A F) (zgrowSA_c c A (16 + n))
             /\ vm_rel hp (ac_pay F) (ac_cfg F) d' (zgrowSA_c c A (16 + n)) /\ vm_wf d'
             /\ arena_chain psegsAS m' A (d_arena d') ((p, A, 16 + n) :: LA) /\ scratch_okA m' d' ((p, A, 16 + n) :: LA)
             /\ AHEAPa (ac_L F) RNG' (psa_m s') (LBa F ((p, A, 16 + n) :: LA) LBL) m'
             /\ librep m' d (pws c) LA LBL
             /\ rw_cells psegsAS m' (A + 16) pay
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' A (16 + n)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + n + 7))
         end.

   
  Definition new_stream_postSA (F : actxA) (d : DS) (s : PStateA) (c : vmc) (LA LBL : list ablk3) (m : mem) (sp : Z)
      (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 : word) : bool * DS -> PStateA -> footprint -> machine_state -> Prop :=
    zsite_post_cellsSA F d s c LA LBL m sp 112 ns_streamSA errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1.

   
  Definition NewStreamSiteA_stmt : Prop :=
    forall F RNG (d : DS) s m c LA LBL errv (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      actx_siteA F -> fpA F RNG ->
      MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      rw_cells psegsAS m AddrAS.d_fa_ready [C1 (Z_to_bv 8 1)] ->    
      stk psegsAS m (ac_lo F) sp -> ac_lo F + NEW_STREAM_STACK_SA <= sp ->
      sp <= ac_sp F - 32 -> sp mod 16 = 0 ->
      stk_shz0 psegsAS m sp NEW_STREAM_STACK_SA ->
      bv_unsigned x1 mod 2 = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA RNG
        (DslPrimD.dsl_zalloc (amallocD RESV) Lz SIZEOF_z_stream d) s
        (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
           /\ new_stream_postSA F d s c LA LBL m sp errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1
                r s' RNG' ms')
        (MS (mkR x1 (wz sp) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz (V_A F)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_NEW_STREAM) fc None m (seg_rom psegsAS)).
End NewStreamSiteSA.
