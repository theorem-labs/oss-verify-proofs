(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAUx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState DslPrimD VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA RTlsA StdioFilesA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_zallocA A_zsiteSAU RelroLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation mem := (word -> option byte).
Local Notation psegsAUS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

Module AS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.
Module DSt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.
Module VC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.
Module VR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.
Module MA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Module MI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module ZA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zsiteSAU.
Module ZS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.



Definition ns_streamA : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64);
   C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zalloc_hook);
   C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

Section NewStreamSiteA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).

   
  Definition newstreamA_siteA_post (F : AS.actxA) (d : DS) (s : MA.PStateA) (c : VC.vmc) (LA LBL : list ablk3) (m : mem)
      (sp : Z) (errv : word) (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word)
      (fc : bv 32) (x1 : word)
      : bool * DS -> MA.PStateA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun r s' RNG' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (MState.ret_pc x1) fc None m' (PropExec.seg_rom psegsAUS)
      /\ ZS.zsite_commonA AI F s s' d LA LBL sp m m' errv
      /\ AS.vhull_okA RNG' m' (AS.V_A F)
      /\ match r with
         | (false, d') => d' = d /\ a0 = Z_to_bv 64 0 /\ VC.VAT psegsAUS m' (AS.V_A F) c
                          /\ VR.arena_chain psegsAUS m' (VC.mv_arena c) (DSt.d_arena d) LA /\ AS.scratch_okA m' d LA
                          /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F LA LBL) m' /\ librep m' d (AS.pws c) LA LBL
         | (true, d') => exists (p : aptrA) (A : Z),
             d' = ZA.zgrantA d p (16 + 112) /\ a0 = Z_to_bv 64 (A + 16)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_range A (16 + 112) /\ DSt.d_live d + (16 + 112) <= 4194304
             /\ VC.VAT psegsAUS m' (AS.V_A F) (VC.set_arena c A (VC.mv_live c + (16 + 112)))
             /\ VR.vm_rel hp (AS.ac_pay F) (AS.ac_cfg F) d' (VC.set_arena c A (VC.mv_live c + (16 + 112))) /\ VR.vm_wf d'
             /\ VR.arena_chain psegsAUS m' A (DSt.d_arena d') ((p, A, 16 + 112) :: LA) /\ AS.scratch_okA m' d' ((p, A, 16 + 112) :: LA)
             /\ AHEAPa (AS.ac_L F) RNG' (MA.psa_m s') (MI.LBa F ((p, A, 16 + 112) :: LA) LBL) m'
             /\ librep m' d (AS.pws c) LA LBL
             /\ rw_cells psegsAUS m' (A + 16) ns_streamA
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' A (16 + 112)
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad A)
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (16 + 112 + 7))
         end.

   
  Definition new_stream_siteA_r2_stmt : Prop :=
    forall F RNG (d : DS) s m c LA LBL errv (sp : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    AS.actx_siteA F -> AS.fpA F RNG ->
    MI.MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (AS.ac_L F) RESV ->
    stk psegsAUS m (AS.ac_lo F) sp -> AS.ac_lo F + (16 + A_zallocA.ZALLOC_STACK_A) <= sp ->
    sp <= AS.ac_sp F - 32 -> sp mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m sp (16 + A_zallocA.ZALLOC_STACK_A) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_zalloc (MA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz (Z.to_N 112) d) s
      (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG'
         /\ newstreamA_siteA_post F d s c LA LBL m sp errv x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1 r s' RNG' ms')
      (MState.MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) x5 x6 x7 x8 x9
                      (Z_to_bv 64 (AS.V_A F)) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_new_stream) fc None m (PropExec.seg_rom psegsAUS)).
End NewStreamSiteA.
