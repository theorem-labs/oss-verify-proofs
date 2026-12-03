(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATEINIT_ : Z := AddrAUS.f_inflateInit_.             

Section I1wStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  

  Definition inflateInit_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv : Z),
       
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok L RESV ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.hook_ciA CI ->
      LibRepA.lbl_relA (d_blocks d) LBL -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 1 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      mem_inv psegsAUS m -> RtCellsA.rt_cellsA m ->
      stk psegsAUS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo ->
      lo + A_i2wStmt.I2W_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAUS m (bv_unsigned sp) A_i2wStmt.I2W_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
       
      bytes_at psegsAUS m A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49] ->
      (exists vk, u8ro psegsAUS m (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) ->
       
      rw_cells psegsAUS m pv A_i2wStmt.fresh_zstreamA -> pv mod 8 = 0 -> 0 < pv -> shz0 psegsAUS m pv A_i2wStmt.ZSTRM_SIZE_A ->
      amem_rng pv A_i2wStmt.ZSTRM_SIZE_A -> AddrAUS.img_hi <= pv ->
      (pv + A_i2wStmt.ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) ->
      (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + A_i2wStmt.ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) ->
       
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
      rng RNG pv A_i2wStmt.ZSTRM_SIZE_A -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv A_i2wStmt.ZSTRM_SIZE_A)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) s
        (A_i2wStmt.i2w_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz A_i2wStmt.A_ZLIB_VERSION_A) (wz A_i2wStmt.ZSTRM_SIZE_A) a3
                 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEINIT_) fc None m (seg_rom psegsAUS)).
End I1wStmt.

 
Lemma i1w_stack_fits : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.HOOK_STACK_A
                       <= A_i2wStmt.I2W_STACK_A.
Proof. vm_compute. discriminate. Qed.
