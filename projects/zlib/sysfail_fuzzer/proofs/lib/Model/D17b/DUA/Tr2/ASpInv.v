(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake.
Local Notation fflag := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.





Definition fkprivA (F : actxA) (m : mem) : Prop :=
  rw_cells psegs m (ac_fr F) fkhdr_cells
  /\ (exists j, rw_cells psegs m (ac_fr F + 24) [CB 8 j])
  /\ (exists j, rw_cells psegs m (ac_fr F + 1128) [CB 136 j])
  /\ (exists line, rw_cells psegs m (ac_fr F + A_TR_LINE) [CB 240 line])
  /\ (exists j, rw_cells psegs m (ac_fr F + 1504) [CB 536 j])
  /\ rw_cells psegs m (ac_fr F + 2040) [C8 (wz (fflag (ac_L F) A_TR_FKC (ac_fr F)))]
  /\ rw_cells psegs m (shadow_of (ac_fr F)) fksh_hd_cells
  /\ rw_cells psegs m (shadow_of (ac_fr F) + A_FKSH_TL) fksh_tl_cells.









Definition sprestA (F : actxA) (SPE : Z) (sv : svregs) (fsv : list cell) (m : mem) : Prop :=
  (exists top pad : list cell,
     Z.of_nat (cells_size top) = SPE - ac_sp F
     /\ fsv ++ top = pad ++ sv_cells sv
     /\ rw_cells psegs m (ac_sp F) top)
  /\ fkprivA F m
  /\ shz0 psegs m (ac_sp F) (SPE - ac_sp F)
  /\ stk psegs m (ac_sp F) SPE
  /\ shw psegs m (ac_sp F) (SPE - ac_sp F).
 
Definition sprivA (F : actxA) (SPE : Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (sv : svregs) (m : mem) : Prop :=
  exists fsv : list cell,
    cells_size fsv = 104%nat /\ aframeA F T X hv sn st h2 fsv m /\ sprestA F SPE sv fsv m.

 


Definition slots_invA (F : actxA) (K : spconst) (T : atrsA) : Prop :=
  at_cfg T = ac_cfg F /\ at_pay T = ac_pay F
  /\ at_pay_len T = zlength (k_prog K) /\ at_cfg_len T = zlength (k_cfg K)
  /\ at_repeats T = k_repeats K /\ at_c03 T = k_repeats K - 1 /\ at_terse T = zb (k_terse K)
  /\ at_step_max T = k_step_max K
  /\ at_seed T = seed_of (nth 1 (k_cfg K) 0).
 
Definition rep_slotA (T : atrsA) (rep : Z) : Prop := at_rep T = rep.

 
Definition dconstA (K : spconst) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.



Definition flags_slotsA (T : atrsA) (any_failed : bool) : Prop :=
  at_f256 T = zb any_failed.



Definition lregsA (F : actxA) (SPE : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (wz 1) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576))
      (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31.


Definition hregsA (F : actxA) (SPE rep : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  lregsA F SPE x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31.
 
Lemma lregsA_arm : forall F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31,
  lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31
  = arm_regsA F x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
      (wz 1) x28 x29 x30 x31.
Proof. reflexivity. Qed.

 
Definition unw_okA (F : actxA) (SPE : Z) (sv : svregs) : Prop :=
  4096 <= bv_unsigned (sv1 sv) /\ bv_unsigned (sv1 sv) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC
  /\ bv_unsigned (sv1 sv) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC
  /\ atr_cstop (ac_L F) (wz SPE) (sv8 sv)
  /\ (forall r, In r A_TR_MALLOC_RAS ->
        In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: r :: atr_unw (ac_L F) (wz SPE) (sv1 sv))
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)))
  /\ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw (ac_L F) (wz SPE) (sv1 sv))
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)).

 
Definition winFA (F : actxA) (SPE : Z) (a : Z) : Prop :=
  (ac_s1 F <= a < SPE)    
  \/ (ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).

Section Inv.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.

   
  Definition BaseA (F : actxA) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists errv : word,
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so st)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ glob_shzA m /\ glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)
      

      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA_m m.

   
  Definition statics0A (m : mem) : Prop :=
    (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
    /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].

   
  Definition RepHeadA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    (exists vjunk : list cell, rw_cells psegs m (V_A F) vjunk /\ cells_size vjunk = 648%nat)
    /\ shz0 psegs m (V_A F) A_V_SIZE /\ statics0A m
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m /\ BaseA F d st m
     
    /\ vhull_okA RNG m (V_A F).

  

  Definition BegunA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3) (armed : Z) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, 32784); (p3, 32784); (p2, 16400); (p1, 8208)]
      /\ LA = [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ rw_cells psegs m (A1 + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))]
      /\ rw_cells psegs m (A2 + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))]
      /\ rw_cells psegs m (A3 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
      /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]
      /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
      /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))]
      /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))]
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

   
  Definition EndedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ statics0A m /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

   
  Definition FreedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m
      /\ statics0A m /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

   
  Definition SummedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    FreedA F RNG d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.
