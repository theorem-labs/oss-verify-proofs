(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.

 
 
Record svregsSAU : Type := SVRSAU { sv27 : word; sv26 : word; sv25 : word; sv24 : word; sv23 : word; sv22 : word;
                                    sv21 : word; sv20 : word; sv19 : word; sv18 : word; sv9 : word; sv8 : word; sv1 : word }.
Definition sv_cellsSAU (r : svregsSAU) : list cell :=
  [C8 (sv27 r); C8 (sv26 r); C8 (sv25 r); C8 (sv24 r); C8 (sv23 r); C8 (sv22 r); C8 (sv21 r); C8 (sv20 r); C8 (sv19 r);
   C8 (sv18 r); C8 (sv9 r); C8 (sv8 r); C8 (sv1 r)].
Lemma sv_cellsSAU_size : forall r, Z.of_nat (cells_size (sv_cellsSAU r)) = SAU_TR_SAVES. Proof. intros r. reflexivity. Qed.
 
Record spconstSAU : Type := SPCSAU { k_prog : list Z; k_cfg : list Z; k_repeats : Z; k_terse : bool; k_step_max : Z }.
Definition dconstSAU (K : spconstSAU) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.

 
Definition slots_ctxSAU (F : actxA) (s : trslotsSAU) : Prop :=
  ta_vp96 s = V_A F + 96 /\ ta_nvh s = 2^64 - 1 - (V_A F + 192) /\ ta_vp80 s = V_A F + 80
  /\ ta_fr s = ac_fr F /\ ta_fkr s = ac_fr F /\ ta_shv s = shadow_of (V_A F)
  /\ ta_fmt_snap s = SAU_FMT_SNAP /\ ta_fmt_allocs s = SAU_FMT_ALLOCS /\ ta_cfg s = ac_cfg F
  /\ ta_ihdr s = AddrAUS.d_ihdr /\ ta_vpc s = V_A F + 16 /\ ta_pay s = ac_pay F
  /\ ta_vp104 s = V_A F + 104 /\ ta_vp88 s = V_A F + 88 /\ ta_line s = ac_fr F + SAU_TR_LINE
  /\ ta_fmt_short s = SAU_FMT_SHORT /\ ta_varena s = V_A F + 176
  /\ ta_scw s = SAU_SCW_BASE /\ ta_scd s = SAU_SCD_BASE /\ ta_sco s = SAU_SCO_BASE /\ ta_sci s = SAU_SCI_BASE
  /\ ta_str_trunc s = SAU_STR_TRUNC /\ ta_fnvp s = SAU_FNV_PRIME
  /\ ta_fnvb s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv_basis.


Definition seed_ofSAU (c1 : Z) : Z := Z.lxor SAU_RNG_XOR c1.
Definition slots_invSAU (F : actxA) (K : spconstSAU) (s : trslotsSAU) : Prop :=
  slots_ctxSAU F s
  /\ ta_pay_len s = zlength (k_prog K) /\ ta_cfg_len s = zlength (k_cfg K)
  /\ ta_repeats s = k_repeats K /\ ta_rep_last s = k_repeats K - 1
  /\ ta_terse s = zb (k_terse K) /\ ta_step_max s = k_step_max K
  /\ ta_rng s = seed_ofSAU (nth 1 (k_cfg K) 0).
Definition flags_slotsSAU (s : trslotsSAU) (any_failed : bool) : Prop := ta_any_failed s = zb any_failed.

 


Definition fkprivSAU (F : actxA) (m : mem) : Prop :=
  rw_cells psegsAUS m (ac_fr F) fkhdrSAU_cells
  /\ (exists j, rw_cells psegsAUS m (ac_fr F + SAU_TR_MID) [CB SAU_TR_MID_N j])
  /\ (exists line, rw_cells psegsAUS m (ac_fr F + SAU_TR_LINE) [CB SAU_TR_LINE_N line])
  /\ (exists j, rw_cells psegsAUS m (ac_fr F + SAU_TR_RZ) [CB 984 j])
  /\ rw_cells psegsAUS m (ac_fr F + SAU_TR_FLAGW)
       [C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag (ac_L F) SAU_TR_FKC (ac_fr F)))]
  /\ rw_cells psegsAUS m (shadow_of (ac_fr F)) (shcellsSAU SAU_TR_SH_LEFT)
  /\ rw_cells psegsAUS m (shadow_of (ac_fr F) + SAU_TR_SH_TAIL_OFF) (shcellsSAU SAU_TR_SH_TAIL).



Definition sprivSAU (F : actxA) (SPE : Z) (s : trslotsSAU) (sv : svregsSAU) (m : mem) : Prop :=
  (exists j, rw_cells psegsAUS m (ac_sp F) [CB SAU_SCR_N j])
  /\ rw_cells psegsAUS m (ac_sp F + SAU_SLOT_OFF) (slotsSAU_cells s)
  /\ (exists j, rw_cells psegsAUS m (ac_sp F + SAU_GAP_OFF) [CB SAU_GAP_N j])
  /\ rw_cells psegsAUS m (ac_sp F + SAU_SLOT_FR2) [C8 (wz (ac_fr F))]
  /\ (exists j, rw_cells psegsAUS m (ac_sp F + SAU_S_OFF) [CB 24 j])
  /\ rw_cells psegsAUS m (SPE - SAU_TR_SAVES) (sv_cellsSAU sv)
  /\ fkprivSAU F m
  /\ shz0 psegsAUS m (ac_sp F) (SPE - ac_sp F)
  /\ stk psegsAUS m (ac_sp F) SPE
  /\ shw psegsAUS m (ac_sp F) (SPE - ac_sp F).



Definition lregsSAU (F : actxA) (SPE : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_sp F)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (V_A F + 192)) (wz 16) x20 (wz SHB) x22 (wz (shadow_of (ac_fr F))) x24
      (wz (V_A F)) (wz 1) (wz (V_A F + 576)) x28 x29 x30 x31.
 
Definition hregsSAU (F : actxA) (SPE rep : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  lregsSAU F SPE x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x20 (wz (ac_cfg F)) x24 x28 x29 x30 x31.



Definition winFSAU (F : actxA) (SPE : Z) (a : Z) : Prop :=
  (ac_sp F <= a < SPE)
  \/ (ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC).



Definition SAU_START_OFF : Z := 128.
Definition TR_STACK_SAU : Z := SAU_TR_FRAME + ARM_STACK_A.



Definition spctx_okSAU {rc : runConstT} (F : actxA) (K : spconstSAU) (SPE : Z) : Prop :=
  actx_okA F
  /\ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_TR_FKC) (ac_fr F)
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_TR_FKC)) (ac_fk F)
  /\ ac_sp F = ac_s1 F + SAU_DS_FRAME /\ ac_sp F = sau_tr_s1 SPE /\ SPE mod 16 = 0
  /\ SPE <= ac_ab F
  /\ ab3_addr (ac_buf F) < ac_cfg F /\ ac_cfg F + zlength (k_cfg K) <= ac_pay F
  /\ ac_pay F + zlength (k_prog K) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
  /\ ab3_size (ac_buf F) <= 2^26 /\ ab3_size (ac_buf F) mod 8 = 0
  /\ Forall (fun b => 0 <= b < 256) (k_prog K) /\ Forall (fun b => 0 <= b < 256) (k_cfg K)
  /\ 1 <= k_repeats K <= 4
  /\ (k_step_max K = 1024 \/ k_step_max K = 4096 \/ k_step_max K = 16384 \/ k_step_max K = 65536)
  /\ (forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_DS_FKC) a n) (ac_fk F))
  /\ SPE + SAU_START_OFF = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 (ac_L F).

 
Section Inv.
  Context {rc : runConstT}.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).

  

  Definition BaseSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists errv : word,
      aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so st)
      /\ bytes_at psegsAUS m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegsAUS m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegsAUS m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegsAUS m /\ stk psegsAUS m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegsAUS m (ac_sp F) ARM_STACK_A /\ stk_shw psegsAUS m (ac_sp F) ARM_STACK_A
      /\ glob_shzSAU m
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA RNG m
      /\ errv = wz (zt_errno (d_t d))
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m (zt_sys (d_t d))
      /\ sbufs_cellsA m.

  

  Definition statics0SAU (m : mem) : Prop :=
    (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz 0)] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz 0)]
    /\ rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz 0)] /\ rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz 0)].

  

  Definition statics_liveSAU (m : mem) : Prop :=
    (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ (exists ih : list byte, rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 ih]).

   
  Definition RepHeadSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    (exists vjunk : list cell, rw_cells psegsAUS m (V_A F) vjunk /\ cells_size vjunk = 648%nat)
    /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ statics0SAU m
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m /\ BaseSAU F RNG d st m
    /\ vhull_okA RNG m (V_A F).

  

  Definition BegunSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3) (armed : Z) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      VAT psegsAUS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAUS m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, SAU_ZSZ_C); (p3, SAU_ZSZ_C); (p2, SAU_ZSZ_B); (p1, SAU_ZSZ_A)]
      /\ LA = [(p4, A4, SAU_ZSZ_C); (p3, A3, SAU_ZSZ_C); (p2, A2, SAU_ZSZ_B); (p1, A1, SAU_ZSZ_A)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ rw_cells psegsAUS m (A1 + 16) [CB (Z.to_nat (SAU_ZSZ_A - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SAU_ZSZ_A - 16)))]
      /\ rw_cells psegsAUS m (A2 + 16) [CB (Z.to_nat (SAU_ZSZ_B - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SAU_ZSZ_B - 16)))]
      /\ rw_cells psegsAUS m (A3 + 16) [CB (Z.to_nat (SAU_ZSZ_C - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SAU_ZSZ_C - 16)))]
      /\ rw_cells psegsAUS m (A4 + 16) [CB (Z.to_nat (SAU_ZSZ_C - 16)) (repeat (Z_to_bv 8 0) (Z.to_nat (SAU_ZSZ_C - 16)))]
      /\ 0 <= armed < 256 /\ rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
      /\ rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 (Z_to_bv 8 1)]
      /\ rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
      /\ rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz (A2 + 16))]
      /\ rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegsAUS m AddrAUS.d_sc_win [C8 (wz (A4 + 16))]
      /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ BaseSAU F RNG d st m /\ vhull_okA RNG m (V_A F).

  

  Definition EndedSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3),
      VAT psegsAUS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegsAUS m (mv_arena c) (d_arena d) LA
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ statics0SAU m /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ BaseSAU F RNG d st m /\ vhull_okA RNG m (V_A F).

  

  Definition FreedSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc),
      VAT psegsAUS m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m
      /\ statics0SAU m /\ shz0 psegsAUS m (V_A F) SAU_V_SIZE /\ BaseSAU F RNG d st m /\ vhull_okA RNG m (V_A F).

   
  Definition SummedSAU (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    FreedSAU F RNG d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.

 


Definition SAU_TR_MALLOC_RAS : list Z := [].
Definition SAU_TR_FREE_RA : Z := (addr! (AddrAUS.f_target_run + 0xe48)).



Definition atr_unwSAU (L : alayout) (sp ra : word) : list Z :=
  if bv_unsigned sp + 16 <? al_top L then [bv_unsigned ra] else [].
 
Definition atr_cstopSAU (L : alayout) (sp s0 : word) : Prop :=
  ~ (bv_unsigned sp < bv_unsigned s0 /\ bv_unsigned s0 < al_top L - 16 /\ bv_unsigned s0 mod 8 = 0).

 
Definition unw_okSAU (F : actxA) (SPE : Z) (sv : svregsSAU) : Prop :=
  4096 <= bv_unsigned (sv1 sv) /\ bv_unsigned (sv1 sv) <> AMALLOC_PC
  /\ bv_unsigned (sv1 sv) <> AFREE_PC
  /\ atr_cstopSAU (ac_L F) (wz SPE) (sv8 sv)
  /\ (forall r, In r SAU_TR_MALLOC_RAS ->
        In (AMALLOC_PC :: r :: atr_unwSAU (ac_L F) (wz SPE) (sv1 sv))
           (al_U (ac_L F)))
  /\ In (AFREE_PC :: SAU_TR_FREE_RA :: atr_unwSAU (ac_L F) (wz SPE) (sv1 sv))
        (al_U (ac_L F)).



Lemma spctx_tr_stackSAU : forall {rc : runConstT} (F : actxA) (K : spconstSAU) (SPE : Z),
  spctx_okSAU F K SPE -> ac_lo F + TR_STACK_SAU <= SPE.
Proof.
  intros rc F K SPE (AO & _ & _ & ES & A16 & _).
  destruct AO as (_ & A2 & A3 & _).
  pose proof ATOP_range as [TP _]. unfold ATOP_MIN in TP.
  assert (AP : 0 <= ARM_STACK_A) by (vm_compute; discriminate).
  assert (H448 : 448 <= SPE).
  { destruct (Z_lt_le_dec SPE 448) as [L|L]; [|exact L]. exfalso.
    assert (N : sau_tr_s1 SPE < 0) by (unfold sau_tr_s1, SAU_TR_FRAME; apply Z.land_neg; lia).
    lia. }
  destruct (sau_tr_s1_cases SPE H448 A16) as ([E|E] & _); unfold TR_STACK_SAU, SAU_TR_FRAME; lia.
Qed.



Lemma sm_free4_of_noneSAU : forall (L : alayout) (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  (forall a n, ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake SAU_DS_FKC) a n) LB) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB SAU_DS_FKC.
Proof.
  intros L LB H. exists 0. split; [| apply H].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_nframes, SAU_DS_FKC. split; [lia | apply Z.pow_pos_nonneg; lia].
Qed.
Lemma spctx_sm_free4SAU : forall {rc : runConstT} (F : actxA) (K : spconstSAU) (SPE : Z),
  spctx_okSAU F K SPE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) SAU_DS_FKC.
Proof.
  intros rc F K SPE (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  exact (sm_free4_of_noneSAU (ac_L F) (ac_fk F) H).
Qed.
