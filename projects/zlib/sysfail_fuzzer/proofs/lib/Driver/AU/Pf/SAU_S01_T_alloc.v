(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv RDriver_ifaceSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA A_hclearA ShzArithA ShadowKitA ArmFreeKitSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S11_XR_walk SAU_S01_T0_walk SAU_S01_T0f_walk SAU_S01_T1_walk SAU_S01_T_chain1 SAU_S01_T_chain1s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_T_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.

 
Local Tactic Notation "dbg" string(tag) := (lazymatch goal with |- ?G => idtac tag G end; fail).

Section FrTAlloc.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Hypothesis SMALLOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 5.

Lemma frT_allocSAU : forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
    (RNG : ExecF.footprint) (Q : machine_state -> Prop)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
    (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
    (SPE lo AB : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AHEAPa L RNG st LB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L LB 5 ->
  stk psegsAUS m lo SPE -> ATOP + 4096 <= lo -> lo <= SPE - PTARGET_RUN_STACK_SAU ->
  SPE + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_sp0 L -> SPE <= AB -> AB <= 2^47 ->
  SPE mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAUS m ->
  stk_shz0 psegsAUS m SPE PTARGET_RUN_STACK_SAU ->
  ExecF.rng RNG lo (al_top L - lo) -> ExecF.rng RNG lo (SPE - lo) ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
  (forall (Fr : Z) (m1 m2 : word -> option byte)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
     rw_cells psegsAUS m1 (SPE - SAU_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAUS m1 (SPE - SAU_TR_SAVES) (sau_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     rw_cells psegsAUS m1 (sau_tr_s1 SPE + 144) [C8 x12; C8 x13] ->
     rw_cells psegsAUS m1 (sau_tr_s1 SPE + 176) [C8 x11] ->
     munch (t01_wrSAU SPE) m m1 -> wmono psegsAUS m m1 ->
     munch [(al_fake L, al_fake L + FAKESZ); (shadow_of (al_fake L), shadow_of (al_fake L) + FAKESZ / 8);
            (sau_tr_s1 SPE - 4096, sau_tr_s1 SPE);
            (shadow_of (sau_tr_s1 SPE - 4096),
             shadow_of (sau_tr_s1 SPE - 4096) + Z.of_nat (nshz (sau_tr_s1 SPE - 4096) 4096))] m1 m2 ->
     wmono psegsAUS m1 m2 -> mem_inv psegsAUS m2 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m1 m2 ->
     stk_shz0 psegsAUS m2 (sau_tr_s1 SPE) 4096 ->
     0 < Fr -> Fr mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Fr (Fr + 2048) ->
     al_fake L <= Fr -> Fr + 2048 <= al_fake L + FAKESZ ->
     AHEAPa L RNG st (FKBo 5 Fr :: LB) m2 -> shz0 psegsAUS m2 Fr 2048 -> shw psegsAUS m2 Fr 2048 ->
     (exists (j0 j1 j2 : word) (junk : list byte),
        rw_cells psegsAUS m2 Fr [C8 j0; C8 j1; C8 j2; CB 2016 junk;
                                C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 Fr))]) ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_SM_RA) (Z_to_bv 64 (sau_tr_s1 SPE)) x3 (Z_to_bv 64 RATP_A) t0' t1' t2' (Z_to_bv 64 SPE)
                (Z_to_bv 64 (sau_tr_s1 SPE)) (Z_to_bv 64 Fr) a1' a2' a3' a4' a5' a6' a7'
                x18 x19 x20 (Z_to_bv 64 SHB) x10 x23 x24 x25 x26 x27 t3' t4' t5' t6')
           F (Z_to_bv 64 SAU_T_SM_RA) fc None m2 (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_ENTRY) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros HP SMF5 ST TL1 LO SP0 SAB AB47 SP16 RTC MI SZS RLO RLOS RIMG RFAKE K.
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold PTARGET_RUN_STACK_SAU, TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in LO, SZS.
  assert (SPA : 448 <= SPE) by (clear - LO TL1 AL; lia).
  assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448)
    by (destruct (sau_tr_s1_cases SPE SPA SP16) as ([E|E] & _); lia).
  set (S1 := sau_tr_s1 SPE) in *.
  assert (TOPB : SPE - 32 <= al_top L).
  { clear - SP0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z. rewrite <- SP0.
    unfold page_size. Z.div_mod_to_equations. lia. }
   
  eapply (SAU_tr_T01s RNG Q SPE lo m F fc);
    [unfold SAU_TR_FRAME; first [ lia | dbg "G1" ]| exact SP16| first [ clear - TL1 AL; lia | dbg "G3" ]
    | first [ fold S1; clear - LO B; lia | dbg "G4" ]| first [ clear - SAB AB47; lia | dbg "G5" ]| exact ST| exact RTC
    | exact MI
    | eapply ExecF.rng_sub; [exact RLOS| unfold SAU_TR_FRAME; first [ clear - LO TL1 AL; lia | dbg "G9a" ]
                            | unfold SAU_TR_FRAME; first [ lia | dbg "G9b" ]]
    | eapply ExecF.rng_sub; [exact RLOS| first [ fold S1; clear - LO B; lia | dbg "G10a" ]
                            | first [ fold S1; clear - B; lia | dbg "G10b" ]]
    | exact RIMG| ].
  intros m1 C0 SAV SL1 SL2 MU1 WM1 MI1. fold S1 in SL1, SL2.
   
  assert (RTC1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU1| exact WM1|].
    intros x Hx.
    unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES. fold S1. cbn [outside fst snd].
    repeat split; try exact I; first [ clear - Hx LO B TL1 AL; lia | dbg "RTC1" ]. }
  assert (HP1 : AHEAPa L RNG st LB m1).
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU1| exact WM1|].
    unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES. fold S1.
    repeat (constructor; [first [ left; left; cbn [fst snd]; split; clear - LO B TL1 AL SAB AB47; lia | dbg "HP1" ]|]).
    constructor. }
  assert (ST1 : stk psegsAUS m1 lo SPE).
  { eapply stk_wmonoSAU; [exact ST| first [ clear - TL1 AL; lia | dbg "ST1" ]| exact WM1]. }
  assert (SZK1 : stk_shz0 psegsAUS m1 S1 4096).
  { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [| exact MU1|].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZS];
        first [ clear - LO B TL1 AL SAB AB47; lia | dbg "SZ1" ].
    - unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES. fold S1.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by (clear - LO B TL1 AL; lia).
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB.
      cbn [disjoint_from]. clear - LO B TL1 AL AH SAB AB47.
      repeat split; try exact I; first [ Z.div_mod_to_equations; lia | dbg "SZ2" ]. }
  assert (MP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (S1 - 4096) 4096).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped; [exact ST1| | |];
      first [ clear - LO B TL1 AL; lia | dbg "MP1" ]. }
  destruct RTC1 as (SB1 & UO1 & _).
   
  eapply ExecF.evtF_cut.
  { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFreeKitSAU.smallocA_spec AI SMALLOC RNG L st LB
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 S1 SAU_TR_FKN lo);
      [reflexivity| first [ clear - LO B TL1 AL SAB AB47; lia | dbg "A2" ]| exact HP1| exact UO1| exact SB1| exact MI1
      | first [ clear - LO B TL1 AL; lia | dbg "A7" ]| first [ clear - B TOPB; lia | dbg "A8" ]| exact SZK1| exact MP1
      | first [ unfold SAU_TR_FKN; lia | dbg "A11" ]| reflexivity| reflexivity
      | first [ clear - LO B; lia | dbg "A14" ]| exact RLO| exact RIMG| exact RFAKE| exact SMF5]. }
  intros ms (Fr & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2
             & FKK & SZK2 & F0 & F64 & FAB & FLO & FHI & HP2 & SZF & SWF & RW).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even SAU_T_SM_RA);
    [| unfold SAU_T_SM_RA; lia| reflexivity].
  eapply (K Fr m1 m2);
    [exact C0| exact SAV| exact SL1| exact SL2| exact MU1| exact WM1| exact MU2| exact WM2| exact MI2| exact FKK| exact SZK2
    | exact F0| exact F64| exact FAB| exact FLO| exact FHI| exact HP2| exact SZF| exact SWF| exact RW].
Qed.
End FrTAlloc.
