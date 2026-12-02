(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameA FrameOccA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv RDriver_ifaceSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S11_XR_walk SAU_S01_T0_walk SAU_S01_T0f_walk SAU_S01_T1_walk SAU_S01_T_chain1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_T_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T2_walk SAU_S01_T3_walk SAU_S01_T4_walk SAU_S01_T_chain2 SAU_S01_T_chain3 SAU_S01_T_calls SAU_S01_T5z_walk SAU_S01_T5_walk SAU_S01_T_chain25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import setshA_spec_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).
Local Notation HBo p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation al_fake := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake.
Local Notation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.
Local Notation shadA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad.
Local Notation z8 := (Z_to_bv 8 0).

 
Local Tactic Notation "dbg" string(tag) := (lazymatch goal with |- ?G => idtac tag G end; fail).

 
Lemma bytes_at_fk_keepSAU : forall LB (m m' : word -> option byte) A bs,
  bytes_at psegsAUS m A bs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fk_keep LB m m' ->
  (forall i, (i < length bs)%nat -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB (A + Z.of_nat i)) ->
  bytes_at psegsAUS m' A bs.
Proof.
  intros LB m m' A bs (H0 & H1 & H) FK IN. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd.
  assert (E : m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))).
  { apply FK; [lia| left; exact (IN i Hi)]. }
  rewrite E. reflexivity.
Qed.

 
Lemma ro1_of_ovSAU : forall (m : word -> option byte) a b, 0 <= a -> a + 1 <= 2^64 -> m (wa a) = Some b ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m a [C1 b].
Proof.
  intros m a b H0 H1 E. split; [cbn; first [ repeat split; exact I | dbg "W1" ]|].
  split; [exact H0|]. split; [cbn; lia|].
  intros i Hi. destruct i as [|i]; [| cbn in Hi; lia]. cbn [nth_error cells_bytes cbytes app].
  rewrite Z.add_0_r. unfold mrd. rewrite E. reflexivity.
Qed.



Lemma fresh_shadowSAU : forall (m : word -> option byte) Fr, 0 <= Fr -> Fr mod 8 = 0 ->
  shz0 psegsAUS m Fr 2048 -> shw psegsAUS m Fr 2048 ->
  rw_cells psegsAUS m (shadow_of Fr) (repeat (C1 z8) 4)
  /\ rw_cells psegsAUS m (shadow_of Fr + 4) [CB 81 (repeat z8 81)]
  /\ rw_cells psegsAUS m (shadow_of Fr + 85) (repeat (C1 z8) 55).
Proof.
  intros m Fr F0 F8 SZ SW.
  assert (N : nshz Fr 2048 = Z.to_nat (2048 / 8)).
  { apply Nat2Z.inj. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia.
    rewrite Z2Nat.id by (vm_compute; discriminate). clear - F0 F8. Z.div_mod_to_equations. lia. }
  unfold shz0 in SZ. unfold shw in SW. rewrite N in SZ, SW.
  assert (ALL : rw_cells psegsAUS m (shadow_of Fr)
                  (repeat (C1 z8) 4 ++ [CB 81 (repeat z8 81)] ++ repeat (C1 z8) 55
                   ++ [CB (Z.to_nat (2048 / 8) - 140) (repeat z8 (Z.to_nat (2048 / 8) - 140))])).
  { split; [split|].
    - cbn. first [ repeat split; first [ exact I | reflexivity ] | dbg "W2" ].
    - exact SZ.
    - exact SW. }
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m (shadow_of Fr) (repeat (C1 z8) 4) _) ALL) as [H1 H2].
  change (Z.of_nat (cells_size (repeat (C1 z8) 4))) with 4 in H2.
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m (shadow_of Fr + 4) [CB 81 (repeat z8 81)] _) H2) as [H3 H4].
  change (Z.of_nat (cells_size [CB 81 (repeat z8 81)])) with 81 in H4.
  replace (shadow_of Fr + 4 + 81) with (shadow_of Fr + 85) in H4 by lia.
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m (shadow_of Fr + 85) (repeat (C1 z8) 55) _) H4) as [H5 _].
  exact (conj H1 (conj H3 H5)).
Qed.

Section FrT25.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
 
Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.

Lemma frT_t25SAU : setshA_f8_r2_stmt -> setshA_00_r2_stmt ->
    forall (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
    (RNG : ExecF.footprint) (Q : machine_state -> Prop)
    (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
    (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
    (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
    (A cap Lc SPE lo AB Fr : Z) (c0 c1 : bv 8) (j0 j1 j2 flag : word) (junk : list byte)
    (m2 : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AHEAPa L RNG st (FKBo 5 Fr :: LB) m2 -> In (HBo p A cap) LB ->
  0 <= Lc -> 6 + Lc <= cap -> cap <= 2^26 -> cap mod 8 = 0 ->
  stk psegsAUS m2 lo SPE -> ATOP + 4096 <= lo -> lo <= SPE - PTARGET_RUN_STACK_SAU ->
  SPE <= AB -> AB <= 2^47 -> SPE mod 16 = 0 ->
  mem_inv psegsAUS m2 ->
  0 < Fr -> Fr mod 64 = 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk Fr (Fr + 2048) ->
  al_fake L <= Fr -> Fr + 2048 <= al_fake L + FAKESZ ->
  shz0 psegsAUS m2 Fr 2048 -> shw psegsAUS m2 Fr 2048 ->
  rw_cells psegsAUS m2 Fr [C8 j0; C8 j1; C8 j2; CB 2016 junk; C8 flag] ->
  bytes_at psegsAUS m2 (A + 2) [c0; c1] ->
  rw_cells psegsAUS m2 (sau_tr_s1 SPE + 176) [C8 (Z_to_bv 64 Lc)] ->
  ExecF.rng RNG lo (SPE - lo) ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
  (forall (m' : word -> option byte)
          (t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' v160 : word),
     rw_cells psegsAUS m' ((sau_tr_s1 SPE) + 312) [C8 (Z_to_bv 64 Fr)] ->
     rw_cells psegsAUS m' Fr fkhdrSAU_cells ->
     rw_cells psegsAUS m' (shadow_of Fr) (shcellsSAU SAU_TR_SH_LEFT) ->
     rw_cells psegsAUS m' (shadow_of Fr + 85) (shcellsSAU SAU_TR_SH_TAIL) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m' (shadow_of Fr + 4) (shadow_of Fr + 4 + 81)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) ->
     rw_cells psegsAUS m' ((sau_tr_s1 SPE) + 64) [C8 (Z_to_bv 64 (shadow_of Fr + 4))] ->
     rw_cells psegsAUS m' ((sau_tr_s1 SPE) + 160) [C8 v160] ->
     rw_cells psegsAUS m' ((sau_tr_s1 SPE) + 176) [C8 (Z_to_bv 64 Lc)] ->
     v160 = Z_to_bv 64 (if Lc <? 2 then SAU_RNG_XOR else Z.lxor (bv_unsigned c1) SAU_RNG_XOR) ->
     munch (t25_wrSAU (sau_tr_s1 SPE) Fr) m2 m' -> wmono psegsAUS m2 m' -> mem_inv psegsAUS m' ->
     AHEAPa L RNG st (FKBo 5 Fr :: LB) m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 (sau_tr_s1 SPE)) x3 x4 t0' t1' t2' x8 (Z_to_bv 64 (sau_tr_s1 SPE))
                (Z_to_bv 64 (if Lc <? 3 then 0 else (A + 2) + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2)) a2'
                a3' a4' a5' a6' a7'
                (Z_to_bv 64 (if Lc =? 0 then 0 else bv_unsigned c0)) (Z_to_bv 64 Fr) (Z_to_bv 64 Fr)
                (Z_to_bv 64 SHB) (Z_to_bv 64 (A + 2)) (Z_to_bv 64 (shadow_of Fr)) (Z_to_bv 64 (shadow_of Fr + 4))
                x25 x26 x27 t3' t4' t5' t6')
           F (Z_to_bv 64 SAU_AE) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 (sau_tr_s1 SPE)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 (sau_tr_s1 SPE)) (Z_to_bv 64 Fr) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (Z_to_bv 64 SHB) (Z_to_bv 64 (A + 2)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_SM_RA) fc None m2 (seg_rom psegsAUS)).
Proof.
  intros SETF8 SET00. intros until x31.
  intros HP2 INB L0 LCC CAPB CAP8 ST2 TL1 LO SAB ABB SP16 MI2 F0 F64 FAB FLO FHI SZF SWF RW CFG LC176 RLOS RIMG RFAKE K.
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold PTARGET_RUN_STACK_SAU, TR_STACK_SAU, SAU_TR_FRAME, ARM_STACK_A in LO.
  assert (SPA : 448 <= SPE) by (clear - LO TL1 AL; lia).
  assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448)
    by (destruct (sau_tr_s1_cases SPE SPA SP16) as ([E|E] & _); lia).
  set (S1 := sau_tr_s1 SPE) in *.
  assert (IH : AddrAUS.img_hi <= SHB) by (vm_compute; discriminate).
  assert (I0 : 0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
   
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP2)
    as (_ & _ & _ & _ & _ & _ & LY7 & LY8).
  assert (INB' : In (HBo p A cap) (FKBo 5 Fr :: LB)) by (right; exact INB).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP2 INB')
    as (_ & (BK & B0 & BT & BM) & BRNG & BSRNG & ABS & _).
  assert (DJF : A + cap <= Fr \/ Fr + 2048 <= A).
  { destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                INB' (or_introl eq_refl) ltac:(discriminate)) as [D|D];
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D;
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; clear - D; lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FAB, BK, LY7.
  unfold FAKESZ in FHI, LY8.
  assert (CP8 : 8 <= cap) by (clear - LCC L0 CAP8; Z.div_mod_to_equations; lia).
  assert (ES : forall x, shadA x = shadow_of x)
    by (intros x; unfold shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB; lia).
   
  pose proof RFAKE as (RFK1 & RFK2 & _).
  rewrite ES in RFK2, BSRNG.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, FAKESZ in RFK1, RFK2, BSRNG.
  rewrite Z.shiftr_div_pow2 in RFK2 by lia. rewrite Z.shiftr_div_pow2 in BSRNG by lia.
  change (2 ^ 3) with 8 in RFK2, BSRNG.
   
  assert (P1 : AddrAUS.img_hi <= S1) by first [ clear - LO B TL1 AL; lia | dbg "P1" ].
  assert (P2 : S1 + 320 <= 2^47) by first [ clear - B SAB ABB; lia | dbg "P2" ].
  assert (P3 : ExecF.rng RNG S1 320)
    by (eapply ExecF.rng_sub; [exact RLOS| first [ clear - LO B; lia | dbg "P3a" ]| first [ clear - B; lia | dbg "P3b" ]]).
  assert (P4 : AddrAUS.img_hi <= Fr) by first [ clear - LY7 FLO; lia | dbg "P4" ].
  assert (P5 : Fr + 24 <= 2^47) by first [ clear - FHI LY8 AH; lia | dbg "P5" ].
  assert (P6 : ExecF.rng RNG Fr 24)
    by (eapply ExecF.rng_sub; [exact RFK1| exact FLO| first [ clear - FHI; lia | dbg "P6" ]]).
  assert (P7 : AddrAUS.img_hi <= shadow_of Fr)
    by first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB in *;
               clear - IH F0; Z.div_mod_to_equations; lia | dbg "P7" ].
  assert (P8 : shadow_of Fr + 140 <= 2^47)
    by first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB;
               clear - FHI LY8 AH F0; Z.div_mod_to_equations; lia | dbg "P8" ].
  assert (P9 : ExecF.rng RNG (shadow_of Fr) 140)
    by (eapply ExecF.rng_sub; [exact RFK2
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - FLO;
                  Z.div_mod_to_equations; lia | dbg "P9a" ]
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - FLO FHI F64;
                  Z.div_mod_to_equations; lia | dbg "P9b" ]]).
  assert (P10 : 0 < A + 2) by first [ clear - BK I0; lia | dbg "P10" ].
  assert (P11 : A + 2 + 2 <= 2^47) by first [ clear - BT CP8 AH; lia | dbg "P11" ].
  assert (P12 : 0 <= Lc <= 2^26) by first [ clear - L0 LCC CAPB; lia | dbg "P12" ].
  assert (P13 : amem_rng S1 320)
    by first [ unfold amem_rng, SHB, HIGHMEM_LO; clear - LO B TL1 AL SAB ABB; lia | dbg "P13" ].
  assert (P14 : amem_rng Fr 1120)
    by first [ unfold amem_rng, SHB, HIGHMEM_LO; clear - FAB F0 AH; lia | dbg "P14" ].
  assert (P15 : amem_rng (A + 2) 2)
    by first [ unfold amem_rng, SHB, HIGHMEM_LO; clear - BK I0 CP8 AH; lia | dbg "P15" ].
  assert (P16 : Fr mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
  assert (P17 : Fr + 1120 <= S1 \/ S1 + 320 <= Fr) by first [ clear - FHI LY8 TL1 AL LO B; lia | dbg "P17" ].
  assert (P18 : A + 2 + 2 <= S1 \/ S1 + 320 <= A + 2) by first [ clear - BT CP8 TL1 AL LO B; lia | dbg "P18" ].
  assert (P19 : A + 2 + 2 <= Fr \/ Fr + 1120 <= A + 2) by first [ clear - DJF CP8; lia | dbg "P19" ].
   
  destruct (stk_wordSAU m2 lo SPE (S1 + 312) ST2 ltac:(clear - LO B; lia) ltac:(clear - B; lia)) as (jfr & W312).
  destruct (stk_wordSAU m2 lo SPE (S1 + 64) ST2 ltac:(clear - LO B; lia) ltac:(clear - B; lia)) as (j64 & W64).
  destruct (stk_wordSAU m2 lo SPE (S1 + 160) ST2 ltac:(clear - LO B; lia) ltac:(clear - B; lia)) as (j160 & W160).
   
  change [C8 j0; C8 j1; C8 j2; CB 2016 junk; C8 flag] with ([C8 j0; C8 j1; C8 j2] ++ [CB 2016 junk; C8 flag]) in RW.
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m2 Fr _ _) RW) as [HD _].
  destruct (fresh_shadowSAU m2 Fr ltac:(clear - F0; lia) P16 SZF SWF) as (SH4 & S81 & TL55).
  cbn [repeat] in SH4, TL55.
  assert (MP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m2 (shadow_of Fr + 4) 81).
  { refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.cells_mapped m2 (shadow_of Fr + 4) _ S81 _).
    first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB; clear - F0;
            Z.div_mod_to_equations; lia | dbg "MP" ]. }
   
  assert (CB2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m2 (A + 2) [C1 c0; C1 c1]).
  { split; [cbn; first [ repeat split; exact I | dbg "W3" ]| exact CFG]. }
  pose proof (ABS 0 ltac:(lia) ltac:(clear - CP8; lia)) as Z0.
  replace (8 * 0 + 8 <=? cap) with true in Z0 by (symmetry; apply Z.leb_le; clear - CP8; lia).
  assert (SC0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m2 (shadow_of (A + 2)) [C1 z8]).
  { replace (shadow_of (A + 2)) with (shadA A + 0)
      by first [ rewrite ES, !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM;
                 Z.div_mod_to_equations; lia | dbg "SC0e" ].
    apply ro1_of_ovSAU; [| | exact Z0];
      first [ rewrite ES, Z.add_0_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB;
              clear - BK BT B0 I0 AH; Z.div_mod_to_equations; lia | dbg "SC0b" ]. }
  assert (SC1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m2 (shadow_of (A + 2 + 1)) [C1 z8]).
  { replace (shadow_of (A + 2 + 1)) with (shadA A + 0)
      by first [ rewrite ES, !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM;
                 Z.div_mod_to_equations; lia | dbg "SC1e" ].
    apply ro1_of_ovSAU; [| | exact Z0];
      first [ rewrite ES, Z.add_0_r, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB;
              clear - BK BT B0 I0 AH; Z.div_mod_to_equations; lia | dbg "SC1b" ]. }
  assert (P34 : ExecF.rng RNG (A + 2) 2)
    by (eapply ExecF.rng_sub; [exact BRNG| first [ lia | dbg "P34a" ]| first [ clear - CP8; lia | dbg "P34b" ]]).
  assert (P35 : ExecF.rng RNG (shadow_of (A + 2)) 1)
    by (eapply ExecF.rng_sub; [exact BSRNG
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM;
                  Z.div_mod_to_equations; lia | dbg "P35a" ]
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM CP8;
                  Z.div_mod_to_equations; lia | dbg "P35b" ]]).
  assert (P36 : ExecF.rng RNG (shadow_of (A + 2 + 1)) 1)
    by (eapply ExecF.rng_sub; [exact BSRNG
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM;
                  Z.div_mod_to_equations; lia | dbg "P36a" ]
        | first [ rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - BM CP8;
                  Z.div_mod_to_equations; lia | dbg "P36b" ]]).
   
  eapply (SAU_tr_T25 SETF8 SET00 RNG Q S1 Fr (A + 2) Lc);
    [exact P1| exact P2| exact P3| exact P4| exact P5| exact P6| exact P7| exact P8| exact P9| exact P10| exact P11
    | exact P12| exact P13| exact P14| exact P15| exact P16| exact P17| exact P18| exact P19
    | exact W312| exact HD| exact SH4| exact MP| exact TL55| exact W64| exact W160| exact LC176
    | exact CB2| exact SC0| exact SC1| exact MI2
    | exact (RTMS _ _ _ _ _ HP2)
    | exact P34| exact P35| exact P36| exact RIMG| ].
  intros m5 t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' v160
         K312 KHD KSH KTL KFL K64 K160 K176 EV MU5 WM5 MI5.
  eapply (K m5); [exact K312| exact KHD| exact KSH| exact KTL| exact KFL| exact K64| exact K160| exact K176
                 | exact EV| exact MU5| exact WM5| exact MI5| ].
   
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP2| exact MU5| exact WM5|].
  unfold t25_wrSAU.
  constructor; [first [ left; left; cbn [fst snd]; split; clear - LO B TL1 AL SAB ABB; lia | dbg "F1" ]|].
  constructor; [first [ left; left; cbn [fst snd]; split; clear - LO B TL1 AL SAB ABB; lia | dbg "F2" ]|].
  constructor; [first [ left; left; cbn [fst snd]; split; clear - LO B TL1 AL SAB ABB; lia | dbg "F3" ]|].
  constructor; [first [ right; left; exists (FKBo 5 Fr); split; [left; reflexivity|];
                        cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size];
                        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048; lia
                      | dbg "F6" ]|].
  constructor; [| constructor].
  first [ right; right; right; right;
          exists 5, Fr, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5);
          split; [left; reflexivity|]; cbn [fst snd];
          change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048;
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
          unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF; clear - F64; Z.div_mod_to_equations; lia
        | dbg "F7" ].
Qed.
End FrT25.
