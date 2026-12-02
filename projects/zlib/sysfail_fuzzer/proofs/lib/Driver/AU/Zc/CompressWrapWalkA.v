(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA DeflPremA TreesApiF6a FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcKitA ZcC2EntA1 ZcC2EntA4 ZcC2EpiA ZcC2TopA0 ZcC2TopA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a ShadowE1 ShadowSym CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState CellBridge Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2KeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac dlia_l := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.LiaTuning.dlia.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module S6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.


Lemma ret_pc_c2wr : ret_pc (zw ZcC2EpiA.pcz_c2wr) = zw ZcC2EpiA.pcz_c2wr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma ret_pc_cwr : ret_pc (zw ZcC2EpiA.pcz_cwr) = zw ZcC2EpiA.pcz_cwr.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma even_c2wr : bv_unsigned (zw ZcC2EpiA.pcz_c2wr) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma even_cwr : bv_unsigned (zw ZcC2EpiA.pcz_cwr) mod 2 = 0.
Proof. vm_compute. reflexivity. Qed.

 
 
 
Section Wrap.
  Context {rc : runConstT}.

  

  Definition wrap_pro (pcw pcwr : Z) (A4 : word -> word) : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dlc dlen : Z),
    Mem.mem_inv S6.s6a_segs m -> RtCellsA.rt_cellsA m -> stk psegsAUS m lo (bv_unsigned sp) -> HIGHMEM_LO <= lo ->
    lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    AddrAUS.img_hi <= dlc -> dlc + 8 <= lo -> dlc mod 8 = 0 -> 0 <= dlen < 2 ^ 64 ->
    rw_cells psegsAUS m dlc [C8 (wz dlen)] -> ZdStmtA.slice_okA RNG m dlc 8 ->
    (forall (m1 : mem) (x15 : word),
       Mem.mem_inv S6.s6a_segs m1 -> RtCellsA.rt_cellsA m1 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 32) 8 dlen ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 24) 8 (bv_unsigned s1) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 16) 8 (bv_unsigned s0) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m1 (bv_unsigned sp - 8) 8 (bv_unsigned ra) ->
       (forall x : word, ~ (bv_unsigned sp - 32 <= bv_unsigned x < bv_unsigned sp) -> m1 x = m x) ->
       (forall x : word, m x <> None -> m1 x <> None) ->
       evtF psegsAUS RNG Q
         (MS (mkR (zw pcwr) (zw (bv_unsigned sp - 32)) gp tp t0 t1 t2 (zw dlc)
                  (zw (dlc / 2 ^ 3 + 2147450880)) a0 (zw (bv_unsigned sp - 32)) a2 a3 (A4 a4) x15 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (zw ZcC2EntA1.pcz_c2) fc None m1 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (zw pcw) fc None m (seg_rom psegsAUS)).

   
  Definition wrap_epi (pcwr : Z) : Prop :=
    forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (SPw dlc dl' v1 v8 v9 : Z),
    AddrAUS.img_hi + 1024 <= SPw -> SPw + 32 <= 2 ^ 47 -> SPw mod 16 = 0 ->
    AddrAUS.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> (SPw + 32 <= dlc \/ dlc + 8 <= SPw) ->
    0 <= dl' < 2 ^ 64 -> 0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m SPw 8 dl' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (SPw + 8) 8 v9 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (SPw + 16) 8 v8 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (SPw + 24) 8 v1 ->
    (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> m x <> None) ->
    rng RNG SPw 32 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 ->
    (forall (m' : mem) (a1' : word),
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m' dlc 8 dl' ->
       (forall x : word, ~ (dlc <= bv_unsigned x < dlc + 8) -> m' x = m x) ->
       (forall x : word, m x <> None -> m' x <> None) ->
       evtF psegsAUS RNG Q
         (MS (mkR (zw v1) (zw (SPw + 32)) gp tp t0 t1 t2 (zw v8) (zw v9) a0 a1' a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (zw v1) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR (zw pcwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
               a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (zw pcwr) fc None m (seg_rom psegsAUS)).

   
  Lemma c2w_top_pro : wrap_pro ZcC2EpiA.pcz_c2w ZcC2EpiA.pcz_c2wr (fun w => w).
  Proof.
    unfold wrap_pro.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc dlen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG DLO D8 DLN DLC DSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAUS.img_hi in assert (Ei : AddrAUS.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 32) 32 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
     
    pose proof (DSL dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (CD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m dlc 8 dlen) by exact (ZdDeflRepA.rw8_cellA m dlc dlen DLC).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (CDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]).
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
     
    destruct (@ZcC2EpiA.c2w_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SP dlc dlen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl ltac:(unfold HIGHMEM_LO; lia) SPH SP16
                DIMG ltac:(lia) D8 DLN ltac:(lia) CSG CSV CDS CD ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) DRNG RDS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & C32 & C24 & C16 & C8 & AG1 & G1).
     
    assert (AG1' : agree_out [(SP - 32, 32)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 32, 32)] 0 AddrAUS.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegsAUS RNG _ _ FR (zw ZcC2EpiA.pcz_c2w) (zw ZcC2EntA1.pcz_c2) fc m M1
              (seg_rom psegsAUS) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
    exact (K M1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1).
  Qed.

   
  Lemma c2w_top_epi : wrap_epi ZcC2EpiA.pcz_c2wr.
  Proof.
    unfold wrap_epi.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc dl' v1 v8 v9 HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9 CDS C0 C8 C16 C24 WD RS RD RDS K.
    let eiw := eval vm_compute in (AddrAUS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw + 4096 < AddrAUS.img_hi) by (vm_compute; reflexivity).
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
    destruct (@ZcC2EpiA.c2w_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcC2EpiA.pcz_c2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SPw dlc dl' v1 v8 v9 eq_refl eq_refl eq_refl HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9
                CDS C0 C8 C16 C24 WD RS RD RDS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & CD1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegsAUS RNG _ _ FR (zw ZcC2EpiA.pcz_c2wr) (zw v1) fc m M1
              (seg_rom psegsAUS) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcC2EpiA.pcz_c2wr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 _ CD1 AG1 G1).
  Qed.

   
  Lemma cw_top_pro : wrap_pro ZcC2EpiA.pcz_cw ZcC2EpiA.pcz_cwr (fun _ => Z_to_bv 64 (-1)).
  Proof.
    unfold wrap_pro.
    intros Q RNG m FR fc ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo dlc dlen MI RTC STK HHI LOSP SPH SP16 RLO RIMG DIMG DLO D8 DLN DLC DSL K.
    set (SP := bv_unsigned sp) in *.
    assert (SPb : 0 <= SP < 2 ^ 64) by (subst SP; apply bv_unsigned_in_range).
    let v := eval vm_compute in AddrAUS.img_hi in assert (Ei : AddrAUS.img_hi = v) by reflexivity.
    unfold HIGHMEM_LO in HHI.
    pose proof RTC as (SHB0 & _ & _).
    pose proof (ShadowE1.shbase_cells S6.s6a_segs m SHB0) as (CSG & CSV).
    pose proof (ZdDeflRepA.mapped_of_stkA m lo SP (SP - 32) 32 STK ltac:(lia) ltac:(lia) ltac:(unfold HIGHMEM_LO; lia))
      as MF.
     
    pose proof (DSL dlc 8 ltac:(lia) ltac:(lia) ltac:(lia)) as (DSZ & DWIN & DRNG & DWSR).
    assert (CD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m dlc 8 dlen) by exact (ZdDeflRepA.rw8_cellA m dlc dlen DLC).
    assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44) by (Z.div_mod_to_equations; lia).
    assert (ESD : shadow_of dlc = dlc / 2 ^ 3 + 2147450880) by apply ShadowSym.shadow_of_div.
    assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
    { destruct DSZ as (r & Hr & U). unfold shz_bytes in U.
      replace (nshz dlc 8) with 1%nat in U
        by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
      cbn [Nat.pred repeat app] in U.
      assert (R0 : r = 0) by (unfold shz_last_ok in Hr; Z.div_mod_to_equations; lia). subst r.
      destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
      rewrite Z.add_0_r, ESD in U. rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by lia; lia).
      exact U. }
    assert (CDS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell S6.s6a_segs m (dlc / 2 ^ 3 + 2147450880) 1 0)
      by (apply ZcC2TopA0.cell1_0_of_byte; [lia| exact SD0]).
    assert (RDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1).
    { unfold CalleeF6a.win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in DWSR.
      rewrite !Z.shiftr_div_pow2 in DWSR by lia. change (2 ^ 3) with 8 in *.
      eapply rng_sub; [exact DWSR | Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia]. }
     
    destruct (@ZcC2EpiA.cw_pro_a (OP.mkFP FR fc) RNG m
                (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SP dlc dlen ltac:(subst SP; rewrite zw_u; reflexivity) eq_refl ltac:(unfold HIGHMEM_LO; lia) SPH SP16
                DIMG ltac:(lia) D8 DLN ltac:(lia) CSG CSV CDS CD ltac:(intros x Hx; apply MF; lia)
                ltac:(eapply rng_sub; [exact RLO | lia | lia]) DRNG RDS RIMG)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & R1_14 & FR1 & C32 & C24 & C16 & C8 & AG1 & G1).
     
    assert (AG1' : agree_out [(SP - 32, 32)] m M1).
    { intros x Hx. apply AG1. intros Hin. apply Hx. cbn [in_franges]. left. lia. }
    assert (D1 : disj_franges [(SP - 32, 32)] 0 AddrAUS.img_hi).
    { intros x Hx Hin. cbn [in_franges] in Hin. lia. }
    pose proof (IbRt6a.rt_cellsA_agree _ m M1 AG1' D1 RTC) as RTC1.
    assert (MI1 : Mem.mem_inv S6.s6a_segs M1).
    { eapply IbRt6a.mem_inv_agree; [exact AG1' | | exact MI]. intros x Hx. cbn [in_franges] in Hx. apply MF. lia. }
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegsAUS RNG _ _ FR (zw ZcC2EpiA.pcz_cw) (zw ZcC2EntA1.pcz_c2) fc m M1
              (seg_rom psegsAUS) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (zw dlc) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11. rewrite g14 in R1_14.
    rewrite h1 in C8. rewrite h8 in C16. rewrite h9 in C24.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31.
    exact (K M1 x15 MI1 RTC1 C32 C24 C16 C8 AG1 G1).
  Qed.

   
  Lemma cw_top_epi : wrap_epi ZcC2EpiA.pcz_cwr.
  Proof.
    unfold wrap_epi.
    intros Q RNG m FR fc gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      SPw dlc dl' v1 v8 v9 HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9 CDS C0 C8 C16 C24 WD RS RD RDS K.
    let eiw := eval vm_compute in (AddrAUS.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw + 4096 < AddrAUS.img_hi) by (vm_compute; reflexivity).
    assert (DD : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
    destruct (@ZcC2EpiA.cw_epi_a (OP.mkFP FR fc) RNG m
                (mkR (zw ZcC2EpiA.pcz_cwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                SPw dlc dl' v1 v8 v9 eq_refl eq_refl eq_refl HSP HSP2 SP16 DIMG D47 D8 DSEP DLN V1 V1E V8 V9
                CDS C0 C8 C16 C24 WD RS RD RDS)
      as (R1 & M1 & MS1 & R1_1 & R1_2 & R1_8 & R1_9 & R1_11 & FR1 & CD1 & AG1 & G1).
    eapply (ZcC2EntA4.zc_evtF_of_mstepsF_mkR' psegsAUS RNG _ _ FR (zw ZcC2EpiA.pcz_cwr) (zw v1) fc m M1
              (seg_rom psegsAUS) R1).
    { apply RF.rfull_mkR. }
    { exact MS1. }
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
      x31 ER1.
    subst R1.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19 & g20
          & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    destruct (BK.getr_mkR (zw ZcC2EpiA.pcz_cwr) (zw SPw) gp tp t0 t1 t2 (zw dlc) (zw (dlc / 2 ^ 3 + 2147450880))
                a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19 & h20
          & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
    rewrite g1 in R1_1. rewrite g2 in R1_2. rewrite g8 in R1_8. rewrite g9 in R1_9. rewrite g11 in R1_11.
    pose proof (FR1 3%bv eq_refl) as X3. rewrite g3, h3 in X3.
    pose proof (FR1 4%bv eq_refl) as X4. rewrite g4, h4 in X4.
    pose proof (FR1 5%bv eq_refl) as X5. rewrite g5, h5 in X5.
    pose proof (FR1 6%bv eq_refl) as X6. rewrite g6, h6 in X6.
    pose proof (FR1 7%bv eq_refl) as X7. rewrite g7, h7 in X7.
    pose proof (FR1 10%bv eq_refl) as X10. rewrite g10, h10 in X10.
    pose proof (FR1 12%bv eq_refl) as X12. rewrite g12, h12 in X12.
    pose proof (FR1 13%bv eq_refl) as X13. rewrite g13, h13 in X13.
    pose proof (FR1 14%bv eq_refl) as X14. rewrite g14, h14 in X14.
    pose proof (FR1 15%bv eq_refl) as X15. rewrite g15, h15 in X15.
    pose proof (FR1 16%bv eq_refl) as X16. rewrite g16, h16 in X16.
    pose proof (FR1 17%bv eq_refl) as X17. rewrite g17, h17 in X17.
    pose proof (FR1 18%bv eq_refl) as X18. rewrite g18, h18 in X18.
    pose proof (FR1 19%bv eq_refl) as X19. rewrite g19, h19 in X19.
    pose proof (FR1 20%bv eq_refl) as X20. rewrite g20, h20 in X20.
    pose proof (FR1 21%bv eq_refl) as X21. rewrite g21, h21 in X21.
    pose proof (FR1 22%bv eq_refl) as X22. rewrite g22, h22 in X22.
    pose proof (FR1 23%bv eq_refl) as X23. rewrite g23, h23 in X23.
    pose proof (FR1 24%bv eq_refl) as X24. rewrite g24, h24 in X24.
    pose proof (FR1 25%bv eq_refl) as X25. rewrite g25, h25 in X25.
    pose proof (FR1 26%bv eq_refl) as X26. rewrite g26, h26 in X26.
    pose proof (FR1 27%bv eq_refl) as X27. rewrite g27, h27 in X27.
    pose proof (FR1 28%bv eq_refl) as X28. rewrite g28, h28 in X28.
    pose proof (FR1 29%bv eq_refl) as X29. rewrite g29, h29 in X29.
    pose proof (FR1 30%bv eq_refl) as X30. rewrite g30, h30 in X30.
    pose proof (FR1 31%bv eq_refl) as X31. rewrite g31, h31 in X31.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
          g30 g31 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
          h28 h29 h30 h31 FR1 MS1.
    subst x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31.
    exact (K M1 _ CD1 AG1 G1).
  Qed.
End Wrap.
