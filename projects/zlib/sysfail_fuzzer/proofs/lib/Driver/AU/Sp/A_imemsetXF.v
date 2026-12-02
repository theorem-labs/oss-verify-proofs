(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells Step Frame Arr MState CellBridge PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module IMSX_MG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK.MstepsGrows.
Module IMSX_RE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21.RegsEqv0.
Module IMSX_MS6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.
Module IMSX_IS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_memset.

Lemma imsx_eqv0_self : forall ms, IMSX_RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply IMSX_RE.regs_eqv0_refl|]. repeat split. Qed.

 
Lemma imsx_stk_grow : forall m m' lo hi,
  stk psegsAUS m lo hi -> AddrAUS.img_hi <= lo -> (forall x, m x <> None -> m' x <> None) -> stk psegsAUS m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) HI G. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (_ & b & Hb).
  rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
  assert (NN : m' (wa a) <> None) by (apply G; rewrite Hb; discriminate).
  split.
  - rewrite ref_wview_overlay by (rewrite wa_unsigned by lia; lia). exact NN.
  - rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia). destruct (m' (wa a)) as [b'|]; [eexists; reflexivity| contradiction].
Qed.



Definition imemsetA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word)
    (fc : bv 32) (mem : word -> option byte) (lo SP dst c : Z) (n : nat) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
    /\ munch [(dst, dst + Z.of_nat n); (SP - 4096, SP)] mem mem'
    /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
    /\ rw_cells psegsAUS mem' dst [CB n (repeat (Z_to_bv 8 (c mod 256)) n)]
    /\ stk_shz0 psegsAUS mem' SP 4096 /\ stk psegsAUS mem' lo SP.

Section ImemsetX.
  Context {rc : runConstT}.

  Lemma imemsetA_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (lo SP dst c : Z) (n : nat) (junk : list byte),
    sp = Z_to_bv 64 SP -> stk psegsAUS mem lo SP -> AddrAUS.img_hi <= lo ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 < Z.of_nat n -> 0 <= c < 2 ^ 64 ->
    rw_cells psegsAUS mem dst [CB n junk] ->
    shz psegsAUS mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mem dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mem ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mem -> mem_inv psegsAUS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAUS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + Z.of_nat n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG dst (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG dst (Z.of_nat n) ->
    evtF psegsAUS RNG (imemsetA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem lo SP dst c n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_memset) fc None mem (seg_rom psegsAUS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      lo SP dst c n junk ESP STK LOI D0 DN NP CR DST SZD AWD RT RTI MI HL S47 SZK MAPS SEPD A0 A1 A2 RIMG RSTK RD WD.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    destruct RT as ((_ & SB2) & _ & _ & _ & (LG1 & LG2)).
    destruct RTI as (RIC & INI & REALM).
    unfold HIGHMEM_LO in HL.
    assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
    assert (BC : bv_unsigned a1 = c) by (subst a1; apply MState.unsigned_lit; lia).
    assert (BN : bv_unsigned a2 = Z.of_nat n) by (subst a2; apply MState.unsigned_lit; lia).
    assert (STK2 : Frame.stk asegs mem (SP - 4096) SP).
    { replace SP with (SP - 4096 + 4096) at 2 by lia. apply IMSX_MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
    assert (DST2 : Step.rw_cells asegs mem dst [CB (Z.to_nat (Z.of_nat n)) junk]) by (rewrite Nat2Z.id; exact DST).
    destruct AWD as (AMD & NSZ & WIND).
    destruct (IMSX_MS6.am_win mem dst (Z.of_nat n) D0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND)
      as (R2W & WR2).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in WD.
    change psegsAUS with asegs.
    eapply evtF_cut with
      (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               FR (Z_to_bv 64 AddrAUS.f____interceptor_memset) fc None mem (seg_rom asegs)).
    { zstep. apply evtF_done. reflexivity. }
    intros ms' ->.
    assert (K : evtF asegs RNG
        (IMSX_IS.memset_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 (SP - 4096) mem)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrAUS.f____interceptor_memset) fc None mem (seg_rom asegs))).
    { eapply (IMSX_IS.memset_i_spec RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc mem (SP - 4096) junk (64 * (dst / 64)) (64 * ((dst + Z.of_nat n + 63) / 64)));
        rewrite ?BD, ?BC, ?BN, ?US.
      all: first [ exact MI | exact STK2 | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
                 | exact DST2 | exact R2W | exact WR2 | exact RIMG | exact RD | exact WD
                 | (replace (SP - (SP - 4096)) with 4096 by lia; exact RSTK)
                 | (apply IMSX_MS6.am_app_blk; [lia | exact AMD])
                 | (apply IMSX_MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SZD])
                 | (unfold KHIGH; lia) | lia ]. }
    destruct K as (ms2 & RUN & Q).
    destruct (IMSX_RE.mstepsF_eqv0 asegs RNG _ _ RUN _ (imsx_eqv0_self _)) as (ms2' & R2 & E2).
    pose proof (IMSX_MG.msteps_mem_grows _ _ _ R2) as GROW.
    destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
    exists ms2. split; [exact RUN|].
    unfold IMSX_IS.memset_i_post in Q.
    destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW').
    cbn [ms_mem MS] in GROW.
    rewrite BD, BN, US in MUB. rewrite BD, BC, BN, !Nat2Z.id in RW'.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [subst a0; reflexivity|].
    apply (Frame.munch_weaken _ [(SP - 4096, SP); (dst, dst + Z.of_nat n)]) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. cbn [Frame.outside] in Hy |- *. intuition lia. }
    split.
    { apply (Frame.munch_weaken _ [(dst, dst + Z.of_nat n); (SP - 4096, SP)]) in MUB; [exact MUB|].
      unfold Frame.sub_fp. intros y Hy. cbn [Frame.outside] in Hy |- *. intuition lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact RW'|].
    split.
    { unfold stk_shz0, shz0 in SZK |- *.
      eapply Arr.u8ro_transport; [exact SZK | exact MUB |].
      rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      cbn [Frame.disjoint_from].
      unfold amem_rng, SHB, HIGHMEM_LO in AMD.
      split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
    exact (imsx_stk_grow _ _ _ _ STK LOI GROW).
  Qed.

End ImemsetX.
