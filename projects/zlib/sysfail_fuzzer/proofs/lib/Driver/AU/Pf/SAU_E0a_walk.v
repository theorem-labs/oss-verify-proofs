(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a CalleeR6a AMemsetW AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA A_u32 ASpPresSAU A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.




Definition e0a_wsSAU (SP : Z) : list (Z * Z) :=
  [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8); (AddrAUS.d_sc_dict, AddrAUS.d_sc_dict + 8);
   (AddrAUS.d_sc_out, AddrAUS.d_sc_out + 8); (AddrAUS.d_sc_in, AddrAUS.d_sc_in + 8);
   (AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48);
   (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A, SP); (shadow_of (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A), shadow_of SP);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAUS.d_fabsent)].

 
 
 
 
Lemma e0a_shSAU : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  shadow_of (S1 - 4096) = shadow_of S1 - 512 /\ shadow_of (S1 - 4112) = shadow_of S1 - 514
  /\ Z.of_nat (nshz (S1 - 4096) 4096) = 512 /\ Z.of_nat (nshz (S1 - 4112) 4112) = 514
  /\ Z.of_nat (nshz (S1 - 4112) 16) = 2
  /\ 2^40 <= shadow_of (S1 - 4112) /\ shadow_of S1 <= S1 - 4112.
Proof.
  intros S1 H1 H2 H3. unfold shadow_of, nshz, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  all: try (rewrite Z2Nat.id; [| Z.div_mod_to_equations; lia]).
  all: Z.div_mod_to_equations; lia.
Qed.

 
Lemma stk_mappedSAU : forall m lo hi, stk psegsAUS m lo hi -> AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m lo (hi - lo).
Proof.
  intros m lo hi (S0 & S1 & S2) HI x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Nodes.wa_unsigned_id in Hb. rewrite Hb. discriminate.
Qed.

 
Lemma rt_imem_slots_munchSAU : forall W m m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m -> munch W m m' ->
  disjoint_from W AddrAUS.a___asan_memcpy_1 8 -> disjoint_from W AddrAUS.d__ZN6__asanL11asan_initedE 2 ->
  disjoint_from W AddrAUS.d__ZN14__interception11real_memcpyE 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m'.
Proof.
  intros W m m' (R1 & R2 & R3) MU D1 D2 D3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  split; [| split].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD _ _ _ _ _ R1 MU D1).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD _ _ _ _ _ R2 MU D2).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD _ _ _ _ _ R3 MU D3).
Qed.

 
Lemma sys_asanA_munchSAU : forall W m m' RNG,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m RNG -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, SHB <= x < 2^40 -> outside W x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m' RNG.
Proof.
  intros W m m' RNG (Z0 & AW & WR) MU WM OUT. split; [| split; [| exact WR]].
  - unfold shz0, u8ro in *. eapply (bytes_at_munch psegsAUS); [exact Z0| exact MU|].
    intros i Hi. rewrite repeat_length in Hi. apply OUT.
    unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
    rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwbodyFS.asan_win_wmono _ _ _ _ AW WM).
Qed.



Definition memset_postSAU (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (lo SP dst c n : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
    /\ munch [(dst, dst + n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
    /\ rw_cells psegsAUS mem' dst [CB (Z.to_nat n) (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb c) (Z.to_nat n))]
    /\ stk_shz0 psegsAUS mem' SP 4096 /\ stk psegsAUS mem' lo SP.

Section CalleeSAU.
  Context {rc : runConstT}.

   
  Lemma asan_memset_runSAU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memset_run6aR.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst c n
      junk H0 Hn Hdn Hc DST SHZW RTC MI SPLO SPHI SZ0 MAPS SEP A0 A1 A2 RIMG RSTK RD RWIN.
    destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & _ & RM4) & (LG1 & LG2)).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPLO.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
    assert (BD : bv_unsigned a0 = dst) by (subst a0; apply unsigned_lit; lia).
    assert (BC : bv_unsigned a1 = c) by (subst a1; apply unsigned_lit; lia).
    assert (BN : bv_unsigned a2 = n) by (subst a2; apply unsigned_lit; lia).
    assert (STK : stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
    { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_mapped_stk; [exact MAPS | lia | lia]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.cell_ro_cells_C8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs mem _ _ RM4 ltac:(lia) ltac:(lia)) as REAL.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs in *.
    assert (K : ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 (bv_unsigned sp - 4096) mem)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrAUS.f___asan_memset) fc None mem (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs))).
    { destruct (Z.eq_dec n 0) as [N0 | NP].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset0_spec; rewrite ?BD, ?BN;
          first [ exact MI | exact STK | exact FG1 | exact FG2 | exact REAL | exact DST | exact N0 | exact RIMG | exact RD
                | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia | lia ].
      - destruct (SHZW ltac:(lia)) as (SHZ & AMR & NSZ & WIN).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_win mem dst n H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia) WIN)
          as (R2W & WR2).
        pose proof (RWIN ltac:(lia)) as RW. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in RW.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ junk
                  (64 * (dst / 64)) (64 * ((dst + n + 63) / 64))); rewrite ?BD, ?BN;
          first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
                | exact DST | exact R2W | exact WR2 | exact RIMG | exact RD | exact RW
                | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_app_blk; [lia | exact AMR]
                | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia | exact SHZ]
                | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; lia | lia ]. }
    destruct K as (ms2 & RUN & Q).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21.RegsEqv0.mstepsF_eqv0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs RNG _ _ RUN _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imsx_eqv0_self _)) as (ms2' & R2 & E2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK.MstepsGrows.msteps_mem_grows _ _ _ R2) as GROW.
    destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
    exists ms2. split; [exact RUN|].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.amemset_post in Q.
    destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW').
    cbn [ms_mem MS] in GROW.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memsetR_post.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
    split; [subst a0; reflexivity|].
    rewrite BD, BN in *. rewrite BC in RW'.
    split; [exact RW'|].
    split.
    { intros x Hx. apply MUB. cbn [outside].
      unfold stk_out, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx.
      repeat split; try exact I; intro; apply Hx; lia. }
    split.
    { unfold stk_shz0, shz0 in SZ0 |- *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
      apply (munch_weaken _ ([(bv_unsigned sp - 2224, bv_unsigned sp)] ++ (if Z.eq_dec n 0 then [] else [(dst, dst + n)]))) in MUB.
      2:{ unfold sub_fp. intros y Hy. destruct (Z.eq_dec n 0); cbn [app outside] in Hy |- *; intuition lia. }
      eapply u8ro_transport; [exact SZ0 | exact MUB |].
      rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
      destruct (Z.eq_dec n 0) as [N0 | NP]; cbn [app disjoint_from].
      - split; [|exact I]. Z.div_mod_to_equations; lia.
      - destruct (SHZW ltac:(lia)) as (_ & AMR & _). unfold amem_rng, SHB, HIGHMEM_LO in AMR.
        split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
    split; [exact GROW|].
    exact MI'.
  Qed.

  Lemma memset_specSAU : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (lo SP dst c n : Z) (junk : list byte),
    sp = Z_to_bv 64 SP -> stk psegsAUS mem lo SP -> AddrAUS.img_hi <= lo ->
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    rw_cells psegsAUS mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz psegsAUS mem dst n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mem dst n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mem -> mem_inv psegsAUS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAUS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG dst n ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG dst n) ->
    ExecF.evtF psegsAUS RNG (memset_postSAU ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem lo SP dst c n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f___asan_memset) fc None mem (seg_rom psegsAUS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      lo SP dst c n junk ESP STK LOI. intros D0 N0 DN C0 RW0 SZW RT0 MI0 HL S47 SZS MAPS. intros.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    eapply ExecF.evtF_mono.
    - change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      eapply (asan_memset_runSAU RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc mem dst c n junk);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; rewrite ?US; eassumption.
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      split.
      { intros x Hx. apply AG. unfold stk_out.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. cbn [outside] in Hx. lia. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [exact RW|]. split; [exact SZ|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imsx_stk_grow _ _ _ _ STK LOI GR).
  Qed.
End CalleeSAU.

Local Ltac dj := cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Local Ltac sfp := unfold sub_fp; cbn [outside]; intros ?x ?Hx; repeat split; try exact I; lia.

Section TrE0SAU.
  Context {rc : runConstT}.

   
   
   
  Lemma tr_E0aSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z)
      (w1 w2 w3 w4 : word) (junk : list byte) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysS) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
     
    ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A <= S1 -> S1 + 448 <= 2^47 -> S1 mod 16 = 0 ->
    stk psegsAUS m lo S1 -> stk_shz0 psegsAUS m S1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A ->
     
    rw_cells psegsAUS m (S1 + 224)
      [C8 (Z_to_bv 64 SAU_SCW_BASE); C8 (Z_to_bv 64 SAU_SCD_BASE); C8 (Z_to_bv 64 SAU_SCO_BASE); C8 (Z_to_bv 64 SAU_SCI_BASE)] ->
     
    rw_cells psegsAUS m AddrAUS.d_sc_win [C8 w1] -> rw_cells psegsAUS m AddrAUS.d_sc_dict [C8 w2] ->
    rw_cells psegsAUS m AddrAUS.d_sc_out [C8 w3] -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 w4] ->
    rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 junk] -> shz psegsAUS m AddrAUS.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m AddrAUS.d_ihdr 48 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG AddrAUS.d_ihdr 48 ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m RNG ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m -> mem_inv psegsAUS m ->
     
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (S1 - lo) -> rng RNG S1 344 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAUS m' AddrAUS.d_sc_win [C8 (Z_to_bv 64 0)] -> rw_cells psegsAUS m' AddrAUS.d_sc_dict [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAUS m' AddrAUS.d_sc_out [C8 (Z_to_bv 64 0)] -> rw_cells psegsAUS m' AddrAUS.d_sc_in [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAUS m' AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_reset s) ->
       munch (e0a_wsSAU S1) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo S1 -> stk_shz0 psegsAUS m' S1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A ->
       ExecF.evtF psegsAUS RNG Q
         (MS (lregs0SAU S1 GP SPE V FB (Z_to_bv 64 SAU_E0_FREE) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x20 x22 x24
                        y28 y29 y30 y31)
             F (Z_to_bv 64 SAU_E0_FREE) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (lregs0SAU S1 GP SPE V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31)
          F (Z_to_bv 64 SAU_E0) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31.
    intros ALO LOD S1B S16 STK SZS FRW C1 C2 C3 C4 CI SZI AWI WSI SC SAS RT IMS MI RIMG RSTK RFR K.
    assert (RD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.RESET_DEPTH_A = 4112) by reflexivity.
    rewrite RD in LOD, SZS. unfold stk_shz0 in SZS.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (HLO : HIGHMEM_LO + 4112 <= S1) by (unfold HIGHMEM_LO; lia).
    assert (ILO : AddrAUS.img_hi <= lo) by lia.
    pose proof (e0a_shSAU S1 HLO ltac:(lia) S16) as (SH1 & SH2 & NZ1 & NZ2 & NZ3 & SHL & SHU).
    assert (US : bv_unsigned (Z_to_bv 64 S1) = S1) by (apply unsigned_lit; lia).
    pose proof sau_sc_bases as (B1 & B2 & B3 & B4).
    unfold lregs0SAU in *. unfold SAU_E0, SAU_E0_FREE, SAU_SCW_BASE, SAU_SCD_BASE, SAU_SCO_BASE, SAU_SCI_BASE in *.
    pose proof (munch_refl [(AddrAUS.d_sc_win, AddrAUS.d_sc_win + 8); (AddrAUS.d_sc_dict, AddrAUS.d_sc_dict + 8);
                            (AddrAUS.d_sc_out, AddrAUS.d_sc_out + 8); (AddrAUS.d_sc_in, AddrAUS.d_sc_in + 8)] m) as MUs.
    pose proof (wmono_refl psegsAUS m) as WM.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
     
    assert (SZI1 : shz psegsAUS m1 AddrAUS.d_ihdr 48).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS _ m m1 AddrAUS.d_ihdr 48); [lia| lia| lia| | exact SZI| exact MUs].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia. }
    assert (AWI1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m1 AddrAUS.d_ihdr 48) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_uwbodyFS.asan_win_wmono _ _ _ _ AWI WM).
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|].
      intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (IM1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m1) by (eapply rt_imem_slots_munchSAU; [exact IMS| exact MUs| dj| dj| dj]).
    assert (SC1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m1 s).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_munchSAU; [exact SC| exact MUs|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END. dj. }
    assert (SA1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m1 RNG).
    { eapply sys_asanA_munchSAU; [exact SAS| exact MUs| exact WM|].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB in Hx; lia. }
    assert (SZS1 : shz0 psegsAUS m1 (S1 - 4096) 4096).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 (S1 - 4096) 4096); [lia| lia| lia| | | exact MUs].
      - intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia.
      - eapply (shz0_sub psegsAUS m (S1 - 4112) 4112); [lia| lia| lia| lia| lia| exact SZS]. }
    assert (SZT1 : shz0 psegsAUS m1 (S1 - 4112) 16).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m1 (S1 - 4112) 16); [lia| lia| lia| | | exact MUs].
      - intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia.
      - eapply (shz0_sub psegsAUS m (S1 - 4112) 4112); [lia| lia| lia| lia| lia| exact SZS]. }
    assert (MAP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (S1 - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped_sub; [exact (stk_mappedSAU _ _ _ STK ILO)| lia| lia]).
     
    eapply ExecF.evtF_cut.
    { eapply (memset_specSAU RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 lo S1
                AddrAUS.d_ihdr 0 48 junk).
      all: lazymatch goal with
           | |- _ = _ => reflexivity
           | |- stk _ _ _ _ => exact STK
           | |- rw_cells _ _ _ _ => exact CI
           | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZI1| exact AWI1]
           | |- 0 < _ -> _ => intros _; exact WSI
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RT1
           | |- mem_inv _ _ => exact MI
           | |- stk_shz0 _ _ _ _ => unfold stk_shz0; exact SZS1
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAP1
           | |- rng _ _ _ => first [ exact RIMG | eapply rng_sub; [exact RSTK| lia| lia] | eapply rng_sub; [exact RIMG| lia| lia] ]
           | |- ?G => first [ (unfold HIGHMEM_LO in *; lia) | (idtac "UNSOLVED-MS" G; fail 1) ]
           end. }
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & EMS & MU2 & WM2 & MI2 & RW2 & SZ2 & ST2).
    subst ms'.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia | reflexivity]) end.
     
    zstep.
     
    assert (SC2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m2 s).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_munchSAU; [exact SC1| exact MU2|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END. dj. }
    assert (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT1| exact MU2| exact WM2|].
      intros x Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (IM2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m2) by (eapply rt_imem_slots_munchSAU; [exact IM1| exact MU2| dj| dj| dj]).
    assert (SA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_asanA m2 RNG).
    { eapply sys_asanA_munchSAU; [exact SA1| exact MU2| exact WM2|].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB in Hx; lia. }
    assert (SZT2 : shz0 psegsAUS m2 (S1 - 4112) 16).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.shz0_munchA; [exact SZT1| exact MU2|]. dj. }
    assert (SZR2 : stk_shz0 psegsAUS m2 S1 4112).
    { unfold stk_shz0 in *. change (shz0 psegsAUS m2 (S1 - 4112) (16 + 4096)).
      apply (shz0_app psegsAUS m2 (S1 - 4112) 16 4096); [lia| lia| lia| | | lia| exact SZT2| ].
      - Z.div_mod_to_equations; lia.
      - Z.div_mod_to_equations; lia.
      - replace (S1 - 4112 + 16) with (S1 - 4096) by lia. exact SZ2. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.F_tramp_sysm_reset.tramp_sysm_resetSAU_spec rc) as TRS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt in TRS.
    eapply ExecF.evtF_cut.
    { eapply (TRS RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 s lo).
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre. rewrite US, RD.
        split; [exact SC2|]. split; [exact ST2|]. split; [lia|]. split; [exact MI2|].
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia|].
        unfold RATP_A. rewrite unsigned_lit by lia. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.sys_icpt_preA. rewrite US, RD.
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [exact S16|].
        split; [exact SZR2|]. split; [exact RT2|]. split; [exact IM2| exact SA2].
      - exact RIMG.
      - rewrite US. exact RSTK. }
    intros ms' (r & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & EMS
                & MU3 & WM3 & MI3 & ST3 & SZ3 & SC3).
    subst ms'.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia | reflexivity]) end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.stk_shadow_ivlA in MU3. rewrite US in MU3, ST3, SZ3. rewrite RD in MU3. cbn [app] in MU3.
     
    assert (MUa : munch (e0a_wsSAU S1) m m3).
    { unfold e0a_wsSAU. rewrite RD. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
      eapply munch_trans; [eapply munch_weaken; [| exact MUs]; sfp |].
      eapply munch_trans; [eapply munch_weaken; [| exact MU2]; sfp | eapply munch_weaken; [| exact MU3]; sfp]. }
    eapply K.
    all: lazymatch goal with
         | |- rw_cells _ _ AddrAUS.d_ihdr _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact RW2| exact MU3| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; dj]
         | |- rw_cells _ _ ?A _ =>
             lazymatch goal with H : rw_cells _ _ A _ |- _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD;
                 [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact H| exact MU2| dj] | exact MU3 | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; dj ]
             end
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells _ _ => exact SC3
         | |- munch _ _ _ => exact MUa
         | |- wmono _ _ _ => exact (wmono_trans psegsAUS _ _ _ (wmono_trans psegsAUS _ _ _ WM WM2) WM3)
         | |- mem_inv _ _ => exact MI3
         | |- stk _ _ _ _ => exact ST3
         | |- stk_shz0 _ _ _ _ => exact SZ3
         | |- ?G => idtac "UNSOLVED-K" G
         end.
  Qed.
End TrE0SAU.
