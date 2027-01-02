(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a CalleeR6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA TrampSysStmt2SA F_tramp_sysm_reset SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA A_hclearA A_aefXF A_u32 ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeListSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AFpZoneSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_S09_E.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


 
Definition SA_E0_BODY : Z := (addr! (AddrAS.f_target_run + 0x15bc)).



Definition e0a_wsSA (SP : Z) : list (Z * Z) :=
  [(AddrAS.d_sc_win, AddrAS.d_sc_win + 8); (AddrAS.d_sc_dict, AddrAS.d_sc_dict + 8);
   (AddrAS.d_sc_out, AddrAS.d_sc_out + 8); (AddrAS.d_sc_in, AddrAS.d_sc_in + 8);
   (AddrAS.d_ihdr, AddrAS.d_ihdr + 48);
   (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A, SP); (shadow_of (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A), shadow_of SP);
   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent)].

 
 
 
 
Lemma e0a_shSA : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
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

 
Lemma stk_mappedSA : forall m lo hi, stk psegsAS m lo hi -> AddrAS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m lo (hi - lo).
Proof.
  intros m lo hi (S0 & S1 & S2) HI x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  rewrite ref_mrd_overlay in Hb by (rewrite wa_unsigned by lia; lia).
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Nodes.wa_unsigned_id in Hb. rewrite Hb. discriminate.
Qed.

 
Lemma rt_imem_slots_munchSA : forall W m m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m -> munch W m m' ->
  disjoint_from W AddrAS.a___asan_memcpy_1 8 -> disjoint_from W AddrAS.d__ZN6__asanL11asan_initedE 2 ->
  disjoint_from W AddrAS.d__ZN14__interception11real_memcpyE 16 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m'.
Proof.
  intros W m m' (R1 & R2 & R3) MU D1 D2 D3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in *.
  split; [| split].
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD _ _ _ _ _ R1 MU D1).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD _ _ _ _ _ R2 MU D2).
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD _ _ _ _ _ R3 MU D3).
Qed.

 
Lemma sys_asanA_munchSA : forall W m m' RNG,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG -> munch W m m' -> wmono psegsAS m m' ->
  (forall x, SHB <= x < 2^40 -> outside W x) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m' RNG.
Proof.
  intros W m m' RNG (Z0 & AW & WR) MU WM OUT. split; [| split; [| exact WR]].
  - unfold shz0, u8ro in *. eapply (bytes_at_munch psegsAS); [exact Z0| exact MU|].
    intros i Hi. rewrite repeat_length in Hi. apply OUT.
    unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
    rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
  - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefXF.asan_win_wmonoX _ _ _ _ AW WM).
Qed.



Definition memset_postSA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (lo SP dst c n : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAS)
    /\ munch [(dst, dst + n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegsAS mem mem' /\ mem_inv psegsAS mem'
    /\ rw_cells psegsAS mem' dst [CB (Z.to_nat n) (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb c) (Z.to_nat n))]
    /\ stk_shz0 psegsAS mem' SP 4096 /\ stk psegsAS mem' lo SP.

Section CalleeSA.
  Context {rc : runConstT}.

  Lemma memset_specSA : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (lo SP dst c n : Z) (junk : list byte),
    sp = Z_to_bv 64 SP -> stk psegsAS mem lo SP -> AddrAS.img_hi <= lo ->
    0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    rw_cells psegsAS mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz psegsAS mem dst n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mem dst n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mem -> mem_inv psegsAS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG dst n ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG dst n) ->
    ExecF.evtF psegsAS RNG (memset_postSA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem lo SP dst c n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAS.f___asan_memset) fc None mem (seg_rom psegsAS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      lo SP dst c n junk ESP STK LOI. intros D0 N0 DN C0 RW0 SZW RT0 MI0 HL S47 SZS MAPS. intros.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    eapply ExecF.evtF_mono.
    - change psegsAS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc mem dst c n junk);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; rewrite ?US; eassumption.
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.agree_out_munch _ _ _ AG) as MU3. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.fr_ivs stk_out] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. exact MU3. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [exact RW|]. split; [exact SZ|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefXF.stk_grow _ _ _ _ STK LOI GR).
  Qed.
End CalleeSA.

Local Ltac dj := cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
Local Ltac sfp := unfold sub_fp; cbn [outside]; intros ?x ?Hx; repeat split; try exact I; lia.

Section TrE0SA.
  Context {rc : runConstT}.

   
   
   
  Lemma tr_E0aSA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z)
      (w1 w2 w3 w4 : word) (junk : list byte) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysS) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
     
    ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A <= S1 -> S1 + 512 <= 2^47 -> S1 mod 16 = 0 ->
    stk psegsAS m lo S1 -> stk_shz0 psegsAS m S1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A ->
     
    rw_cells psegsAS m (S1 + 272)
      [C8 (Z_to_bv 64 SA_SCW_BASE); C8 (Z_to_bv 64 SA_SCD_BASE); C8 (Z_to_bv 64 SA_SCO_BASE); C8 (Z_to_bv 64 SA_SCI_BASE)] ->
     
    rw_cells psegsAS m AddrAS.d_sc_win [C8 w1] -> rw_cells psegsAS m AddrAS.d_sc_dict [C8 w2] ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 w3] -> rw_cells psegsAS m AddrAS.d_sc_in [C8 w4] ->
    rw_cells psegsAS m AddrAS.d_ihdr [CB 48 junk] -> shz psegsAS m AddrAS.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m AddrAS.d_ihdr 48 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG AddrAS.d_ihdr 48 ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m s -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m -> mem_inv psegsAS m ->
     
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG lo (S1 - lo) -> rng RNG S1 408 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAS m' AddrAS.d_sc_win [C8 (Z_to_bv 64 0)] -> rw_cells psegsAS m' AddrAS.d_sc_dict [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' AddrAS.d_sc_out [C8 (Z_to_bv 64 0)] -> rw_cells psegsAS m' AddrAS.d_sc_in [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsAS m' AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_reset s) ->
       munch (e0a_wsSA S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo S1 -> stk_shz0 psegsAS m' S1 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A ->
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_E0_FREE) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 x19 x20 x21
                      y28 y29 y30 y31)
             F (Z_to_bv 64 SA_E0_FREE) fc None m' (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 SA_E0) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros ALO LOD S1B S16 STK SZS FRW C1 C2 C3 C4 CI SZI AWI WSI SC SAS RT IMS MI RIMG RSTK RFR K.
    assert (RD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A = 4112) by reflexivity.
    rewrite RD in LOD, SZS. unfold stk_shz0 in SZS.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (HLO : HIGHMEM_LO + 4112 <= S1) by (unfold HIGHMEM_LO; lia).
    assert (ILO : AddrAS.img_hi <= lo) by lia.
    pose proof (e0a_shSA S1 HLO ltac:(lia) S16) as (SH1 & SH2 & NZ1 & NZ2 & NZ3 & SHL & SHU).
    assert (US : bv_unsigned (Z_to_bv 64 S1) = S1) by (apply unsigned_lit; lia).
    pose proof sa_sc_bases as (B1 & B2 & B3 & B4).
    unfold lregs0S in *. unfold SA_E0, SA_E0_FREE, SA_SCW_BASE, SA_SCD_BASE, SA_SCO_BASE, SA_SCI_BASE in *.
    pose proof (munch_refl [(AddrAS.d_sc_win, AddrAS.d_sc_win + 8); (AddrAS.d_sc_dict, AddrAS.d_sc_dict + 8);
                            (AddrAS.d_sc_out, AddrAS.d_sc_out + 8); (AddrAS.d_sc_in, AddrAS.d_sc_in + 8)] m) as MUs.
    pose proof (wmono_refl psegsAS m) as WM.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [ is_var mx; rename mx into m1 | set (m1 := mx) in *; clearbody m1 ] end.
     
    assert (SZI1 : shz psegsAS m1 AddrAS.d_ihdr 48).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.shz_munch psegsAS _ m m1 AddrAS.d_ihdr 48); [lia| lia| lia| | exact SZI| exact MUs].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia. }
    assert (AWI1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m1 AddrAS.d_ihdr 48) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_aefXF.asan_win_wmonoX _ _ _ _ AWI WM).
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m1).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (IM1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m1) by (eapply rt_imem_slots_munchSA; [exact IMS| exact MUs| dj| dj| dj]).
    assert (SC1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m1 s).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_munchSA; [exact SC| exact MUs|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END. dj. }
    assert (SA1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m1 RNG).
    { eapply sys_asanA_munchSA; [exact SAS| exact MUs| exact WM|].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB in Hx; lia. }
    assert (SZS1 : shz0 psegsAS m1 (S1 - 4096) 4096).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.shz0_munch psegsAS _ m m1 (S1 - 4096) 4096); [lia| lia| lia| | | exact MUs].
      - intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia.
      - eapply (shz0_sub psegsAS m (S1 - 4112) 4112); [lia| lia| lia| lia| lia| exact SZS]. }
    assert (SZT1 : shz0 psegsAS m1 (S1 - 4112) 16).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_u32.shz0_munch psegsAS _ m m1 (S1 - 4112) 16); [lia| lia| lia| | | exact MUs].
      - intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB, HIGHMEM_LO in Hx; lia.
      - eapply (shz0_sub psegsAS m (S1 - 4112) 4112); [lia| lia| lia| lia| lia| exact SZS]. }
    assert (MAP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (S1 - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped_sub; [exact (stk_mappedSA _ _ _ STK ILO)| lia| lia]).
     
    eapply ExecF.evtF_cut.
    { eapply (memset_specSA RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 lo S1
                AddrAS.d_ihdr 0 48 junk).
      all: lazymatch goal with
           | |- _ = _ => reflexivity
           | |- stk _ _ _ _ => exact STK
           | |- rw_cells _ _ _ _ => exact CI
           | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZI1| exact AWI1]
           | |- 0 < _ -> _ => intros _; exact WSI
           | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT1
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
     
    assert (SC2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m2 s).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_munchSA; [exact SC1| exact MU2|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END. dj. }
    assert (RT2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m2).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT1| exact MU2| exact WM2|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. cbn [outside]. repeat split; try exact I; lia. }
    assert (IM2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m2) by (eapply rt_imem_slots_munchSA; [exact IM1| exact MU2| dj| dj| dj]).
    assert (SA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m2 RNG).
    { eapply sys_asanA_munchSA; [exact SA1| exact MU2| exact WM2|].
      intros x Hx. cbn [outside]. repeat split; try exact I; unfold SHB in Hx; lia. }
    assert (SZT2 : shz0 psegsAS m2 (S1 - 4112) 16).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.shz0_munchA; [exact SZT1| exact MU2|]. dj. }
    assert (SZR2 : stk_shz0 psegsAS m2 S1 4112).
    { unfold stk_shz0 in *. change (shz0 psegsAS m2 (S1 - 4112) (16 + 4096)).
      apply (shz0_app psegsAS m2 (S1 - 4112) 16 4096); [lia| lia| lia| | | lia| exact SZT2| ].
      - Z.div_mod_to_equations; lia.
      - Z.div_mod_to_equations; lia.
      - replace (S1 - 4112 + 16) with (S1 - 4096) by lia. exact SZ2. }
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.F_tramp_sysm_reset.tramp_sysm_resetSA_spec rc) as TRS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.tramp_sysm_resetSA_stmt in TRS.
    eapply ExecF.evtF_cut.
    { eapply (TRS RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m2 s lo).
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.sys_pre. rewrite US, RD.
        split; [exact SC2|]. split; [exact ST2|]. split; [lia|]. split; [exact MI2|].
        split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia|].
        unfold RATP_A. rewrite unsigned_lit by lia. lia.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_icpt_preA. rewrite US, RD.
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [exact S16|].
        split; [exact SZR2|]. split; [exact RT2|]. split; [exact IM2| exact SA2].
      - exact RIMG.
      - rewrite US. exact RSTK. }
    intros ms' (r & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & EMS
                & MU3 & WM3 & MI3 & ST3 & SZ3 & SC3).
    subst ms'.
    lazymatch goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia | reflexivity]) end.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.stk_shadow_ivlA in MU3. rewrite US in MU3, ST3, SZ3. rewrite RD in MU3. cbn [app] in MU3.
     
    assert (MUa : munch (e0a_wsSA S1) m m3).
    { unfold e0a_wsSA. rewrite RD. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
      eapply munch_trans; [eapply munch_weaken; [| exact MUs]; sfp |].
      eapply munch_trans; [eapply munch_weaken; [| exact MU2]; sfp | eapply munch_weaken; [| exact MU3]; sfp]. }
    eapply K.
    all: lazymatch goal with
         | |- rw_cells _ _ AddrAS.d_ihdr _ =>
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD; [exact RW2| exact MU3| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; dj]
         | |- rw_cells _ _ ?A _ =>
             lazymatch goal with H : rw_cells _ _ A _ |- _ =>
               eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD;
                 [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.rw_cells_munchD; [exact H| exact MU2| dj] | exact MU3 | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; dj ]
             end
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells _ _ => exact SC3
         | |- munch _ _ _ => exact MUa
         | |- wmono _ _ _ => exact (wmono_trans psegsAS _ _ _ (wmono_trans psegsAS _ _ _ WM WM2) WM3)
         | |- mem_inv _ _ => exact MI3
         | |- stk _ _ _ _ => exact ST3
         | |- stk_shz0 _ _ _ _ => exact SZ3
         | |- ?G => idtac "UNSOLVED-K" G
         end.
  Qed.

   
   
   
  Lemma tr_E0_headSA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrAS.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegsAS m V v -> vmc_wf v -> rng RNG V VSIZE ->
    0 <= S1 -> S1 + 512 <= 2^64 -> rng RNG S1 408 ->
    rw_cells psegsAS m (S1 + 200) [C8 (Z_to_bv 64 CL)] -> rw_cells psegsAS m (S1 + 328) [C8 (Z_to_bv 64 (V + 176))] ->
    (mv_arena v = 0 ->
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 CL)
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SA_S0) fc None m (seg_rom psegsAS))) ->
    (mv_arena v <> 0 ->
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x19 x20
                      (Z_to_bv 64 CL) x28 x29 x30 x31)
             F (Z_to_bv 64 SA_E0_BODY) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 SA_E0_FREE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VI VB V0 WF RV S10 S1B RS SCL SVA KZ KN. unfold lregs0S in *. unfold VSIZE in *.
    pose proof (wf_arena v WF) as RA. unfold zu64 in RA.
    unfold SA_E0_FREE, SA_S0, SA_E0_BODY in *. vat_open V0.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
    - brF_t Br. clear Br. rewrite E0 in *. apply KZ. reflexivity.
    - brF_f Br. clear Br. apply (KN N0).
  Qed.

   
   
   
  Lemma tr_E0_bodySA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB A next t : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    AddrAS.img_hi <= A -> A + 16 <= 2^47 -> rw_cells psegsAS m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] ->
    rng RNG A 16 -> u8ro psegsAS m (shadow_of A) [Z_to_bv 8 0] -> rng RNG (shadow_of A) 1 ->
    (forall y11 : word,
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_FREE_RA) x5 x6 x7 (Z_to_bv 64 A) y11 x12 x13 x14 x15 x16
                      x17 (Z_to_bv 64 next) x20 x21 x28 x29 x30 x31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 SA_E0_BODY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AI AB' CA RA SZA RSA K. unfold lregs0S in *.
    unfold SA_E0_BODY, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_FREE_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_SYM in *.
    assert (SH0 : 0 <= Z.shiftr A 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (RD : ov_read_bytes psegsAS m (wa (Z.shiftr A 3 + SHB)) 1 = Some [Z_to_bv 8 0]).
    { eapply (u8ro_read psegsAS m (shadow_of A) [Z_to_bv 8 0] 0); [exact SZA| reflexivity| lia|].
      unfold shadow_of. rewrite Z.add_0_r. reflexivity. }
    unfold shadow_of in RSA.
     
    zstep. zstep. zstep. zstep.
    brF_f Br. clear Br.
     
    zstep. zstep.
    apply K.
  Qed.

   
   
   
  Lemma tr_E0_tailSA : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB next : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word),
    0 <= next < 2^64 ->
    (next = 0 ->
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x20 x21
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SA_S0) fc None m (seg_rom psegsAS))) ->
    (next <> 0 ->
       ExecF.evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x20 x21
                      x28 x29 x30 x31)
             F (Z_to_bv 64 SA_E0_BODY) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x20 x21 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_FREE_RA) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR KZ KN. unfold lregs0S in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.SA_TR_FREE_RA, SA_S0, SA_E0_BODY in *.
     
    zstep. zstep.
    destruct (Z.eq_dec next 0) as [E0|N0].
    - brF_f Br. clear Br. subst next. apply KZ. reflexivity.
    - brF_t Br. clear Br. apply (KN N0).
  Qed.
End TrE0SA.

 
 
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StdioFilesA ArmStmtSA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface Stdio_kit StdioFiles F_syscalls.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ASpKitSA ASpKitFSA ASpCloseSA ASpKitBSA.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslRun.
Import -(notations) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.StdioFilesA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.SASpInv.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitFSA.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitBSA.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Local Ltac zc := apply Z.leb_le; vm_compute; reflexivity.
 
Local Ltac csz := cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].



Lemma e0a_ws_apartSA : forall S1 A k,
  (A + k <= AddrAS.d_ihdr \/ AddrAS.d_sc_win + 8 <= A) ->
  (A + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent <= A) ->
  (A + k <= S1 - 4112 \/ S1 <= A) ->
  (A + k <= shadow_of (S1 - 4112) \/ shadow_of S1 <= A) ->
  disjoint_from (e0a_wsSA S1) A k.
Proof.
  intros S1 A k H1 H2 H3 H4. unfold e0a_wsSA. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A with 4112.
  cbn [disjoint_from]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *. repeat split; lia.
Qed.

 
Lemma e0a_ws_aboveSA : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, S1 <= A -> disjoint_from (e0a_wsSA S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA.
  pose proof (e0a_shSA S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, HIGHMEM_LO in *; lia.
Qed.

 
Lemma e0a_ws_imgSA : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, A + k <= AddrAS.img_hi ->
  (A + k <= AddrAS.d_ihdr \/ AddrAS.d_sc_win + 8 <= A) ->
  (A + k <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent <= A) ->
  disjoint_from (e0a_wsSA S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA G1 G2.
  pose proof (e0a_shSA S1 H1 H2 H3) as (_ & _ & _ & _ & _ & SL & _).
  apply e0a_ws_apartSA; [exact G1| exact G2| unfold HIGHMEM_LO in *; lia| lia].
Qed.

 
Lemma e0a_ws_bandSA : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, AddrAS.img_hi <= A -> A + k <= shadow_of (S1 - 4112) -> disjoint_from (e0a_wsSA S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA HB.
  pose proof (e0a_shSA S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia.
Qed.

 
Lemma e0a_ws_midSA : forall S1, HIGHMEM_LO + 4112 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
  forall A k, shadow_of S1 <= A -> A + k <= S1 - 4112 -> disjoint_from (e0a_wsSA S1) A k.
Proof.
  intros S1 H1 H2 H3 A k HA HB.
  pose proof (e0a_shSA S1 H1 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
  apply e0a_ws_apartSA; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia.
Qed.

 
Lemma arena_chain_munchSA : forall W (m m' : mem) head ar (LA : list ablk3),
  VmRepA.arena_chain psegsAS m head ar LA -> munch W m m' -> wmono psegsAS m m' ->
  (forall b, In b LA -> disjoint_from W (ab3_addr b) (ab3_size b)) ->
  VmRepA.arena_chain psegsAS m' head ar LA.
Proof.
  intros W m m' head ar LA CH MU WM. revert head LA CH.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH DJ; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  exists next. split.
  - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
    pose proof (DJ (b', A, sz) (or_introl eq_refl)) as D. cbn in D.
    eapply disjoint_from_sub; [exact D| lia| cbn; lia].
  - apply IH; [exact CH'|]. intros b0 Hb0. apply DJ. right. exact Hb0.
Qed.

Section E0aProofSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis LR_EMPTY : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [].
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

   
  Lemma e0a_ws_blkSA : forall S1, ATOP + 8208 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
    forall A k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk A (A + k) -> disjoint_from (e0a_wsSA S1) A k.
  Proof.
    intros S1 H1 H2 H3 A k HB. pose proof (@ATOP_lo rc) as AL.
    assert (H0 : HIGHMEM_LO + 4112 <= S1) by (unfold HIGHMEM_LO; lia).
    pose proof (e0a_shSA S1 H0 H2 H3) as (_ & E2 & _ & _ & _ & SL & SU).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HB.
    destruct HB as [(B1 & B2)|(B1 & B2)].
    - apply (e0a_ws_bandSA S1 H0 H2 H3); lia.
    - apply (e0a_ws_midSA S1 H0 H2 H3); [| lia].
      rewrite shadow_of_div. pose proof (div8_bounds S1). unfold SHB. lia.
  Qed.

   
  Lemma sys_asan_ofSA : forall (m : mem) (RNG : footprint),
    glob_shzSA m -> rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG.
  Proof.
    intros m RNG G R4. pose proof G as (_ & _ & SHWD).
    assert (SZS : ShadowA.shz0 psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)) by (destruct G as (_ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GSYS & _) & _); exact GSYS).
    split; [exact SZS|]. split.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, amem_rng, SHB; lia|]. split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia|].
      exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB AddrAS.d_fabsent), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END AddrAS.d_fabsent + 40).
      split; [reflexivity|]. split; [reflexivity|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END.
      split; [lia|]. split; [lia|].
      eapply (shw_sub psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)); [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia.
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng. eapply rng_sub; [exact R4| zc| zc].
  Qed.

   
  Lemma rt_imem_of_aheapSA : forall L RNG st LB (m : mem), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m.
  Proof.
    intros L RNG st LB m H. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as AC.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.artcells in AC.
    destruct AC as (_ & _ & G3 & G4 & _ & _ & G7 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots. split; [exact G3|]. split; [exact G7| exact G4].
  Qed.

   
  Lemma aheap_e0aSA : forall L RNG st LB (m m' : mem) S1,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> munch (e0a_wsSA S1) m m' -> wmono psegsAS m m' ->
    ATOP + 8208 <= S1 -> S1 <= 2^47 -> S1 mod 16 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m'.
  Proof.
    intros L RNG st LB m m' S1 HP MU WM H1 H2 H3.
    destruct ACI_DSLC as (iv & Hiv & I1 & I2). unfold A_DSLC_LO, A_DSLC_HI in I1, I2.
    assert (IMG : forall l h, AddrAS.d_fa_n <= l -> h <= AddrAS.d_environ ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) LB (ATOP + 4096) l (h - l)).
    { intros l h L1 L2. left. right. left. exists iv. split; [exact Hiv| lia]. }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    unfold e0a_wsSA. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A with 4112.
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; apply IMG; lia|].
    apply Forall_cons; [cbn [fst snd]; left; left; lia|].
    apply Forall_cons.
    { cbn [fst snd]. right. right. left. rewrite !shadow_of_div. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB.
      clear - H1 H2 H3. Z.div_mod_to_equations. lia. }
    apply Forall_cons; [cbn [fst snd]; apply IMG; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END; lia| apply Forall_nil].
  Qed.

   
  Lemma e0a_ctx_factsSA : forall F K SPE, spctx_okSA F K SPE ->
    HIGHMEM_LO + 4112 <= ac_sp F /\ 2^44 <= ac_sp F /\ ac_sp F + 512 <= 2^47 /\ ac_sp F mod 16 = 0
    /\ ATOP + 8208 <= ac_sp F.
  Proof.
    intros F K SPE SP. close_ctxSA F K SPE SP. unfold ARM_STACK_A in ALS.
    split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [lia|].
    split; [clear - Q1; Z.div_mod_to_equations; lia| lia].
  Qed.

   
  Local Ltac e0a_ctx F K SPE SP :=
    close_ctxSA F K SPE SP; unfold ARM_STACK_A in *;
    destruct (e0a_ctx_factsSA F K SPE SP) as (HLO & S1L & S47' & S16' & SAT);
    assert (RD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A = 4112) by reflexivity;
    pose proof (e0a_shSA (ac_sp F) HLO ltac:(lia) S16') as (SH1 & SH2 & NZ1 & NZ2 & NZ3 & SHL & SHU);
    pose proof (e0a_ws_imgSA (ac_sp F) HLO ltac:(lia) S16') as DIMG;
    pose proof (e0a_ws_aboveSA (ac_sp F) HLO ltac:(lia) S16') as DABV;
    pose proof (e0a_ws_bandSA (ac_sp F) HLO ltac:(lia) S16') as DBND;
    pose proof (e0a_ws_midSA (ac_sp F) HLO ltac:(lia) S16') as DMID;
    pose proof (e0a_ws_blkSA (ac_sp F) SAT ltac:(lia) S16') as DBLK;
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in DIMG.

   
  Lemma spriv_e0aSA : forall F K SPE k s sv (m m' : mem),
    spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> munch (e0a_wsSA (ac_sp F)) m m' -> wmono psegsAS m m' ->
    sprivSA F SPE k s sv m'.
  Proof.
    intros F K SPE k s sv m m' SP SPR MU WM.
    e0a_ctx F K SPE SP.
    eapply (sprivSA_frame F SPE k s sv m m' _ SPR MU WM).
    - apply DABV. lia.
    - apply DBLK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, SA_V_OFF. lia.
    - rewrite fk_fsize_trSA. apply DBLK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, SA_V_OFF, SA_V_SIZE. lia.
    - apply DMID; [lia|].
      rewrite nshz_val by lia. rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F)).
      pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)). unfold SHB, HIGHMEM_LO in *. lia.
    - apply DBND.
      + rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). unfold SHB. lia.
      + rewrite !shadow_of_div. pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F - 4112)).
        unfold SA_TR_SH_V. lia.
    - apply DBND.
      + rewrite shadow_of_div. pose proof (div8_bounds (ac_fr F)). unfold SA_TR_SH_TL, SHB. lia.
      + let n := eval vm_compute in (Z.of_nat (cells_size sa_tr_sh_tl_cells)) in
          change (Z.of_nat (cells_size sa_tr_sh_tl_cells)) with n.
        rewrite !shadow_of_div. pose proof (div8_bounds (ac_fr F)). pose proof (div8_bounds (ac_sp F - 4112)).
        unfold SA_TR_SH_TL. lia.
  Qed.

   
  Lemma pres_e0aSA : forall F K SPE RNG st (LA LBL : list ablk3) (m m' : mem),
    spctx_okSA F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    munch (e0a_wsSA (ac_sp F)) m m' -> wmono psegsAS m m' ->
    presFA AI F (winFSA F SPE) m m'.
  Proof.
    intros F K SPE RNG st LA LBL m m' SP HP MU WM.
    e0a_ctx F K SPE SP.
    set (W := e0a_wsSA (ac_sp F)) in *. clearbody W.
    intros a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
    unfold aclientA, alib_w, A_DSLC_LO, A_DSLC_HI in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NV)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - eapply disjoint_outside'; [apply (DABV a 1); lia| lia].
    - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      destruct (blkA_range AI _ _ _ F LA LBL m b HP HbL) as (BK & _ & _).
      eapply disjoint_outside'; [exact (DBLK _ _ BK)| lia].
    - pose proof (FKA b Hb) as BK. eapply disjoint_outside'; [exact (DBLK _ _ BK)| lia].
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      eapply disjoint_outside'; [apply (DIMG a 1); lia| lia].
    - destruct Ha' as [H1|(b & Hb & Hr)].
      + eapply disjoint_outside'; [apply (DMID (shadow_of a') 1)| lia].
        * rewrite !shadow_of_div. pose proof (Z.div_le_mono (ac_sp F) a' 8 ltac:(lia) ltac:(lia)). lia.
        * rewrite !shadow_of_div. pose proof (div8_bounds a'). unfold SHB, HIGHMEM_LO in *. lia.
      + pose proof (FKA b Hb) as BK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
        eapply disjoint_outside'; [apply (DBND (shadow_of a') 1)| lia].
        * rewrite shadow_of_div. pose proof (div8_bounds a'). unfold SHB. lia.
        * rewrite !shadow_of_div. pose proof (div8_bounds a'). pose proof (div8_bounds (ac_sp F - 4112)). lia.
  Qed.

  

  Lemma base_e0aSA : forall F K SPE RNG (d : DS) st (m m' : mem) (LA LBL : list ablk3),
    spctx_okSA F K SPE ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m ->
    BaseSA F RNG d st m ->
    munch (e0a_wsSA (ac_sp F)) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) (ac_sp F) -> stk_shz0 psegsAS m' (ac_sp F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_reset (zt_sys (d_t d))) ->
    BaseSA F RNG (sd_t d (zt_end (d_t d))) st m'.
  Proof.
    intros F K SPE RNG d st m m' LA LBL SP HP BASE MU WM MI' ST' SZ' SC'.
    e0a_ctx F K SPE SP.
    destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB & PENV
                      & SYSC & SBUF).
    set (W := e0a_wsSA (ac_sp F)) in *. clearbody W.
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP ltac:(apply in_or_app; left; exact INB)) as (BKB & _ & _).
    pose proof (DBLK _ _ BKB) as DBUF.
    pose proof (Zle_0_nat (length (d_prog d))) as LP0. pose proof (Zle_0_nat (length (d_cfg d))) as LC0.
    assert (AEF' : VmRepA.aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d).
    { destruct AEF as (AE1 & AE2 & AE3 & (rest & LRS & AE4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact AE1| exact MU| csz; apply DIMG; lia]|].
      split; [eapply rw_cells_munchD; [exact AE2| exact MU| csz; apply DIMG; lia]|].
      split; [eapply rw_cells_munchD; [exact AE3| exact MU| csz; apply DIMG; lia]|].
      exists rest. split; [exact LRS|]. eapply rw_cells_munchD; [exact AE4| exact MU|].
      match goal with |- disjoint_from _ _ ?n => replace n with 4096 by (vm_compute; reflexivity) end.
      apply DIMG; lia. }
    assert (SO' : stdout_file m' (psa_so st)).
    { eapply stdout_file_munchA; [exact SO| exact MU| apply DIMG; lia| apply DIMG; lia]. }
    assert (PAY' : bytes_at psegsAS m' (ac_pay F) (to_bytes (d_prog d))).
    { eapply bytes_at_munchD; [exact PAY| exact MU|]. eapply disjoint_from_sub; [exact DBUF| |];
        unfold Prelim.zlength, to_bytes in *; rewrite ?length_map; lia. }
    assert (CFG' : bytes_at psegsAS m' (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply bytes_at_munchD; [exact CFG| exact MU|]. eapply disjoint_from_sub; [exact DBUF| |];
        unfold Prelim.zlength, to_bytes in *; rewrite ?length_map; lia. }
    assert (ERR' : rw_cells psegsAS m' RERRNO_A [C4 (Z_to_bv 64 (zt_errno (d_t d)))]).
    { eapply rw_cells_munchD; [exact ERR| exact MU| unfold RERRNO_A; csz; apply DIMG; lia]. }
    assert (SPC' : astdout_ptr_cells m').
    { destruct SPC as [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
      split; [eapply rw_cells_munchD; [exact U1| exact MU| csz; apply DIMG; lia]|].
      eapply rw_cells_munchD; [exact U2| exact MU| csz; apply DIMG; lia]. }
    assert (AUX' : rauxv_okA m' (ac_ab F)).
    { destruct AUX as (av & vs & r & rnd & XC & XB1 & XB2 & XAT & XBA & XR1 & XBR & XR2 & XS).
      exists av, vs, r, rnd.
      split; [eapply rw_cells_munchD; [exact XC| exact MU| unfold RAUXV_CELL; csz; apply DIMG; lia]|].
      split; [eapply bytes_at_munchD; [exact XB1| exact MU| apply DABV; lia]|].
      split; [eapply bytes_at_munchD; [exact XB2| exact MU| apply DABV; lia]|].
      repeat (split; [assumption|]). exact XS. }
    assert (RTC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WM|].
      intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx. eapply disjoint_outside'; [apply (DIMG x 1); lia| lia]. }
    assert (SZ0' : stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in *. rewrite RD in SZ'. unfold ARM_STACK_A in *.
      assert (P1 : shz0 psegsAS m' (ac_sp F - 131072) (131072 - 4112)).
      { eapply shz0_munchA; [eapply (shz0_sub psegsAS m (ac_sp F - 131072) 131072); [lia| lia| lia| lia| lia| exact SZ0]| exact MU|].
        apply DBND.
        - rewrite shadow_of_div. pose proof (div8_bounds (ac_sp F - 131072)). unfold SHB. lia.
        - rewrite nshz_val by lia. rewrite !shadow_of_div. clear - S16' S1L. Z.div_mod_to_equations. lia. }
      pose proof (shz0_app psegsAS m' (ac_sp F - 131072) (131072 - 4112) 4112) as P2.
      replace (ac_sp F - 131072 + (131072 - 4112)) with (ac_sp F - 4112) in P2 by lia.
      replace (131072 - 4112 + 4112) with 131072 in P2 by lia.
      apply P2; [lia| lia| lia| clear - S16'; Z.div_mod_to_equations; lia| clear - S16'; Z.div_mod_to_equations; lia
                | lia| exact P1| exact SZ']. }
    assert (SW' : stk_shw psegsAS m' (ac_sp F) ARM_STACK_A).
    { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    assert (GLOB' : glob_shzSA m').
    { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      split; [| intros X; apply WM; exact X]. apply MU.
      pose proof (div8_bounds a) as D8. rewrite (shadow_of_div a).
      rewrite Mem.wa_unsigned by (unfold SHB; lia).
      eapply disjoint_outside'; [apply (DBND (a / 8 + SHB) 1)| lia]; unfold SHB in *; lia. }
    assert (PENV' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA RNG m').
    { destruct PENV as (PM & PR). split; [| exact PR].
      destruct PM as (ASH & (can & SS1 & SS2) & (SHC & LTC) & STRS).
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
        repeat split; apply DIMG; lia. }
      split.
      { exists can.
        split; [eapply rw_cells_transport; [exact SS1| exact MU| exact WM| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp; csz; apply DIMG; lia]|].
        eapply rw_cells_transport; [exact SS2| exact MU| exact WM| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard; csz; apply DIMG; lia]. }
      split.
      { split; [| exact LTC]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.shclean_transport; [exact SHC| exact MU| exact WM| | exact LTC].
        apply DBND; [zc|].
        match goal with |- ?x + (?y - ?x) <= _ => assert (E : y <= 2^40) by zc end. lia. }
      eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW).
      cbn [fst snd] in B, FBz, A1, A2, U, AW |- *.
      split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
      - eapply bytes_at_munchD; [exact B| exact MU|]. rewrite length_app.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map. cbn [length].
        unfold Prelim.zlength in *. apply DIMG; lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. unfold Prelim.zlength in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        pose proof (div8_bounds a). pose proof (div8_bounds (a + Z.of_nat (length str) + 1 - 1)).
        apply DBND; lia.
      - destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW0). split; [exact AR|]. split; [exact AN|].
        exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW0| exact WM]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply sbufs_cellsA_munch; [exact SBUF| exact MU| apply DIMG; lia| apply DIMG; lia| apply DIMG; lia| apply DIMG; lia]. }
    refine (conj AEF' (conj SO' (conj PAY' (conj CFG' (conj IB1 (conj IB2 (conj IB3 (conj ERR' (conj SPC' _))))))))).
    exact (conj MI' (conj ST' (conj AUX' (conj RTC' (conj SZ0' (conj SW' (conj GLOB' (conj PENV' (conj SC' SBUF'))))))))).
  Qed.

   
  Lemma frag_E0a_proofSA : SA_S09_E.frag_E0a_stmtSA librep hp AI.
  Proof.
    unfold SA_S09_E.frag_E0a_stmtSA.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP MI SPR SLI DC HK SL FRM.
     
    destruct MI as (c & LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                    & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & MREST).
    destruct (LR_EMPTY _ _ _ _ _ LR HK) as [-> DB0].
    destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4
                     & J1 & J2 & J3).
    destruct SL as ((armed & ARB & ARMC) & FAR & (ih & CIH)).
    pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6 & FP7 & FP8 & FP9).
     
    pose proof GLOB as (_ & (_ & _ & SZI0 & _) & SHWD).
    e0a_ctx F K SPE SP.
    destruct (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof (al_top_speSA F K SPE SP) as ATS.
    assert (HP0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m)
      by (rewrite app_nil_r in HP; exact HP).
    pose proof SPR as ((X & sh & sn & stw & pad & SLOTS) & _).
    pose proof (rw_cells_takeSA _ _ _ 4 (rw_cells_skipSA _ _ _ 34 SLOTS)) as SLW.
    unfold sa_tr_slot_cells in SLW. cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SLW.
    assert (BASE : BaseSA F RNG d st m).
    { rewrite ERRV in ERR. repeat (split; [assumption|]). exact SBUF. }
     
    change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    eapply (tr_E0aSA RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (ac_lo F)
              (Z_to_bv 64 (A4 + 16)) (Z_to_bv 64 (A3 + 16)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (A1 + 16)) ih (zt_sys (d_t d))
              m FR fc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    1: exact ALO.
    1: rewrite RD; lia.
    1: exact S47'.
    1: exact S16'.
    1: exact STK.
    1: unfold stk_shz0 in *; rewrite RD;
         eapply (shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A); [| | | | | exact SZ0]; unfold ARM_STACK_A; lia.
    1: exact SLW.
    1: exact C4.
    1: exact C3.
    1: exact C2.
    1: exact C1.
    1: exact CIH.
    1: apply shz0_shz; [lia| lia| exact SZI0].
    1: { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win. split; [unfold amem_rng, SHB; lia|]. split; [lia|].
         exists AddrAS.d_ihdr, (AddrAS.d_ihdr + 64). split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
         change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS.
         eapply (shw_sub psegsAS m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)); [| | | | | exact SHWD]; unfold A_DSLC_LO, A_DSLC_HI; lia. }
    1: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng; eapply rng_sub; [exact FP4| zc| zc].
    1: exact SYSC.
    1: exact (sys_asan_ofSA m RNG GLOB FP4).
    1: exact RTC.
    1: exact (rt_imem_of_aheapSA _ _ _ _ _ HP).
    1: exact MEMI.
    1: exact FP3.
    1: eapply rng_sub; [exact FP1| lia| lia].
    1: eapply rng_sub; [exact RS1| lia| lia].
     
    intros m' y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 Z1 Z2 Z3 Z4 ZI SC' MU WM MI' ST' SZ'.
    apply ExecF.evtF_done.
    exists y5, y6, y7, y10, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split; [| split].
    -  
      exists c, LA.
      split.
      { unfold VAT in *. eapply rw_cells_munchD; [exact V| exact MU|]. rewrite vcells_size. apply DBLK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, V_A, SA_V_OFF, VSIZE. lia. }
      split; [exact REL|].
      split; [destruct WF; constructor; dvcbnA; assumption|].
      split.
      { eapply arena_chain_munchSA; [exact CH| exact MU| exact WM|]. intros b Hb.
        assert (HbL : In b (ac_lb F ++ LA ++ [])) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        destruct (blkA_range AI _ _ _ F LA [] m b HP HbL) as (BK & _ & _). exact (DBLK _ _ BK). }
      split; [exact (aheap_e0aSA _ _ _ _ m m' (ac_sp F) HP0 MU WM ltac:(lia) ltac:(lia) S16')|].
      split.
      { split; [exists armed; split; [exact ARB| eapply rw_cells_munchD; [exact ARMC| exact MU| csz; apply DIMG; lia]]|].
        split; [eapply rw_cells_munchD; [exact FAR| exact MU| csz; apply DIMG; lia]|].
        split; [exact ZI|]. split; [exact Z4|]. split; [exact Z3|]. split; [exact Z2| exact Z1]. }
      split.
      { eapply shz0_munchA; [exact SHZV| exact MU|]. apply DBND.
        - rewrite shadow_of_div. pose proof (div8_bounds (V_A F)). unfold SHB. lia.
        - rewrite nshz_val by (unfold V_A, SA_V_OFF, SA_V_SIZE; lia). rewrite !shadow_of_div.
          pose proof (div8_bounds (V_A F)). pose proof (div8_bounds (V_A F + SA_V_SIZE - 1)).
          pose proof (div8_bounds (ac_sp F - 4112)). unfold SA_V_SIZE in *. lia. }
      split; [exact (base_e0aSA F K SPE RNG d st m m' LA [] SP HP BASE MU WM MI' ST' SZ' SC')|].
      eapply vhull_okA_mono; [exact VHU| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl].
    - exact (spriv_e0aSA F K SPE k s sv m m' SP SPR MU WM).
    - exact (pres_e0aSA F K SPE RNG st LA [] m m' SP HP MU WM).
  Qed.
End E0aProofSA.



 


 


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep ITree Nodes Decode FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA ASpPresSA A_minvA ASpKitFSA ASpCloseSA ASpKitBSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKeepKitSA KillKeepSA ArmReadLemA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzFreeStepSA.
Open Scope Z_scope.


#[local] Abbreviation DSS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).

 
Local Ltac cszSA H := match type of H with context [Z.of_nat (cells_size ?cs)] =>
  let n := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with n in H end.
 
Local Ltac rkSA KR := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; apply KR; cszSA Hx; clear - Hx;
  unfold A_DSLC_LO, A_DSLC_HI, PAEF_BLOCK, PAEF_EXT, RERRNO_A, RAUXV_CELL, A_GOT_STDOUT, A_STDOUT_CONST,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI in *; lia.
 
Local Ltac rkfSA KR := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; apply KR; cszSA Hx; rewrite ?fk_fsize_trSA in Hx;
  unfold SA_V_OFF, SA_V_SIZE, SA_TR_LINE, SA_TR_LINE_SZ, SA_TR_SH_TL in Hx; clear - Hx; lia.

Section E0ProofSA.
  Context {rc : runConstT}.
  Variable hp : option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_AUXV : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAS.d___stack_chk_guard /\ AddrAS.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= (addr! (AddrAS.d_ofl_lock / 64 * 64)) /\ (addr! ((AddrAS.d_stdout__buf + 0x428 + 63) / 64 * 64)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) /\ fst iv <= AddrAS.img_lo /\ (AddrAS.seg1_lo + 0x1000) <= snd iv.

  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation rdk := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep psegsAS).

   
   
   
   
  Lemma u8ro_byteSA : forall (m : mem) x b, m (wa x) = Some b -> AddrAS.img_hi <= x -> x + 1 <= 2^64 ->
    u8ro psegsAS m x [b].
  Proof.
    intros m x b H H1 H2. unfold u8ro, bytes_at. split; [lia|]. split; [cbn; lia|].
    intros [|i] Hi; [| cbn in Hi; lia]. cbn [nth_error]. rewrite Z.add_0_r.
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia). exact H.
  Qed.

   
  Lemma arena_head_rangeSA : forall (m : mem) head ar LA L RNG st LB, arena_chain psegsAS m head ar LA ->
    AHEAPa L RNG st LB m -> (forall b, In b LA -> In (to_ablock b) LB) -> 0 <= head < 2^64.
  Proof.
    intros m head [|[b t] ar] [|[[b' A] sz] LA] L RNG st LB CH HP SUB; cbn in CH; try contradiction; [lia|].
    destruct CH as (E1 & E2 & E3 & A0 & _). subst.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & B0 & B).
    cbn in B0, B. pose proof (@ATOP_hi rc). lia.
  Qed.

   
  Lemma shz0_keepSA : forall (m m' : mem) P len, shz0 psegsAS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rdk m m' (shadow_of a')) -> shz0 psegsAS m' P len.
  Proof.
    intros m m' P len H P0 L0 K. unfold shz0, u8ro in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact H|]. intros i Hi.
    rewrite repeat_length in Hi. pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : Z.of_nat i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + Z.of_nat i = shadow_of (Z.max P (8 * (P / 8 + Z.of_nat i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + Z.of_nat i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj1 (K _ R)).
  Qed.

  Lemma shw_keepSA : forall (m m' : mem) P len, shw psegsAS m P len -> 0 <= P -> 0 < len ->
    (forall a', P <= a' < P + len -> rdk m m' (shadow_of a')) -> shw psegsAS m' P len.
  Proof.
    intros m m' P len (W0 & W1 & W) P0 L0 K. split; [exact W0|]. split; [exact W1|]. intros i Hi.
    pose proof (nshz_val P len P0 L0) as NV.
    assert (IB : i < (P + len - 1) / 8 - P / 8 + 1) by lia.
    assert (E : shadow_of P + i = shadow_of (Z.max P (8 * (P / 8 + i)))).
    { rewrite !shadow_of_div. Z.div_mod_to_equations. lia. }
    assert (R : P <= Z.max P (8 * (P / 8 + i)) < P + len) by (Z.div_mod_to_equations; lia).
    rewrite E. apply (proj2 (K _ R)). rewrite <- E. apply W. exact Hi.
  Qed.

   
   
   
  

  Lemma aunw_trSA : forall F K SPE k s sv m RNG,
    spctx_okSA F K SPE -> sprivSA F SPE k s sv m -> unw_okSA F SPE sv -> fpA F RNG ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw m (ac_L F) RNG (ac_lo F) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 SPE) (Z_to_bv 64 SA_TR_FREE_RA)
      (atr_unwSA (ac_L F) (Z_to_bv 64 SPE) (sv1 sv)).
  Proof.
    intros F K SPE k s sv m RNG SP SPR UW FP.
    close_ctxSA F K SPE SP.
    unfold ARM_STACK_A in ALS.
    pose proof (al_top_speSA F K SPE SP) as TOPB.
    pose proof FP as (FP1 & _).
    pose proof UW as (U1 & U2 & U3 & CST & _ & UF).
    destruct SPR as (_ & (padc & EPAD & SV0) & _).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Startup_kit.rw_cells_app in SV0. destruct SV0 as (_ & SV).
    rewrite EPAD in SV. unfold SA_TR_FRAME, SA_TR_SAVES in SV.
    replace (ac_sp F + (512 - 104) + (SPE - 512 - ac_sp F)) with (SPE - 104) in SV by lia.
    pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 11 SV)) as S8.
    pose proof (rw_cells_skipSA _ _ _ 12 SV) as S1.
    unfold sv_cellsSA, sa_saves_cells in S8, S1.
    cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in S8, S1.
    replace (SPE - 104 + 88) with (SPE - 16) in S8 by lia. replace (SPE - 104 + 96) with (SPE - 8) in S1 by lia.
    apply rw_cells_bytes_at in S8. apply rw_cells_bytes_at in S1.
    cbn [cells_bytes cbytes] in S8, S1. rewrite app_nil_r in S8, S1.
    pose proof (bv_unsigned_in_range 64 (sv8 sv)) as R8. pose proof (bv_unsigned_in_range 64 (sv1 sv)) as R1.
    unfold bv_modulus in R8, R1. cbn in R8, R1.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw.
    rewrite (unsigned_lit SPE) by lia. rewrite (unsigned_lit (ac_sp F)) by lia.
    rewrite (unsigned_lit SA_TR_FREE_RA) by (unfold SA_TR_FREE_RA; lia).
    left. split; [lia|].
    split; [| split; [unfold atr_unwSA; destruct (_ <? _); cbn; lia| split; [exact UF| exact FP1]]].
    unfold atr_unwSA. rewrite (unsigned_lit SPE) by lia.
    destruct (Z.ltb_spec (SPE + 16) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top (ac_L F))) as [LT|GE].
    - replace [bv_unsigned (sv1 sv)]
        with ((if bv_unsigned (sv1 sv) =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC then [] else [bv_unsigned (sv1 sv)]) ++ [])
        by (rewrite (proj2 (Z.eqb_neq _ _) U3); reflexivity).
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_step _ _ _ _ _ _ (bv_unsigned (sv8 sv)) (bv_unsigned (sv1 sv)) []).
      + lia.
      + lia.
      + clear - S16. Z.div_mod_to_equations. lia.
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH. lia.
      + rewrite Z_to_bv_bv_unsigned. exact S8.
      + rewrite Z_to_bv_bv_unsigned. exact S1.
      + lia.
      + lia.
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop. unfold atr_cstopSA in CST.
        rewrite (unsigned_lit SPE) in CST by lia. intros (X1 & X2 & X3 & _). apply CST. lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_stop. lia.
  Qed.

  

  Lemma free_callSA : forall F K SPE k s sv RNG (st : PStateA) (m : mem) (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr)
      A t LB {B : Type}
      (f : unit -> MD PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj B)
      (d : DSS) Q (x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word) (next : Z)
      (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> unw_okSA F SPE sv -> sprivSA F SPE k s sv m ->
    AHEAPa (ac_L F) RNG (psa_m st) LB m -> In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t) LB ->
    mem_inv psegsAS m -> stk psegsAS m (ac_lo F) (ac_sp F) ->
    (forall (st1 : PStateA) (RNG1 : ExecF.footprint) (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       psa_so st1 = psa_so st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG1 ->
       mem_inv psegsAS m1 -> stk psegsAS m1 (ac_lo F) (ac_sp F) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aheap_pres CI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove p LB) (ac_sp F) m m1 ->
       AHEAPa (ac_L F) RNG1 (psa_m st1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove p LB) m1 ->
       ImplA.implMDA RNG1 (f tt d) st1 Q
         (MS (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (Z_to_bv 64 SA_TR_FREE_RA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 next) x20 x21 t3 t4 t5 t6)
             FR (Z_to_bv 64 SA_TR_FREE_RA) fc None m1 (seg_rom psegsAS))) ->
    ImplA.implMDA RNG (bindD (liftP (afreeD p)) f d) st Q
      (MS (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (Z_to_bv 64 SA_TR_FREE_RA) x5 x6 x7 (Z_to_bv 64 A) y11
             x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x20 x21 x28 x29 x30 x31)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegsAS)).
  Proof.
    intros F K SPE k s sv RNG st m p A t LB B f d Q x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 next FR fc
      SP FP UW SPR HP INH MI STK KC.
    close_ctxSA F K SPE SP.
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FP1 & _).
    pose proof (al_top_speSA F K SPE SP) as TOPB.
    pose proof (aunw_trSA F K SPE k s sv m RNG SP SPR UW FP) as UNW.
    assert (US : bv_unsigned (Z_to_bv 64 (ac_sp F)) = ac_sp F) by (apply unsigned_lit; lia).
    assert (UE : bv_unsigned (Z_to_bv 64 SPE) = SPE) by (apply unsigned_lit; lia).
    assert (UR : bv_unsigned (Z_to_bv 64 SA_TR_FREE_RA) = SA_TR_FREE_RA) by (apply unsigned_lit; unfold SA_TR_FREE_RA; lia).
    eapply (GzFreeStepSA.implMDA_liftP_bindS RNG (afreeD p) f d st
              (fun (u : unit) (s' : PStateA) (RNG' : ExecF.footprint) (ms' : machine_state) => psa_so s' = psa_so st
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.afree_post CI AHEAPa (ac_L F) RNG (Z_to_bv 64 SA_TR_FREE_RA) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F))
                      (Z_to_bv 64 RATP_A) (Z_to_bv 64 SPE) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 SHB) (Z_to_bv 64 next) x20 x21
                      (Z_to_bv 64 SA_FNV_BASIS) (Z_to_bv 64 (shadow_of (ac_fr F))) (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F))
                      (Z_to_bv 64 (V_A F + 192)) (Z_to_bv 64 1) FR fc (psa_m st) LB p (ac_lo F) m (psa_m s') RNG' ms')).
    - apply A_hookF.implMDA_afree.
      eapply ITreeAU2.implF_epost_mono.
      + unfold lregs0S.
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_free AI (ac_L F) RNG _ _ _ _  _ _ _  _ _  _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _
                  FR fc m (psa_m st) LB p A t
                  (ac_lo F) (atr_unwSA (ac_L F) (Z_to_bv 64 SPE) (sv1 sv))); rewrite ?US, ?UE, ?UR.
        all: first [ exact HP | exact INH | exact MI | exact STK | exact UNW | reflexivity
                   | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_STACK, ARM_STACK_A in *; lia)
                   | (unfold SA_TR_FREE_RA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AFREE_PC; lia)
                   | (clear - Q1; Z.div_mod_to_equations; lia)
                   | (eapply ExecF.rng_sub'; [exact FP1| lia]) ].
      + cbv beta. intros r RNG' ms' PO. split; [reflexivity| exact PO].
    - cbv beta. intros [] st1 RNG1 ms1 (SOE & PO).
      destruct PO as (LE & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m1 & EMS & MI1 & ST1 & PR1 & HP1).
      subst ms1. rewrite US in ST1, PR1.
      replace (ret_pc (Z_to_bv 64 SA_TR_FREE_RA)) with (Z_to_bv 64 SA_TR_FREE_RA)
        by (symmetry; apply ret_pc_even; [unfold SA_TR_FREE_RA; lia| reflexivity]).
      exact (KC st1 RNG1 m1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SOE LE MI1 ST1 PR1 HP1).
  Qed.

   
   
   
  

  Lemma free_keepSA : forall F K SPE RNG RNG' (d : DSS) (st st' : PStateA) (m m' : mem) k s sv c LA' head ar LB,
    spctx_okSA F K SPE ->
    AHEAPa (ac_L F) RNG (psa_m st) LB m -> incl (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) LB ->
    AHEAPa (ac_L F) RNG' (psa_m st') (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aheap_pres CI (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) (ac_sp F) m m' ->
    mem_inv psegsAS m' -> stk psegsAS m' (ac_lo F) (ac_sp F) -> psa_so st' = psa_so st ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    VAT psegsAS m (V_A F) c -> statics0SA m -> shz0 psegsAS m (V_A F) SA_V_SIZE -> BaseSA F RNG d st m ->
    sprivSA F SPE k s sv m -> arena_chain psegsAS m head ar LA' -> vhull_okA RNG m (V_A F) ->
    VAT psegsAS m' (V_A F) c /\ statics0SA m' /\ shz0 psegsAS m' (V_A F) SA_V_SIZE /\ BaseSA F RNG' d st' m'
    /\ sprivSA F SPE k s sv m' /\ arena_chain psegsAS m' head ar LA' /\ presFA AI F (winFSA F SPE) m m'
    /\ vhull_okA RNG' m' (V_A F).
  Proof.
    intros F K SPE RNG RNG' d st st' m m' k s sv c LA' head ar LB SP HP INC HP' P MI' ST' SOE LE V0 S0 SZV BASE SPR CH VHU.
    close_ctxSA F K SPE SP.
    unfold ARM_STACK_A in ALS.
    assert (FK5' : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC))
                      (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
      by (apply in_or_app; right; exact FK5).
     
    assert (KP : forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) (ac_sp F) a ->
                   rdk m m' a).
    { intros a Ha HC. destruct (P a Ha HC) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KS : forall x, ac_sp F <= x < 2^47 -> rdk m m' x) by (intros x Hx; apply KP; [lia| left; lia]).
    assert (KIe : forall iv x, In iv CI -> fst iv <= x < snd iv ->
                    m' (wa x) = m (wa x) /\ (wview psegsAS m (wa x) <> None -> wview psegsAS m' (wa x) <> None)).
    { intros iv x IN Hx. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as H1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv IN) as H0.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. apply P; [lia|]. right. left. exists iv. split; [exact IN| lia]. }
    assert (KI : forall iv x, In iv CI -> fst iv <= x < snd iv -> rdk m m' x).
    { intros iv x IN Hx. destruct (KIe iv x IN Hx) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KF : forall x, ac_fr F <= x < ac_fr F + 2048 -> rdk m m' x).
    { intros x Hx. apply KP; [lia|]. right. right. left. eexists. split; [exact FK5'|].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]. rewrite fk_fsize_trSA. lia. }
    assert (KB : forall b x, In b (ac_lb F ++ LA') -> ab3_addr b <= x < ab3_addr b + ab3_size b -> rdk m m' x).
    { intros b x Hb Hx.
      assert (IN : In (to_ablock b) (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
        by (apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IN) as (BB0 & _ & BB1).
      destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hx. cbn [to_ablock fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in BB0, BB1, Hx.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BB0.
      apply KP; [lia|]. right. right. left. exists (to_ablock (q, A, n)). split; [exact IN| cbn; lia]. }
    assert (KHe : forall a', 0 <= a' < 2^47 ->
                  (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a' \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) a') ->
                  m' (wa (shadow_of a')) = m (wa (shadow_of a'))
                  /\ (wview psegsAS m (wa (shadow_of a')) <> None -> wview psegsAS m' (wa (shadow_of a')) <> None)).
    { intros a' R H. apply P; [rewrite shadow_of_div; pose proof (div8_bounds a'); unfold SHB; lia|].
      right. right. right. exists a'. split; [exact H| symmetry; apply ArmKeepKitSA.shad_shadow_of]. }
    assert (KH : forall a', 0 <= a' < 2^47 ->
                 (ATOP <= a' < 2^47 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a' \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_fake (map to_ablock (ac_lb F ++ LA') ++ ac_fk F) a') ->
                 rdk m m' (shadow_of a')).
    { intros a' R H. destruct (KHe a' R H) as [E W]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.rd_keep_eq; assumption. }
    assert (KHS : forall a', ATOP <= a' < 2^47 -> rdk m m' (shadow_of a')) by (intros a' Ha'; apply KH; [lia| left; lia]).
    assert (KHF : forall a', ac_fr F <= a' < ac_fr F + 2048 -> rdk m m' (shadow_of a')).
    { intros a' Ha'. apply KH; [lia|]. right. right. exists SA_TR_FKC, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC).
      split; [exact FK5'| rewrite fk_fsize_trSA; lia]. }
    assert (KFS : forall x, shadow_of (ac_fr F) <= x < shadow_of (ac_fr F) + 256 -> rdk m m' x).
    { intros x Hx.
      assert (E : shadow_of (ac_fr F + 8 * (x - shadow_of (ac_fr F))) = x
                  /\ ac_fr F <= ac_fr F + 8 * (x - shadow_of (ac_fr F)) < ac_fr F + 2048).
      { clear - Hx FR32 F0. rewrite !shadow_of_div in *. Z.div_mod_to_equations. lia. }
      destruct E as [E R]. rewrite <- E. apply KHF. exact R. }
    assert (DSL : forall x, A_DSLC_LO <= x < A_DSLC_HI -> rdk m m' x).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (DSLe : forall x, A_DSLC_LO <= x < A_DSLC_HI -> m' (wa x) = m (wa x)).
    { destruct ACI_DSLC as (iv & IN & L1 & L2). intros x Hx.
      exact (proj1 (KIe iv x IN ltac:(clear - L1 L2 Hx; lia))). }
    assert (ERRK : forall x, RERRNO_A <= x < RERRNO_A + 4 -> rdk m m' x).
    { destruct ACI_ERRNO as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (AUXK : forall x, RAUXV_CELL <= x < RAUXV_CELL + 8 -> rdk m m' x).
    { destruct ACI_AUXV as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (FILEK : forall x, RSTDOUT <= x < RSTDOUT + 232 -> rdk m m' x).
    { destruct ACI_FILE as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (BUFK : forall x, RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024 -> rdk m m' x).
    { destruct ACI_BUF as (iv & IN & L1 & L2). intros x Hx. apply (KI iv x IN). clear - L1 L2 Hx. lia. }
    assert (RELK : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_LO <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ARELRO_HI -> rdk m m' x).
    { intros x Hx. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rd_keep_none; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP x Hx)| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP' x Hx)]. }
    pose proof (vhullA_in_frame (ac_fr F) 2048 FR32 F0 ltac:(lia)) as (VH1 & _ & _ & VH4 & VH5).
    split.
    { unfold VAT in *. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact V0|]. intros x Hx. rewrite vcells_size in Hx.
      apply KF. clear - Hx. unfold VSIZE, V_A, SA_V_OFF in *. lia. }
    split.
    { destruct S0 as ((armed & ARB & ARMC) & FAR & IHD & SCI & SCO & SCD & SCW). unfold statics0SA.
      split; [exists armed; split; [exact ARB| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact ARMC| rkSA DSL]]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact FAR| rkSA DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact IHD| rkSA DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact SCI| rkSA DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact SCO| rkSA DSL]|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact SCD| rkSA DSL]| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact SCW| rkSA DSL]]. }
    split.
    { eapply shz0_keepSA; [exact SZV| unfold V_A, SA_V_OFF in *; lia| unfold SA_V_SIZE; lia|]. intros a' Ha'. apply KHF.
      clear - Ha'. unfold V_A, SA_V_OFF, SA_V_SIZE in *. lia. }
    split.
    { destruct BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW & GLOB
                        & PENV & SYS & SBUF).
      split.
      { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A1| rkSA DSL]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A2| rkSA DSL]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A3| rkSA DSL]|].
        exists rest. split; [exact LRr| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact A4| rkSA DSL]]. }
      split.
      { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
        exists flags, mode, tail, bufbytes.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F1| rkSA FILEK]|]. split; [exact F2|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact F3| rkSA BUFK]|]. split; [exact F4|]. split; [exact F5| exact F6]. }
      assert (INBb : In (ac_buf F) (ac_lb F ++ LA')) by (apply in_or_app; left; exact INB).
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact PAY|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_pay F + Z.of_nat i) INBb ltac:(lia))). }
      split.
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact CFG|]. intros i Hi.
        unfold to_bytes, Prelim.zlength in *. rewrite length_map in Hi.
        apply (proj1 (KB (ac_buf F) (ac_cfg F + Z.of_nat i) INBb ltac:(lia))). }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact ERR| rkSA ERRK]|].
      split.
      { destruct SPC as [U1 U2].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact U1| rkSA RELK]| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact U2| rkSA RELK]]. }
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { destruct AUX as (av & auxvs & auxr & rnd & C1 & B1 & B2 & ATB & BA & R1 & BR & R2 & XS).
        exists av, auxvs, auxr, rnd. split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact C1| rkSA AUXK].
        - pose proof (u64s_length (rauxv_listA auxvs auxr rnd)) as LN.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B1|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (av + Z.of_nat i) ltac:(lia))).
        - assert (LN : length (le8 (Z_to_bv 64 SECRET)) = 8%nat) by reflexivity.
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.bytes_at_keep; [exact B2|]. intros i Hi.
          rewrite LN in Hi. apply (proj1 (KS (rnd + 8 + Z.of_nat i) ltac:(lia))).
        - repeat (split; [assumption|]). exact XS. }
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rt_cellsA_heap; [exact HP| exact HP'| exact RTC]|].
      split.
      { unfold stk_shz0, ARM_STACK_A in *. eapply shz0_keepSA; [exact SZ0| lia| lia|]. intros a' Ha'. apply KHS. lia. }
      split.
      { unfold stk_shw, ARM_STACK_A in *. eapply shw_keepSA; [exact SW| lia| lia|]. intros a' Ha'. apply KHS. lia. }
      assert (KCSH : forall a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges CI a' ->
                       m' (wa (shadow_of a')) = m (wa (shadow_of a'))
                       /\ (wview psegsAS m (wa (shadow_of a')) <> None -> wview psegsAS m' (wa (shadow_of a')) <> None)).
      { intros a' (iv & Hiv & Hr). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as H1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as H0.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. apply KHe; [lia| right; left; exists iv; split; [exact Hiv| lia]]. }
      split; [exact (GS_FRAME m m' GLOB KCSH)|].
      split.
      { destruct PENV as (PM & PR). split.
        - eapply (ZdKillCloseAS.penvA_m_keepXA AI ACI_BUFH ACI_RSEG m m'); [| | exact HP| exact HP'| exact PM].
          + intros a Ha. destruct Ha as [Ha|Ha].
            * destruct ACI_SSP as (iv & IN & L1 & L2). apply (KIe iv a IN). clear - Ha L1 L2. lia.
            * destruct ACI_RSEG as (iv & IN & L1 & L2). apply (KIe iv a IN). clear - Ha L1 L2. lia.
          + intros a' Ha'. apply KCSH. exact Ha'.
        - exact (AFpZoneSA.penvA_rng_fpk _ _ _ LE PR). }
      split.
      { eapply KillKeepSA.sys_cells_agreeSA; [exact SYS|]. intros x Hx. apply DSLe.
        clear - Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END, A_DSLC_LO, A_DSLC_HI in *. lia. }
      eapply KillKeepSA.sbufs_cellsA_agree; [exact SBUF|]. intros x Hx. apply DSLe.
      clear - Hx. unfold A_DSLC_LO, A_DSLC_HI. lia. }
    split.
    { destruct SPR as ((X & sh & sn & stw & pad & SL) & (padc & EP & S2) & FKP & SZF & SWF).
      pose proof (sa_tr_slot_cells_size (ac_fr F) (shadow_of (ac_fr F)) (ac_fr F) k (ps_af s) (ps_rep s) X sh sn stw pad) as E1.
      pose proof (sa_saves_cells_size (sv27 sv) (sv26 sv) (sv25 sv) (sv24 sv) (sv23 sv) (sv22 sv) (sv21 sv) (sv20 sv)
                    (sv19 sv) (sv18 sv) (sv9 sv) (sv8 sv) (sv1 sv)) as E2.
      unfold SA_TR_FRAME, SA_TR_SAVES in E1, E2.
      split; [| split; [| split; [| split]]].
      - exists X, sh, sn, stw, pad. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact SL|]. intros x Hx. apply KS.
        unfold SA_TR_FRAME in EP. lia.
      - exists padc. split; [exact EP|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact S2|]. intros x Hx. apply KS.
        rewrite cells_size_app, Nat2Z.inj_add in Hx. unfold sv_cellsSA, SA_TR_FRAME, SA_TR_SAVES in Hx.
        unfold SA_TR_FRAME in EP. lia.
      - destruct FKP as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
        unfold fkprivSA.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K1| rkfSA KF]|].
        split; [exists j1; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K2| rkfSA KF]|].
        split; [exists j2; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K3| rkfSA KF]|].
        split; [exists ln; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K4| rkfSA KF]|].
        split; [exists j3; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K5| rkfSA KF]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K6| rkfSA KF]|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K7| rkfSA KFS]| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact K8| rkfSA KFS]].
      - eapply shz0_keepSA; [exact SZF| lia| lia|]. intros a' Ha'. apply KHS. lia.
      - eapply shw_keepSA; [exact SWF| lia| lia|]. intros a' Ha'. apply KHS. lia. }
    split.
    { eapply ArmKeepKitSA.arena_chain_keepA; [| exact CH].
      intros b A cs Hb H1 H2 RC. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsHeapA.rw_cells_keep; [exact RC|]. intros x Hx.
      apply (KB b x); [apply in_or_app; right; exact Hb| lia]. }
    split.
    { intros a Ha HC. unfold aclientA, winFSA in HC.
      destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
      - apply P; [exact Ha|]. left. lia.
      - apply P; [exact Ha|]. right. right. left. exists (to_ablock b).
        split; [apply in_or_app; left; apply in_map; apply in_or_app; left; exact Hb|].
        destruct b as [[q A] n]. unfold ab3_addr, ab3_size in Hr. cbn. cbn in Hr. lia.
      - apply P; [exact Ha|]. right. right. left. exists b. split; [apply in_or_app; right; exact Hb| exact Hr].
      - apply P; [exact Ha|]. right. left. exact Hi.
      - assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X|(b & Hb & Hr)]; [lia|]. pose proof (FKA _ Hb) as FKb.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb. lia. }
        destruct Ha' as [X|(b & Hb & Hr)].
        + apply P; [exact Ha|]. right. right. right. exists a'. split; [left; lia| symmetry; apply ArmKeepKitSA.shad_shadow_of].
        + destruct b as [[q|cl] A n].
          * assert (INb : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap q) A n) (map to_ablock (ac_lb F ++ LA') ++ ac_fk F))
              by (apply in_or_app; right; exact Hb).
            cbn in Hr.
            destruct (ArmKeepKitSA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ q A n a' HP (INC _ INb) HP' INb Hr) as [E W].
            split; [exact E| intros _; exact W].
          * apply P; [exact Ha|]. right. right. right. exists a'. split; [| symmetry; apply ArmKeepKitSA.shad_shadow_of].
            right. right. exists cl, A, n. split; [apply in_or_app; right; exact Hb| cbn in Hr; exact Hr]. }
    destruct VHU as (VHW & VHR).
    split.
    - unfold V_A in *. eapply shw_keepSA; [exact VHW| lia| lia|]. intros a' Ha'. apply KHF. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.rng_fpk; [exact LE| exact VHR|].
      exact (AFpZoneSA.vhull_zapart AI F _ _ _ _ (actx_okA_site F AOK) HP').
  Qed.

   
   
   
   
  Lemma e0_loopSA : forall ar LA F K SPE RNG (d : DSS) (st : PStateA) (m m0 : mem) c head k s sv
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_okSA F K SPE -> fpA F RNG -> unw_okSA F SPE sv ->
    arena_chain psegsAS m head ar LA -> head <> 0 ->
    AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m ->
    VAT psegsAS m (V_A F) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0SA m -> shz0 psegsAS m (V_A F) SA_V_SIZE -> BaseSA F RNG d st m -> vhull_okA RNG m (V_A F) ->
    sprivSA F SPE k s sv m -> presFA AI F (winFSA F SPE) m0 m -> frm0 fc ->
    ImplA.implMDA RNG (free_blocksD afreeD ar d) st
      (fun r st' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
         /\ exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word) (FR' : bvmap 5 word)
                   (fc' : bv 32) (m' : mem),
              ms' = MS (lregsSA F SPE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 x20 (Z_to_bv 64 (pk_cfg_len k))
                                  y28 y29 y30 y31)
                       FR' (Z_to_bv 64 SA_S0) fc' None m' (seg_rom psegsAS)
              /\ frm0 fc' /\ snd r = d /\ FreedSA hp AI F RNG' d st' m' /\ sprivSA F SPE k s sv m'
              /\ presFA AI F (winFSA F SPE) m0 m')
      (MS (lregsSA F SPE x1 x5 x6 x7 (Z_to_bv 64 head) x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k))
                   x28 x29 x30 x31)
          FR (Z_to_bv 64 SA_E0_BODY) fc None m (seg_rom psegsAS)).
  Proof.
    induction ar as [|[p t] ar IH];
      intros LA F K SPE RNG d st m m0 c head k s sv x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 FR fc
        SP FP UW CH HNZ HP V REL WF AR S0 SZV BASE VHU SPR PR0 FRM.
    { destruct LA; cbn in CH; [exfalso; exact (HNZ CH)| contradiction]. }
    destruct LA as [|[[p' A] sz] LA']; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (Ep & Et & Eh & A0 & TR & next & CELLS & CH'). subst p' sz head.
    pose proof SP as (AOK & _).
    pose proof BASE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A t) (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)).
    { apply in_or_app. left. apply in_map_iff. exists (p, A, t). split; [reflexivity|].
      apply in_or_app. right. left. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INH) as (NB & (ABK & N0 & ATP & A16) & RA & RSH & ASH & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
    pose proof (@ATOP_hi rc) as AH.
    assert (SZA : u8ro psegsAS m (shadow_of A) [Z_to_bv 8 0]).
    { pose proof (ASH 0 ltac:(lia) ltac:(lia)) as SB. rewrite Z.add_0_r, ArmKeepKitSA.shad_shadow_of in SB.
      replace (8 * 0 + 8 <=? t) with true in SB by (symmetry; apply Z.leb_le; lia).
      pose proof (div8_bounds A) as D8.
      apply u8ro_byteSA; [exact SB| rewrite shadow_of_div; unfold SHB; lia| rewrite shadow_of_div; unfold SHB; lia]. }
    assert (RSA : ExecF.rng RNG (shadow_of A) 1).
    { rewrite <- ArmKeepKitSA.shad_shadow_of. eapply ExecF.rng_sub'; [exact RSH|].
      unfold AsanEmbed.shlen. rewrite ?Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
    assert (RA16 : ExecF.rng RNG A 16) by (eapply ExecF.rng_sub'; [exact RA| lia]).
    assert (NR : 0 <= next < 2^64)
      by (eapply (arena_head_rangeSA m next ar LA' (ac_L F) RNG (psa_m st) _ CH' HP);
          intros b Hb; apply in_or_app; left; apply in_map; apply in_or_app; right; right; exact Hb).
     
    cbn [free_blocksD].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    change (lregsSA F SPE x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k))
              x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x19 x20
              (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
    apply (tr_E0_bodySA RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) A next t m FR fc
             x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31);
      [lia| lia| exact CELLS| exact RA16| exact SZA| exact RSA|].
    intros y11. apply ExecF.evtF_done. cbv beta.
     
    eapply (free_callSA F K SPE k s sv RNG st m p A t _ (fun _ => free_blocksD afreeD ar) d _
              x5 x6 x7 y11 x12 x13 x14 x15 x16 x17 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31 next FR fc
              SP FP UW SPR HP INH MEMI STK).
    intros st1 RNG1 m1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 SOE LE MI1 ST1 PR1 HP1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP) as ND.
    assert (ELB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.lb_remove p (map to_ablock (ac_lb F ++ (p, A, t) :: LA') ++ ac_fk F)
                  = map to_ablock (ac_lb F ++ LA') ++ ac_fk F)
      by exact (GzFreeListSA.lb_remove_midS p (ac_lb F) LA' A t (ac_fk F) ND).
    rewrite ELB in PR1, HP1.
    destruct (free_keepSA F K SPE RNG RNG1 d st st1 m m1 k s sv c LA' next ar _ SP HP
                ltac:(intros b Hb; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb]; [left| right; exact Hb];
                      rewrite map_app in Hb |- *; apply in_app_or in Hb; apply in_or_app; destruct Hb as [Hb|Hb];
                      [left; exact Hb| right; right; exact Hb])
                HP1 PR1 MI1 ST1 SOE LE V S0 SZV BASE SPR CH' VHU)
      as (V1 & S01 & SZV1 & BASE1 & SPR1 & CH1 & PR1' & VHU1).
     
    cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    apply (tr_E0_tailSA RNG1 _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) next m1 FR fc
             (Z_to_bv 64 SA_TR_FREE_RA) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 (Z_to_bv 64 (pk_cfg_len k)) t3 t4 t5 t6);
      [exact NR| |].
    -  
      intros ->. apply ExecF.evtF_done. cbv beta.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA' as [|[[b' A'] sz'] LA'']; cbn in CH1; [contradiction| lia]].
      destruct LA' as [|x LA'']; [| cbn in CH1; contradiction]. rewrite app_nil_r in HP1.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [exact LE|].
      exists (Z_to_bv 64 SA_TR_FREE_RA), t0, t1, t2, (Z_to_bv 64 0), a1, a2, a3, a4, a5, a6, a7, (Z_to_bv 64 0),
        t3, t4, t5, t6, FR, fc, m1.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR1| eapply presFA_trans; [exact PR0| exact PR1']]].
      exists c. split; [exact V1|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP1|].
      split; [exact S01|]. split; [exact SZV1|]. split; [exact BASE1| exact VHU1].
    -  
      intros NZ. apply ExecF.evtF_done. cbv beta.
      eapply ImplAKit.implMDA_mono.
      { change (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (Z_to_bv 64 SA_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next)
                  a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next) x20 (Z_to_bv 64 (pk_cfg_len k)) t3 t4 t5 t6)
          with (lregsSA F SPE (Z_to_bv 64 SA_TR_FREE_RA) t0 t1 t2 (Z_to_bv 64 next) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 next)
                  x20 (Z_to_bv 64 (pk_cfg_len k)) t3 t4 t5 t6).
        eapply (IH LA' F K SPE RNG1 d st1 m1 m0 c next k s sv); try eassumption.
        - exact (AFpZoneSA.fpA_fpk_ok AI F RNG RNG1 RNG1 (psa_m st1) _ m1 AOK HP1 LE FP).
        - eapply presFA_trans; [exact PR0| exact PR1']. }
      cbv beta. intros r st' RNG' ms' (LE2 & REST). split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans; [exact LE| exact LE2]| exact REST].
  Qed.

   
   
   
  Lemma frag_E0_proofSA : SA_S09_E.frag_E0_stmtSA hp AI.
  Proof.
    unfold SA_S09_E.frag_E0_stmtSA.
    intros F K SPE RNG d st m k s sv x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 FR fc
      SP FP EN SPR SLI DC DINV UW FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & SZV & BASE & VHU).
    close_ctxSA F K SPE SP.
    unfold ARM_STACK_A in ALS.
    destruct (frame_ctxSA F K SPE RNG SP FP) as (_ & _ & RS1).
    pose proof FP as (_ & _ & _ & _ & _ & FP6 & _).
    assert (AR : 0 <= mv_arena c < 2^64).
    { eapply (arena_head_rangeSA m _ _ LA (ac_L F) RNG (psa_m st) _ CH HP). intros b Hb. apply in_or_app. left.
      apply in_map. apply in_or_app. right. exact Hb. }
    pose proof BASE as (_ & _ & _ & _ & IB1 & IB2 & IB3 & _).
    assert (WFC : vmc_wf c).
    { pose proof (blkA_range AI (ac_L F) RNG (psa_m st) F LA [] m (ac_buf F)
                    ltac:(unfold LBa; rewrite app_nil_r; exact HP) ltac:(apply in_or_app; left; exact INB)) as (BK & _ & BB).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
      pose proof (vw_prog_len _ WF). pose proof (vw_cfg_len _ WF).
      eapply (ArmReadLemA.vm_rel_wfA hp (ac_pay F) (ac_cfg F) d c REL WF); try exact AR;
        [unfold Prelim.zlength in *; lia..| exact (proj1 (ArmReadLemA.VAT_lengthsA _ _ _ V))]. }
    pose proof SPR as ((X & sh & sn & stw & pad & SLOTS) & _).
    assert (SL200 : rw_cells psegsAS m (ac_sp F + 200) [C8 (Z_to_bv 64 (pk_cfg_len k))]).
    { pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 25 SLOTS)) as H1. unfold sa_tr_slot_cells in H1.
      cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. exact H1. }
    assert (SL328 : rw_cells psegsAS m (ac_sp F + 328) [C8 (Z_to_bv 64 (V_A F + 176))]).
    { pose proof (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 41 SLOTS)) as H1. unfold sa_tr_slot_cells in H1.
      cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in H1. unfold V_A. exact H1. }
    unfold arena_releaseD. apply GzFreeStepSA.gfs_getS. cbv beta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.implMDA_prefix.
    change (lregsSA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
      with (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21
              x28 x29 x30 x31).
    apply (tr_E0_headSA RNG _ (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) (pk_cfg_len k) c m FR fc
             x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31).
    1: exact VIM.
    1: unfold V_A, SA_V_OFF, VSIZE, SA_V_SIZE in *; lia.
    1: exact V.
    1: exact WFC.
    1: exact FP6.
    1, 2: lia.
    1: eapply ExecF.rng_sub; [exact RS1| lia| lia].
    1: exact SL200.
    1: exact SL328.
    -  
      intros E0. apply ExecF.evtF_done. cbv beta. rewrite E0 in CH.
      destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| lia]. }
      destruct LA as [|x LA']; [| cbn in CH; contradiction]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply KillKeepSA.implMDA_retDS. apply ExecF.evtF_done. cbv beta.
      split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_refl|].
      exists x1, x5, x6, x7, (Z_to_bv 64 0), x11, x12, x13, x14, x15, x16, x17, x19, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presFA_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HP|].
      split; [exact S0|]. split; [exact SZV|]. split; [exact BASE| exact VHU].
    -  
      intros N0. apply ExecF.evtF_done. cbv beta.
      change (lregs0S (ac_gp F) SPE (ac_sp F) (V_A F) (ac_fr F) x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17
                x19 x20 (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31)
        with (lregsSA F SPE x1 x5 x6 x7 (Z_to_bv 64 (mv_arena c)) x11 x12 x13 x14 x15 x16 x17 x19 x20
                (Z_to_bv 64 (pk_cfg_len k)) x28 x29 x30 x31).
      eapply (e0_loopSA (d_arena d) LA F K SPE RNG d st m m c (mv_arena c) k s sv); try eassumption.
      apply presFA_refl.
  Qed.
End E0ProofSA.
