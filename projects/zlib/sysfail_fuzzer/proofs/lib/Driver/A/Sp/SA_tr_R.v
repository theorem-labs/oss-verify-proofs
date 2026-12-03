(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeIF6a CalleeR6a AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA TrampSysStmt2SA F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ShzBandSA SA_tr_J A_aefF A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitSA ASpKitBSA A_hclearA ASpPresSA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 


Definition memsetSA_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word)
    (fc : bv 32) (mem : word -> option byte) (SP dst c n : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAS)
    /\ munch [(dst, dst + n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegsAS mem mem' /\ mem_inv psegsAS mem'
    /\ rw_cells psegsAS mem' dst [CB (Z.to_nat n) (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb c) (Z.to_nat n))]
    /\ stk_shz0 psegsAS mem' SP 4096
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem' (SP - 4096) 4096.

Section Callee.
  Context {rc : runConstT}.

   
  Lemma memsetSA_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (SP dst c n : Z) (junk : list byte),
    sp = Z_to_bv 64 SP -> 0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 -> 0 <= c < 2 ^ 64 ->
    rw_cells psegsAS mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz psegsAS mem dst n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mem dst n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mem -> mem_inv psegsAS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 c -> a2 = Z_to_bv 64 n ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG dst n ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG dst n) ->
    evtF psegsAS RNG (memsetSA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem SP dst c n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.A6A_ASAN_MEMSET) fc None mem (seg_rom psegsAS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem SP dst c n
      junk ESP. intros D0 N0 DN C0 RW0 SZW RT0 MI0 HL S47 SZS MAPS. intros.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    eapply evtF_mono.
    - change psegsAS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst c n junk);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK; rewrite ?US; eassumption.
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      split.
      { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.agree_out_munch _ _ _ AG) as MU3.
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.fr_ivs stk_out] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. exact MU3. }
      split; [apply wmono_grow; exact GR|].
      split; [exact MI3|]. split; [exact RW|]. split; [exact SZ|].
      intros x Hx. apply GR. eapply (MAPS x). exact Hx.
  Qed.
End Callee.

 
 
 
 
Definition zjunkSA (bs : list byte) : Z := bytes_le_to_Z bs.

Lemma zjunkSA_range : forall bs, length bs = 8%nat -> 0 <= zjunkSA bs < 2^64.
Proof.
  intros bs L. unfold zjunkSA. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.

Lemma junk8_C8SA : forall bs : list byte, length bs = 8%nat -> cells_bytes [C8 (Z_to_bv 64 (zjunkSA bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. rewrite app_nil_r.
  pose proof (zjunkSA_range bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunkSA. rewrite <- L. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.Z_to_le_bytes_to_Z.
Qed.

Lemma le8_zeroSA : le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8. Proof. vm_compute. reflexivity. Qed.
Lemma le4_zeroSA : le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4. Proof. vm_compute. reflexivity. Qed.
Lemma repeat_app_headSA : forall {A} (x : A) n m l, repeat x n ++ (repeat x m ++ l) = repeat x (n + m) ++ l.
Proof. intros. rewrite repeat_app, app_assoc. reflexivity. Qed.



Lemma vzero_bytesSA : forall p q scr, length scr = 64%nat ->
  cells_bytes (vcells (vzero_tail p q scr)) = le8 (Z_to_bv 64 p) ++ le8 (Z_to_bv 64 q) ++ repeat (Z_to_bv 8 0) 568 ++ scr.
Proof.
  intros p q scr L. unfold vcells, vcells_lo, vcells_hi, vzero_tail, hbytes. cbn [cells_bytes cbytes app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len
    mv_repeats mv_terse mv_step_max mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed
    mv_alloc_base mv_out_bytes mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch].
  rewrite hcells_zero_bytes, !le8_zeroSA, !le4_zeroSA. rewrite !repeat_app_headSA, app_nil_r. reflexivity.
Qed.

Lemma vzero_recastSA : forall m A j0,
  rw_cells psegsAS m A [CB 16 j0; CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  VAT psegsAS m A (vzero_tail (zjunkSA (firstn 8 j0)) (zjunkSA (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytesSA by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8SA (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8SA (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.

 
 
 
 
Definition SA_TR_RM1 : Z := (addr! (AddrAS.f_target_run + 0x47c)).
Definition SA_TR_RM2 : Z := (addr! (AddrAS.f_target_run + 0x524)).
Definition SA_TR_RM3 : Z := (addr! (AddrAS.f_target_run + 0x5c0)).
Definition SA_TR_RM4 : Z := (addr! (AddrAS.f_target_run + 0x654)).
 
Definition SA_TR_RTEST : Z := (addr! (AddrAS.f_target_run + 0x6d0)).



Definition fresh_vmcSA (k : saconst) (CL ab : Z) : vmc :=
  VMC (pk_pay k) (pk_pay_len k) 0 0 0 (pk_cfg k) CL (cfg_repeats (pk_c0 k)) (cfg_terse (pk_c0 k)) (cfg_step_max (pk_c0 k))
      0 0 0 0 0 0 3 0 0 0 ab 0 0 SA_FNV_BASIS (pk_seed k) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

 
Definition rpre_wsSA (V S1 : Z) : list (Z * Z) :=
  [(S1 + 320, S1 + 328); (V, V + 648); (AddrAS.d_ihdr, AddrAS.d_ihdr + 48); (S1 - 4096, S1);
   (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096))].

 
Lemma SA_IHDR_al : AddrAS.d_ihdr mod 64 = 0.
Proof. vm_compute. reflexivity. Qed.



Definition rblk_wsSA (A t V SC S1 : Z) : list (Z * Z) :=
  [(A, A + t); (V + 176, V + 192); (SC, SC + 8); (S1 - 4096, S1);
   (shadow_of (S1 - 4096), shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096))].



Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
Local Ltac sassum := match goal with H : ?G |- ?G => exact H end.

Section TrR.
  Context {rc : runConstT}.

  

  Lemma SA_tr_Rpre : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af r1 rep CL ab : Z)
      (k : saconst) (X : sascr) (sh sn st bits : word) (pad j0 j1 ih : list byte) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
     
    HIGHMEM_LO + 4096 <= S1 -> S1 + 512 <= 2^47 -> rng RNG S1 408 -> V = FB + SA_V_OFF ->
    rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r1 X sh sn st pad)) ->
    rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 r1)] ->
    rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r1 X sh sn st pad)) ->
    0 <= rep < 2^64 -> 0 <= pk_pay k < 2^64 -> 0 <= pk_pay_len k < 2^64 -> 0 <= CL < 2^64 ->
    0 <= pk_cfg k < 2^64 -> 0 <= pk_c0 k < 256 -> 0 <= pk_seed k < 2^64 -> 0 <= ab < 2^31 ->
     
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4096 -> V mod 8 = 0 -> amem_rng V 656 -> rng RNG V 648 ->
    rw_cells psegsAS m V [CB 16 j0; CB 632 j1] -> shz0 psegsAS m V 648 ->
    shw psegsAS m (ArmStmtSA.vhullA_lo V) (ArmStmtSA.vhullA_hi V - ArmStmtSA.vhullA_lo V) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG (V + 16) 632 ->
     
    rw_cells psegsAS m AddrAS.d_ihdr [CB 48 ih] -> shz0 psegsAS m AddrAS.d_ihdr 48 ->
    shw psegsAS m AddrAS.d_ihdr 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG AddrAS.d_ihdr 48 ->
    rw_cells psegsAS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegsAS m' V (fresh_vmcSA k CL ab) ->
       rw_cells psegsAS m' S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r1 X sh sn st pad)) ->
       rw_cells psegsAS m' (S1 + 320) [C8 (Z_to_bv 64 rep)] ->
       rw_cells psegsAS m' (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r1 X sh sn st pad)) ->
       rw_cells psegsAS m' AddrAS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       rw_cells psegsAS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
       munch (rpre_wsSA V S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk_shz0 psegsAS m' S1 4096 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM1) y5 y6 y7 (Z_to_bv 64 SA_ZSZ_A) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 SA_ZSZ_A) x20 (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17
                                  x19 x20 (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 SA_REPEAT_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS RR P1 P2 P3 PCF C0R P6 AB VI VSP V8 AV RV VC SZV VHW WSV
      IHC SZI IHW WSI AEF RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0S in *. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + SA_V_OFF + 16 = V + 16) by lia.
    assert (E176 : FB + SA_V_OFF + 176 = V + 176) by lia.
    unfold sa_tr_slot_cells in SLP, SLS. cbn [firstn skipn] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rpre_wsSA V S1) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold rpre_wsSA, SA_REPEAT_HEAD, SA_TR_RM1, PAEF_BLOCK,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM in *.
     
    apply (proj1 (Startup_kit.rw_cells_app psegsAS m V [CB 16 j0] [CB 632 j1])) in VC. destruct VC as [V0 V1].
    cbn [cells_size csize Nat.add] in V1. replace (V + Z.of_nat 16) with (V + 16) in V1 by lia.
    assert (SZ16 : shz psegsAS m (V + 16) 632).
    { apply shz0_shz; [lia| lia|]. eapply shz0_sub; [| | | | | exact SZV]; lia. }
    assert (AW16 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (V + 16) 632).
    { split; [clear - AV; unfold amem_rng, SHB, HIGHMEM_LO in *; destruct AV as [AV|AV]; [left| right]; lia|].
      split; [lia|]. exists (ArmStmtSA.vhullA_lo V), (ArmStmtSA.vhullA_hi V).
      unfold ArmStmtSA.vhullA_lo, ArmStmtSA.vhullA_hi, VSIZE in *.
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS. exact VHW. }
    clear SZV VHW.
    pose proof (munch_refl [(S1 + 320, S1 + 328)] m) as MUs.
     
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (HAs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(S1 + 320, S1 + 328)])
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem;
            apply Forall_cons; [cbn; unfold amem_rng, HIGHMEM_LO; right; lia| apply Forall_nil]);
      assert (SZ16k : shz psegsAS mk (V + 16) 632)
        by (eapply shz_munch_bandSA; [exact SZ16| exact MUs| exact HAs| lia| lia| lia]);
      assert (SZSk : stk_shz0 psegsAS mk S1 4096)
        by (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
            [exact SZS| exact MUs| exact HAs| lia| lia| lia]);
      assert (RTk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MUs| exact WM|];
            intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx;
            cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AW16k : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mk (V + 16) 632)
        by (destruct AW16 as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM]);
      assert (SZIk : shz0 psegsAS mk AddrAS.d_ihdr 48)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
            [exact SZI| exact MUs| exact HAs| lia| lia| lia])
    end.
    clear MUs HAs SZ16 SZS MAPS AW16.
    assert (SHL : AddrAS.img_hi <= shadow_of (S1 - 4096))
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos (S1 - 4096) (2 ^ 3)); lia).
     
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 (V + 16) 0 632 j1).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZ16k| exact AW16k]
         | |- 0 < _ -> _ => intros _; exact WSV
         | |- rw_cells _ _ _ _ => exact V1
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RV| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
     
    assert (VZ : VAT psegsAS m1 V (vzero_tail (zjunkSA (firstn 8 j0)) (zjunkSA (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
    { apply vzero_recastSA. apply (proj2 (Startup_kit.rw_cells_app psegsAS m1 V [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
      split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (V + Z.of_nat 16) with (V + 16) by lia. exact PC. }
    clear V0 PC. unfold vzero_tail in VZ. vat_open VZ.
    pose proof (munch_refl [(V, V + 648)] m1) as MUv.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep.
     
    zstep.
    eapply evtF_cut; [eapply (A_aef_count_spec RNG); [exact AEF| lia| exact RIMG]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    zstep. zstep. zstep. zstep. zstep.
     
    assert (HAv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(V, V + 648)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem.
      apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold amem_rng, SHB, HIGHMEM_LO.
      destruct VR2 as [VR2|VR2]; [left| right]; lia. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZIk2 : shz psegsAS mk AddrAS.d_ihdr 48)
        by (apply shz0_shz; [lia| lia|]; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.shz0_munchA;
            [exact SZI| exact MU|];
            let s := eval vm_compute in (shadow_of AddrAS.d_ihdr) in change (shadow_of AddrAS.d_ihdr) with s;
            let k := eval vm_compute in (Z.of_nat (nshz AddrAS.d_ihdr 48)) in change (Z.of_nat (nshz AddrAS.d_ihdr 48)) with k;
            cbn [disjoint_from]; repeat split; lia);
      assert (SZSk2 : stk_shz0 psegsAS mk S1 4096)
        by (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
            [exact PC0| exact MUv| exact HAv| lia| lia| lia]);
      assert (RTk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA mk)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
            intros xx Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_hclearA.A_rt_pages in Hx;
            cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk (S1 - 4096) 4096)
        by (intros xx Hx; rewrite MUv; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AWIk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win mk AddrAS.d_ihdr 48)
        by (split; [unfold amem_rng, SHB; left; lia|]; split; [lia|];
            exists AddrAS.d_ihdr, (AddrAS.d_ihdr + 64); split; [exact SA_IHDR_al|];
            split; [rewrite Z.add_mod by lia; rewrite SA_IHDR_al; reflexivity|]; split; [lia|];
            split; [lia|];
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs with psegsAS; unfold shw in *;
            eapply wr_at_transport; [exact IHW| exact WM])
    end.
    clear SZ16k SZSk RTk MAPk AW16k SZIk MUv HAv PC0 POST.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 AddrAS.d_ihdr 0 48 ih).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk2| exact AWIk2]
         | |- 0 < _ -> _ => intros _; exact WSI
         | |- rw_cells _ _ _ _ => exact IHC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RTk2
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk2
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPk2
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    

    zstep. zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep.
    eapply K; try sassum.
    all: first [ (unfold fresh_vmcSA; vat_close; exact VZ)
               | match goal with H : rw_cells _ _ AddrAS.d_ihdr [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)]
                                 |- _ => exact H end
               | (unfold sa_tr_slot_cells; cbn [firstn skipn]; rewrite ?E16, ?E176; eassumption) ].
  Qed.

  

  Lemma SA_tr_R1 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af r CL A SA : Z)
      (k : saconst) (X : sascr) (sh sn st : word) (pad : list byte)
      (c : vmc) (w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 512 <= 2^47 -> rng RNG S1 408 -> V = FB + SA_V_OFF ->
    rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
     
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegsAS m V c -> vmc_wf c -> mv_live c = 0 ->
     
    AddrAS.img_hi <= A -> A + 8208 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 8216 ->
    (V + 648 <= A \/ A + 8208 <= V) ->
    rw_cells psegsAS m A [CB 8208 junk] -> shz psegsAS m A 8208 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A 8208 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG A 8208 -> rng RNG A 8208 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegsAS m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
     
    rw_cells psegsAS m AddrAS.d_sc_in [C8 w] ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 SA_ZSZ_A)] ->
       rw_cells psegsAS m' (A + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))] ->
       VAT psegsAS m' V (set_arena c A 8208) ->
       rw_cells psegsAS m' AddrAS.d_sc_in [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegsAS m' S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       rw_cells psegsAS m' (S1 + 320) [C8 (Z_to_bv 64 r)] ->
       rw_cells psegsAS m' (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       munch (rblk_wsSA A 8208 V AddrAS.d_sc_in S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk_shz0 psegsAS m' S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM2) y5 y6 y7 (Z_to_bv 64 SA_ZSZ_B) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 SA_ZSZ_B) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM1) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16
                                  x17 (Z_to_bv 64 SA_ZSZ_A) x20 (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 SA_TR_RM1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0S in *. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + SA_V_OFF + 16 = V + 16) by lia.
    assert (E176 : FB + SA_V_OFF + 176 = V + 176) by lia.
    unfold sa_tr_slot_cells in SLP, SLS. cbn [firstn skipn] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_wsSA A 8208 V AddrAS.d_sc_in S1) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold rblk_wsSA, SA_TR_RM1, SA_TR_RM2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 8216 <= SHB \/ HIGHMEM_LO <= A /\ A + 8216 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2, AR2. unfold SHB in SAL. clear AV AA.
     
    assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
     
    unfold SA_SCI_BASE, SA_SCO_BASE, SA_SCD_BASE, SA_SCW_BASE in SLP.
     
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
     
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 8208 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegsAS W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zero_block_splitA m1 A 8192 ltac:(lia) H) as [BH BP];
      clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_in, AddrAS.d_sc_in + 8)] m1) as MU2.
     
    assert (SAB : SA + 2 <= A \/ A + 8208 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep.
    assert (EA8 : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1) by (rewrite <- (shr3_off A 1 0) by lia; reflexivity).
    rewrite EA8. clear EA8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_in, AddrAS.d_sc_in + 8)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
        unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold sa_tr_slot_cells; cbn [firstn skipn]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
                  [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  

  Lemma SA_tr_R2 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af r CL A SA : Z)
      (k : saconst) (X : sascr) (sh sn st : word) (pad : list byte)
      (c : vmc) (w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 512 <= 2^47 -> rng RNG S1 408 -> V = FB + SA_V_OFF ->
    rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegsAS m V c -> vmc_wf c -> mv_live c = 8208 ->
    AddrAS.img_hi <= A -> A + 16400 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 16408 ->
    (V + 648 <= A \/ A + 16400 <= V) ->
    rw_cells psegsAS m A [CB 16400 junk] -> shz psegsAS m A 16400 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A 16400 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG A 16400 -> rng RNG A 16400 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegsAS m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 w] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 SA_ZSZ_B)] ->
       rw_cells psegsAS m' (A + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))] ->
       VAT psegsAS m' V (set_arena c A 24608) ->
       rw_cells psegsAS m' AddrAS.d_sc_out [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegsAS m' S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       rw_cells psegsAS m' (S1 + 320) [C8 (Z_to_bv 64 r)] ->
       rw_cells psegsAS m' (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       munch (rblk_wsSA A 16400 V AddrAS.d_sc_out S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk_shz0 psegsAS m' S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM3) y5 y6 y7 (Z_to_bv 64 SA_ZSZ_C) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 SA_ZSZ_C) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM2) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16
                                  x17 (Z_to_bv 64 SA_ZSZ_B) x20 (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 SA_TR_RM2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0S in *. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + SA_V_OFF + 16 = V + 16) by lia.
    assert (E176 : FB + SA_V_OFF + 176 = V + 176) by lia.
    unfold sa_tr_slot_cells in SLP, SLS. cbn [firstn skipn] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_wsSA A 16400 V AddrAS.d_sc_out S1) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold rblk_wsSA, SA_TR_RM2, SA_TR_RM3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 16408 <= SHB \/ HIGHMEM_LO <= A /\ A + 16408 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2, AR2. unfold SHB in SAL. clear AV AA.
    assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    unfold SA_SCI_BASE, SA_SCO_BASE, SA_SCD_BASE, SA_SCW_BASE in SLP.
     
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 16400 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegsAS W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zero_block_splitA m1 A 16384 ltac:(lia) H) as [BH BP];
      clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_out, AddrAS.d_sc_out + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 16400 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep.
    assert (EA8 : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1) by (rewrite <- (shr3_off A 1 0) by lia; reflexivity).
    rewrite EA8. clear EA8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_out, AddrAS.d_sc_out + 8)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
        unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold sa_tr_slot_cells; cbn [firstn skipn]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
                  [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  

  Lemma SA_tr_R3 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af r CL A SA : Z)
      (k : saconst) (X : sascr) (sh sn st : word) (pad : list byte)
      (c : vmc) (w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 512 <= 2^47 -> rng RNG S1 408 -> V = FB + SA_V_OFF ->
    rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegsAS m V c -> vmc_wf c -> mv_live c = 24608 ->
    AddrAS.img_hi <= A -> A + 32784 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 32792 ->
    (V + 648 <= A \/ A + 32784 <= V) ->
    rw_cells psegsAS m A [CB 32784 junk] -> shz psegsAS m A 32784 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A 32784 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG A 32784 -> rng RNG A 32784 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegsAS m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegsAS m AddrAS.d_sc_dict [C8 w] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 SA_ZSZ_C)] ->
       rw_cells psegsAS m' (A + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       VAT psegsAS m' V (set_arena c A 57392) ->
       rw_cells psegsAS m' AddrAS.d_sc_dict [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegsAS m' S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       rw_cells psegsAS m' (S1 + 320) [C8 (Z_to_bv 64 r)] ->
       rw_cells psegsAS m' (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       munch (rblk_wsSA A 32784 V AddrAS.d_sc_dict S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk_shz0 psegsAS m' S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM4) y5 y6 y7 (Z_to_bv 64 SA_ZSZ_C) y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 SA_ZSZ_C) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM3) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16
                                  x17 (Z_to_bv 64 SA_ZSZ_C) x20 (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 SA_TR_RM3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0S in *. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + SA_V_OFF + 16 = V + 16) by lia.
    assert (E176 : FB + SA_V_OFF + 176 = V + 176) by lia.
    unfold sa_tr_slot_cells in SLP, SLS. cbn [firstn skipn] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_wsSA A 32784 V AddrAS.d_sc_dict S1) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold rblk_wsSA, SA_TR_RM3, SA_TR_RM4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_SYM in *.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 32792 <= SHB \/ HIGHMEM_LO <= A /\ A + 32792 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2, AR2. unfold SHB in SAL. clear AV AA.
    assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    unfold SA_SCI_BASE, SA_SCO_BASE, SA_SCD_BASE, SA_SCW_BASE in SLP.
     
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 32784 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegsAS W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zero_block_splitA m1 A 32768 ltac:(lia) H) as [BH BP];
      clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_dict, AddrAS.d_sc_dict + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 32784 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep.
    assert (EA8 : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1) by (rewrite <- (shr3_off A 1 0) by lia; reflexivity).
    rewrite EA8. clear EA8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_dict, AddrAS.d_sc_dict + 8)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
        unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold sa_tr_slot_cells; cbn [firstn skipn]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
                  [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

  

  Lemma SA_tr_R4 : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB af r CL A SA : Z)
      (k : saconst) (X : sascr) (sh sn st : word) (pad : list byte)
      (c : vmc) (w : word) (junk : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4096 <= S1 -> S1 + 512 <= 2^47 -> rng RNG S1 408 -> V = FB + SA_V_OFF ->
    rw_cells psegsAS m S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    rw_cells psegsAS m (S1 + 320) [C8 (Z_to_bv 64 r)] ->
    rw_cells psegsAS m (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4096 -> amem_rng V 656 -> rng RNG V 648 ->
    VAT psegsAS m V c -> vmc_wf c -> mv_live c = 57392 ->
    AddrAS.img_hi <= A -> A + 32784 <= S1 - 4096 -> A mod 16 = 0 -> amem_rng A 32792 ->
    (V + 648 <= A \/ A + 32784 <= V) ->
    rw_cells psegsAS m A [CB 32784 junk] -> shz psegsAS m A 32784 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m A 32784 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng RNG A 32784 -> rng RNG A 32784 ->
    SA = Z.shiftr A 3 + SHB -> SHB <= SA -> SA + 2 <= shadow_of (S1 - 4096) ->
    u8ro psegsAS m SA (repeat (Z_to_bv 8 0) 2) -> rng RNG SA 2 ->
    rw_cells psegsAS m AddrAS.d_sc_win [C8 w] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (S1 - 4096) 4096 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (S1 - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       rw_cells psegsAS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 SA_ZSZ_C)] ->
       rw_cells psegsAS m' (A + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
       VAT psegsAS m' V (set_arena c A (SA_ZSZ_A + SA_ZSZ_B + SA_ZSZ_C + SA_ZSZ_C)) ->
       rw_cells psegsAS m' AddrAS.d_sc_win [C8 (Z_to_bv 64 (A + 16))] ->
       rw_cells psegsAS m' S1 (firstn 40 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       rw_cells psegsAS m' (S1 + 320) [C8 (Z_to_bv 64 r)] ->
       rw_cells psegsAS m' (S1 + 328) (skipn 41 (sa_tr_slot_cells FB (shadow_of FB) FB k af r X sh sn st pad)) ->
       munch (rblk_wsSA A 32784 V AddrAS.d_sc_win S1) m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       stk_shz0 psegsAS m' S1 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (S1 - 4096) 4096 ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RTEST) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17
                      (Z_to_bv 64 SA_ZSZ_C) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 CL) y28 y29 y30 y31)
             F (Z_to_bv 64 AddrAS.f_tramp_sysm_reset) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RM4) x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16
                                  x17 (Z_to_bv 64 SA_ZSZ_C) x20 (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 SA_TR_RM4) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B RS EV SLP SLR SLS VI VSP AV RV V0 WFC LIVE AI ASP A16 AA BV BC SZA AWA WSA RA
      ESA SAL SAS SAZ RSA SCC RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0S in *. unfold HIGHMEM_LO in HSP.
    assert (E16 : FB + SA_V_OFF + 16 = V + 16) by lia.
    assert (E176 : FB + SA_V_OFF + 176 = V + 176) by lia.
    unfold sa_tr_slot_cells in SLP, SLS. cbn [firstn skipn] in SLP, SLS. rewrite E16 in SLP. rewrite E176 in SLS.
    pose proof (munch_refl (rblk_wsSA A 32784 V AddrAS.d_sc_win S1) m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold rblk_wsSA, SA_TR_RM4, SA_TR_RTEST in *.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4096)
                  /\ shadow_of (S1 - 4096) + Z.of_nat (nshz (S1 - 4096) 4096) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    assert (AR2 : A + 32792 <= SHB \/ HIGHMEM_LO <= A /\ A + 32792 <= 2 ^ 47)
      by (clear - AA; unfold amem_rng in AA; destruct AA as [AA|AA]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2, AR2. unfold SHB in SAL. clear AV AA.
    assert (A8 : A mod 8 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    unfold SA_SCI_BASE, SA_SCO_BASE, SA_SCD_BASE, SA_SCW_BASE in SLP.
     
    zstep. brF_f Br. clear Br. zstep. zstep. zstep. zstep.
    vat_open V0. rewrite LIVE in V0.
    lazymatch type of SAZ with ?T0 => change (id T0) in SAZ end.
    call (memsetSA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ S1 A 0 32784 junk).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZA| exact AWA]
         | |- 0 < _ -> _ => intros _; exact WSA
         | |- rw_cells _ _ _ _ => exact BC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPS
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| exact RA]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
    unfold id in SAZ.
    lazymatch type of MU with munch ?W _ _ => apply (u8ro_transport psegsAS W m m1 SA _) in SAZ; [| exact MU|] end.
    2:{ cbn [disjoint_from]. rewrite repeat_length. cbn [Z.of_nat Pos.of_succ_nat Pos.succ].
        destruct AR2 as [AR2|AR2]; destruct VR2 as [VR2|VR2]; repeat split; lia. }
    match goal with H : rw_cells _ m1 A [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)] |- _ =>
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_zallocA.zero_block_splitA m1 A 32768 ltac:(lia) H) as [BH BP];
      clear H end.
    pose proof (munch_refl [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_win, AddrAS.d_sc_win + 8)] m1) as MU2.
    assert (SAB : SA + 2 <= A \/ A + 32784 <= SA) by (destruct AR2 as [AR2|AR2]; [right| left]; lia).
    assert (SAV : SA + 2 <= V \/ V + 648 <= SA) by (destruct VR2 as [VR2|VR2]; [right| left]; lia).
    assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
     
    zstep. zstep. rewrite <- ESA. shz_rd SAZ 0. fix0. zstep. zstep. if_true.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep.
    assert (EA8 : Z.shiftr (A + 8) 3 = Z.shiftr A 3 + 1) by (rewrite <- (shr3_off A 1 0) by lia; reflexivity).
    rewrite EA8. clear EA8. replace (Z.shiftr A 3 + 1 + SHB) with (SA + 1) by (rewrite ESA; ring).
    shz_rd SAZ 1. zstep. zstep. if_true.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep.
    assert (HA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem
                    [(A, A + 16); (V + 176, V + 192); (AddrAS.d_sc_win, AddrAS.d_sc_win + 8)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem;
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd];
        unfold amem_rng, SHB, HIGHMEM_LO.
      - destruct AR2 as [AR2|AR2]; [left| right]; lia.
      - destruct VR2 as [VR2|VR2]; [left| right]; lia.
      - left; lia. }
    eapply K.
    all: try sassum_ce.
    all: try sassum.
    all: first [ (vat_close; exact V0)
               | (unfold sa_tr_slot_cells; cbn [firstn skipn]; rewrite ?E16, ?E176; eassumption)
               | (unfold stk_shz0 in *; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band;
                  [eassumption| exact MU2| exact HA2| lia| lia| lia])
               | (intros xx Hx; rewrite MU2; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia])
               | idtac ].
  Qed.

   
  Lemma stk_shz0_4112SA : forall (m : word -> option byte) S1, S1 mod 16 = 0 -> HIGHMEM_LO + 4112 <= S1 ->
    S1 <= 2 ^ 47 -> shz0 psegsAS m (S1 - 4112) 16 -> stk_shz0 psegsAS m S1 4096 -> stk_shz0 psegsAS m S1 4112.
  Proof.
    intros m S1 M16 HL HH L16 SZ. unfold stk_shz0 in *.
    assert (P8 : (S1 - 4112) mod 8 = 0) by (clear - M16; Z.div_mod_to_equations; lia).
    assert (P8' : (S1 - 4112 + 16) mod 8 = 0) by (clear - M16; Z.div_mod_to_equations; lia).
    replace (S1 - 4096) with (S1 - 4112 + 16) in SZ by lia.
    assert (E : shz0 psegsAS m (S1 - 4112) (16 + 4096))
      by (apply shz0_app; [unfold HIGHMEM_LO in HL; lia| lia| lia| exact P8| exact P8'| lia| exact L16| exact SZ]).
    exact E.
  Qed.

  

  Lemma tsr_atSA : forall (RNG : footprint) (SPF lo : Z)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (sy : SysState.sysS),
    HIGHMEM_LO + 4112 <= SPF -> SPF <= 2 ^ 47 -> SPF mod 16 = 0 ->
    AddrAS.img_hi <= lo -> lo <= SPF - 4112 -> 164 <= bv_unsigned tp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m sy -> stk psegsAS m lo SPF -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m SPF 4112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG lo (SPF - lo) ->
    evtF psegsAS RNG
      (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
         ms' = MS (mkR ra (Z_to_bv 64 SPF) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom psegsAS)
         /\ munch [(SPF - 4112, SPF); (AddrAS.d_fabsent - 1054208, AddrAS.d_fabsent + 1624);
                   (shadow_of (SPF - 4112), shadow_of (SPF - 4112) + Z.of_nat (nshz (SPF - 4112) 4112))] m m'
         /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\ stk psegsAS m' lo SPF /\ stk_shz0 psegsAS m' SPF 4112
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (SysState.sysm_reset sy))
      (MS (mkR ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAS.f_tramp_sysm_reset) fc None m (seg_rom psegsAS)).
  Proof.
    intros until sy. intros HSP S47 S16 LOI LOS TP SC ST MI SZS RT RIS SAS RIMG RLO.
    unfold HIGHMEM_LO in HSP.
    assert (US : bv_unsigned (Z_to_bv 64 SPF) = SPF) by (apply unsigned_lit; lia).
    eapply evtF_mono.
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.F_tramp_sysm_reset.tramp_sysm_resetSA_spec rc RNG
                ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m sy lo).
      + unfold TrampSysStmt.sys_pre, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.SYS_ICPT_STK,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK. rewrite US.
        split; [exact SC|]. split; [exact ST|]. split; [lia|]. split; [exact MI|].
        split; [left; unfold TrampSysStmt.SYS_END; lia| exact TP].
      + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_icpt_preA,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.SYS_ICPT_STK,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK. rewrite US.
        split; [exact LOI|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [exact S16|].
        split; [exact SZS|]. split; [exact RT|]. split; [exact RIS| exact SAS].
      + exact RIMG.
      + rewrite US. exact RLO.
    - cbv beta. intros ms' (r & PO).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_postA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.stk_shadow_ivlA,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.RESET_DEPTH_A,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.SYS_ICPT_STK,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.AM_STK in PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      E & MU & WM & MI' & ST' & SZ' & SC').
      rewrite US in MU, ST', SZ'. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in MU. cbn [app] in MU.
      exists r, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
      split; [exact ST'|]. split; [exact SZ'| exact SC'].
  Qed.

  

  Lemma SA_tr_RT : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB lo : Z) (c : vmc)
      (sy : SysState.sysS) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4112 <= S1 -> S1 + 512 <= 2^47 -> S1 mod 16 = 0 ->
    AddrAS.img_hi <= lo -> lo <= S1 - 4112 ->
    AddrAS.img_hi <= V -> V + 648 <= S1 - 4112 -> amem_rng V 656 -> rng RNG V 648 -> VAT psegsAS m V c -> vmc_wf c ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m sy -> stk psegsAS m lo S1 -> mem_inv psegsAS m ->
    stk_shz0 psegsAS m S1 4112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA m RNG ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG lo (S1 - lo) ->
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegsAS m' V c ->
       munch [(S1 - 4112, S1); (AddrAS.d_fabsent - 1054208, AddrAS.d_fabsent + 1624);
              (shadow_of (S1 - 4112), shadow_of (S1 - 4112) + Z.of_nat (nshz (S1 - 4112) 4112))] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo S1 -> stk_shz0 psegsAS m' S1 4112 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' (SysState.sysm_reset sy) ->
       evtF psegsAS RNG Q
         (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RTEST) y5 y6 y7 (Z_to_bv 64 (mv_prog_len c))
                      (Z_to_bv 64 (mv_pc c)) y12 y13 y14 y15 y16 y17 x19 x20 x21 y28 y29 y30 y31)
             F (Z_to_bv 64 (if mv_pc c <? mv_prog_len c then SA_LOOP_HEAD else SA_TD_HEAD)) fc None m'
             (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (lregs0S GP SPE S1 V FB (Z_to_bv 64 SA_TR_RTEST) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  x19 x20 x21 x28 x29 x30 x31)
                          F (Z_to_bv 64 AddrAS.f_tramp_sysm_reset) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31.
    intros HSP S1B S16 LOI LOS VI VSP AV RV V0 WFC SC ST MI SZS RT RIS SAS RIMG RLO K.
    unfold lregs0S in *.
    assert (TP : 164 <= bv_unsigned (Z_to_bv 64 RATP_A)) by (intro HX; vm_compute in HX; discriminate HX).
    pose proof (wf_prog_len c WFC) as R1. pose proof (wf_pc c WFC) as R2. unfold zu64 in R1, R2.
    pose proof (munch_refl [(S1 - 4112, S1); (AddrAS.d_fabsent - 1054208, AddrAS.d_fabsent + 1624);
                            (shadow_of (S1 - 4112), shadow_of (S1 - 4112) + Z.of_nat (nshz (S1 - 4112) 4112))] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (S1 - 4112)
                  /\ shadow_of (S1 - 4112) + Z.of_nat (nshz (S1 - 4112) 4112) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW, HSP. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2. clear AV.
    unfold SA_TR_RTEST in *.
    vat_open V0.
    call (tsr_atSA RNG S1 lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sy).
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells _ _ => exact SC
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeIF6a.rt_imem_slots _ => exact RIS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmt2SA.sys_asanA _ _ => exact SAS
         | |- rng _ AddrAS.img_lo _ => exact RIMG
         | |- rng _ _ _ => exact RLO
         | |- ?G => first [ exact TP | (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
     
    zstep. zstep. zstep.
    unfold SA_LOOP_HEAD, SA_TD_HEAD in K.
    destruct (Z.ltb_spec (mv_pc c) (mv_prog_len c)) as [LT|GE].
    - brF_f Br. clear Br. try (rewrite (proj2 (Z.ltb_lt _ _) LT) in K).
      eapply K; try sassum_ce; try sassum; first [ (vat_close; exact V0) | eassumption ].
    - brF_t Br. clear Br. try (rewrite (proj2 (Z.ltb_ge _ _) GE) in K).
      eapply K; try sassum_ce; try sassum; first [ (vat_close; exact V0) | eassumption ].
  Qed.
End TrR.
