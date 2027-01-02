(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SAU22_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x2584)).
Definition SAU22_RET_WI : Z := (addr! (AddrAUS.f_dsl_step + 0x2590)).
Definition SAU22_RET_STAGE : Z := (addr! (AddrAUS.f_dsl_step + 0x25c0)).
Definition SAU22_RET_SYNC : Z := (addr! (AddrAUS.f_dsl_step + 0x2610)).
Definition SAU22_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x265c)).
Definition SAU22_RET_NM : Z := (addr! (AddrAUS.f_dsl_step + 0x2668)).
Definition SAU22_STATICS : Z := AddrAUS.d_sc_in - 1476.          
Definition SAU22_SPILL : Z := (addr! (AddrAUS.f_dsl_step + 0x25b4)).
Definition SAU22_FMT : Z := AddrAUS.d___str__67.                

Lemma sa22_entry_arm : SAU22_ENTRY = SAU_ARM_ENTRY 22.
Proof. vm_compute. reflexivity. Qed.

 
Lemma zs22_facts : forall pv, amem_rng pv 112 ->
  0 <= pv /\ pv + 112 <= 2 ^ 47 /\ (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB).
Proof.
  intros pv H. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  change (2 ^ 47) with 140737488355328 in *. destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

Section SAU22Walk.
  Context {rc : runConstT}.

   
  Lemma sa22_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SAU22_RET_WI) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 0) x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz AddrAUS.f_want_inf) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz SAU22_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU22_ENTRY, SAU22_RET_WI in *.
     
    zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma sa22_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv scin : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 -> 0 <= scin < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz scin)] -> rng RNG AddrAUS.d_sc_in 8 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> scin = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz scin) x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 (wz SAU22_STATICS) x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 -> scin <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz scin) (wz 8192) (wz 2) x14 x15 x16 x17
                         x18 x19 x20 x21 (wz pv) x23 (wz SAU22_STATICS) x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz SAU22_SPILL) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                      FR (wz SAU22_RET_WI) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR SCR MI SC RSC KS0 KS1 KC.
    unfold SAU22_RET_WI, SAU22_SPILL, SAU22_STATICS, SAU_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep.
      destruct (Z.eq_dec scin 0) as [DZ|DNZ].
      + subst scin. brF_f B1. try clear B1.
         
        zstep. exact (KS1 PNZ eq_refl).
      + brF_t B1. try clear B1.
         
        zstep. zstep. zstep. exact (KC PNZ DNZ).
  Qed.

  

  Lemma sa22_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv DI : Z) (nw w0 w8 : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x27 x28 x29 x30 x31 : word),
    pv mod 8=0 -> amem_rng pv 112 -> 0 < DI < 2^64 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz DI)] -> rw_cells psegsAUS m pv [C8 w0; C4 w8] ->
    u8ro psegsAUS m (shadow_of pv) [Z_to_bv 8 0] -> u8ro psegsAUS m (shadow_of (pv + 8)) [Z_to_bv 8 0] ->
    rng RNG AddrAUS.d_sc_in 8 -> rng RNG pv 12 -> rng RNG (shadow_of pv) 14 ->
    (forall m', munch [(pv, pv + 12)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' pv [C8 (wz DI); C4 nw] ->
       forall (y11 : word),
       evtF psegsAUS RNG Q (MS (mkR (wz SAU22_RET_SYNC) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) y11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 (wz (pv + 8)) (wz pv) nw (wz SAU22_STATICS) (wz (shadow_of pv)) (wz SHB) (wz (shadow_of (pv + 8))) x28 x29 x30 x31)
                      FR (wz AddrAUS.f_inflateSync) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 nw x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz pv) x23 (wz SAU22_STATICS) x25 (wz SHB) x27 x28 x29 x30 x31)
                      FR (wz SAU22_RET_STAGE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros AL ZR DIR MI CI C0 SH0 SH8 RCI R0 RS0 K.
    unfold SAU22_RET_STAGE, SAU22_RET_SYNC, SAU22_STATICS, shadow_of in *.
    destruct (zs22_facts pv ZR) as (P0 & PH & PFS).
    pose proof (shr3_leA pv P0) as Q0. pose proof (shr3_rngA pv 8 P0 ltac:(lia)) as G8.
    pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (mask:Z.land pv 7=0) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact AL).
    zstep. zstep. brF_t_by B0 ltac:(first [rewrite mask;reflexivity|lia]).
    zstep. sh1 SH0.
     
    zstep. zstep. zstep. zstep. brF_t0 G0.
     
    zstep. zstep. zstep. zstep. zstep.
    sh1 SH8.
     
    zstep. zstep. brF_t0 G1. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma sa22_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv ai SP : Z) (nw rc1w w16 : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x24 x28 x29 x30 x31 : word),
    0<=SP<2^47 -> rw_cells psegsAUS m (SP+88) [C8(wz vA)] -> rng RNG (SP+88) 8 -> amem_rng pv 112 -> 0 <= ai < 2 ^ 32 ->
    rw_cells psegsAUS m (pv + 8) [C4 (wz ai)] -> ro_cells psegsAUS m (pv + 16) [C8 w16] ->
    u8ro psegsAUS m (shadow_of (pv + 8)) [Z_to_bv 8 0] -> u8ro psegsAUS m (shadow_of (pv + 16)) [Z_to_bv 8 0] ->
    rng RNG pv 24 -> rng RNG (shadow_of pv) 14 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SAU22_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz SAU22_FMT) nw rc1w (wz ai) w16 x16 x17
                         x18 x19 x20 (wz (pv + 8)) (wz pv) nw rc1w (wz (shadow_of pv)) (wz vA) (wz (shadow_of (pv + 8))) x28 x29 x30 x31)
                      FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SP) rc1w x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 (wz (pv + 8)) (wz pv) nw x24 (wz (shadow_of pv)) (wz SHB) (wz (shadow_of (pv + 8))) x28 x29 x30 x31)
                      FR (wz SAU22_RET_SYNC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros SPR PIN SLOT ZR AIR C8' C16 SH8 SH16 R0 RS0 K.
    unfold SAU22_RET_SYNC, SAU22_RET_NOTE, SAU22_FMT, shadow_of in *.
    destruct (zs22_facts pv ZR) as (P0 & PH & PFS).
    pose proof (shr3_leA pv P0) as Q0. pose proof (shr3_rngA pv 8 P0 ltac:(lia)) as G8.
    pose proof (shr3_rngA pv 16 P0 ltac:(lia)) as G16.
    sh1 SH8. sh1 SH16.
     
    zstep. zstep. zstep. brF_t0 G0.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1.
     
    zstep. zstep.
    replace (zx32 (wz ai)) with (wz ai) by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma sa22_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SAU22_RET_NM) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz pv) x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz pv) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                      FR (wz AddrAUS.f_note_msg) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 x21 (wz pv) x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                      FR (wz SAU22_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU22_RET_NOTE, SAU22_RET_NM in *.
     
    zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma sa22_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA pv r : Z) (w0 w8 : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x28 x29 x30 x31 : word),
    amem_rng pv 112 -> -2^31 <= r < 2^31 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m pv [C8 w0; C4 w8] ->
    u8ro psegsAUS m (shadow_of pv) [Z_to_bv 8 0] -> u8ro psegsAUS m (shadow_of (pv + 8)) [Z_to_bv 8 0] ->
    rng RNG pv 12 -> rng RNG (shadow_of pv) 14 ->
    (forall m', munch [(pv, pv + 12)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' pv [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 : word),
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 (wz (if r =? 0 then 0 else 1)) (wz pv) x23 (wz r) (wz (shadow_of pv)) (wz vA) (wz (shadow_of (pv + 8))) x28 x29 x30 x31)
                      FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                         x18 x19 x20 (wz (pv + 8)) (wz pv) x23 (wz r) (wz (shadow_of pv)) (wz vA) (wz (shadow_of (pv + 8))) x28 x29 x30 x31)
                      FR (wz SAU22_RET_NM) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ZR RR MI C0 SH0 SH8 R0 RS0 K.
    unfold SAU22_RET_NM, SAU_DEPI, shadow_of in *.
    destruct (zs22_facts pv ZR) as (P0 & PH & PFS).
    pose proof (shr3_leA pv P0) as Q0. pose proof (shr3_rngA pv 8 P0 ltac:(lia)) as G8.
    pose proof (munch_refl [(pv, pv + 12)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    sh1 SH0.
     
    zstep. zstep. brF_t0 G0. zstep.
    sh1 SH8.
     
    zstep. zstep. brF_t0 G1. zstep. zstep.
    destruct (Z.eq_dec r 0) as [R0'|R1].
    - subst r. cbn [Z.eqb] in K.
       
      zstep. eapply K; eassumption.
    - rewrite (snez_int_nzA r) by lia. rewrite (proj2 (Z.eqb_neq r 0) R1) in K.
      zstep. eapply K; eassumption.
  Qed.
End SAU22Walk.
