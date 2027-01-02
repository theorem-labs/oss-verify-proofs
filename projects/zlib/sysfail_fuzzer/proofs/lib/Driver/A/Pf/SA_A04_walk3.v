(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A04_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
Definition zsblk4 (S1 pv : Z) : Prop :=
  0 <= pv /\ pv + 112 <= 2 ^ 47 /\ 0 <= S1 /\ S1 + 224 <= 2 ^ 47
  /\ (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB)
  /\ (pv + 112 <= S1 \/ S1 + 224 <= pv)
  /\ (Z.shiftr pv 3 + SHB + 14 <= S1 \/ S1 + 224 <= Z.shiftr pv 3 + SHB).

Lemma bv_ltu_lit4A : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

Lemma snez_rc4A : forall rcz, -2^31 <= rcz < 2^31 ->
  Z.b2z (0 <? rcz mod 18446744073709551616) = if rcz =? 0 then 0 else 1.
Proof.
  intros rcz R. destruct (Z.eqb_spec rcz 0) as [->|NZ]; [reflexivity|].
  replace (0 <? rcz mod 18446744073709551616) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. clear - R NZ. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_sub4A : forall oc ao, 0 <= ao <= 16384 -> 0 <= oc <= 16384 -> ao < oc -> bv_swrap 32 (oc - ao) = oc - ao.
Proof. intros oc ao A B L. apply swrap32_id. lia. Qed.

 
Ltac blk4 ZB pv :=
  destruct ZB as (P0 & P1 & S0 & S1H & PS & PF & PFS);
  pose proof (eq_refl : SHB = ltac:(let x := eval vm_compute in SHB in exact x)) as ESHB;
  pose proof (shr3_leA pv ltac:(lia)) as Q0;
  pose proof (shr3_rngA pv 8 ltac:(lia) ltac:(lia)) as G8;
  pose proof (shr3_rngA pv 24 ltac:(lia) ltac:(lia)) as G24;
  pose proof (shr3_rngA pv 32 ltac:(lia) ltac:(lia)) as G32.

Section SA4Walk3.
  Context {rc : runConstT}.

  

  Lemma sa4_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA pv so : Z)
      (w0 w8 w24 w40 w48 w56 w64 w72 w80 : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x12 x13 x14 x15 x16 x17 x18 x19 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    zsblk4 S1 pv -> 0 <= so < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m pv [C8 w0; C4 w8] -> rw_cells psegsAS m (pv + 24) [C8 w24] ->
    rw_cells psegsAS m (S1 + 40) [C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    u8ro psegsAS m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegsAS m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegsAS m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 -> rng RNG (S1 + 40) 48 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 32); (S1 + 40, S1 + 88)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegsAS m' (pv + 24) [C8 (wz so)] ->
       rw_cells psegsAS m' (S1 + 40)
         [C8 x6; C8 w48; C8 x7; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 w80] ->
       forall (y12 y13 : word),
       evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_U16) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz so) y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 (wz so) x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_NF) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ZB DOR MI C0 C24 C40 SH0 SH8 SH24 R0 RS0 R40 K.
    unfold SA4_NF, SA4_RET_U16 in *.
    blk4 ZB pv.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 32); (S1 + 40, S1 + 88)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
    sh1 SH0.
     
    zstep. zstep. zstep. zstep. brF_t0 G0.
     
    zstep. zstep. zstep. zstep.
    sh1 SH8.
     
    zstep. zstep. brF_t0 G1. zstep.
     
    sh1 SH24.
    zstep. zstep. zstep. zstep. zstep. brF_t0 G2.
     
    do 7 zstep.
    first [eapply K; eassumption | idtac "S6GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 pv u : Z)
      (j32 w40 w48 w56 w64 w72 w80 : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    zsblk4 S1 pv -> 0 <= u < 65536 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 32) [C4 j32] ->
    rw_cells psegsAS m (S1 + 40) [C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 -> rng RNG (S1 + 40) 48 ->
    (forall m', munch [(S1 + 40, S1 + 88); (pv + 32, pv + 36)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (pv + 32) [C4 (wz (u mod 16385))] ->
       rw_cells psegsAS m' (S1 + 40) [C8 w40; C8 (wz (u mod 16385)); C8 w56; C8 w64; C8 w72; C8 (wz (pv + 32))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA4_RET_PAR) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz pv) x23 w56 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (Z.shiftr (pv + 32) 3 + SHB)) (wz pv) x23 x24 x25 x26 w56 x28 x29 x30
                                 x31)
                            FR (wz AddrAS.f_deflateParams) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz u) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA4_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ZB UR MI C32 C40 SH32 R0 RS0 R40 K.
    unfold SA4_RET_U16, SA4_RET_PAR in *.
    blk4 ZB pv.
    pose proof (munch_refl [(S1 + 40, S1 + 88); (pv + 32, pv + 36)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep. zstep. zstep. zstep.
    sh1 SH32.
     
    zstep. zstep. brF_t0 G0.
     
    do 11 zstep.
    first [reg16 10 u (fun x : Z => x mod 16385)
          | idtac "S7REG"; match goal with |- ?G => idtac G end; fail 1].
     
    do 7 zstep.
    first [eapply K; eassumption | idtac "S7GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA pv ao oc so : Z) (w56 w64 w72 : word)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    zsblk4 S1 pv -> 0 <= ao <= 16384 -> 0 <= oc <= 16384 -> 0 <= so < 2 ^ 64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 32) [C4 (wz ao)] ->
    rw_cells psegsAS m (S1 + 40) [C8 (wz (SA4_SCOUT + 124)); C8 (wz oc); C8 w56; C8 w64; C8 w72; C8 (wz (pv + 32))] ->
    rw_cells psegsAS m SA4_SCOUT [C8 (wz so)] ->
    u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 -> rng RNG (S1 + 40) 48 -> rng RNG SA4_SCOUT 8 ->
    (oc <= ao ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz ao) x11 x12 x13 (wz oc) x15 x16 x17
                                 x18 x19 (wz vA) (wz (Z.shiftr (pv + 32) 3 + SHB)) x22 (wz (pv + 32)) x24 x25 x26 x27
                                 x28 x29 x30 x31)
                            FR (wz SA4_MSG) fc None m (seg_rom psegsAS))) ->
    (ao < oc ->
       evtF psegsAS RNG Q (MS (mkR (wz SA4_MSG) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz SA4_RFMT) x25 (wz so)
                                 (wz (oc - ao)) x15 x16 x17
                                 x18 x19 (wz vA) (wz (Z.shiftr (pv + 32) 3 + SHB)) x22 (wz (pv + 32)) x24 x25 x26 x27
                                 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) (wz (Z.shiftr (pv + 32) 3 + SHB)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA4_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ZB AO OC SOR MI C32 C40 CSO SH32 R0 RS0 R40 RSO K0 K1.
    unfold SA4_RET_NOTE, SA4_MSG, SA4_RFMT, SA4_SCOUT in *.
    blk4 ZB pv.
    sh1 SH32.
     
    zstep. zstep. brF_t0 G0.
     
    do 4 zstep.
    first [rewrite (sx32_small ao) by lia | idtac].
    first [rewrite (bv_ltu_lit4A ao oc) by lia
          | idtac "S10LTU"; match goal with |- ?G => idtac G end; fail 1].
    destruct (Z.ltb_spec ao oc) as [LT|GE].
    - cbn [negb].
      

      do 8 zstep.
      try rewrite (unsigned_lit ao) by lia.
      first [rewrite (swrap32_sub4A oc ao AO OC LT) | idtac].
      first [exact (K1 LT) | idtac "S10REP"; match goal with |- ?G => idtac G end; fail 1].
    - cbn [negb].
      first [exact (K0 GE) | idtac "S10SKIP"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa4_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 pv rcz : Z) (j24 j32 w40 w48 w56 w80 : word)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x26 x27 x28 x29 x30 x31 : word),
    zsblk4 S1 pv -> - 2 ^ 31 <= rcz < 2 ^ 31 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (pv + 24) [C8 j24] -> rw_cells psegsAS m (pv + 32) [C4 j32] ->
    rw_cells psegsAS m (S1 + 40)
      [C8 w40; C8 w48; C8 w56; C8 (wz (Z.shiftr (pv + 24) 3 + SHB)); C8 (wz (pv + 24)); C8 w80] ->
    u8ro psegsAS m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegsAS m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG pv 40 -> rng RNG (Z.shiftr pv 3 + SHB) 14 -> rng RNG (S1 + 40) 48 ->
    (forall (m' : mem) (y10 : word), munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmono psegsAS m m' ->
       mem_inv psegsAS m' ->
       rw_cells psegsAS m' (pv + 24) [C8 (wz 0)] -> rw_cells psegsAS m' (pv + 32) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 (wz (pv + 32)) x24 (wz rcz) x26 x27
                                 x28 x29 x30 x31)
                            FR (wz SA4_P) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (Z.shiftr (pv + 32) 3 + SHB)) x22 (wz (pv + 32)) x24 (wz rcz) x26 x27
                              x28 x29 x30 x31)
                         FR (wz SA4_RET_MSG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ZB RC MI C24 C32 C40 SH24 SH32 R0 RS0 R40 K.
    unfold SA4_RET_MSG, SA4_P in *.
    blk4 ZB pv.
    pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
    sh1 SH24.
     
    zstep. zstep. brF_t0 G0.
     
    zstep. zstep.
    sh1 SH32.
     
    zstep. zstep. brF_t0 G1.
     
    zstep. zstep.
    first [rewrite (snez_rc4A rcz RC)
          | idtac "S12SNEZ"; match goal with |- ?G => idtac G end; fail 1].
    first [eapply K; eassumption | idtac "S12GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA4Walk3.
