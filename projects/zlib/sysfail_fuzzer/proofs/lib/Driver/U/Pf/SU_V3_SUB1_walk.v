(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_tr_V.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_V4_SUB14_walk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_FMT_DIGEST_SHORT : Z := AddrUS.a_target_run_12.    
Definition SU_FMT_DIGEST : Z := AddrUS.a_target_run_27.          
Definition SU_R_WG : Z := (addr! (AddrUS.f_target_run + 0x818)).   

Local Ltac unf := unfold slregsSU, SU_FNV_PRIME, SU_FNV_BASIS, SU_JOIN, SU_FAIL_TAIL, SU_DSL_VNOTE, SU_V_DIGEST, SU_VH_OFF, SU_VH_END,
                         SU_R_SHORT, SU_R_WG, SU_STR_PASS, SU_STR_FAIL, SU_FMT_DIGEST_SHORT, SU_FMT_DIGEST in *.

 
Lemma land_ones64SU : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.
Lemma lor_pow2SU : forall k x y, 0 <= k -> 0 <= x < 2^k -> 0 <= y -> Z.lor (y * 2^k) x = x + y * 2^k.
Proof.
  intros k x y Hk Hx Hy.
  assert (L : Z.land (y * 2^k) x = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n k).
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - assert (T : Z.testbit x n = false).
      { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
        apply Z.lt_le_trans with (2^k); [lia|]. apply Z.pow_le_mono_r; lia. }
      rewrite T. apply Bool.andb_false_r. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.
Lemma lor_shl32SU : forall lo hi, 0 <= lo < 2^32 -> 0 <= hi < 2^32 ->
  Z.lor (Z.land (Z.shiftl (Z.land hi 18446744073709551615) 32) 18446744073709551615) (Z.land lo 18446744073709551615) = lo + 4294967296 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite !land_ones64SU. rewrite (Z.mod_small hi), (Z.mod_small lo) by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite (lor_pow2SU 32 lo hi) by lia. lia.
Qed.

 
 
 
Lemma tr_ret_wgSU : forall (Q : machine_state -> Prop) (SPF rep want got : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x27 x28 x29 x30 x31 : word),
  0 <= want < 2^64 -> 0 <= got < 2^64 ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) (Z_to_bv 64 want) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (if want =? got then SU_JOIN else SU_FAIL_TAIL)) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 got) (Z_to_bv 64 want) x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_R_WG) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros RW RG K. unf.
  zstep. destruct (Z.eqb_spec want got) as [E|NE].
  - br_f Br. clear Br. zstep. exact K.
  - br_t Br. clear Br. exact K.
Qed.

 
 
 
Lemma tr_S1SU : forall (Q : machine_state -> Prop) (SPF rep lo : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= lo -> lo + 32 <= SPF -> SPF + SU_TR_FRAME <= 2^64 -> mv_prog v + mv_prog_len v <= lo ->
  rd_okSU SPF lo v payload m ->
  let want := u32_at4SU payload (mv_pc v) + 4294967296 * u32_at4SU payload (mv_pc v + 4) in
   
  (mv_frame_end v - mv_pc v < 8 ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_SHORT) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_DIGEST_SHORT)
                          x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m (seg_rom psegsUS))) ->
   
  (forall (m' : word -> option byte), 8 <= mv_frame_end v - mv_pc v ->
     rd_okSU SPF lo (set_pc v (mv_pc v + 8)) payload m' -> munch (rdWSU SPF) m m' -> wmono psegsUS m m' ->
     evt psegsUS Q (MS (slregsSU SPF rep (Z_to_bv 64 SU_R_WG) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 432)) (Z_to_bv 64 SU_FMT_DIGEST)
                          (Z_to_bv 64 want) (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 (pf_strSU (want =? mv_digest v))) x15 x16 x17
                          (Z_to_bv 64 (mv_digest v)) (Z_to_bv 64 want) x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 SU_DSL_VNOTE) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (slregsSU SPF rep x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_V_DIGEST) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros LO0 LO SPB PLO RD. cbv zeta. intros K1 K2.
  pose proof RD as (V & WF & MI & PB & PRE & ST).
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_digest v WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof PRE as (_ & _ & _ & _ & PL & LE & FE & _).
  unf. unfold SU_TR_FRAME in *.
  vat_open V.
   
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.lt_ge_cases (mv_frame_end v - mv_pc v) 8) as [LT|GE].
  { br_f Br. clear Br.   zstep. zstep. zstep. zstep. zstep. apply (K1 LT). }
  br_t Br. clear Br.
   
  zstep. zstep. zstep. clear V.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) v payload lo); [exact (proj1 RD)| exact PB| exact MI| exact PRE| exact ST| lia| lia| lia]|].
  cbv beta. intros ms1 (z1 & y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1 & ST1).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x5ec))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo v payload m m1 RD ltac:(lia) V1 PB1 MI1 ST1) as (EV1 & RD1). rewrite EV1.
  clear V1 PB1 ST1.
  pose proof RD1 as (V1 & WF1 & _ & PB1 & PRE1 & ST1).
   
  zstep. zstep. zstep.
  eapply evt_cut; [eapply (dsl_u32_spec SPF (SPF + 432) (set_pc v (mv_pc v + 4)) payload lo); [exact V1| exact PB1| exact MI1| exact PRE1| exact ST1| lia| lia| vmcbn; lia]|].
  cbv beta. intros ms2 (z2 & y11' & y12' & y13' & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2).
  rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0x5f8))) by (cbn; lia).
  destruct (rd_ok_u32SU SPF lo (set_pc v (mv_pc v + 4)) payload m1 m2 RD1 ltac:(vmcbn; lia) V2 PB2 MI2 ST2) as (EV2 & RD2).
  rewrite EV2. rewrite set_pc_pcSU in *. rewrite set_pc_set_pcSU in RD2. replace (mv_pc v + 4 + 4) with (mv_pc v + 8) in RD2 by lia.
  assert (MU : munch (rdWSU SPF) m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
  clear MU1 MU2 PB2 V2.
   
  zstep. zstep.
  pose proof (u32_at4SU_range payload (mv_pc v)) as RLO. pose proof (u32_at4SU_range payload (mv_pc v + 4)) as RHI.
  rewrite (lor_shl32SU _ _ RLO RHI).
  specialize (K2 m2 GE RD2 MU WM).
   
  zstep.
  destruct (Z.eqb_spec (u32_at4SU payload (mv_pc v) + 4294967296 * u32_at4SU payload (mv_pc v + 4)) (mv_digest v)) as [E|NE].
  - br_t Br. clear Br.
    try rewrite (proj2 (Z.eqb_eq _ _) E) in K2. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K2.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
  - br_f Br. clear Br.
    try rewrite (proj2 (Z.eqb_neq _ _) NE) in K2. cbv beta iota delta [pf_strSU SU_STR_PASS SU_STR_FAIL] in K2.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K2.
Qed.
