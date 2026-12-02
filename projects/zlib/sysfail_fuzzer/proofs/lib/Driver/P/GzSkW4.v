(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkArith.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.

 
Lemma s64_mod_eq : forall a b, a mod 2^64 = b mod 2^64 -> SysState.s64 a = SysState.s64 b.
Proof. intros a b H. unfold SysState.s64, SysState.m64. rewrite H. reflexivity. Qed.

Lemma s64_mod64 : forall z, SysState.s64 z mod 2^64 = z mod 2^64.
Proof.
  intros z. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (z mod 2^64 <? 2^63).
  - apply Z.mod_mod. lia.
  - replace (z mod 2^64 - 2^64) with (z mod 2^64 + (-1) * 2^64) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma s64_rng : forall x, -2^63 <= SysState.s64 x < 2^63.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)). destruct (Z.ltb_spec (x mod 2^64) (2^63)); lia.
Qed.

Lemma s64_nonneg_mod : forall z, 0 <= SysState.s64 z -> SysState.s64 z = z mod 2^64.
Proof.
  intros z. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound z (2^64) ltac:(lia)) as B.
  destruct (Z.ltb_spec (z mod 2^64) (2^63)) as [E|E]; intros H; [reflexivity| lia].
Qed.

Lemma mod_opp_cong : forall a b, a mod 2^64 = b mod 2^64 -> (- a) mod 2^64 = (- b) mod 2^64.
Proof.
  intros a b H. replace (- a) with (0 - a) by ring. replace (- b) with (0 - b) by ring.
  rewrite Zminus_mod, H, <- Zminus_mod. reflexivity.
Qed.

Lemma mod_add_cong : forall a b c, a mod 2^64 = b mod 2^64 -> (a + c) mod 2^64 = (b + c) mod 2^64.
Proof. intros a b c H. rewrite Zplus_mod, H, <- Zplus_mod. reflexivity. Qed.

Lemma bv_signed_s64 : forall z, bv_signed (Z_to_bv 64 z) = SysState.s64 z.
Proof. intros z. rewrite zb_signed, unsigned_lit_wrap. unfold SysState.s64, SysState.m64. reflexivity. Qed.

Lemma bv_lts_s64 : forall a b, bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (SysState.s64 a <? SysState.s64 b).
Proof. intros a b. unfold bv_lts. rewrite !bv_signed_s64. reflexivity. Qed.

Lemma Z_to_bv_cong : forall a b, a mod 2^64 = b mod 2^64 -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof. intros a b H. apply bv_eq. rewrite !unsigned_lit_wrap. exact H. Qed.

Lemma slt_mod : forall x y,
  (Z.lxor (x mod 18446744073709551616) 9223372036854775808 <? Z.lxor (y mod 18446744073709551616) 9223372036854775808)
  = (SysState.s64 x <? SysState.s64 y).
Proof.
  intros x y. change 18446744073709551616 with (2^64). change 9223372036854775808 with (2^63).
  rewrite GzSkArith.slt_s64 by (apply Z.mod_pos_bound; lia).
  rewrite (s64_mod_eq (x mod 2^64) x) by (apply Z.mod_mod; lia).
  rewrite (s64_mod_eq (y mod 2^64) y) by (apply Z.mod_mod; lia). reflexivity.
Qed.

Lemma slt0_mod : forall y,
  (9223372036854775808 <? Z.lxor (y mod 18446744073709551616) 9223372036854775808) = (0 <? SysState.s64 y).
Proof.
  intros y. pose proof (slt_mod 0 y) as H.
  change (Z.lxor (0 mod 18446744073709551616) 9223372036854775808) with 9223372036854775808 in H.
  change (SysState.s64 0) with 0 in H. exact H.
Qed.

Lemma land_b2z_ne0 : forall b1 b2,
  negb (bv_eqb (Z_to_bv 64 (Z.land (Z.b2z b1) (Z.b2z b2))) (Z_to_bv 64 0)) = b1 && b2.
Proof. intros [|] [|]; vm_compute; reflexivity. Qed.

 
Lemma ovf1_eq : forall X offset, -2^63 <= offset < 2^63 ->
  (9223372036854775808 <? Z.lxor (X mod 18446744073709551616) 9223372036854775808)
  && (Z.lxor ((9223372036854775807 + - (X mod 18446744073709551616)) mod 18446744073709551616) 9223372036854775808
      <? Z.lxor (offset mod 18446744073709551616) 9223372036854775808)
  = (0 <? SysState.s64 X) && (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset).
Proof.
  intros X offset Ho. rewrite slt0_mod, slt_mod, (GzSeekM.s64_id offset) by lia.
  destruct (Z.ltb_spec 0 (SysState.s64 X)) as [H|H]; [|reflexivity]. cbn [andb].
  change 18446744073709551616 with (2^64). rewrite <- (s64_nonneg_mod X) by lia. pose proof (s64_rng X) as R.
  rewrite (GzSeekM.s64_id (9223372036854775807 + - SysState.s64 X)) by lia.
  unfold GzSeekM.GZ_OFF_MAX. f_equal; lia.
Qed.

 
Lemma ovf2_eq : forall X offset, -2^63 <= offset < 2^63 ->
  bv_lts (Z_to_bv 64 offset) (Z_to_bv 64 (0 + - (X mod 18446744073709551616)))
  = (offset <? SysState.s64 (- SysState.s64 X)).
Proof.
  intros X offset Ho. rewrite bv_lts_s64, (GzSeekM.s64_id offset) by lia. f_equal. apply s64_mod_eq.
  rewrite Z.add_0_l. apply mod_opp_cong. change 18446744073709551616 with (2^64).
  rewrite Z.mod_mod by lia. symmetry. apply s64_mod64.
Qed.

 
Lemma bgez_eq : forall x, -2^63 <= x < 2^63 ->
  negb (bv_lts (Z_to_bv 64 x) (Z_to_bv 64 0)) = negb (x <? 0).
Proof. intros x Hx. rewrite bv_lts_s64, (GzSeekM.s64_id x) by lia. reflexivity. Qed.

 
Lemma ovf3_eq : forall X offset x, -2^63 <= x < 0 ->
  bv_lts (Z_to_bv 64 (x + 9223372036854775807)) (Z_to_bv 64 (X + offset))
  = (GzSeekM.GZ_OFF_MAX + x <? SysState.s64 (SysState.s64 X + offset)).
Proof.
  intros X offset x Hx. rewrite bv_lts_s64, (GzSeekM.s64_id (x + 9223372036854775807)) by lia.
  rewrite (s64_mod_eq (X + offset) (SysState.s64 X + offset)).
  - unfold GzSeekM.GZ_OFF_MAX. f_equal; lia.
  - apply mod_add_cong. symmetry. apply s64_mod64.
Qed.

 
Definition ovf_refuse (pos0 offset xpos : Z) : bool :=
  ((0 <? pos0) && (GzSeekM.GZ_OFF_MAX - pos0 <? offset)) || (offset <? SysState.s64 (- pos0))
  || ((xpos <? 0) && (GzSeekM.GZ_OFF_MAX + xpos <? SysState.s64 (pos0 + offset))).



Lemma seek_ovf : forall (ra sp gp tp t0 t1 t2 s0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (offset X : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^63 <= offset < 2^63 -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (ovf_refuse (SysState.s64 X) offset (gz_pos g) = true -> forall (s1' a2' a5' a6' : word),
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p) (Z_to_bv 64 offset) a2' (Z_to_bv 64 (-1)) a4 a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 432)) fc None m
           (seg_rom psegsS))) ->
  (ovf_refuse (SysState.s64 X) offset (gz_pos g) = false -> forall (a5' a6' : word),
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (SysState.s64 (SysState.s64 X + offset))) (Z_to_bv 64 p)
                (Z_to_bv 64 offset) (Z_to_bv 64 (gz_pos g)) (Z_to_bv 64 (-1)) a4 a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 172)) fc None m
           (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 X) (Z_to_bv 64 p) (Z_to_bv 64 offset) a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 116)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Ho Hxp Hc L1 L2 L3 L4 HR HG.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite land_b2z_ne0, (ovf1_eq X offset Ho).
  destruct ((0 <? SysState.s64 X) && (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset)) eqn:K1.
  { apply evt_done. apply HR. unfold ovf_refuse. rewrite K1. reflexivity. }
   
  zstep. zstep. rewrite (ovf2_eq X offset Ho).
  destruct (offset <? SysState.s64 (- SysState.s64 X)) eqn:K2.
  { apply evt_done. apply HR. unfold ovf_refuse. rewrite K1, K2. reflexivity. }
   
  zstep. zstep. zstep. rewrite (bgez_eq (gz_pos g) Hxp).
  assert (ES : Z_to_bv 64 (X + offset) = Z_to_bv 64 (SysState.s64 (SysState.s64 X + offset))).
  { apply Z_to_bv_cong. rewrite s64_mod64. apply mod_add_cong. symmetry. apply s64_mod64. }
  destruct (gz_pos g <? 0) eqn:K3; cbn [negb].
  -  
    pose proof K3 as K3'. apply Z.ltb_lt in K3'.
    zstep. zstep. rewrite (ovf3_eq X offset (gz_pos g) ltac:(lia)).
    destruct (GzSeekM.GZ_OFF_MAX + gz_pos g <? SysState.s64 (SysState.s64 X + offset)) eqn:K4.
    + apply evt_done. apply HR. unfold ovf_refuse. rewrite K1, K2, K3, K4. reflexivity.
    + rewrite ES. apply evt_done. apply HG. unfold ovf_refuse. rewrite K1, K2, K3, K4. reflexivity.
  - rewrite ES. apply evt_done. apply HG. unfold ovf_refuse. rewrite K1, K2, K3. reflexivity.
Qed.

 
Lemma seek_epi : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (spe : word) (lo : Z) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  rw_cells psegsS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  sp = Z_to_bv 64 (bv_unsigned spe + -32) ->
  (stk psegsS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o a3 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rao) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzseek64 + 432)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI Esp HP. subst sp.
  zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned spe).
  zstep. zstep. apply evt_done. apply HP. exact ST.
Qed.
