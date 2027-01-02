(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).
Local Ltac bf K := first [br_f K; try clear K | idtac].
Local Ltac bt K := first [br_t K; try clear K | idtac].
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.


Local Ltac beq_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = false)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_neq; lia)
            | assert (K : bv_eqb x y = true)
                by (rewrite ?sx32_small by lia; unfold bv_eqb; try unfold z64; try unfold zx32;
                    rewrite ?unsigned_lit_wrap; apply Z.eqb_eq; lia) ];
      rewrite K; cbv iota; cbn [negb]; clear K
  end.
 
 
Local Ltac wval := first [ rewrite unsigned_lit by lia; reflexivity
                         | unfold zx32; rewrite ?unsigned_lit by lia; rewrite ?Z.mod_small by lia; rewrite ?unsigned_lit by lia;
                           reflexivity ].

 
Local Ltac bz_dec :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_eq;
                    rewrite ?Z.mod_small by lia; lia)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    rewrite ?Z.mod_small by lia; lia) ];
      rewrite K; cbn [negb]; cbv iota; clear K
  | |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      first [ assert (K : bv_eqb x y = true)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_eq;
                    rewrite ?Z.mod_small by lia; lia)
            | assert (K : bv_eqb x y = false)
                by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
                    rewrite ?Z.mod_small by lia; lia) ];
      rewrite K; cbv iota; clear K
  end.

 
Lemma gzv_refuse_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_mode g) -> gz_s32 (gz_err g) -> gz_s32 (gz_again g) ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsS m ->
  (gz_mode g <> GZ_WRITE \/ (gz_err g <> 0 /\ gz_again g = 0)) ->
  (forall (a3' a4' : word) (m' : mem), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsS m m' ->
     mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned sp) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gzvprintf) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hp Hp2 Hc L1 L2 L3 L4 RM RE RA ST LO0 LOSP SPHI SP16 PSP MI Hcond HP.
  unfold gz_s32 in RM, RE, RA. unfold GZ_WRITE in Hcond.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. carve_frame 48%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep.
  zstep. beq_dec.
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (gz_mode g) 31153) as [EM | NM].
  -  
    destruct Hcond as [Hc0 | [HE HA]]; [exfalso; exact (Hc0 EM) |].
    beq_dec.
    zstep. zstep. beq_dec.
    zstep. zstep. beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done.
    replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
      by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
          unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
    eapply HP; [exact MU | exact WM | exact MI | exact ST].
  -  
    beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done.
    replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
      by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
          unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
    eapply HP; [exact MU | exact WM | exact MI | exact ST].
Qed.

 
Lemma gzv_to_error_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_mode g) -> gz_s32 (gz_err g) -> gz_s32 (gz_again g) ->
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsS m ->
  gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
  (forall (a3' a4' : word) (m1 : mem), munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m1 -> wmono psegsS m m1 ->
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp - 48) ->
     rw_cells psegsS m1 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 a0 a2
                a0 (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 a1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_error) fc None m1 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gzvprintf) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Ha0 Hp Hp2 Hc L1 L2 L3 L4 RM RE RA ST LO0 LOSP SPHI SP16 PSP MI HM Hcond HP.
  unfold gz_s32 in RM, RE, RA. unfold GZ_WRITE in HM.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. carve_frame 48%nat ST.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep.
  zstep. beq_dec.
  zstep. zstep. zstep. zstep. beq_dec.
  zstep. zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc].
  - beq_dec.
    zstep. zstep.
    destruct Hcond as [Hc0 | HA]; [exfalso; exact (N0 Hc0) |].
    beq_dec.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | exact FR | exact Hc].
Qed.

 
Lemma gzv_ret_err_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rac s0c s1c s2c s3c s4c : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) ->
  rw_cells psegsS m (bv_unsigned sp - 48) [C8 s4c; C8 s3c; C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
  stk psegsS m lo (bv_unsigned sp - 48) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p ->
  mem_inv psegsS m ->
  (stk psegsS m lo (bv_unsigned sp) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c (Z_to_bv 64 (gz_err g)) a1 a2 a3 a4 a5 a6 a7 s2c s3c s4c s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE FR ST LO0 LOSP SPHI PSP MI HP.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  apply HP. exact ST.
Qed.

 
Lemma gzv_after_error_machine : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_u32 (gz_size g) -> gz_size g < 2^31 ->
  (gz_size g = 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_init) fc None m (seg_rom psegsS))) ->
  (forall a0' : word, gz_size g <> 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x78)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SZ SZ31 HZ HNZ.
  unfold gz_u32 in SZ.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x60))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. rewrite (sx32_small (gz_size g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_size g) 0) as [E0 | N0].
  - beq_dec. zstep. zstep. apply evt_done. apply HZ. exact E0.
  - beq_dec. apply evt_done. apply HNZ. exact N0.
Qed.

 
Lemma gzv_skip_test_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_skip g < 2^63 ->
  (gz_skip g <> 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom psegsS))) ->
  (forall a0' : word, gz_skip g = 0 ->
     P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x90)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x78)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SK HZ HNZ.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep.
  zstep.
  destruct (Z.eq_dec (gz_skip g) 0) as [E0 | N0].
  - beq_dec. apply evt_done. apply HNZ. exact E0.
  - beq_dec. zstep. zstep. apply evt_done. apply HZ. exact N0.
Qed.

 
Lemma gzv_after_m1_machine : forall (k next : Z)
    (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (P : machine_state -> Prop),
  (k = 0x70 /\ next = 0x78) \/ (k = 0x88 /\ next = 0x90) ->
  bv_unsigned a0 = r mod 2^64 -> -2^31 <= r < 2^31 ->
  (r = -1 -> forall a1' : word,
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) fc None m (seg_rom psegsS))) ->
  (r <> -1 -> forall a1' : word,
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + next)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + k)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + k))) fc None m (seg_rom psegsS)).
Proof.
  intros k next sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m r P
    HK Ha0 Hr HM1 HN1.
  destruct HK as [[-> ->] | [-> ->]].
  - replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x70))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [E1 | N1].
    + beq_dec. apply evt_done. apply HM1. exact E1.
    + beq_dec. apply evt_done. apply HN1. exact N1.
  - replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x88))
      by (symmetry; apply ret_pc_even; [lia | reflexivity]).
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [E1 | N1].
    + beq_dec. apply evt_done. apply HM1. exact E1.
    + beq_dec. apply evt_done. apply HN1. exact N1.
Qed.

 
Lemma gzv_vac_skip_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   nv = 0 \/ (0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 <= ia /\ ia + gz_size g < 2^47 /\ nv + gz_avail_in g <= ia + gz_size g)) ->
  (forall (a0' a1' a2' s3' s4' : word),
     bv_unsigned s3' = (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) -> bv_unsigned s4' = 1 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf0)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x90)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA RS Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv, HP. clearbody nv.
  subst p.
  zstep. zstep.
  destruct Hnv as [Z0 | (NZ & NA & IA0 & IAS & ROOM)].
  - subst nv. zstep. brc.
    apply evt_done. eapply HP; wval.
  - zstep. bf B0.
    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (Z.mod_small (gz_size g) 4294967296), (Z.mod_small (gz_avail_in g) 4294967296) by lia.
    lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_ltu x y = false)
        by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia);
      rewrite K; cbn [negb]; clear K
    end.
    apply evt_done. eapply HP; wval.
Qed.



Lemma gzv_vac_to_comp_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 ->
  (let nv := (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in
   0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 <= ia /\ ia + gz_size g < 2^47 /\ ia + gz_size g < nv + gz_avail_in g) ->
  (forall (a2' s3' s4' : word),
     bv_unsigned s3' = (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) -> bv_unsigned s4' = 1 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0)) sp gp tp t0 t1 t2 s0 s1 s0 (Z_to_bv 64 0) a2' a3 a4 a5 a6 a7
                s2 s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x90)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA RS Hnv HP.
  unfold gz_cells, c4, c8, pick in Hc. cbv zeta in Hnv.
  set (nv := if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) in Hc, Hnv, HP.
  destruct Hnv as (NZ & NA & IA0 & IAS & NOROOM).
  subst p.
  zstep. zstep.
  zstep. bf B0.
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (Z.mod_small (gz_size g) 4294967296), (Z.mod_small (gz_avail_in g) 4294967296) by lia.
  lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_ltu x y = true)
      by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_lt; lia);
    rewrite K; cbn [negb]; clear K
  end.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; wval.
Qed.



Lemma gzv_vac_avail0_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_avail_in g = 0 -> 0 <= ia < 2^64 -> gz_s32 (gz_err g) ->
  mem_inv psegsS m ->
  (gz_err g <> 0 -> forall (a0' a2' s3' : word) (m' : mem),
     bv_unsigned s3' = ia -> bv_unsigned a0' = gz_err g mod 2^64 ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf8)) fc None m' (seg_rom psegsS))) ->
  (gz_err g = 0 -> forall (a0' a2' s3' : word) (m' : mem),
     bv_unsigned s3' = ia ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x104)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA RE MI HE HZ.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc. rewrite A0 in Hc. cbn [Z.eqb] in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. brc.
  zstep. zstep.
  rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (rewrite E0; vm_compute; reflexivity);
      rewrite K; cbn [negb]; cbv iota; clear K
    end.
    zstep. apply evt_done.
    eapply (HZ E0);
      [ wval | exact MU | exact WM | exact MI
      | unfold gz_cells, c4, c8, pick; rewrite A0; cbn [Z.eqb]; exact Hc ].
  - lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
            rewrite ?Z.mod_small by lia; intro HH; apply N0;
            destruct (Z_lt_le_dec (gz_err g) 0); [rewrite Z.mod_small in HH by lia | ]; lia);
      rewrite K; cbn [negb]; cbv iota; clear K
    end.
 apply evt_done.
    eapply (HE N0);
      [ wval | rewrite ?unsigned_lit_wrap; reflexivity
      | exact MU | exact WM | exact MI
      | unfold gz_cells, c4, c8, pick; rewrite A0; cbn [Z.eqb]; exact Hc ].
Qed.



Lemma gzv_vac_to_memmove_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  mem_inv psegsS m ->
  (forall (a0' a1' a2' s3' : word),
     bv_unsigned a0' = ia -> bv_unsigned a1' = gz_ptr_val ia (gz_next_in g) -> bv_unsigned a2' = gz_avail_in g ->
     bv_unsigned s3' = ia ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xd8)) sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7
                s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_memmove) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 IA NV MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xc0))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_eqb x y = false)
      by (unfold bv_eqb, zx32; try unfold z64; rewrite (unsigned_lit (gz_avail_in g)) by lia;
          rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia);
    rewrite K; cbv iota; clear K
  end.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; wval.
Qed.



Lemma gzv_vac_after_memmove_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 < gz_avail_in g < 2^31 -> 0 <= gz_size g < 2^31 -> 0 <= ia < 2^64 -> 0 <= gz_ptr_val ia (gz_next_in g) < 2^64 ->
  mem_inv psegsS m ->
  (forall (a0' a1' s3' s4' : word) (m' : mem),
     bv_unsigned s3' = ia -> bv_unsigned s4' = (if gz_size g <? gz_avail_in g then 0 else 1) ->
     munch [(p + 136, p + 144)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3' s4' s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf0)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xd8))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 A0 SZ IA NV MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xd8))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xd8))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done.
  eapply HP; [ wval | | exact MU | exact WM | exact MI | ].
  - rewrite (sx32_small (gz_size g)), (sx32_small (gz_avail_in g)) by lia.
    rewrite (unsigned_lit (gz_size g)), (unsigned_lit (gz_avail_in g)) by lia.
    destruct (gz_size g <? gz_avail_in g); first [reflexivity | vm_compute; reflexivity].
  - unfold gz_cells, c4, c8, pick.
    change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g).
    change (gz_next_in (gz_set_next_in (GpBuf 0) g)) with (GpBuf 0).
    replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [gz_ptr_val]. rewrite Z.add_0_r.
    exact Hc.
Qed.

 
Lemma gzv_err_test_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) ->
  (gz_err g = 0 -> forall a0' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x104)) fc None m (seg_rom psegsS))) ->
  (gz_err g <> 0 -> forall a0' : word, bv_unsigned a0' = gz_err g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf8)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf0)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE HZ HE.
  unfold gz_s32 in RE.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (rewrite E0; vm_compute; reflexivity);
      rewrite K; cbv iota; clear K
    end.
 apply evt_done. apply (HZ E0).
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
            intro HH; apply N0; destruct (Z_lt_le_dec (gz_err g) 0);
            [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
      rewrite K; cbv iota; clear K
    end.
 apply evt_done. apply (HE N0). rewrite ?unsigned_lit_wrap. reflexivity.
Qed.



Lemma gzv_stall_test_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_again g) -> (bv_unsigned s4 = 0 \/ bv_unsigned s4 = 1) ->
  (bv_unsigned s4 = 0 -> forall a1' : word, bv_unsigned a1' = gz_again g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x170)) fc None m (seg_rom psegsS))) ->
  (bv_unsigned s4 = 1 -> gz_again g = 0 -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS))) ->
  (bv_unsigned s4 = 1 -> gz_again g <> 0 -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x104)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0xf8)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RA S4 HS0 HA0 HA1.
  unfold gz_s32 in RA.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  zstep. rewrite (sx32_small (gz_again g)) by lia.
  zstep.
  destruct S4 as [S40 | S41].
  - bz_dec. apply evt_done. apply (HS0 S40). rewrite ?unsigned_lit_wrap. reflexivity.
  - bz_dec.
    zstep.
    destruct (Z.eq_dec (gz_again g) 0) as [E0 | N0].
    + lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_eqb x y = true) by (rewrite E0; vm_compute; reflexivity);
        rewrite K; cbv iota; clear K
      end.
 apply evt_done. apply (HA0 S41 E0).
    + lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_eqb x y = false)
          by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
              intro HH; apply N0; destruct (Z_lt_le_dec (gz_again g) 0);
              [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
        rewrite K; cbv iota; clear K
      end.
 apply evt_done. apply (HA1 S41 N0).
Qed.



Lemma gzv_to_vsnprintf_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (b0 : byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  0 <= gz_avail_in g < 2^31 -> 1 <= gz_size g < 2^31 -> 0 <= ia < 2^47 ->
  (gz_avail_in g <> 0 -> bv_unsigned s3 = gz_ptr_val ia (gz_next_in g)) ->
  let nxt := (if gz_avail_in g =? 0 then ia else gz_ptr_val ia (gz_next_in g)) + gz_avail_in g in
  0 < nxt -> nxt + gz_size g <= 2^47 ->
  rw_cells psegsS m (nxt + gz_size g - 1) [CB 1 [b0]] ->
  (p + 248 <= nxt + gz_size g - 1 \/ nxt + gz_size g <= p) ->
  mem_inv psegsS m ->
  (forall (a0' a1' s3' : word) (m' : mem),
     bv_unsigned a0' = nxt -> bv_unsigned a1' = gz_size g -> bv_unsigned s3' = nxt ->
     munch [(p + 136, p + 144); (nxt + gz_size g - 1, nxt + gz_size g)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (if gz_avail_in g =? 0 then gz_set_next_in (GpBuf 0) g else g)
                                    pa ma ia oa nx st0 jk hw ef rs fn (if gz_avail_in g =? 0 then ia else ni) no ao
                                    pad1 pad2 zr1 zr2) ->
     rw_cells psegsS m' (nxt + gz_size g - 1) [C1 (Z_to_bv 8 0)] ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x144)) sp gp tp t0 t1 t2 s0 s1 a0' a1' s2 s1 a4 a5 a6 a7
                s2 s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_vsnprintf) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x104)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 AV SZ IA HS3 nxt NX0 NXS BC BSEP MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned s0 + 136, bv_unsigned s0 + 144); (nxt + gz_size g - 1, nxt + gz_size g)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep.
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A1].
  - rewrite A0 in Hc. cbn [Z.eqb] in Hc.
    zstep. rewrite A0. brc.
    zstep. zstep.
    zstep. try rewrite (sx32_small (gz_size g)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    try rewrite (sx32_small (gz_size g)) by lia.
    rewrite ?(Z.mod_small (gz_size g + -1) 18446744073709551616) by lia.
    rewrite ?(Z.mod_small (gz_size g + -1) 4294967296) by lia.
    assert (NXE : nxt = ia) by (unfold nxt; rewrite A0; cbn [Z.eqb]; lia).
    rewrite NXE in BC, BSEP, HP, MU, NX0, NXS.
    replace (ia + (gz_size g + -1)) with (ia + gz_size g - 1) by lia.
    zstep.
    zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP.
    + rewrite unsigned_lit by lia. lia.
    + unfold zx32. rewrite ?unsigned_lit by lia. rewrite ?Z.mod_small by lia. rewrite ?unsigned_lit by lia. lia.
    + rewrite unsigned_lit by lia. lia.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros. lia.
    + exact WM.
    + exact MI.
    + rewrite A0. cbn [Z.eqb]. unfold gz_cells, c4, c8, pick.
      change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g). rewrite A0. cbn [Z.eqb].
 exact Hc.
    + exact BC.
  - zstep.
    lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_eqb ?x ?y) then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb, zx32; try unfold z64; rewrite (unsigned_lit (gz_avail_in g)) by lia;
            rewrite (Z.mod_small (gz_avail_in g)) by lia; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia);
      rewrite K; cbn [negb]; cbv iota; clear K
    end.
    zstep. try rewrite (sx32_small (gz_size g)) by lia.
    zstep. zstep. zstep. zstep. zstep.
    specialize (HS3 A1).
    try rewrite (sx32_small (gz_size g)) by lia.
    rewrite HS3.
    rewrite ?(Z.mod_small (gz_avail_in g) 4294967296) by lia.
    rewrite ?(Z.mod_small (gz_size g + -1) 18446744073709551616) by lia.
    rewrite ?(Z.mod_small (gz_size g + -1) 4294967296) by lia.
    assert (NXE : nxt = gz_ptr_val ia (gz_next_in g) + gz_avail_in g)
      by (unfold nxt; replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    rewrite NXE in BC, BSEP, HP, MU, NX0, NXS.
    replace (gz_ptr_val ia (gz_next_in g) + gz_avail_in g + (gz_size g + -1))
      with (gz_ptr_val ia (gz_next_in g) + gz_avail_in g + gz_size g - 1) by lia.
    zstep.
    zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP.
    + rewrite unsigned_lit by lia. lia.
    + unfold zx32. rewrite ?unsigned_lit by lia. rewrite ?Z.mod_small by lia. rewrite ?unsigned_lit by lia. lia.
    + rewrite unsigned_lit by lia. lia.
    + eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros. lia.
    + exact WM.
    + exact MI.
    + replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      unfold gz_cells, c4, c8, pick. replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
 exact Hc.
    + exact BC.
Qed.



Lemma gzv_after_vsnprintf_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r nxt : Z) (b : byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  1 <= gz_size g < 2^31 -> bv_unsigned a0 = r -> 0 <= r < 2^31 ->
  bv_unsigned s3 = nxt -> 0 < nxt -> nxt + gz_size g <= 2^47 ->
  rw_cells psegsS m (nxt + gz_size g - 1) [C1 b] ->
  mem_inv psegsS m ->
  ((r = 0 \/ gz_size g <= r \/ bv_unsigned b <> 0) -> forall (a0' a1' : word), bv_unsigned a0' = 0 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS))) ->
  (0 < r -> r < gz_size g -> bv_unsigned b = 0 -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1bc)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x144))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 SZ Ha0 Hr Hs3 NX0 NXS BC MI HZ HT.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x144))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x144))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep.
  destruct (Z.eq_dec r 0) as [R0 | R1].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (unfold bv_eqb; try unfold z64; apply Z.eqb_eq; rewrite Ha0, R0; reflexivity);
      rewrite K; cbv iota; clear K
    end.
 apply evt_done. apply HZ; [left; exact R0 | rewrite Ha0; exact R0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; apply Z.eqb_neq; rewrite Ha0; intro HH; apply R1; rewrite HH; reflexivity);
      rewrite K; cbv iota; clear K
    end.
    zstep. rewrite (sx32_small (gz_size g)) by lia.
    zstep.
    destruct (Z_lt_le_dec r (gz_size g)) as [RL | RG].
    + lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_ltu x y = true) by (unfold bv_ltu; rewrite Ha0, unsigned_lit by lia; apply Z.ltb_lt; lia);
        rewrite K; cbn [negb]; cbv iota; clear K
      end.
      zstep. zstep. zstep. zstep.
      rewrite ?(Z.mod_small (gz_size g + -1) 18446744073709551616) by lia.
      rewrite ?(Z.mod_small (gz_size g + -1) 4294967296) by lia.
      rewrite ?Hs3.
      replace (nxt + (gz_size g + -1)) with (nxt + gz_size g - 1) by lia.
      zstep.
      zstep.
      pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB.
      change (2 ^ Z.of_N 8)%Z with 256%Z in RB.
      destruct (Z.eq_dec (bv_unsigned b) 0) as [B0 | B1].
      * rewrite B0. brc.
        apply evt_done. apply HT; [lia | exact RL | exact B0].
      * lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
          let K := fresh "K" in
          assert (K : bv_eqb x y = false)
            by (unfold bv_eqb; apply Z.eqb_neq; rewrite unsigned_lit by lia; intro HH; apply B1; rewrite HH;
                reflexivity);
          rewrite K; cbv iota; clear K
        end.
        zstep. zstep.
        apply evt_done. apply HZ; [right; right; exact B1 | rewrite unsigned_lit by lia; reflexivity].
    + lazymatch goal with |- evt _ _ (MS _ _ (if negb (bv_ltu ?x ?y) then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_ltu x y = false) by (unfold bv_ltu; rewrite Ha0, unsigned_lit by lia; apply Z.ltb_ge; lia);
        rewrite K; cbn [negb]; cbv iota; clear K
      end.
 zstep. zstep.
      apply evt_done. apply HZ; [right; left; exact RG | rewrite unsigned_lit by lia; reflexivity].
Qed.



Lemma gzv_tail_to_vacate_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  bv_unsigned a0 = r -> 0 < r -> 0 <= gz_avail_in g -> gz_avail_in g + r < 2^31 ->
  0 <= gz_pos g -> gz_pos g + r < 2^63 ->
  (gz_avail_in g = 0 -> ni = gz_ptr_val ia (gz_next_in g)) ->
  mem_inv psegsS m ->
  (forall (a1' a2' s1' : word) (m' : mem), bv_unsigned s1' = r ->
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) sp gp tp t0 t1 t2 s0 s1' s0 a1' a2' a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_vacate) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1bc)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 Ha0 R0 AV0 AVR PS0 PSR NI MI HP.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  pose proof (munch_refl [(bv_unsigned s0 + 16, bv_unsigned s0 + 24); (bv_unsigned s0 + 144, bv_unsigned s0 + 148)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. try rewrite (sx32_small (gz_avail_in g)) by lia.
  zstep. zstep.
  rewrite ?Ha0.
  zstep.
  zstep. zstep.
  zstep.
  zstep. zstep.
  apply evt_done. eapply HP; [ first [exact Ha0 | rewrite unsigned_lit by lia; lia] | exact MU | exact WM | exact MI | ].
  unfold gz_cells, c4, c8, pick.
  change (gz_avail_in (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_avail_in g + r).
  change (gz_pos (gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_pos g + r).
  rewrite Ha0 in Hc.
  assert (ENI : (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) = gz_ptr_val ia (gz_next_in g)).
  { destruct (Z.eq_dec (gz_avail_in g) 0) as [A | A].
    - rewrite A. cbn [Z.eqb]. apply NI. exact A.
    - replace (gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. }
  rewrite ENI in Hc.
  cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
       gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
       gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
  replace (gz_avail_in g + r =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  exact Hc.
Qed.

 
Lemma gzv_epilogue_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (rac s0c s1c s2c s3c s4c : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (P : machine_state -> Prop),
  rw_cells psegsS m (bv_unsigned sp - 48) [C8 s4c; C8 s3c; C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
  stk psegsS m lo (bv_unsigned sp - 48) -> 0 <= lo -> lo + 48 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  mem_inv psegsS m ->
  (stk psegsS m lo (bv_unsigned sp) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c a0 a1 a2 a3 a4 a5 a6 a7 s2c s3c s4c s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI MI HP.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 48 + 48)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  apply HP. exact ST.
Qed.



Lemma gzv_after_vacate0_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_s32 (gz_err g) -> gz_s32 (gz_again g) -> bv_unsigned a0 = 0 ->
  ((gz_err g = 0 \/ gz_again g <> 0) -> forall a1' : word,
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 s1 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS))) ->
  (gz_err g <> 0 -> gz_again g = 0 -> forall (a0' a1' : word), bv_unsigned a0' = gz_err g mod 2^64 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 RE RA Ha0 HR HE.
  unfold gz_s32 in RE, RA.
  unfold gz_cells, c4, c8, pick in Hc.
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_eqb x y = true) by (unfold bv_eqb; apply Z.eqb_eq; rewrite Ha0; reflexivity);
    rewrite K; cbv iota; clear K
  end.
  zstep. rewrite (sx32_small (gz_err g)) by lia.
  zstep.
  destruct (Z.eq_dec (gz_err g) 0) as [E0 | N0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (rewrite E0; vm_compute; reflexivity);
      rewrite K; cbv iota; clear K
    end.
    zstep. zstep. apply evt_done. apply HR. left; exact E0.
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
            intro HH; apply N0; destruct (Z_lt_le_dec (gz_err g) 0);
            [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
      rewrite K; cbv iota; clear K
    end.
    zstep. rewrite (sx32_small (gz_again g)) by lia.
    zstep.
    destruct (Z.eq_dec (gz_again g) 0) as [A0 | A1].
    + lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_eqb x y = true) by (rewrite A0; vm_compute; reflexivity);
        rewrite K; cbv iota; clear K
      end.
 apply evt_done. apply (HE N0 A0). rewrite ?unsigned_lit_wrap. reflexivity.
    + lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
        let K := fresh "K" in
        assert (K : bv_eqb x y = false)
          by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
              intro HH; apply A1; destruct (Z_lt_le_dec (gz_again g) 0);
              [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
        rewrite K; cbv iota; clear K
      end.
      zstep. zstep. apply evt_done. apply HR. right; exact A1.
Qed.

 
Lemma gzv_stall_call_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  (forall a1' : word, bv_unsigned a1' = (-5) mod 2^64 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) sp gp tp t0 t1 t2 s0 s1 s0 a1' a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x17c)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros HP.
  zstep. zstep. zstep.
  apply evt_done. apply HP. rewrite ?unsigned_lit_wrap. first [reflexivity | rewrite unsigned_lit by lia; reflexivity].
Qed.



Lemma gzv_stall_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  (bv_unsigned a1 = 0 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x18c)) fc None m (seg_rom psegsS))) ->
  (bv_unsigned a1 <> 0 -> forall (a0' a2' : word), bv_unsigned a2' = AddrPS.d_build_mode__extra + 0xc5 ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1 a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x17c)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x170)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros HZ HN.
  zstep.
  destruct (Z.eq_dec (bv_unsigned a1) 0) as [Z0 | N0].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (unfold bv_eqb; apply Z.eqb_eq; rewrite Z0; reflexivity);
      rewrite K; cbv iota; clear K
    end.
 apply evt_done. apply HZ. exact Z0.
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; apply Z.eqb_neq; intro HH; apply N0; rewrite HH; reflexivity);
      rewrite K; cbv iota; clear K
    end.
    zstep. zstep.
    apply evt_done. apply (HN N0). rewrite ?unsigned_lit_wrap. first [reflexivity | rewrite unsigned_lit by lia; reflexivity].
Qed.



Lemma gzv_after_vacate1_machine : forall (rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (r : Z) (P : machine_state -> Prop),
  bv_unsigned s0 = p -> 0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  bv_unsigned a0 = 1 -> bv_unsigned s1 = r -> 0 <= r -> r <= gz_avail_in g -> 0 < gz_avail_in g < 2^31 ->
  r <= gz_pos g -> gz_pos g < 2^63 -> gz_s32 (gz_again g) ->
  mem_inv psegsS m ->
  (gz_again g = 0 -> forall (a0' a1' a2' : word) (m' : mem),
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn (gz_ptr_val ia (gz_next_in g)) no ao
                                    pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) fc None m' (seg_rom psegsS))) ->
  (gz_again g <> 0 -> forall (a0' a1' a2' : word) (m' : mem), bv_unsigned a2' = AddrPS.d_build_mode__extra + 0xc5 ->
     munch [(p + 16, p + 24); (p + 144, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g))
                                    pa ma ia oa nx st0 jk hw ef rs fn (gz_ptr_val ia (gz_next_in g)) no ao
                                    pad1 pad2 zr1 zr2) ->
     P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x17c)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR rax sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hs0 Hp Hp2 Hc L1 L2 L3 L4 Ha0 Hs1 R0 RA AV RP PS RAG MI HZ HN.
  unfold gz_s32 in RAG.
  unfold gz_cells, c4, c8, pick in Hc.
  replace (gz_avail_in g =? 0) with false in Hc by (symmetry; apply Z.eqb_neq; lia).
  subst p.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  pose proof (munch_refl [(bv_unsigned s0 + 16, bv_unsigned s0 + 24); (bv_unsigned s0 + 144, bv_unsigned s0 + 148)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
    let K := fresh "K" in
    assert (K : bv_eqb x y = false) by (unfold bv_eqb; apply Z.eqb_neq; rewrite Ha0; intro HH; discriminate HH);
    rewrite K; cbv iota; clear K
  end.
  zstep. try rewrite (sx32_small (gz_avail_in g)) by lia.
  zstep. zstep. try rewrite (sx32_small (gz_again g)) by lia.
  zstep.
  rewrite ?Hs1.
  zstep. zstep. zstep.
  zstep.
  rewrite ?Hs1 in Hc.
  replace (gz_pos g + - r) with (gz_pos g - r) in Hc by lia.
  rewrite (swrap32_small (gz_avail_in g - r)) in Hc by lia.
  destruct (Z.eq_dec (gz_again g) 0) as [A0 | A1].
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = true) by (rewrite A0; vm_compute; reflexivity);
      rewrite K; cbv iota; clear K
    end.
 apply evt_done.
    eapply (HZ A0); [ eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia
                    | exact WM | exact MI | ].
    unfold gz_cells, c4, c8, pick.
    cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
         gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
         gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
    destruct (gz_avail_in g - r =? 0); exact Hc.
  - lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb ?x ?y then _ else _) _ _ _ _) =>
      let K := fresh "K" in
      assert (K : bv_eqb x y = false)
        by (unfold bv_eqb; try unfold z64; rewrite ?unsigned_lit_wrap; apply Z.eqb_neq;
            intro HH; apply A1; destruct (Z_lt_le_dec (gz_again g) 0);
            [rewrite Z.mod_small in HH by lia | rewrite Z.mod_small in HH by lia]; lia);
      rewrite K; cbv iota; clear K
    end.
    zstep. zstep. zstep. apply evt_done.
    eapply (HN A1); [ rewrite ?unsigned_lit_wrap; first [reflexivity | rewrite unsigned_lit by lia; reflexivity]
                    | eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia
                    | exact WM | exact MI | ].
    unfold gz_cells, c4, c8, pick.
    cbn [gz_set_pos gz_set_avail_in gz_self gz_have gz_next gz_pos gz_mode gz_fd gz_path_blk gz_path gz_size gz_want
         gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish
         gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out gz_avail_out gz_strm].
    destruct (gz_avail_in g - r =? 0); exact Hc.
Qed.
