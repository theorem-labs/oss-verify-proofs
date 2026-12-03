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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac bf K := first [br_f K; try clear K | idtac].
 
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Lemma rdt_swrap32 : forall v, -2^31 <= v < 2^31 -> bv_swrap 32 (v mod 18446744073709551616 + 0) = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  change (2 ^ 31) with 2147483648 in Hv.
  Z.div_mod_to_equations. lia.
Qed.

Lemma rdt_swrap32n : forall v, -2^31 <= v < 2^31 -> bv_swrap 32 (v + 0) = v.
Proof.
  intros v Hv. unfold bv_swrap, bv_wrap.
  replace (bv_half_modulus 32) with 2147483648 by reflexivity.
  replace (bv_modulus 32) with 4294967296 by reflexivity.
  change (2 ^ 31) with 2147483648 in Hv.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma rdt_frame : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (P : machine_state -> Prop),
  stk psegsS m lo q -> lo <= q - 48 -> 0 <= q < 2^64 -> mem_inv psegsS m ->
  (forall (m0 : mem) (junk : list byte), munch [(q - 48, q)] m m0 -> wmono psegsS m m0 ->
     mem_inv psegsS m0 -> stk psegsS m0 lo (q - 48) ->
     rw_cells psegsS m0 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     evt psegsS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                         s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 24)) fc None m0 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_gzread) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros ST LOq Q64 MI HK.
  pose proof (munch_refl [(q - 48, q)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
  replace (q + -48) with (q - 48) in * by lia.
  exact (HK _ _ MU WM MI ST FR).
Qed.

 
Lemma rdt_exit : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo v : Z) (junk : list byte) (P : machine_state -> Prop),
  -2^31 <= v < 2^31 ->
  rw_cells psegsS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk psegsS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (stk psegsS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6) F (ret_pc RA) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 (Z_to_bv 64 v) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hv FR ST LOq Q64 HK.
  zstep. rewrite (rdt_swrap32 v Hv).
  zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q.
  zstep.
  replace (q - 48 + 48) with q by lia.
  apply evt_done. apply HK. exact ST.
Qed.



Lemma rdt_refuse : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_again g < 2^31 ->
  -2^31 <= gz_have g < 2^31 ->
  gz_mode g <> GZ_READ \/ (gz_mode g = GZ_READ /\ gz_err g <> 0 /\ gz_err g <> -5 /\ gz_again g = 0 /\ gz_have g = 0) ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a3' a4' : word),
     evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (-1)) s1 (Z_to_bv 64 p) a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6
                         s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 24)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HMr HEr HAr HHr Hbad Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. unfold GZ_READ in Hbad.
  zstep. zstep. bf B0.
  zstep. rewrite (sx32_small (gz_mode g)) by (clear - HMr; lia). zstep. zstep. zstep.
  destruct Hbad as [NM | (M & E0 & E5 & A0 & H0)].
  - br_ne_t B1. apply HK.
  - rewrite M. brc.
    zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. zstep. br_eq_f B2. zstep. br_eq_f B3.
    zstep. rewrite (sx32_small (gz_again g)) by (clear - HAr; lia). rewrite A0. zstep. brc.
    zstep. rewrite (sx32_small (gz_have g)) by (clear - HHr; lia). rewrite H0. zstep. brc.
    apply HK.
Qed.

 
Lemma rdt_lts0 : forall x, 0 <= x < 2^63 -> bv_lts (Z_to_bv 64 x) (Z_to_bv 64 0) = false.
Proof.
  intros x Hx. unfold bv_lts, bv_signed. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap.
  replace (bv_half_modulus 64) with 9223372036854775808 by reflexivity.
  replace (bv_modulus 64) with 18446744073709551616 by reflexivity.
  change (2 ^ 63) with 9223372036854775808 in Hx.
  apply Z.ltb_ge. Z.div_mod_to_equations. lia.
Qed.



Lemma rdt_pass0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_err g < 2^31 -> -2^31 <= gz_have g < 2^31 ->
  0 <= len < 2^31 -> a2 = Z_to_bv 64 len ->
  gz_mode g = GZ_READ -> gz_again g = 0 -> (gz_err g = 0 \/ gz_err g = -5 \/ gz_have g <> 0) ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a3' a4' : word),
     evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 136)) sp gp tp t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p)
                         (Z_to_bv 64 p) a1 (Z_to_bv 64 len) a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_gz_read) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 24)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HEr HHr Hlen A2 HM HA Hok Hc L1 L2 L3 L4 HK. subst a2.
  unfold gz_cells, c4, c8 in Hc. rewrite HM, HA in Hc. unfold GZ_READ in Hc.
  zstep. zstep. bf B0.
  zstep. zstep. zstep. zstep. brc.
  zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. zstep.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  - rewrite E5. brc.
    zstep. zstep. brc. zstep. rewrite (rdt_lts0 len) by lia. cbv iota. zstep. zstep. apply HK.
  - br_eq_f B2. zstep.
    destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
    + rewrite E0. brc.
      zstep. zstep. brc. zstep. rewrite (rdt_lts0 len) by lia. cbv iota. zstep. zstep. apply HK.
    + br_eq_f B3. zstep. zstep. brc.
      zstep. rewrite (sx32_small (gz_have g)) by (clear - HHr; lia). zstep.
      assert (HH : gz_have g <> 0) by (destruct Hok as [E|[E|E]]; [contradiction | contradiction | exact E]).
      br_eq_f B4.
      zstep. zstep. brc. zstep. rewrite (rdt_lts0 len) by lia. cbv iota. zstep. zstep. apply HK.
Qed.



Lemma rdt_pass1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_err g < 2^31 ->
  gz_mode g = GZ_READ -> gz_again g = 1 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a3' a4' : word),
     evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 112)) sp gp tp t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p)
                         (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 a1 a2 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 24)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HEr HM HA Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite HM, HA in Hc. unfold GZ_READ in Hc.
  zstep. zstep. bf B0.
  zstep. zstep. zstep. zstep. brc.
  zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. zstep.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  - rewrite E5. brc.
    zstep. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. apply HK.
  - br_eq_f B2. zstep.
    destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
    + rewrite E0. brc.
      zstep. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. apply HK.
    + br_eq_f B3. zstep. zstep. brc.
      zstep. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. apply HK.
Qed.



Lemma rdt_back_err : forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BUF : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p len : Z) (P : machine_state -> Prop),
  0 <= len < 2^31 ->
  evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 136)) sp gp tp t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 p) BUF
                      (Z_to_bv 64 len) a3 a4 a5 a6 a7 BUF (Z_to_bv 64 len) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrPS.f_gz_read) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 p) a0 a1 a2 a3 a4 a5 a6 a7 BUF (Z_to_bv 64 len) s4 s5 s6 s7 s8
                      s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 112)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hlen HK.
  zstep. zstep. zstep. zstep. rewrite (rdt_lts0 len) by lia. cbv iota. zstep. zstep. exact HK.
Qed.

 
Lemma rdt_back_pos : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (n : Z) (P : machine_state -> Prop),
  0 < n < 2^31 ->
  (forall a0' : word,
     evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 n) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 136)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hn HK.
  zstep. zstep. rewrite (rdt_swrap32n n) by lia. zstep. br_ne_t B0. apply HK.
Qed.

 
Lemma rdt_back_zero_ser : forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1' : word,
     evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (-1)) (Z_to_bv 64 p) a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 136)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HEr N0 N5 Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. zstep. brc.
  zstep. rewrite (sx32_small (gz_err g)) by (clear - HEr; lia). zstep. br_eq_f B1.
  zstep. zstep. zstep. br_ne_t B2. apply HK.
Qed.

 
Lemma rdt_back_zero_ok : forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> (gz_err g = 0 \/ gz_err g = -5) -> gz_again g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1' : word,
     evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 p) a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                         s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 136)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HE HA Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite HA in Hc.
  zstep. zstep. zstep. brc.
  destruct HE as [HE|HE]; rewrite HE in Hc.
  - zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. apply HK.
  - zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. apply HK.
Qed.



Lemma rdt_back_zero_eno : forall (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ew : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> (gz_err g = 0 \/ gz_err g = -5) -> gz_again g = 1 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ew] ->
  (forall s0' a1' : word,
     evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 188)) sp gp tp t0 t1 t2 s0' (Z_to_bv 64 p) (sx32 ew) a1' a2 a3
                         a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_strerror) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 p) (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                      s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzread + 136)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH HE HA Hc L1 L2 L3 L4 HEW HK.
  unfold gz_cells, c4, c8 in Hc. rewrite HA in Hc.
  zstep. zstep. zstep. brc.
  destruct HE as [HE|HE]; rewrite HE in Hc.
  - zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. apply HK.
  - zstep. zstep. brc. zstep. zstep. zstep. brc.
    zstep. zstep. brc. zstep. zstep. zstep. zstep. zstep. zstep. apply HK.
Qed.



Lemma rdt_back_str : forall (ra sp gp tp t0 t1 t2 s0 s1 w a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzread + 208)) sp gp tp t0 t1 t2 (Z_to_bv 64 (-1)) s1 s1 (Z_to_bv 64 (-1)) w
                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 w a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gzread + 188)) fc None m (seg_rom psegsS)).
Proof. intros until P. intros HK. zstep. zstep. zstep. zstep. zstep. exact HK. Qed.

 
Lemma rdt_back_err2 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gzread + 248)) fc None m (seg_rom psegsS)) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gzread + 208)) fc None m (seg_rom psegsS)).
Proof. intros until P. intros HK. zstep. exact HK. Qed.
