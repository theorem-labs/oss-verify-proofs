(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzUngetcWalkU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcA_zkit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzGetcWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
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

Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.



Lemma gzungetc_prefix_U : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a1 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv psegsUS m ->
  (forall (m1 : mem) (a0' a1' : word),
     munch [(q - 32, q)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (q - 32) ->
     rw_cells psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) a0 a0' a1' a2 a3 a4 a5 a6 a7
                          (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 60)) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_gzungetc) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha1 HPU Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  pose proof (GzGetcWalkU.land7_ptrU' _ HPU) as HA7.
  rewrite (GzGetcWalkU.word_of_unsigned' a1 p Ha1).
  pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  zstep.
  zstep. rewrite (GzGetcWalkU.eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep.
  zstep. zstep. rewrite HA7. brc.
  zstep. zstep. zstep. zstep. brc.
  replace (q + -32) with (q - 32) in FR, ST by lia.
  eapply HK; [exact MU | exact WM | exact MI | exact ST | exact FR |].
  unfold gz_cells, c4, c8. rewrite Hmode. unfold GZ_READ. exact Hc.
Qed.

 
Lemma gzungetc_epi_U : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (s0c s1c s2c rac : word) (P : machine_state -> Prop),
  rw_cells psegsUS m (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
  stk psegsUS m lo (q - 32) -> lo <= q - 32 -> 0 <= q < 2^64 -> mem_inv psegsUS m ->
  (stk psegsUS m lo q ->
     P (MS (mkR rac (Z_to_bv 64 q) gp tp t0 t1 t2 s0c s1c s2 a1 a2 a3 a4 a5 a6 a7 s2c s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
              t5 t6) F (ret_pc rac) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros FR ST LOq Q64 MI HK.
  zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
  apply evt_done. replace (q - 32 + 32) with q by lia. apply HK. exact ST.
Qed.

 
Lemma gzungetc_look_take_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_how g = LOOK -> gz_have g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 76)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 60)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hhow Hhv Hc L1 L2 L3 L4 HK.
  assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
  unfold gz_cells, c4, c8 in Hc. rewrite RD in Hc. unfold pick in Hc. cbv iota in Hc.
  rewrite Hmode, Hhow, Hhv in Hc. unfold GZ_READ, LOOK in Hc.
  zstep. zstep. brc.
  zstep. zstep. brc. apply HK.
Qed.

 
Lemma gzungetc_look_skip_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> -2^31 <= gz_how g < 2^31 -> 0 <= gz_have g < 2^31 ->
  gz_how g <> LOOK \/ gz_have g <> 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 60)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hhw Hhv Hor Hc L1 L2 L3 L4 HK.
  assert (RD : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
  unfold gz_cells, c4, c8 in Hc. rewrite RD in Hc. unfold pick in Hc. cbv iota in Hc.
  rewrite Hmode in Hc. unfold GZ_READ in Hc.
  destruct (Z.eq_dec (gz_how g) LOOK) as [EL|NL].
  - assert (Hh0 : gz_have g <> 0) by (destruct Hor as [H|H]; [contradiction| exact H]).
    rewrite EL in Hc. unfold LOOK in Hc.
    zstep. zstep. brc.
    zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) Hh0). cbv iota. apply HK.
  - zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_how g) 0 Hhw ltac:(lia) ltac:(unfold LOOK in NL; exact NL)).
    cbv iota. apply HK.
Qed.

Lemma ug_serious_of : forall g, gz_err g <> 0 -> gz_err g <> -5 -> GzReadM.gz_serious g = true.
Proof.
  intros g N0 N5. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR.
  destruct (Z.eqb_spec (gz_err g) 0); [contradiction|]. destruct (Z.eqb_spec (gz_err g) (-5)); [contradiction|].
  reflexivity.
Qed.

 
Lemma lts_lit0 : forall c, -2^63 <= c < 2^63 -> bv_lts (Z_to_bv 64 c) (Z_to_bv 64 0) = (c <? 0).
Proof. intros c Hc. unfold bv_lts. rewrite !GzGetcWalkU.signed_lit by lia. reflexivity. Qed.
Lemma lts_lit : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !GzGetcWalkU.signed_lit by lia. reflexivity. Qed.
Lemma eqb_lit_ne : forall x y, -2^63 <= x < 2^63 -> -2^63 <= y < 2^63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof.
  intros x y Hx Hy Hne. rewrite bv_eqb_Z, !unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. apply Z.eqb_neq. intros E. Z.div_mod_to_equations. lia.
Qed.

 
Lemma gzungetc_early_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 -> gz_again g = 0 ->
  gz_size g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                          s8 s9 s10 s11 t3 t4 t5 t6)
                                     F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Herr Hne0 Hne5 Hag Hsz Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) (-5) Herr ltac:(lia) Hne5). cbv iota.
  zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) 0 Herr ltac:(lia) Hne0). cbv iota.
  zstep. zstep. rewrite Hag. brc.
  zstep. zstep. rewrite Hsz. brc.
  apply HK.
Qed.

 
Lemma gzungetc_errpass_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> -2^31 <= gz_err g < 2^31 -> (gz_again g = 0 \/ gz_again g = 1) -> 0 <= gz_size g < 2^31 ->
  (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_size g =? 0)) = false ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                          s8 s9 s10 s11 t3 t4 t5 t6)
                                     F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 84)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Herr Hag Hsz EA Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  { zstep. zstep. zstep. rewrite E5. brc. apply HK. }
  destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
  { zstep. zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
    zstep. rewrite E0. brc. apply HK. }
  rewrite (ug_serious_of g N0 N5) in EA. cbn [andb] in EA.
  zstep. zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
  zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
  destruct Hag as [Ag|Ag].
  - rewrite Ag in EA. cbn [Z.eqb andb] in EA. apply Z.eqb_neq in EA.
    zstep. zstep. rewrite Ag. brc.
    zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_size g) 0 ltac:(lia) ltac:(lia) EA). cbv iota. apply HK.
  - zstep. zstep. rewrite Ag. brc. apply HK.
Qed.

 
Lemma gzungetc_again0_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_again g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hag Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite Hag. brc. apply HK.
Qed.

 
Lemma gzungetc_skip_take_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> 0 < gz_skip g < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 148)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hsk Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite (GzGetcWalkU.eqb0_lit (gz_skip g) Hsk). cbv iota. apply HK.
Qed.

Lemma gzungetc_skip_none_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_skip g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 172)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hsk Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite Hsk. brc. apply HK.
Qed.

 
Lemma gzungetc_noskip_U : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p c : Z) (P : machine_state -> Prop),
  -2^31 <= c < 2^31 ->
  (c < 0 -> evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                   s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m (seg_rom psegsUS))) ->
  (0 <= c -> evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                    s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 172)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hc HN HP.
  zstep. rewrite (lts_lit0 c) by lia.
  destruct (Z.ltb_spec c 0) as [L|L]; cbv iota; [exact (HN L)| exact (HP L)].
Qed.

 
Lemma gzungetc_after_skip_U : forall (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p c r : Z) (P : machine_state -> Prop),
  -2^31 <= c < 2^31 -> -2^31 <= r < 2^31 ->
  (c < 0 \/ r = -1 -> forall a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (Z_to_bv 64 r)
                                                     a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m (seg_rom psegsUS))) ->
  (0 <= c -> r <> -1 -> evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (Z_to_bv 64 r)
                                              (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                              t5 t6)
                                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                       s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 156)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hc Hr HN HP.
  zstep. rewrite (lts_lit0 c) by lia.
  destruct (Z.ltb_spec c 0) as [L|L]; cbv iota; [exact (HN (or_introl L) a1)|].
  zstep. zstep.
  destruct (Z.eq_dec r (-1)) as [E|E].
  - subst r. brc. zstep. exact (HN (or_intror eq_refl) _).
  - rewrite (eqb_lit_ne r (-1) ltac:(lia) ltac:(lia) E). cbv iota. exact (HP L E).
Qed.

 
Lemma gzungetc_full_serious_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                                          s8 s9 s10 s11 t3 t4 t5 t6)
                                     F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Herr Hne0 Hne5 Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) 0 Herr ltac:(lia) Hne0). cbv iota.
  zstep. zstep. rewrite (GzGetcWalkU.eqb_s32 (gz_err g) (-5) Herr ltac:(lia) Hne5). cbv iota. apply HK.
Qed.

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

 
Lemma gzungetc_have0_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_have g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 240)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hh0 Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite Hh0. brc. apply HK.
Qed.

 
Local Ltac have_cmp_U :=
  rewrite (sx32_small (gz_size _)) by lia; rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia;
  rewrite Z.add_0_r; rewrite !GzGetcWalkU.swrap32_small by lia.

Lemma gzungetc_haveN_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < gz_size g <= 65536 -> gz_have g <> 2 * gz_size g ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' (Z_to_bv 64 (gz_have g)) a2
                                      (Z_to_bv 64 (2 * gz_size g)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzungetc + 304)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hhv Hsz Hne Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite (zx32_lit (gz_have g)) by lia. rewrite (GzGetcWalkU.eqb0_lit (gz_have g)) by lia. cbv iota.
  zstep. zstep. zstep. zstep. have_cmp_U.
  rewrite (eqb_lit_ne (gz_have g) (gz_size g * 2 ^ 1)) by lia. cbn [negb]. cbv iota.
  replace (gz_size g * 2 ^ 1) with (2 * gz_size g) by lia. apply HK.
Qed.

 
Lemma gzungetc_haveF_U : forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> 0 < gz_size g <= 65536 -> gz_have g = 2 * gz_size g ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a0' a1' a3', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1' a2 a3' a4 a5 a6 a7 s2 s3 s4 s5
                                              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 176)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hsz Hfull Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite (zx32_lit (gz_have g)) by lia. rewrite (GzGetcWalkU.eqb0_lit (gz_have g)) by lia. cbv iota.
  zstep. zstep. zstep. zstep. have_cmp_U.
  replace (gz_size g * 2 ^ 1) with (gz_have g) by lia. rewrite bv_eqb_Z, Z.eqb_refl. cbn [negb]. cbv iota. apply HK.
Qed.

 
Lemma dbl_size : forall s, 0 <= s < 2^31 ->
  Z.shiftr (Z.shiftl (bv_unsigned (sx32 (Z_to_bv 64 s))) 33 mod 18446744073709551616) 32 = 2 * s.
Proof.
  intros s Hs. rewrite sx32_small by lia. rewrite unsigned_lit by lia. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (s * 2 ^ 33) with (2 * s * 2 ^ 32) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.
Lemma cb1_c1_U : forall segs (m : mem) A b, rw_cells segs m A [CB 1 [b]] -> rw_cells segs m A [C1 b].
Proof. intros segs m A b [[_ HB] HW]. split; [split; [cbn; tauto| exact HB]| exact HW]. Qed.
Lemma eqb_lit_ne_u : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy Hne. rewrite bv_eqb_Z, !unsigned_lit by lia. apply Z.eqb_neq. exact Hne. Qed.
Lemma ltu_lit_false : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> b <= a ->
  bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = false.
Proof. intros a b Ha Hb Hab. rewrite bv_ltu_Z, !unsigned_lit by lia. apply Z.ltb_ge. lia. Qed.
 
Lemma ungetc_le1_Z : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.



Lemma gzungetc_pushe_U : forall (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p c : Z) (g : gzst) (s0c s1c s2c rac : word)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b0 : byte)
    (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_have g = 0 -> 0 < gz_size g <= 65536 -> 0 < oa -> oa + 2 * gz_size g <= lo ->
  0 <= gz_pos g < 2^63 -> 0 <= c < 2^31 -> GzHandleSU.gz_ptrU p -> p + 248 <= lo -> lo <= q - 32 -> 0 <= q < 2^64 ->
  (oa + 2 * gz_size g <= p \/ p + 248 <= oa + 2 * gz_size g - 1) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (oa + 2 * gz_size g - 1) [CB 1 [b0]] ->
  rw_cells psegsUS m (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] -> stk psegsUS m lo (q - 32) ->
  mem_inv psegsUS m ->
  (forall (m' : mem) (a0' a1' a2' a3' : word),
     munch [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa + 2 * gz_size g - 1, oa + 2 * gz_size g)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (q - 32) ->
     rw_cells psegsUS m' (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
     rw_cells psegsUS m' p (gz_cells (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g))
                              pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (oa + 2 * gz_size g - 1) [C1 (Z_to_bv 8 c)] ->
     evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0' a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 c)
                          s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 240)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hh0 Hsz Hoa Hoa2 Hpos Hcr HPU HAP LOq Q64 Hdj Hc L1 L2 L3 L4 Hb FR ST MI HK.
  pose proof HPU as (Hp0 & _).
  apply cb1_c1_U in Hb. replace (oa + 2 * gz_size g - 1) with (2 * gz_size g + oa + -1) in Hb by lia.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96);
                          (oa + 2 * gz_size g - 1, oa + 2 * gz_size g)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (dbl_size (gz_size g)) by lia. rewrite (ltu_lit_false (2 * gz_size g + oa) oa) by lia. cbv iota.
  zstep. zstep. zstep. zstep.
  replace (0 <? oa) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (2 * gz_size g + oa <? 1) with false by (symmetry; apply Z.ltb_ge; lia). brc.
  zstep. rewrite (GzGetcWalkU.eqb0_lit oa) by lia. cbv iota.
  zstep. zstep. rewrite (eqb_lit_ne_u (2 * gz_size g + oa) 1) by lia. cbn [negb]. cbv iota.
  destruct (ex_intro (fun x => x = 2 * gz_size g + oa + -1) _ eq_refl) as (bb & Ebb).
  replace (2 * gz_size g + oa + -1) with bb in Hb by lia.
  replace (2 * gz_size g + oa) with (bb + 1) by lia.
  replace (oa + 2 * gz_size g - 1) with bb in MU by lia. replace (oa + 2 * gz_size g) with (bb + 1) in MU by lia.
  zstep. zstep. zstep.
  rewrite ungetc_le1_Z. mem_after_store.
  zstep. zstep. zstep.
  rewrite (lts_lit (gz_pos g + -1) (gz_pos g)) by lia.
  replace (gz_pos g + -1 <? gz_pos g) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb]. cbv iota.
  zstep. zstep. zstep.
  replace (oa + 2 * gz_size g - 1) with bb in HK by lia. replace (oa + 2 * gz_size g) with (bb + 1) in HK by lia.
  eapply HK; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact Hb].
  assert (Hm' : gz_mode (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g)) = GZ_READ) by exact Hmode.
  assert (Hnl : gz_next_live (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g)) = true).
  { unfold gz_next_live, gz_rd. rewrite Hm'. reflexivity. }
  unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
  change (gz_next (gz_set_past 0 (gz_set_x 1 (2 * gz_size g - 1) (gz_pos g - 1) g))) with (2 * gz_size g - 1).
  replace (oa + (2 * gz_size g - 1)) with bb by lia.
  exact Hc.
Qed.



Lemma gzungetc_push_U : forall (ra sp gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p c : Z) (g : gzst) (s0c s1c s2c rac : word)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (b0 : byte)
    (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> 0 < gz_have g < 2^31 -> 0 < gz_next g -> 0 < oa -> oa + gz_next g <= lo ->
  - 2^32 <= gz_pos g < 2^63 -> 0 <= c < 2^31 -> GzHandleSU.gz_ptrU p -> p + 248 <= lo -> lo <= q - 32 -> 0 <= q < 2^64 ->
  (oa + gz_next g <= p \/ p + 248 <= oa + gz_next g - 1) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (oa + gz_next g - 1) [CB 1 [b0]] ->
  rw_cells psegsUS m (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] -> stk psegsUS m lo (q - 32) ->
  mem_inv psegsUS m ->
  (forall (m' : mem) (a0' a1' a2' a3' : word),
     munch [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (oa + gz_next g - 1, oa + gz_next g)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (q - 32) ->
     rw_cells psegsUS m' (q - 32) [C8 s2c; C8 s1c; C8 s0c; C8 rac] ->
     rw_cells psegsUS m' p (gz_cells (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))
                              pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (oa + gz_next g - 1) [C1 (Z_to_bv 8 c)] ->
     evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0' a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 c)
                          s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzungetc + 468)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 (Z_to_bv 64 (gz_have g)) a2 a3 a4 a5 a6 a7
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzungetc + 304)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hhv Hnx Hoa Hoa2 Hpos Hcr HPU HAP LOq Q64 Hdj Hc L1 L2 L3 L4 Hb FR ST MI HK.
  pose proof HPU as (Hp0 & _).
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite Hmode, Z.eqb_refl. apply Z.ltb_lt. lia. }
  apply cb1_c1_U in Hb.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
  destruct (ex_intro (fun x => x = oa + gz_next g + -1) _ eq_refl) as (bb & Ebb).
  replace (oa + gz_next g) with (bb + 1) in Hc by lia.
  replace (oa + gz_next g - 1) with bb in Hb by lia.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24); (p + 92, p + 96); (bb, bb + 1)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. zstep. zstep. rewrite (eqb_lit_ne_u (bb + 1) oa) by lia. cbn [negb]. cbv iota.
   
  zstep. zstep. zstep. zstep. rewrite (ltu_lit_false (bb + 1) 2) by lia. cbv iota.
   
  zstep. zstep. zstep.
  rewrite ungetc_le1_Z. mem_after_store.
   
  zstep. zstep. zstep.
  rewrite (lts_lit (gz_pos g + -1) (gz_pos g)) by lia.
  replace (gz_pos g + -1 <? gz_pos g) with true by (symmetry; apply Z.ltb_lt; lia). cbn [negb]. cbv iota.
   
  zstep. zstep. zstep.
  replace (oa + gz_next g - 1) with bb in HK by lia. replace (oa + gz_next g) with (bb + 1) in HK by lia.
  eapply HK; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact Hb].
  assert (Hm' : gz_mode (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g)) = GZ_READ)
    by exact Hmode.
  assert (Hnl : gz_next_live (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g)) = true).
  { unfold gz_next_live, gz_rd. rewrite Hm', Z.eqb_refl. cbv iota.
    change (gz_have (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))) with (gz_have g + 1).
    apply Z.ltb_lt. lia. }
  unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
  change (gz_next (gz_set_past 0 (gz_set_x (gz_have g + 1) (gz_next g - 1) (gz_pos g - 1) g))) with (gz_next g - 1).
  replace (oa + (gz_next g - 1)) with bb by lia.
  exact Hc.
Qed.
