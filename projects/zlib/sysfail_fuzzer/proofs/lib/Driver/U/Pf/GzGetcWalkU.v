(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzGetcWalkU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/CkA/CrcAGlue.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU.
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
Local Ltac brboth K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K
  end.

Lemma land7_ptrU' : forall p, GzHandleSU.gz_ptrU p -> Z.land p 7 = 0.
Proof. intros p (_ & HM8). change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact HM8. Qed.

Lemma eqb_s32 : forall e c, -2^31 <= e < 2^31 -> -2^31 <= c < 2^31 -> e <> c ->
  bv_eqb (sx32 (Z_to_bv 64 e)) (Z_to_bv 64 c) = false.
Proof.
  intros e c He Hc Hne. rewrite (sx32_small e He), bv_eqb_Z, !unsigned_lit_wrap.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.eqb_neq. intros E. Z.div_mod_to_equations. lia.
Qed.

Lemma eqb0_false : forall a : word, 0 < bv_unsigned a -> bv_eqb a (Z_to_bv 64 0) = false.
Proof.
  intros a Ha. rewrite bv_eqb_Z, unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z.mod_0_l by lia. apply Z.eqb_neq. lia.
Qed.

Lemma eqb0_lit : forall p, 0 < p < 2^64 -> bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false.
Proof.
  intros p Hp. rewrite bv_eqb_Z, !unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z.mod_0_l by lia. rewrite Z.mod_small by lia.
  apply Z.eqb_neq. lia.
Qed.
Lemma word_of_unsigned' : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Lemma signed_lit : forall y, -2^63 <= y < 2^63 -> bv_signed (Z_to_bv 64 y) = y.
Proof.
  intros y Hy. rewrite zb_signed, unsigned_lit_wrap.
  destruct (Z.ltb_spec0 y 0) as [Hn|Hn].
  - replace (y mod 2^64) with (y + 2^64)
      by (rewrite <- (Z.mod_add y 1 (2^64)) by lia; rewrite Z.mod_small by lia; lia).
    destruct (Z.ltb_spec0 (y + 2^64) (2^63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec0 y (2^63)); lia.
Qed.
Lemma lts_succ_false : forall x, -2^63 <= x < 2^63 - 1 ->
  bv_lts (Z_to_bv 64 (x + 1)) (Z_to_bv 64 x) = false.
Proof. intros x Hx. unfold bv_lts. rewrite !signed_lit by lia. apply Z.ltb_ge. lia. Qed.

Lemma ltu_one_lit : forall x, 1 < x < 2^64 -> bv_ltu (Z_to_bv 64 1) (Z_to_bv 64 x) = true.
Proof. intros x Hx. rewrite bv_ltu_Z, !unsigned_lit by lia. apply Z.ltb_lt. lia. Qed.

Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.

Definition cells_take1 (g : gzst) (bp : Z) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [c4 (gz_have g - 1); CB 4 pad1; c8 (bp + 1); c8 (gz_pos g + 1)]
  ++ skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).

Lemma gzgetc_fast_probe : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (bt : byte)
    (P : machine_state -> Prop),
  bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ -> gz_again g = 0 ->
  0 < gz_have g < 2^31 -> -2^31 <= gz_err g < 2^31 -> -2^63 <= gz_pos g < 2^63 - 1 ->
  0 < oa + gz_next g < 2^64 - 1 ->
  (oa + gz_next g + 1 <= p \/ p + 248 <= oa + gz_next g) ->
  (oa + gz_next g + 1 <= q - 32 \/ q <= oa + gz_next g) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (oa + gz_next g) [CB 1 [bt]] ->
  stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
  mem_inv psegsUS m ->
  (forall (m' : mem) (a0' a1' a2' a3' a4' : word),
     munch [(q - 32, q); (p, p + 4); (p + 8, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo q ->
     rw_cells psegsUS m' p (cells_take1 g (oa + gz_next g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (oa + gz_next g) [CB 1 [bt]] ->
     a0' = Z_to_bv 64 (bv_unsigned bt) ->
     P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_gzgetc) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 HPU Hmode Hag Hhv Her Hpos Hnx Hnp Hnq Hc L1 L2 L3 L4 Hb ST LOq Q64 HAP MI HP.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite Hmode. cbn. apply Z.ltb_lt. lia. }
  unfold cells_take1 in HP.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  unfold gz_cells, c4, c8 in Hc, HP. rewrite NL, Hmode, Hag in Hc, HP. unfold GZ_READ in Hc, HP. cbn [skipn] in HP.
  pose proof (land7_ptrU' _ HPU) as HA7.
  rewrite (word_of_unsigned' a0 p Ha0).
  remember (oa + gz_next g) as bp eqn:Ebp. clear Ebp.
  pose proof (munch_refl [(q - 32, q); (p, p + 4); (p + 8, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  rewrite (eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep. rewrite HA7. brc.
  zstep. zstep. zstep. zstep. brc.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5]; [|destruct (Z.eq_dec (gz_err g) 0) as [E0|N0]].
  - zstep. zstep. zstep. rewrite E5. brc.
    zstep. zstep. brc.
    zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
    zstep. zstep. zstep. zstep.
    zstep. rewrite (lts_succ_false (gz_pos g) Hpos). cbv iota.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ltu_one_lit (bp + 1) ltac:(lia)). cbn [negb]. cbv iota.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | | exact Hb | reflexivity].
    rewrite (swrap32_small (gz_have g)) in Hc by lia. exact Hc.
  - zstep. zstep. zstep. rewrite (eqb_s32 (gz_err g) (-5) Her ltac:(lia) N5). cbv iota.
    zstep. rewrite E0. brc.
    zstep. zstep. brc.
    zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
    zstep. zstep. zstep. zstep.
    zstep. rewrite (lts_succ_false (gz_pos g) Hpos). cbv iota.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ltu_one_lit (bp + 1) ltac:(lia)). cbn [negb]. cbv iota.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | | exact Hb | reflexivity].
    rewrite (swrap32_small (gz_have g)) in Hc by lia. exact Hc.
  - zstep. zstep. zstep. rewrite (eqb_s32 (gz_err g) (-5) Her ltac:(lia) N5). cbv iota.
    zstep. rewrite (eqb_s32 (gz_err g) 0 Her ltac:(lia) N0). cbv iota.
    zstep. zstep. brc.
    zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
    zstep. zstep. brc.
    zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
    zstep. zstep. zstep. zstep.
    zstep. rewrite (lts_succ_false (gz_pos g) Hpos). cbv iota.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (ltu_one_lit (bp + 1) ltac:(lia)). cbn [negb]. cbv iota.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
    apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST | | exact Hb | reflexivity].
    rewrite (swrap32_small (gz_have g)) in Hc by lia. exact Hc.
Qed.

 
Lemma gzgetc_early_U : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 -> gz_again g = 0 -> gz_have g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv psegsUS m ->
  (forall (m' : mem) (a1' a2' a3' : word),
     munch [(q - 32, q)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
     rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_gzgetc) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 HPU Hmode Herr Hne0 Hne5 Hag Hh Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  pose proof (land7_ptrU' _ HPU) as HA7.
  rewrite (word_of_unsigned' a0 p Ha0).
  pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  rewrite (eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep. rewrite HA7. brc.
  zstep. zstep. zstep. zstep. brc.
  zstep. zstep. zstep. rewrite (eqb_s32 (gz_err g) (-5) Herr ltac:(lia) Hne5). cbv iota.
  zstep. rewrite (eqb_s32 (gz_err g) 0 Herr ltac:(lia) Hne0). cbv iota.
  zstep. zstep. rewrite Hag. brc.
  zstep. zstep. rewrite Hh. brc.
  zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI | exact ST |].
  unfold gz_cells, c4, c8. rewrite Hmode. unfold GZ_READ. exact Hc.
Qed.



Lemma gzgetc_prefix_U : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> (gz_again g = 0 \/ gz_again g = 1) -> 0 <= gz_have g < 2^31 ->
  (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv psegsUS m ->
  (forall (m1 : mem) (jk1 : list byte) (a2' a3' : word),
     munch [(q - 32, q)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 -> stk psegsUS m1 lo (q - 32) ->
     rw_cells psegsUS m1 (q - 32) [CB 16 jk1; C8 s0; C8 ra] ->
     rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) a2' a3' a4 a5 a6
                          a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzgetc + 76)) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_gzgetc) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 HPU Hmode Herr Hag Hhv EA Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  pose proof (land7_ptrU' _ HPU) as HA7.
  rewrite (word_of_unsigned' a0 p Ha0).
  pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
  rewrite (eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep. rewrite HA7. brc.
  zstep. zstep. zstep. zstep. brc.
  replace (q + -32) with (q - 32) in FR, ST by lia.
  assert (FIN : forall m1 jk1, munch [(q - 32, q)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
            stk psegsUS m1 lo (q - 32) -> rw_cells psegsUS m1 (q - 32) [CB 16 jk1; C8 s0; C8 ra] ->
            rw_cells psegsUS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
            forall a2' a3', evt psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p)
                              (Z_to_bv 64 (-1)) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (AddrUS.f_gzgetc + 76)) fc None m1 (seg_rom psegsUS)))
    by (intros mm jj M1 W1 I1 S1 F1 C1 a2' a3'; exact (HK mm jj a2' a3' M1 W1 I1 S1 F1 C1)).
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  { zstep. zstep. zstep. rewrite E5. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc]. }
  destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
  { zstep. zstep. zstep. rewrite (eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
    zstep. rewrite E0. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc]. }
  assert (ES : GzReadM.gz_serious g = true).
  { unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR.
    destruct (Z.eqb_spec (gz_err g) 0); [contradiction|]. destruct (Z.eqb_spec (gz_err g) (-5)); [contradiction|].
    reflexivity. }
  rewrite ES in EA. cbn [andb] in EA.
  zstep. zstep. zstep. rewrite (eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
  zstep. rewrite (eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
  destruct Hag as [Ag|Ag].
  - rewrite Ag in EA. cbn [Z.eqb andb] in EA. apply Z.eqb_neq in EA.
    zstep. zstep. rewrite Ag. brc.
    zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) EA). cbv iota.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc].
  - zstep. zstep. rewrite Ag. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc].
Qed.

 
Lemma gzgetc_again0_U : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_again g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzgetc + 104)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzgetc + 76)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hag Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite Hag. brc. apply HK.
Qed.

 
Lemma gzgetc_againN_U : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  gz_mode g = GZ_READ -> gz_again g = 1 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a1', evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                                      s9 s10 s11 t3 t4 t5 t6)
                                 F (Z_to_bv 64 (AddrUS.f_gzgetc + 84)) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                       t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzgetc + 76)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hmode Hag Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  zstep. zstep. rewrite Hag. brc. apply HK.
Qed.



Lemma gzgetc_fast68_U : forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (jk1 : list byte) (s0c rac : word)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (bt : byte)
    (P : machine_state -> Prop),
  GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  0 < gz_have g < 2^31 -> -2^63 <= gz_pos g < 2^63 - 1 ->
  0 < oa + gz_next g < 2^64 - 1 ->
  (oa + gz_next g + 1 <= p \/ p + 248 <= oa + gz_next g) ->
  (oa + gz_next g + 1 <= q - 32 \/ q <= oa + gz_next g) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (oa + gz_next g) [CB 1 [bt]] ->
  rw_cells psegsUS m (q - 32) [CB 16 jk1; C8 s0c; C8 rac] ->
  stk psegsUS m lo (q - 32) -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
  mem_inv psegsUS m ->
  (forall (m' : mem) (a1' a2' a3' a4' : word),
     munch [(p, p + 4); (p + 8, p + 24)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo q ->
     rw_cells psegsUS m' p (cells_take1 g (oa + gz_next g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     rw_cells psegsUS m' (oa + gz_next g) [CB 1 [bt]] ->
     P (MS (mkR rac (Z_to_bv 64 q) gp tp t0 t1 t2 s0c s1 (Z_to_bv 64 (bv_unsigned bt)) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5
              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rac) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                       s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrUS.f_gzgetc + 104)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros HPU Hmode Hhv Hpos Hnx Hnp Hnq Hc L1 L2 L3 L4 Hb FR ST LOq Q64 HAP MI HP.
  assert (NL : gz_next_live g = true).
  { unfold gz_next_live, gz_rd. rewrite Hmode. cbn. apply Z.ltb_lt. lia. }
  unfold cells_take1 in HP.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  unfold gz_cells, c4, c8 in Hc, HP. rewrite NL, Hmode in Hc, HP. unfold GZ_READ in Hc, HP. cbn [skipn] in HP.
  remember (oa + gz_next g) as bp eqn:Ebp. clear Ebp.
  pose proof (munch_refl [(p, p + 4); (p + 8, p + 24)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  zstep. zstep. rewrite (eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
  zstep. zstep. zstep. zstep.
  zstep. rewrite (lts_succ_false (gz_pos g) Hpos). cbv iota.
  zstep. zstep. zstep. zstep. zstep.
  rewrite (ltu_one_lit (bp + 1) ltac:(lia)). cbn [negb]. cbv iota.
  zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
  apply evt_done. replace (q - 32 + 32) with q by lia.
  eapply HP; [exact MU | exact WM | exact MI | exact ST | | exact Hb].
  rewrite (swrap32_small (gz_have g)) in Hc by lia. exact Hc.
Qed.
