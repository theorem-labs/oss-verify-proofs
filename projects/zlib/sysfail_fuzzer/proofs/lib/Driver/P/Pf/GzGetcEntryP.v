(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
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
#[local] Abbreviation PS := DPSImg.psegsS.

 
Lemma gzgetc_A_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 -> gz_again g = 0 -> gz_have g = 0 ->
  rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a1' a2' a3', P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                               s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom DPSImg.psegsS))) ->
  evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_gzgetc) fc None m (seg_rom DPSImg.psegsS)).
Proof.
  intros until P. intros Ha0 Hmode Herr Hne0 Hne5 Hag Hh Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, Hag, Hh in Hc. unfold GZ_READ in Hc. subst p.
  zstep. zstep. rdk_brboth K0.
  - zstep. zstep. apply evt_done. apply HP.
  - zstep. zstep. zstep. zstep. rdk_brc.
    zstep. zstep. zstep.
    rewrite (rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) Hne5). cbv iota.
    zstep.
    rewrite (rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) Hne0). cbv iota.
    zstep. zstep. rdk_brc.
    zstep. zstep. rdk_brc.
    zstep. zstep. apply evt_done. apply HP.
Qed.



Lemma gzgetc_B_prefix : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> 0 < p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> (gz_again g = 0 \/ gz_again g = 1) -> 0 <= gz_have g < 2^31 ->
  (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false ->
  rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a2' a3', evt DPSImg.psegsS P
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (AddrPS.f_gzgetc + 56)) fc None m (seg_rom DPSImg.psegsS))) ->
  evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrPS.f_gzgetc) fc None m (seg_rom DPSImg.psegsS)).
Proof.
  intros until P. intros Ha0 Hp Hmode Herr Hag Hhv EA Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc. subst p.
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  { rewrite E5 in Hc. zstep. zstep. rewrite (rdk_eqb0_false a0 Hp). cbv iota.
    zstep. zstep. zstep. zstep. rdk_brc. zstep. zstep. zstep. rdk_brc. apply HK. }
  destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
  { rewrite E0 in Hc. zstep. zstep. rewrite (rdk_eqb0_false a0 Hp). cbv iota.
    zstep. zstep. zstep. zstep. rdk_brc. zstep. zstep. zstep. rdk_brc. zstep. rdk_brc. apply HK. }
  assert (ES : GzReadM.gz_serious g = true).
  { unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR.
    destruct (Z.eqb_spec (gz_err g) 0); [contradiction|]. destruct (Z.eqb_spec (gz_err g) (-5)); [contradiction|].
    reflexivity. }
  rewrite ES in EA. cbn [andb] in EA.
  destruct Hag as [Ag|Ag].
  - rewrite Ag in Hc, EA. cbn [Z.eqb andb] in EA. apply Z.eqb_neq in EA.
    zstep. zstep. rewrite (rdk_eqb0_false a0 Hp). cbv iota.
    zstep. zstep. zstep. zstep. rdk_brc. zstep. zstep. zstep.
    rewrite (rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
    zstep. rewrite (rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
    zstep. zstep. rdk_brc. zstep. zstep.
    rewrite (rdk_eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) EA). cbv iota.
    apply HK.
  - rewrite Ag in Hc.
    zstep. zstep. rewrite (rdk_eqb0_false a0 Hp). cbv iota.
    zstep. zstep. zstep. zstep. rdk_brc. zstep. zstep. zstep.
    rewrite (rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
    zstep. rewrite (rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
    zstep. zstep. rdk_brc. apply HK.
Qed.



Lemma gzgetc_fast_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (bt : byte) (P : machine_state -> Prop),
  bv_unsigned a0 = p -> gz_mode g = GZ_READ -> gz_again g = 0 -> 0 < gz_have g < 2^31 ->
  rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_next_live g = true ->
  rw_cells DPSImg.psegsS m (oa + gz_next g) [C1 bt] -> 0 <= oa + gz_next g ->
  (oa + gz_next g + 1 <= p \/ p + 248 <= oa + gz_next g) ->
  stk DPSImg.psegsS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo -> oa + gz_next g + 1 <= lo ->
  mem_inv DPSImg.psegsS m ->
  (forall (m' : mem) (a1' a2' a3' a4' : word),
     munch [(q - 32, q); (p, p + 24)] m m' -> wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' ->
     stk DPSImg.psegsS m' lo q ->
     rw_cells DPSImg.psegsS m' p [C4 (Z_to_bv 64 (bv_swrap 32 (gz_have g) + -1))] ->
     rw_cells DPSImg.psegsS m' (p + 4) [CB 4 pad1; C8 (Z_to_bv 64 (oa + gz_next g + 1))] ->
     rw_cells DPSImg.psegsS m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + 1))] ->
     rw_cells DPSImg.psegsS m' (p + 24) (skipn 4 (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
     rw_cells DPSImg.psegsS m' (oa + gz_next g) [C1 bt] ->
     P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (bv_unsigned bt)) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom DPSImg.psegsS))) ->
  evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                            s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrPS.f_gzgetc + 56)) fc None m (seg_rom DPSImg.psegsS)).
Proof.
  intros until P. intros Ha0 Hmode Hag Hhv Hc L1 L2 L3 L4 HNL Hbt HB0 Hap ST LOq Q64 HAP HBL MI HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, Hag, HNL in Hc. unfold GZ_READ in Hc.
  pose proof (rdk_word_range a0 p Ha0) as PR. pose proof (rdk_word_of_unsigned a0 p Ha0) as A0. subst a0.
  remember (oa + gz_next g) as nxa eqn:ENX.
  pose proof (munch_refl [(q - 32, q); (p, p + 24)] m) as MU. pose proof (wmono_refl DPSImg.psegsS m) as WM.
   
  zstep. carve_frame 32%nat ST. zstep. zstep.
  zstep. zstep. rdk_brc.
  zstep. zstep. rewrite (rdk_eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
   
  zstep. zstep. zstep. zstep. zstep.
   
  rdk_split_groups Hc [1; 2; 1; 28]%nat.
  zstep. zstep. zstep.
   
  zstep.
  zstep. zstep. zstep. zstep. release_frame FR ST q.
  zstep. zstep.
  apply evt_done. subst nxa. eapply HP; try eassumption.
  unfold gz_cells, c4, c8. rewrite Hmode, Hag, HNL. unfold GZ_READ. cbn [skipn]. exact R.
Qed.

Lemma serious_ne : forall g, GzReadM.gz_serious g = true -> gz_err g <> 0 /\ gz_err g <> -5.
Proof.
  intros g H. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in H.
  destruct (Z.eqb_spec (gz_err g) 0); destruct (Z.eqb_spec (gz_err g) (-5)); cbn in H; try discriminate. lia.
Qed.
