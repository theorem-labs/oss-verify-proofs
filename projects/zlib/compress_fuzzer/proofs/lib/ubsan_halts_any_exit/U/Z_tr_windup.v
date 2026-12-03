                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_windup: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_BI_WINDUP : Z := 0x1bd44.

Definition wuF_PB (PB : arr) (PD BB BV : Z) : arr :=
  if 8 <? BV then arr_set (arr_set PB PD (wrap8 (Z.land BB 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8))
  else if 0 <? BV then arr_set PB PD (wrap8 BB) else PB.
Definition wuF_PD (PD BV : Z) : Z := if 8 <? BV then PD + 1 + 1 else if 0 <? BV then PD + 1 else PD.

Lemma bi_windup_wuF : forall s PB PD BB BV, bi_windup (upd4 s PB PD BB BV) = upd4 s (wuF_PB PB PD BB BV) (wuF_PD PD BV) 0 0.
Proof.
  intros s PB PD BB BV.
  unfold bi_windup, upd4, put_short, put_byte, wuF_PB, wuF_PD.
  simpl.
  destruct (8 <? BV) eqn:H8; simpl.
  - reflexivity.
  - destruct (0 <? BV) eqn:H0; simpl; reflexivity.
Qed.

Definition bi_windup_post (L : dlay) (s : deflate_state) (PB : arr) (PD : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 a4 a5 a6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD (wz 0) (wz 0).

Lemma land7_of16 : forall a : Z, 0 <= a -> a mod 16 = 0 -> Z.land a 7 = 0.
Proof.
  intros a Ha H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. lia.
Qed.

Lemma bv_lts_wz_small : forall a b : Z, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_lts. rewrite !signed_wz by lia. reflexivity. Qed.

Lemma bi_windup_spec : forall (L : dlay) (s : deflate_state) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EM m L s PB PD wbb (wz BV) -> mem_inv usegs m -> dlay_ok L ->
  bv_unsigned wbb mod 2^16 = BB mod 2^16 ->
  0 <= BV <= 16 -> 0 <= PD -> wuF_PD PD BV <= 65536 ->
  a0 = wz (dl_As L) ->
  evt usegs (bi_windup_post L s (wuF_PB PB PD BB BV) (wuF_PD PD BV)
                ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_BI_WINDUP) fc None m (seg_rom usegs)).
Proof.
  intros L s PB PD BB BV wbb ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m HEM MI DL HBB HBV HPD HPDW HA0.
  subst a0.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (lo_s _ DL) as LS. unfold blk_ok in LS. destruct LS as (LS0 & LS16 & LS2 & _).
  zstep. zstep.
  assert (HX : Z.land (dl_As L) 7 = 0) by (apply land7_of16; lia).
  assert (HN : negb (bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0)) = false)
    by (rewrite HX; vm_compute; reflexivity).
  rewrite HN. cbv_concl_iota.
  open_EM HEM.
  zstep. zstep. zstep. zstep. zstep. zstep.
  if_cases K1; zify_cond K1; rewrite (sx32_wz BV) in K1 by lia; rewrite (signed_wz BV) in K1 by lia.
  - zstep. if_cases K2.
    + try rewrite (sx32_wz BV) in K2 by lia.
      rewrite bv_lts_wz_small in K2 by lia.
      apply Bool.negb_true_iff in K2. apply Z.ltb_ge in K2.
      assert (BV0 : BV = 0) by lia. subst BV.
      zstep. zstep. zstep.
      if_cases K3.
      2: { zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. unfold bi_windup_post.
           eexists _, _, _, _, _, _, _, _. split; [reflexivity|].
           split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
           close_EM GA GD Gpend. }
      assert (HL : bv_lts (wz (bv_swrap 32 (bv_unsigned (sx32 (wz 0)) + -1))) (sx32 (wz 0)) = true)
        by (vm_compute; reflexivity).
      rewrite HL in K3. discriminate K3.
    + try rewrite (sx32_wz BV) in K2 by lia.
      rewrite bv_lts_wz_small in K2 by lia.
      apply Bool.negb_false_iff in K2. apply Z.ltb_lt in K2.
      assert (HPD3 : PD + 1 <= 65536).
      { revert HPDW. unfold wuF_PD. destruct (8 <? BV) eqn:E8; simpl; [intros; lia | destruct (0 <? BV) eqn:E0; simpl; [intros; lia | apply Z.ltb_ge in E0; intros; lia]]. }
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      pose proof (lo_b _ DL) as LB. unfold blk_ok in LB. destruct LB as (LB0 & LB16 & LB2 & _).
      assert (HPD2 : PD <= 65536).
      { revert HPDW. unfold wuF_PD. destruct (8 <? BV); simpl; [intros; lia | destruct (0 <? BV); simpl; intros; lia]. }
      assert (HF : bv_ltu (wz (dl_Ab L + PD)) (wz (dl_Ab L)) = false)
        by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
      if_cases K4.
      1: { congruence. }
      { zstep. zstep. zstep. zstep. if_cases K5.
        2: { zstep. if_cases K6.
             2: { pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 BB) ltac:(apply lo8_wrap8; rewrite lo16_zx16; exact HBB).
                  zstep. zstep. zstep. if_cases K7.
                  2: { zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. unfold bi_windup_post.
                       eexists _, _, _, _, _, _, _, _. split; [reflexivity|].
                       split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
                       assert (HWP : wuF_PD PD BV = PD + 1).
                       { unfold wuF_PD. destruct (8 <? BV) eqn:E8.
                         { apply Z.ltb_lt in E8; lia. }
                         destruct (0 <? BV) eqn:E0.
                         { reflexivity. }
                         apply Z.ltb_ge in E0; lia. }
                       assert (HWB : wuF_PB PB PD BB BV = arr_set PB PD (wrap8 BB)).
                       { assert (E8 : (8 <? BV) = false) by (apply Z.ltb_ge; lia).
                         assert (E0 : (0 <? BV) = true) by (apply Z.ltb_lt; lia).
                         unfold wuF_PB. rewrite E8, E0. reflexivity. }
                       assert (HV8 : BV = 1 \/ BV = 2 \/ BV = 3 \/ BV = 4 \/ BV = 5 \/ BV = 6 \/ BV = 7 \/ BV = 8) by lia.
                       assert (Hsw : bv_swrap 32 (bv_unsigned (sx32 (wz BV)) + -1) mod 18446744073709551616 = BV - 1).
                       { rewrite (sx32_wz BV) by lia. rewrite (unsigned_lit BV) by lia.
                         destruct HV8 as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst BV; vm_compute; reflexivity. }
                       rewrite Hsw in GD.
                       set (V := Z.land (BV - 1) 7 + 1) in GD. clearbody V.
                       rewrite HWP. unfold EM. split; [eexists _,_,_,_,_; unfold eA_cells; exact GA|].
                       split; [exists hD0, hD1, hD2, (le4 (wz V)), hD4; unfold eD_cells; set (Z0 := wz 0) in GD |- *; clearbody Z0; eapply rw_cells_sim; [exact GD | cbn [cells_sim cell_sim]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|exact I]]|].
                       rewrite HWB. split.
                       2: { rewrite arr_len_set. exact LNP. }
                       match goal with H : u8arr _ _ (dl_Ab L) (av8 (arr_set PB PD (wrap8 BB)) 65536) |- _ => exact H end. }
                  rewrite (sx32_wz BV) in K7 by lia. rewrite (unsigned_lit BV) in K7 by lia.
                  assert (HV : BV = 1 \/ BV = 2 \/ BV = 3 \/ BV = 4 \/ BV = 5 \/ BV = 6 \/ BV = 7 \/ BV = 8) by lia.
                  destruct HV as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst BV; vm_compute in K7; discriminate K7. }
             rewrite bv_eqb_wz in K6 by lia. apply Z.eqb_eq in K6. lia. }
        assert (H0 : (0 <? dl_Ab L) = true) by (apply Z.ltb_lt; lia).
        assert (H1 : (dl_Ab L + PD <? 1) = false) by (apply Z.ltb_ge; lia).
        rewrite H0, H1 in K5. vm_compute in K5. discriminate K5. }
  - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (lo_b _ DL) as LB. unfold blk_ok in LB. destruct LB as (LB0 & LB16 & LB2 & _).
    assert (HB9 : 8 < BV) by (first [ apply Z.ltb_ge in K1; lia | apply Z.ltb_lt in K1; lia | (apply Bool.negb_true_iff in K1; apply Z.ltb_ge in K1; lia) | (apply Bool.negb_false_iff in K1; apply Z.ltb_lt in K1; lia) ]).
    assert (E8 : (8 <? BV) = true) by (apply Z.ltb_lt; lia).
    assert (HWP : wuF_PD PD BV = PD + 2) by (unfold wuF_PD; rewrite E8; lia).
    assert (HPD4 : PD + 2 <= 65536) by (unfold wuF_PD in HPDW; rewrite E8 in HPDW; simpl in HPDW; lia).
    assert (HF : bv_ltu (wz (dl_Ab L + PD)) (wz (dl_Ab L)) = false)
      by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
    assert (HF2 : bv_ltu (wz (dl_Ab L + (PD + 1))) (wz (dl_Ab L)) = false)
      by (unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_ge; lia).
    assert (HV9 : BV = 9 \/ BV = 10 \/ BV = 11 \/ BV = 12 \/ BV = 13 \/ BV = 14 \/ BV = 15 \/ BV = 16) by lia.
    if_cases K8.
    1: { congruence. }
    zstep. zstep. zstep. zstep. if_cases K9.
    1: { assert (H0 : (0 <? dl_Ab L) = true) by (apply Z.ltb_lt; lia).
         assert (H1 : (dl_Ab L + PD <? 1) = false) by (apply Z.ltb_ge; lia).
         rewrite H0, H1 in K9. vm_compute in K9. discriminate K9. }
    zstep. if_cases K10.
    1: { rewrite bv_eqb_wz in K10 by lia. apply Z.eqb_eq in K10. lia. }
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact HBB).
    zstep. zstep. rd_c2 GD 55%nat 1. zstep. zstep. zstep. zstep. zstep. if_cases K11.
    1: { congruence. }
    zstep. zstep. zstep. zstep. if_cases K12.
    2: { assert (H0 : (0 <? dl_Ab L) = true) by (apply Z.ltb_lt; lia).
         assert (H1 : (dl_Ab L + (PD + 1) <? 1) = false) by (apply Z.ltb_ge; lia).
         rewrite H0, H1 in K12. vm_compute in K12. discriminate K12. }
    zstep. if_cases K13.
    1: { rewrite bv_eqb_wz in K13 by lia. apply Z.eqb_eq in K13. lia. }
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply hi8_lo16; exact HBB).
    zstep. zstep. zstep. if_cases K14.
    1: { rewrite (sx32_wz BV) in K14 by lia. rewrite (unsigned_lit BV) in K14 by lia.
         destruct HV9 as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst BV; vm_compute in K14; discriminate K14. }
    zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. unfold bi_windup_post.
    eexists _, _, _, _, _, _, _, _. split; [reflexivity|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    assert (HWB : wuF_PB PB PD BB BV = arr_set (arr_set PB PD (wrap8 (Z.land BB 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8))).
    { unfold wuF_PB. rewrite E8. reflexivity. }
    assert (Hsw : bv_swrap 32 (bv_unsigned (sx32 (wz BV)) + -1) mod 18446744073709551616 = BV - 1).
    { rewrite (sx32_wz BV) by lia. rewrite (unsigned_lit BV) by lia.
      destruct HV9 as [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; subst BV; vm_compute; reflexivity. }
    rewrite Hsw in GD.
    set (V := Z.land (BV - 1) 7 + 1) in GD. clearbody V.
    rewrite HWP. unfold EM. split; [eexists _,_,_,_,_; unfold eA_cells; exact GA|].
    split; [exists hD0, hD1, hD2, (le4 (wz V)), hD4; unfold eD_cells; set (Z0 := wz 0) in GD |- *; clearbody Z0; eapply rw_cells_sim; [exact GD | cbn [cells_sim cell_sim]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [split; reflexivity|]; split; [reflexivity|exact I]]|].
    rewrite HWB. split.
    2: { rewrite !arr_len_set. exact LNP. }
    match goal with H : u8arr _ _ (dl_Ab L) (av8 (arr_set (arr_set PB PD (wrap8 (Z.land BB 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8))) 65536) |- _ => exact H end.
Qed.

