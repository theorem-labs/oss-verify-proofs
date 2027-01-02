                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit Z_tr_cb1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_cb2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* lia case-splits on every disjunctive arithmetic fact in the context (x <> y, A \/ B, A -> B):
   k such facts cost up to 2^k linear problems per lia call, and the steps below call lia hundreds
   of times. Branch facts are cleared once their branch is decided, implications are specialised,
   and the Z disequalities are dropped before the long store sequences. *)
Local Ltac drop_neq := repeat match goal with H : ~ (@eq Z _ _) |- _ => clear H end.

Definition cb_S2_post (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV BV0 : Z) (dist lc code : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s6 s7 s8 s9 s10 w m',
    ms' = MS (ucbR L LT DT sx ra sp gp tp (wz dist) w (wz lc) (wz BV) (wz (code * 4)) (wz code) s6 s7 s8 s9 s10 s11) F (wz 0x1d9f0) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD w (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma cb_S2 : forall (L : dlay) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc dist code V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  code = arr_get length_code_a lc -> V = arr_get lfc (code + 257) -> l = arr_get ldl (code + 257) ->
  EM m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlay_ok L ->
  ct_readable (Wem L) m LT lfc ldl 286 -> 0 <= lc < 256 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) ->
  evt usegs (cb_S2_post L s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) BV dist lc code
                ra sp gp tp s11 F fc m)
      (MS (ucbR L LT DT sx ra sp gp tp (wz dist) s1 (wz lc) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz 0x1d7e0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ecode EV El EMH HBB MI LAY RDL Rlc RLT1 RLT2 RLTm RV Rl RBV RPD ROOM. unfold ucbR.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI (code + 257) ltac:(lia)) as [RDc RDl].
  rewrite <- EV in RDc. rewrite <- El in RDl.
  pose proof (u8ro_read usegs m Z_LENGTH_CODE (av8 length_code_a 256) lc _ (wa (Z_LENGTH_CODE + lc)) (rod_length_code m MI)
                (av8_nth length_code_a 256 lc ltac:(lia)) ltac:(lia) eq_refl) as RDlc. rewrite <- Ecode in RDlc.
  unfold Z_LENGTH_CODE in *.
  zb K0. zs2. zsb. rewrite (bv8_small code) by lia.
  zs2. shl_norm. zs2. zs2.
  zb K1. zb K2. zb K3. zs2. zb K4.
  zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
  zstep. br_cases K5.
  -
    clear Ecode EV El.
    rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia.
    zstep. br_cases K6; [exfalso; rewrite (zx16_small V) in K6 by lia; rewrite (unsigned_wz_pos V) in K6 by lia;
      rewrite (a5_nz V BV) in K6 by lia; rewrite (unsigned_wz_pos 1) in K6 by lia; rewrite (unsigned_wz_pos 0) in K6 by lia; lia |].
    ubn K6. clear K6. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2.
    apply evt_done. unfold cb_S2_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia)). do 7 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia; exact LO].
  -
    clear Ecode EV El.
    rewrite (zx16_small l) in K5 by lia. rewrite (unsigned_wz_pos l) in K5 by lia.
    rewrite (signed_wz BV) in K5 by lia. rewrite (signed_wz (16 - l)) in K5 by lia.
    zstep. br_cases K7; [exfalso; rewrite (zx16_small V) in K7 by lia; rewrite (unsigned_wz_pos V) in K7 by lia;
      rewrite (a5_nz V BV) in K7 by lia; rewrite (unsigned_wz_pos 1) in K7 by lia; rewrite (unsigned_wz_pos 0) in K7 by lia; lia |].
    ubn K7. clear K7. specialize (ROOM ltac:(lia)).
    zs2. zs2. zs2. zs2. zs2. sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs2. zs2. zs2. zs2. zstep. br_cases K8; [exfalso; lia |]. ubn K8. zs2. zs2. zs2.
    zg (dl_Ab L) (dl_Ab L + PD) K9. zb K10.
    rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in LO by lia.
    drop_neq.
    sbf_b0 L Gpend PB PD (nbv BB BV V) LO.
    zs2. zs2. rd_c2 GD 55%nat 1. zs. zs2. zs2. zs2.
    zb K11. zs2. zs2. zs2. zg (dl_Ab L) (dl_Ab L + (PD + 1)) K12. zb K13.
    drop_neq.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs2. zs2. zs2. zs2. eqself. zs2. zb K15. zs2. assert (0 <= 16 - BV < 32) by lia. assert (0 <= V < 2^16) by lia. rewrite srlw_val16; [ | rewrite (zx16_small V), (unsigned_wz_pos V) by lia; lia | lia ].
    zs2. zs2. zs2. zs2.
    zstep. rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia. rewrite eqb_swrap by lia.
    try replace (Z_to_bv 64 (l + BV + -16)) with (Z_to_bv 64 (BV + l - 16)) in * by (f_equal; lia). try replace (l + BV + -16) with (BV + l - 16) in * by lia. rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in GD by lia.
    apply evt_done. unfold cb_S2_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 7 eexists.
    split; [ (unfold ucbR, mkR; cbn; repeat (first [reflexivity | f_equal | lia])) |]. split; [ first [ exact MU | eapply munch_trans; [ exact MU | apply munch_write; [ apply munch_refl | lia | lia | cbn [inside]; simpl_sizes; slia ] ] ] |]. split; [exact WM|]. split; [eassumption|].
    split; [rewrite ?(zx16_small V), ?(unsigned_wz_pos V) by lia; close_EM GA GD Gpend| rewrite ?(zx16_small V), ?(unsigned_wz_pos V) by lia; apply lo16_unsigned_wz].
Qed.




Lemma eqb_swrap3 : forall l BV, 0 <= l <= 16 -> 0 <= BV <= 16 ->
  bv_eqb (wz (bv_swrap 32 (BV + (l + -16) mod 18446744073709551616))) (wz (BV + (l + -16))) = true.
Proof.
  intros l BV Hl HB.
  assert (Hs : bv_swrap 32 (BV + (l + -16) mod 18446744073709551616) = BV + (l + -16)).
  { unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
    change (2 ^ 32) with 4294967296. change (4294967296 / 2) with 2147483648.
    Z.div_mod_to_equations. lia. }
  rewrite Hs. unfold bv_eqb. apply Z.eqb_refl.
Qed.

Definition cb_S3_post (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (dist : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s2 s4 s5 s6 s7 s8 s9 s10 w m',
    ms' = MS (ucbR L LT DT sx ra sp gp tp (wz dist) w s2 (wz BV) s4 s5 s6 s7 s8 s9 s10 s11) F (wz 0x1db34) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma cb_S3 : forall (L : dlay) (s : deflate_state) (LT DT sx lc dist code V l : Z) (X : bool) (PB : arr) (PD BB BV BV0 : Z) (w : word)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  code = arr_get length_code_a lc -> V = lc - arr_get base_length_a code -> l = arr_get extra_lbits_a code -> X = (8 <=? code) && (code <=? 27) ->
  EM m L s PB PD w (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 ->
  mem_inv usegs m -> dlay_ok L -> 0 <= lc < 256 -> 0 <= BV0 < 2^32 ->
  0 <= BV <= 16 -> 0 <= PD -> (X = true -> 16 - l < BV -> PD + 2 <= 65536) ->
  evt usegs (cb_S3_post L s LT DT sx (if X then sbF_PB PB PD BB BV V l else PB) (if X then sbF_PD PD BV l else PD)
                (if X then sbF_BB BB BV V l else BB) (if X then sbF_BV BV l else BV) dist ra sp gp tp s11 F fc m)
      (MS (ucbR L LT DT sx ra sp gp tp (wz dist) w (wz lc) (wz BV) (wz (code * 4)) (wz code) s6 s7 s8 s9 s10 s11) F (wz 0x1d9f0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ecode EV El EX EMH HBB MI LAY Rlc RBV0 RBV RPD ROOM. subst X. unfold ucbR.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (extra_lbits_facts code Rcode) as (Rex & Rbase & RX). rewrite <- El in Rex.
  pose proof (length_base_le lc Rlc) as RVlo. rewrite <- Ecode in RVlo.
  pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  pose proof (u32ro_read m Z_BASE_LENGTH (av32 base_length_a 29) code _ (wa (Z_BASE_LENGTH + 4 * code)) (rod_base_length m MI)
                (av32_nth base_length_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDb.
  pose proof (u32ro_read m Z_EXTRA_LBITS (av32 extra_lbits_a 29) code _ (wa (Z_EXTRA_LBITS + 4 * code)) (rod_extra_lbits m MI)
                (av32_nth extra_lbits_a 29 code ltac:(lia)) ltac:(lia) eq_refl) as RDe. rewrite <- El in RDe.
  unfold Z_BASE_LENGTH, Z_EXTRA_LBITS in *.
  zs2. zs2. zs2. zs2. zb K0. zs2.
  zstep. br_cases K1.
  -
    assert (HXf : (8 <=? code) && (code <=? 27) = false).
    { destruct (Z.lt_ge_cases code 28) as [Hc|Hc].
      - rewrite (unsigned_wz_neg (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia.
        apply Bool.andb_false_iff. left. apply Z.leb_gt. lia.
      - apply Bool.andb_false_iff. right. apply Z.leb_gt. lia. }
    apply evt_done. unfold cb_S3_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite HXf. do 10 eexists.
    split; [ (unfold ucbR, mkR; cbn; repeat (first [reflexivity | f_equal | lia])) |].
    split; [ first [ exact MU | eapply munch_trans; [ exact MU | apply munch_write; [ apply munch_refl | lia | lia | cbn [inside]; simpl_sizes; slia ] ] ] |].
    split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend|]. exact HBB.
  -
    clear RDb RDe.
    pose proof (rod_base_length _ MI) as RB1.
    pose proof (u32ro_read _ Z_BASE_LENGTH (av32 base_length_a 29) code _ (wa (Z_BASE_LENGTH + code * 4)) RB1
                  (av32_nth base_length_a 29 code ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDb2.
    pose proof (rod_extra_lbits _ MI) as RE1.
    pose proof (u32ro_read _ Z_EXTRA_LBITS (av32 extra_lbits_a 29) code _ (wa (Z_EXTRA_LBITS + code * 4)) RE1
                  (av32_nth extra_lbits_a 29 code ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDe2. rewrite <- El in RDe2.
    zs2. zs2. zs2. zb K2. zs2. zs2. zs2. zs2. zb K3. zs2. zs2. zs2. zs2. zb K4.
    zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
    zstep. br_cases K5.
    +
      assert (HV : Z.land (lc - arr_get base_length_a code) 65535 = lc - arr_get base_length_a code) by (pose proof (Z.land_ones (lc - arr_get base_length_a code) 16 ltac:(lia)) as LO16; replace (2^16-1) with 65535 in LO16 by lia; rewrite Z.mod_small in LO16 by lia; exact LO16).
      zstep. br_cases K6; [exfalso; rewrite HV in K6; rewrite (a5_nz (lc - arr_get base_length_a code) BV) in K6 by lia; rewrite (unsigned_wz_pos 1) in K6 by lia; rewrite (unsigned_wz_pos 0) in K6 by lia; lia |]. ubn K6. clear K6.
      zs2. zs2. zs2. zs2. zs2. sb_or w1 LO BB ltac:(exact HBB). zb K7.
      zs2.
      assert (HXt : (8 <=? code) && (code <=? 27) = true).
      { destruct (Z.lt_ge_cases code 28) as [Hc|Hc].
        - rewrite (unsigned_wz_neg (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia.
          apply Bool.andb_true_iff. split; apply Z.leb_le; lia.
        - rewrite (unsigned_wz_pos (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia. exfalso. lia. }
      apply evt_done. unfold cb_S3_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
      rewrite HXt. rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia)).
      do 10 eexists.
      split; [ (unfold ucbR, mkR; cbn; repeat (first [reflexivity | f_equal | lia])) |].
      split; [ first [ exact MU | eapply munch_trans; [ exact MU | apply munch_write; [ apply munch_refl | lia | lia | cbn [inside]; simpl_sizes; slia ] ] ] |].
      split; [exact WM|]. split; [eassumption|].
      split; [try (rewrite ?(zx16_small (lc - arr_get base_length_a code)), ?(unsigned_wz_pos (lc - arr_get base_length_a code)) by lia); close_EM GA GD Gpend|]. rewrite ?(zx16_small (lc - arr_get base_length_a code)), ?(unsigned_wz_pos (lc - arr_get base_length_a code)) in LO by lia. rewrite <- EV in LO. exact LO.
    +
      assert (HV : Z.land (lc - arr_get base_length_a code) 65535 = lc - arr_get base_length_a code) by (pose proof (Z.land_ones (lc - arr_get base_length_a code) 16 ltac:(lia)) as LO16; replace (2^16-1) with 65535 in LO16 by lia; rewrite Z.mod_small in LO16 by lia; exact LO16).
      zstep. br_cases K6; [exfalso; rewrite HV in K6; rewrite (a5_nz (lc - arr_get base_length_a code) BV) in K6 by lia; rewrite (unsigned_wz_pos 1) in K6 by lia; rewrite (unsigned_wz_pos 0) in K6 by lia; lia |]. ubn K6. clear K6.
      assert (ROOM' : PD + 2 <= 65536).
      { apply ROOM; [| lia].
        destruct (Z.lt_ge_cases code 28) as [Hc|Hc].
        - rewrite (unsigned_wz_neg (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia.
          apply Bool.andb_true_iff. split; apply Z.leb_le; lia.
        - rewrite (unsigned_wz_pos (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia. exfalso. lia. }
      clear ROOM.
      zs2. zs2. zs2. zs2. sb_or w1 LO BB ltac:(exact HBB).
      zs2. zs2. zs2. zs2. zstep. br_cases K7; [exfalso; lia |]. ubn K7. zs2. zs2. zs2.
      zg (dl_Ab L) (dl_Ab L + PD) K8. zb K9.
      rewrite <- EV in LO.
      drop_neq.
      sbf_b0 L Gpend PB PD (nbv BB BV V) LO.
      zs2. zs2. rd_c2 GD 55%nat 1. zs. zs2. zs2. zs2.
      zb K10. zs2. zs2. zs2. zg (dl_Ab L) (dl_Ab L + (PD + 1)) K11. zb K12.
      drop_neq.
      pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
      zs2. zs2.
      zs2. zs2. eqself. zs2. zb K13. zs2.
      assert (0 <= 16 - BV < 32) by lia. assert (0 <= V < 2^16) by lia.
      rewrite srlw_val16; [ | lia | lia ].
      zs2. zs2.
      zstep. br_cases K14; [exfalso; rewrite ?(signed_wz (l + -16)), ?(signed_wz l) in K14 by lia; lia |]. ubn K14.
      zs2. zs2. zstep. rewrite (eqb_swrap3 l BV) by lia.
      zs2.
      assert (HXt : (8 <=? code) && (code <=? 27) = true).
      { destruct (Z.lt_ge_cases code 28) as [Hc|Hc].
        - rewrite (unsigned_wz_neg (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia.
          apply Bool.andb_true_iff. split; apply Z.leb_le; lia.
        - rewrite (unsigned_wz_pos (code + -28)) in K1 by lia. rewrite (unsigned_wz_neg (-20)) in K1 by lia. exfalso. lia. }
      apply evt_done. unfold cb_S3_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
      rewrite HXt. rewrite (proj2 (Z.ltb_lt (16 - l) BV) ltac:(lia)).
      rewrite ?(zx16_small V), ?(unsigned_wz_pos V) in GD by lia.
      try replace (BV + (l + -16)) with (BV + l - 16) in * by lia.
      do 10 eexists.
      split; [ (unfold ucbR, mkR; cbn; repeat (first [reflexivity | f_equal | lia])) |].
      split; [ first [ exact MU | eapply munch_trans; [ exact MU | apply munch_write; [ apply munch_refl | lia | lia | cbn [inside]; simpl_sizes; slia ] ] ] |].
      split; [exact WM|]. split; [eassumption|].
      split; [rewrite ?(zx16_small V), ?(unsigned_wz_pos V) by lia; close_EM GA GD Gpend|]. rewrite lo16_unsigned_wz. repeat f_equal. first [ rewrite EV; exact HV | rewrite EV; symmetry; exact HV | rewrite EV; rewrite <- HV; reflexivity ].
Qed.


