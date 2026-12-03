                                                  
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
(* kr_t_Z_tr_cb3: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition cb_S4_post (L : dlay) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV BV0 : Z) (dist dcode : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s1 s5 s7 s8 s9 s10 w m',
    ms' = MS (ucbR L LT DT sx ra sp gp tp (wz (dcode * 4)) s1 (wz (dist - 1)) (wz BV) (wz dcode) s5 w s7 s8 s9 s10 s11) F (wz 0x1dc7c) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD w (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Ltac zbt K := zstep; try (br_cases K; [ exfalso; ubn K; lia |]); try (ubn K).
Lemma cb4_s7 : forall V BV, 0 <= V < 32768 -> 0 <= BV <= 16 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 V) (31 - BV)) = 0.
Proof.
  intros V BV H1 H2.
  pose proof (srlw_val16 V (31 - BV) ltac:(lia) ltac:(lia)) as E.
  rewrite (Z.mod_small (31 - BV) 32) in E by lia. rewrite E.
  unfold wrap16. replace (Z.land V 65535) with V.
  2:{ change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
  rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 2^15 <= 2^(31 - BV)) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma shr7_bound : forall d, 0 <= d < 32768 -> 0 <= Z.shiftr d 7 < 256.
Proof. intros d H. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

Lemma land16_small : forall v, 0 <= v < 65536 -> Z.land v 65535 = v.
Proof. intros v H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Ltac zk7 V BV := zstep; rewrite ?(proj2 (Z.ltb_lt BV 32) ltac:(lia)), ?(zx16_small V), ?(unsigned_wz_pos V), ?(lxor_low BV), ?(cb4_s7 V BV) by lia;
  rewrite ?Z.mod_0_l, ?(proj2 (Z.ltb_lt 0 1)) by lia; change (Z.b2z true) with 1; change (Z.land 1 1) with 1; rewrite bv_eqb_wz by lia; change (Z.eqb 1 0) with false; try (cbv beta iota).

Ltac zk a b := zstep; rewrite ?(proj2 (Z.ltb_lt 0 a) ltac:(lia)), ?(proj2 (Z.ltb_ge b 1) ltac:(lia)); change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1; change (Z.b2z false) with 0; rewrite ?bv_eqb_wz by lia; cbn.
Ltac zbe K := zstep; try (br_cases K; [ | exfalso; ubn K; lia ]); try (ubn K).

Lemma cb_S4 : forall (L : dlay) (s : deflate_state) (dfc ddl : arr) (LT DT sx dist dcode V l : Z) (PB : arr) (PD BB BV : Z) (w : word)
    (ra sp gp tp s2 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  dcode = d_code (dist - 1) -> V = arr_get dfc dcode -> l = arr_get ddl dcode ->
  EM m L s PB PD w (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 ->
  mem_inv usegs m -> dlay_ok L ->
  ct_readable (Wem L) m DT dfc ddl 30 -> 1 <= dist <= 32768 -> 0 < DT -> DT + 4 * 30 < 2^63 -> DT mod 2 = 0 ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 65536) ->
  evt usegs (cb_S4_post L s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) BV dist dcode
                ra sp gp tp s11 F fc m)
      (MS (ucbR L LT DT sx ra sp gp tp (wz dist) w s2 (wz BV) s4 s5 s6 s7 s8 s9 s10 s11) F (wz 0x1db34) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Edc EV El EMH HBB MI LAY RDD Rdist RDT1 RDT2 RDT3 RV Rl RBV RPD ROOM.
  unfold ucbR. pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_open LAY. open_EM EMH.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & _). rewrite <- Edc in Rdc.
  destruct (RDD m (munch_refl _ _) (wmono_refl _ _) MI dcode ltac:(lia)) as [RDc RDl].
  rewrite <- EV in RDc. rewrite <- El in RDl.
  set (didx := if dist - 1 <? 256 then dist - 1 else 256 + Z.shiftr (dist - 1) 7).
  assert (Edi : dcode = arr_get dist_code_a didx) by (rewrite Edc; unfold d_code, didx; destruct (dist - 1 <? 256); reflexivity).
  assert (Rdi : 0 <= didx < 512).
  { unfold didx. destruct (Z.ltb_spec (dist - 1) 256); [lia|]. rewrite Z.shiftr_div_pow2 by lia. change (2^7) with 128.
    pose proof (Z.div_pos (dist - 1) 128 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound (dist - 1) 128 256 ltac:(lia) ltac:(lia)). lia. }
  eapply (evt_cut usegs (fun ms' => ms' = MS (mkR ra sp gp tp (wz (-20)) (wz 256) (wz 4) (wz (0x11af0 + didx)) w (wz (dl_As L)) (wz LT) (wz DT)
       (wz (dl_As L + 5888)) (wz sx) (wz 1) (wz 16) (wz 31) (wz (dist - 1)) (wz BV) (wz 0x11af0) (wz 18446744073709479183) s6 s7 s8 s9 s10 s11
       (wz 65535) (wz 72944) (wz 18446744073709478671) (wz 32768)) F (wz 0x1db6c) fc None m (seg_rom usegs))).
  { zs2. zs2. zs2. zstep. br_cases K1.
    - zstep. br_cases K2.
      + exfalso. lia.
      + zs2. rewrite srliw7 by lia. zs2. zs2. pose proof (shr7_bound (dist + -1) ltac:(lia)) as SB. zstep. br_cases K3.
        * exfalso. lia.
        * zs2. apply evt_done. cbv beta. f_equal.
          all: try unfold mkR. all: repeat f_equal.
          all: (try (unfold didx; rewrite (proj2 (Z.ltb_ge (dist - 1) 256) ltac:(lia)))). all: (try reflexivity). all: (try lia). all: (try (rewrite Z.add_comm; reflexivity)). all: (try (rewrite Z.add_comm; lia)).
    - zs2. zs2. zstep. br_cases K4.
      + zs2. apply evt_done. cbv beta. f_equal. all: try unfold mkR. all: repeat f_equal. all: try (unfold didx; rewrite ?(proj2 (Z.ltb_lt _ _)) by lia). all: (try reflexivity). all: (try (unfold didx; rewrite ?(proj2 (Z.ltb_lt _ _)) by lia)). all: (try lia). all: (try (rewrite Z.add_comm; reflexivity)). all: (try (rewrite Z.add_comm; lia)).
      + exfalso. lia. }
  intros ms' ->. clearbody didx.
  pose proof (u8ro_read usegs m Z_DIST_CODE (av8 dist_code_a 512) didx _ (wa (Z_DIST_CODE + didx)) (rod_dist_code m MI)
                (av8_nth dist_code_a 512 didx ltac:(lia)) ltac:(lia) eq_refl) as RDdc. rewrite <- Edi in RDdc.
  unfold Z_DIST_CODE in *.
  zs2. zsb. rewrite (bv8_small dcode) by lia.
  shl_norm. zs2.
  zbt K5.
  zs2. zs2. zs2. zk DT (DT + dcode * 4). zbt K7. zs2. zbt K8.
  zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
  zstep. br_cases K9.
  -
    try rewrite (zx16_small l) in K9 by lia. try rewrite (unsigned_wz_pos l) in K9 by lia. try rewrite (signed_wz BV) in K9 by lia. try rewrite (signed_wz (16 - l)) in K9 by lia.
    zk7 V BV. zs2. zs2. sb_or w1 LO BB (exact HBB). zs2. zs2.
    apply evt_done. unfold cb_S4_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia)).
    rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia. do 8 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| exact LO].
  -
    try rewrite (zx16_small l) in K9 by lia. try rewrite (unsigned_wz_pos l) in K9 by lia. try rewrite (signed_wz BV) in K9 by lia. try rewrite (signed_wz (16 - l)) in K9 by lia.
    zk7 V BV. zs2. zs2. zs2. zs2. sb_or w1 LO BB (exact HBB). zs2. zs2. zs2. zs2. zbt K11.
    zs2. zs2. zs2. zk (dl_Ab L) (dl_Ab L + PD). zbt K13.
    pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs2. zs2. rd_c2 GD 55%nat 1. zs2. zs2. zs2. zs2. zbt K14.
    zs2. zs2. zs2. zk (dl_Ab L) (dl_Ab L + (PD + 1)). zbt K16.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs2. zs2. zs2. zbt K17. zs2. zbt K18. zs2. zs2. zs2. zs2. zs2.
    zstep. rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia. rewrite eqb_swrap by lia.
    apply evt_done. unfold cb_S4_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV.
    rewrite (proj2 (Z.ltb_lt (16 - l) BV) ltac:(lia)).
    rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia.
    try reg_as (BV + l + -16) (BV + l - 16). try reg_as (l + BV + -16) (BV + l - 16). rewrite ?(unsigned_wz_pos BV) by lia. rewrite ?(zx16_small BV) by lia.
    do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EM GA GD Gpend| rewrite ?(srlw_val16 V (16 - BV)) by lia; apply lo16_unsigned_wz].
Qed.

Lemma eqb_swrap2 : forall BV l, 0 <= l <= 16 -> 0 <= BV <= 16 ->
  bv_eqb (wz (bv_swrap 32 (BV + (l + -16) mod 18446744073709551616))) (wz (BV + (l + -16))) = true.
Proof.
  intros BV l Hl HB.
  destruct (Z.eq_dec l 16) as [-> | Hn].
  - replace (16 + -16) with 0 by lia. rewrite Z.mod_0_l by lia.
    rewrite (bv_swrap_small 32 (BV + 0)).
    + unfold bv_eqb. apply Z.eqb_refl.
    + unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia.
  - assert (E1 : (l + -16) mod 18446744073709551616 = l + -16 + 18446744073709551616).
    { rewrite <- (Z.mod_add (l + -16) 1 18446744073709551616) by lia. rewrite Z.mul_1_l. apply Z.mod_small. lia. }
    rewrite E1.
    assert (E2 : bv_swrap 32 (BV + (l + -16 + 18446744073709551616)) = BV + (l + -16)).
    { rewrite <- (bv_swrap_small 32 (BV + (l + -16))).
      - apply bv_swrap_congr. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
        replace (BV + (l + -16 + 18446744073709551616)) with ((BV + (l + -16)) + 4294967296 * 4294967296) by lia.
        rewrite Z.mod_add by lia. reflexivity.
      - unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
    rewrite E2. unfold bv_eqb. apply Z.eqb_refl.
Qed.

Lemma cb_S5 : forall (L : dlay) (s : deflate_state) (LT DT sx dist dcode V l : Z) (X : bool) (PB : arr) (PD BB BV BV0 : Z) (w : word)
    (ra sp gp tp s1 s5 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  dcode = d_code (dist - 1) -> V = dist - 1 - arr_get base_dist_a dcode -> l = arr_get extra_dbits_a dcode -> X = (4 <=? dcode) ->
  EM m L s PB PD w (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 ->
  mem_inv usegs m -> dlay_ok L -> 1 <= dist <= 32768 -> 0 <= BV0 < 2^32 ->
  0 <= BV <= 16 -> 0 <= PD -> (X = true -> 16 - l < BV -> PD + 2 <= 65536) ->
  evt usegs (ucb_post 0x1d768 L s LT DT sx (if X then sbF_PB PB PD BB BV V l else PB) (if X then sbF_PD PD BV l else PD)
                (if X then sbF_BB BB BV V l else BB) (if X then sbF_BV BV l else BV) ra sp gp tp s11 F fc m)
      (MS (ucbR L LT DT sx ra sp gp tp (wz (dcode * 4)) s1 (wz (dist - 1)) (wz BV) (wz dcode) s5 w s7 s8 s9 s10 s11) F (wz 0x1dc7c) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Edc EV El EX EMH HBB MI LAY Rdist RBV0 RBV RPD ROOM.
  unfold ucbR. pose proof (munch_refl (Wem L) m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & RVlo). rewrite <- Edc in Rdc, RVlo.
  lay_open LAY. open_EM EMH.
  pose proof (extra_dbits_facts dcode Rdc) as (Rex & Rbase & _). rewrite <- El in Rex.
  zs2. zs2. zs2. zs.
  pose proof (u32ro_read _ Z_EXTRA_DBITS (av32 extra_dbits_a 30) dcode _ (wa (Z_EXTRA_DBITS + 4 * dcode)) (rod_extra_dbits _ MI)
                (av32_nth extra_dbits_a 30 dcode ltac:(lia)) ltac:(lia) eq_refl) as RDe.
  pose proof (u32ro_read _ Z_BASE_DIST (av32 base_dist_a 30) dcode _ (wa (Z_BASE_DIST + 4 * dcode)) (rod_base_dist _ MI)
                (av32_nth base_dist_a 30 dcode ltac:(lia)) ltac:(lia) eq_refl) as RDb.
  zstep. br_cases KX.
  -
    exfalso. ubn KX. lia.
  -
    zstep. br_cases KY.
    +
      rewrite EX, (proj2 (Z.leb_gt 4 dcode) ltac:(lia)).
      apply evt_done. unfold ucb_post.
      rewrite ?(zx16_small l), ?(unsigned_wz_pos l), ?(unsigned_wz_pos BV) by lia.
      do 13 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EM GA GD Gpend| exact HBB].
    +
      rewrite <- El in RDe. unfold Z_BASE_DIST, Z_EXTRA_DBITS in *. rewrite (Z.mul_comm 4 dcode) in RDe, RDb.
      zs2. zs2. zs2. zbt K3. zs2. zs2. zs2. zs2. zbt K4. zbt K4b.
      zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2. zs2.
      br_cases K5; [ zstep; try rewrite <- EV; rewrite ?(proj2 (Z.ltb_lt BV 32) ltac:(lia)), ?(land16_small V), ?(lxor_low BV), ?(cb4_s7 V BV) by lia;
        try change (Z.b2z true) with 1; rewrite ?Z.mod_0_l, ?(proj2 (Z.ltb_lt 0 1)) by lia;
        try change (Z.b2z true) with 1; try change (Z.land 1 1) with 1; try rewrite (bv_eqb_wz 1 0) by lia; try change (Z.eqb 1 0) with false; try (cbv beta iota);
        zs2; zs2; zs2; zs2; sb_or w1 LO BB (exact HBB); zs2;
        zstep; destruct (bv_eqb (wz (BV + l)) (wz (BV + l))) eqn:K7; [ cbv beta iota; zs; apply evt_done; unfold ucb_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV;
        rewrite EX, (proj2 (Z.leb_le 4 dcode) ltac:(lia)); rewrite (proj2 (Z.ltb_ge (16 - l) BV) ltac:(lia));
        rewrite ?(zx16_small l), ?(unsigned_wz_pos l), ?(unsigned_wz_pos BV) by lia;
        do 13 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
        split; [close_EM GA GD Gpend| exact LO] | exfalso; rewrite (bv_eqb_wz (BV + l) (BV + l)) in K7 by lia; rewrite Z.eqb_refl in K7; discriminate ]
        | zstep; try rewrite <- EV; rewrite ?(proj2 (Z.ltb_lt BV 32) ltac:(lia)), ?(land16_small V), ?(lxor_low BV), ?(cb4_s7 V BV) by lia;
        try change (Z.b2z true) with 1; rewrite ?Z.mod_0_l, ?(proj2 (Z.ltb_lt 0 1)) by lia;
        try change (Z.b2z true) with 1; try change (Z.land 1 1) with 1; try rewrite (bv_eqb_wz 1 0) by lia; try change (Z.eqb 1 0) with false; try (cbv beta iota);
        zs2; zs2; zs2; zs2; zs2; zs2; sb_or w1 LO BB (exact HBB); zs2;
        assert (RM2 : PD + 2 <= 65536) by (apply ROOM; [ rewrite EX; apply Z.leb_le; lia | lia ]);
        zs2; zbt K11;
        zs2; zs2; zs2; zk (dl_Ab L) (dl_Ab L + PD); zbt K13;
        pb_store Gpend PB 65536 (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO);
        zs2; zs2; rd_c2 GD 55%nat 1; zs2; zs2; zs2; zs2; zbt K14;
        zs2; zs2; zs2; zk (dl_Ab L) (dl_Ab L + (PD + 1)); zbt K16;
        pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) 65536 (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO);
        zs2; zs2; zs2; zbt K17; zs2; zbt K18; zs2; zs2; zs2; zbt K19; zs2; zs2;
        zstep; rewrite ?(zx16_small l), ?(unsigned_wz_pos l) by lia; rewrite (eqb_swrap2 BV l) by lia; zs;
        apply evt_done; unfold ucb_post, sbF_PB, sbF_PD, sbF_BB, sbF_BV;
        rewrite EX, (proj2 (Z.leb_le 4 dcode) ltac:(lia)); rewrite (proj2 (Z.ltb_lt (16 - l) BV) ltac:(lia));
        rewrite ?(zx16_small l), ?(unsigned_wz_pos l), ?(zx16_small BV), ?(unsigned_wz_pos BV) by lia;
        try reg_as (BV + (l + -16)) (BV + l - 16); try reg_as (BV + l + -16) (BV + l - 16); try reg_as (l + BV + -16) (BV + l - 16);
        do 13 eexists; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
        split; [close_EM GA GD Gpend| rewrite ?(srlw_val16 V (16 - BV)) by lia; apply lo16_unsigned_wz] ].
Qed.
