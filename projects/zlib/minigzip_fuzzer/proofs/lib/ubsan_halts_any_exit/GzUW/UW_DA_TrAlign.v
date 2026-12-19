(** * GzUW.UW_DA_TrAlign — _tr_align on gzio_fuzzer's patched UBSan link (U-B2 row 14, learnings-courier, 2026-10-22)

    The U twin of GzDA.DA_TrAlign: [UW_DA_Stmt.tr_align_stmt].  trees.c's _tr_align at 0x23adc is
    send_bits(STATIC_TREES << 1, 3), send_code(END_BLOCK, static_ltree) (code 0, length 7), bi_flush.  The UBSan
    build does not inline bi_flush: it tail-jumps to it (0x239e8), so the walk ends in U/Z_tr_bits' [bi_flush_spec]
    on the state after the two sends ([ta_tail]).  The walk is the U side's send_bits walk (U/Z_tr_stored's
    [tsb_send], the same code shape) twice, in the emit view of U/Z_tr_emit; [ta_model] is the model in its
    [sbF] form.  The machine's three paths: bi_valid 0..6 (nothing out), 7..13 (the second send puts a short),
    14..16 (the first send puts a short). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit
  Z_tr_bits.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel
  TrSmallModel DeflateTaintBits.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DA_Stmt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import Usegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** ** The model *)

Lemma sbF_keep : forall PB PD BB BV V l, BV <= 16 - l ->
  sbF_PB PB PD BB BV V l = PB /\ sbF_PD PD BV l = PD /\ sbF_BB BB BV V l = nbv BB BV V /\ sbF_BV BV l = BV + l.
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite (proj2 (Z.ltb_ge (16 - l) BV)) by lia. repeat split.
Qed.

Lemma sbF_flush : forall PB PD BB BV V l, 16 - l < BV ->
  sbF_PB PB PD BB BV V l
  = arr_set (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8))
  /\ sbF_PD PD BV l = PD + 1 + 1 /\ sbF_BB BB BV V l = Z.shiftr (wrap16 V) (16 - BV) /\ sbF_BV BV l = BV + l - 16.
Proof.
  intros. unfold sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite (proj2 (Z.ltb_lt (16 - l) BV)) by lia. repeat split.
Qed.

Lemma ta_model : forall s,
  let PB1 := sbF_PB (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 in
  let PD1 := sbF_PD (ds_pending s) (ds_bi_valid s) 3 in
  let BB1 := sbF_BB (ds_bi_buf s) (ds_bi_valid s) 2 3 in
  let BV1 := sbF_BV (ds_bi_valid s) 3 in
  tr_align s = tr_flush_bits (upd4 s (sbF_PB PB1 PD1 BB1 BV1 0 7) (sbF_PD PD1 BV1 7) (sbF_BB BB1 BV1 0 7) (sbF_BV BV1 7)).
Proof.
  intros s. cbv zeta. rewrite tr_align_unfold. unfold tr_flush_bits. f_equal.
  pose proof (send_bits_sbF s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3) as E1.
  rewrite upd4_self in E1. rewrite E1, send_bits_sbF. reflexivity.
Qed.

Lemma nbv_zero_lo16 : forall X k, nbv X k 0 mod 2^16 = X mod 2^16.
Proof.
  intros X k. unfold nbv. change (wrap16 0) with 0. rewrite Z.shiftl_0_l, Z.lor_0_r, wrap16_mod. apply Z.mod_mod. lia.
Qed.

(** srlw of the literal 2 (the first send's new bi_buf, [2 >> (16 - bi_valid)]) *)
Lemma srlw2 : forall k, 0 <= k < 32 -> bv_swrap 32 (Z.shiftr 2 (k mod 32)) = Z.shiftr (wrap16 2) k.
Proof.
  intros k Hk. rewrite (Z.mod_small k 32) by lia. change (wrap16 2) with 2.
  assert (R : 0 <= Z.shiftr 2 k <= 2).
  { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)).
    split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; nia]. }
  apply bv_swrap_small. assert (HM : bv_half_modulus 32 = 2147483648) by reflexivity. rewrite HM. lia.
Qed.

Lemma nbv_range : forall X k V, 0 <= nbv X k V < 2^16.
Proof. intros. unfold nbv. rewrite wrap16_mod. apply Z.mod_pos_bound. lia. Qed.

(** ** The tail: bi_flush on the state after the two sends *)

Lemma ta_tail : forall (L : dlay) (s X2 : deflate_state) (m mC : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  DST mC L X2 -> mem_inv usegs mC -> BINV DS_PEND X2 -> ds_pending (tr_flush_bits X2) <= DS_PEND ->
  tr_align s = tr_flush_bits X2 ->
  munch [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m mC -> wmono usegs m mC ->
  evt usegs (tr_align_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_BI_FLUSH) fc None mC (seg_rom usegs)).
Proof.
  intros until fc. intros ST MI BI ROOM EQ MU WM.
  eapply evt_mono; [apply (bi_flush_spec L X2); [exact ST| exact MI| exact BI| exact ROOM| reflexivity]|].
  intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU' & WM' & MI' & DS').
  unfold tr_align_post. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_trans; [exact MU| exact MU']|]. split; [eapply wmono_trans; [exact WM| exact WM']|].
  split; [exact MI'| rewrite EQ; exact DS'].
Qed.

(** bi_flush does not lower pending, so the room after it bounds the room before it *)
Lemma room_before : forall X, ds_pending (tr_flush_bits X) <= 65536 -> ds_pending X <= 65536.
Proof. intros X H. unfold tr_flush_bits in H. pose proof (bi_flush_pending_le X). lia. Qed.

(** ** The walk *)

(** the window / prev / head blocks apart from the state and the pending buffer, for [tr_groups] *)
Ltac ta_seps LAY :=
  pose proof (lo_sw _ LAY) as SEPsw; pose proof (lo_sp _ LAY) as SEPsp; pose proof (lo_sh _ LAY) as SEPsh;
  pose proof (lo_wb _ LAY) as SEPwb; pose proof (lo_pb _ LAY) as SEPpb; pose proof (lo_hb _ LAY) as SEPhb;
  unfold apart in SEPsw, SEPsp, SEPsh, SEPwb, SEPpb, SEPhb;
  unfold_ds_sizes_in SEPsw; unfold_ds_sizes_in SEPsp; unfold_ds_sizes_in SEPsh;
  unfold_ds_sizes_in SEPwb; unfold_ds_sizes_in SEPpb; unfold_ds_sizes_in SEPhb.

Lemma tr_align_spec : tr_align_stmt.
Proof.
  unfold tr_align_stmt. intros until m. intros ST MI BI ROOM ->. unfold Z_TR_ALIGN.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (ta_model s) as EQ. cbv zeta in EQ. rewrite EQ in ROOM.
  pose proof (munch_refl [(dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MUf.
  open_DST ST. lay_open LAY. pose proof (ln_pend _ LENS) as LNP.
  pose proof (lo_s _ LAY) as BK. unfold blk_ok in BK.
  pose proof (lo_sb _ LAY) as SEPb. unfold apart in SEPb. unfold_ds_sizes_in SEPb.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend.
  open_EM EMH.
  gF. zs2. al8 (dl_As L). gF.
  do 3 zstep. zs2. zstep.
  zstep. br_cases K.
  - (* bi_valid <= 13: the first send keeps *)
    destruct (sbF_keep (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 ltac:(lia)) as (P1 & D1 & B1 & V1).
    rewrite P1, D1, B1, V1 in EQ, ROOM.
    zstep. gF.
    zs. zs. zs. zs.
      sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zstep. zs2.
    zstep. zstep. zstep. zs. gF.
    zstep. zstep. br_cases K2.
    + (* bi_valid + 3 < 10: the second send keeps *)
      destruct (sbF_keep (ds_pending_buf s) (ds_pending s) (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0 7 ltac:(lia))
        as (P2 & D2 & B2 & V2).
      rewrite P2, D2, B2, V2 in EQ, ROOM.
      zstep. gF. zs2. zs. zstep.
      ta_seps LAY. tr_groups MUf WM.
      lazymatch type of GD with rw_cells _ ?mc _ ?cs =>
        lazymatch cs with context [C4 ?wv :: CB 4 _ :: C4 (wz 0) :: C8 (wz (ds_high_water s)) :: CB 4 _ :: C4 (wz 0) :: nil] =>
          assert (EMF : EM mc L s (ds_pending_buf s) (ds_pending s) w wv) by close_EM GA GD Gpend;
          assert (E4 : le4 wv = le4 (wz (ds_bi_valid s + 3 + 7))) by (do 2 f_equal; lia)
        end end.
      destruct (EM_to_groups _ _ _ _ _ _ _ (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0) _ EMF
                  (le2_wz_mod _ _ ltac:(rewrite nbv_zero_lo16; exact LO)) E4) as (HA & HD & HP).
      apply (ta_tail L s (upd4 s (ds_pending_buf s) (ds_pending s) (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0)
                               (ds_bi_valid s + 3 + 7))).
      * constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
      * assumption.
      * unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending.
        pose proof (nbv_range (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0). lia.
      * exact ROOM.
      * exact EQ.
      * exact MU.
      * exact WM.
    + (* bi_valid + 3 >= 10: the second send puts a short *)
      destruct (sbF_flush (ds_pending_buf s) (ds_pending s) (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0 7 ltac:(lia))
        as (P2 & D2 & B2 & V2).
      rewrite P2, D2, B2, V2 in EQ, ROOM.
      remember (nbv (nbv (ds_bi_buf s) (ds_bi_valid s) 2) (ds_bi_valid s + 3) 0) as N1 eqn:EN1.
      assert (LO1 : bv_unsigned w mod 2^16 = N1 mod 2^16) by (rewrite EN1, nbv_zero_lo16; exact LO).
      pose proof (room_before _ ROOM) as ROOM2. rewrite upd4_pending in ROOM2.
      zstep. gF.
      zs. zs. zs. zs. zs.
        gF. zs2. zs2. zs2. gX. gF.
      pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land N1 255)) ltac:(apply lo8_wrap8_land; exact LO1).
      zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
        gF. zs2. zs2. zs2. gX. gF.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land N1 255))) 65536 (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 N1) 8)) ltac:(apply hi8_lo16; exact LO1).
      zs2. zstep. zs2. zs2.
        gF. zs2. zstep. gF.
      zs2. zstep. gF. zs. zstep.
      ta_seps LAY. tr_groups MUf WM.
      lazymatch type of Gpend with u8arr _ ?mc _ (av8 ?PB2 _) =>
        assert (EMF : EM mc L s PB2 (ds_pending s + 1 + 1) (wz 0) (wz (ds_bi_valid s + -6))) by close_EM GA GD Gpend end.
      assert (E2 : le2 (wz 0) = le2 (wz (Z.shiftr (wrap16 0) (16 - (ds_bi_valid s + 3))))).
      { change (wrap16 0) with 0. rewrite Z.shiftr_0_l. reflexivity. }
      assert (E4 : le4 (wz (ds_bi_valid s + -6)) = le4 (wz (ds_bi_valid s + 3 + 7 - 16))) by (do 2 f_equal; lia).
      destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMF E2 E4) as (HA & HD & HP).
      lazymatch type of HA with dsA _ _ ?X2 => apply (ta_tail L s X2) end.
      * constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
      * assumption.
      * unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending. change (wrap16 0) with 0. rewrite Z.shiftr_0_l. lia.
      * exact ROOM.
      * exact EQ.
      * exact MU.
      * exact WM.
  - (* bi_valid >= 14: the first send puts a short *)
    destruct (sbF_flush (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 2 3 ltac:(lia)) as (P1 & D1 & B1 & V1).
    rewrite P1, D1, B1, V1 in EQ, ROOM.
    destruct (sbF_keep (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255)))
                                (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (nbv (ds_bi_buf s) (ds_bi_valid s) 2)) 8)))
                       (ds_pending s + 1 + 1) (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0 7 ltac:(lia))
      as (P2 & D2 & B2 & V2).
    rewrite P2, D2, B2, V2 in EQ, ROOM.
    pose proof (room_before _ ROOM) as ROOM2. rewrite upd4_pending in ROOM2.
    zstep. gF.
    zs. zs. zs. zs. zs. zs.
      sb_or w LO (ds_bi_buf s) ltac:(rewrite lo16_sx16; apply lo16_unsigned_wz).
    zs. zs. zstep. zs.
      gF. zs2. zs2. zs2. gX. gF.
    pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255))
             ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
      gF. zs2. zs2. zs2. gX. gF.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (nbv (ds_bi_buf s) (ds_bi_valid s) 2) 255))) 65536
             (dl_Ab L) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (nbv (ds_bi_buf s) (ds_bi_valid s) 2)) 8))
             ltac:(apply hi8_lo16; exact LO).
    zs2. zstep. zs2. zs2.
      gF. zs2. zstep. gF.
    zstep. zs2. rewrite srlw2 by lia.
    zs2. zstep.
      zstep. br_true.
    zstep. zstep. zstep. zs. gF.
    zstep. zstep. br_true.
    zstep. gF. zs2. zs. zstep.
    ta_seps LAY. tr_groups MUf WM.
    lazymatch type of Gpend with u8arr _ ?mc _ (av8 ?PB2 _) =>
      assert (EMF : EM mc L s PB2 (ds_pending s + 1 + 1) (wz (Z.shiftr (wrap16 2) (16 - ds_bi_valid s))) (wz (ds_bi_valid s + -6)))
        by close_EM GA GD Gpend end.
    assert (E2 : le2 (wz (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)))
                 = le2 (wz (nbv (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0))).
    { apply le2_wz_mod. rewrite lo16_unsigned_wz, nbv_zero_lo16. reflexivity. }
    assert (E4 : le4 (wz (ds_bi_valid s + -6)) = le4 (wz (ds_bi_valid s + 3 - 16 + 7))) by (do 2 f_equal; lia).
    destruct (EM_to_groups _ _ _ _ _ _ _ _ _ EMF E2 E4) as (HA & HD & HP).
    lazymatch type of HA with dsA _ _ ?X2 => apply (ta_tail L s X2) end.
    + constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
    + assumption.
    + unfold BINV. rewrite upd4_bi_valid, upd4_bi_buf, upd4_pending.
      pose proof (nbv_range (Z.shiftr (wrap16 2) (16 - ds_bi_valid s)) (ds_bi_valid s + 3 - 16) 0). lia.
    + exact ROOM.
    + exact EQ.
    + exact MU.
    + exact WM.
Qed.

Lemma tr_align_g : tr_align_stmt.
Proof. exact tr_align_spec. Qed.
