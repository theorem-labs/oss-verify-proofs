(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_storedG — _tr_stored_block at every deflateInit2 geometry: Z_defl_ifaceG's [tr_stored_block_stmtG]
      (mmap-port,           ; geometry pin, the trees family; beside Z_tr_stored, which is unchanged)

    Z_tr_stored's [tsb_head] / [tr_stored_block_spec] over [EMG LB] / [dlay_okG] / [DSTG] + [dszG]: the pending buffer is
    [4 * LB] bytes (old: 65536), the window [2 * ds_w_size].  [mv_groupG] is Z_tr_kit's [mv_group] for the G buffers'
    munch lemmas (one more side goal, the size's sign).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_stored.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt bac22fc0914d7afe19096156a5cb18de *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac mv_groupG LEM H MUx WMx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb => apply (LEM ma mb _ _ W) in H; [ | exact MUx | exact WMx | lia | cbn [disjoint_from]; slia ]
  end.

Definition tsb_head_postG (L : dlay) (LB : Z) (s : deflate_state) (last len : Z)
    (ra sp gp tp t0 t1 t2 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists a3 a4 a5 a6 a7 wbb wbv m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 (wz len) (wz (dl_As L)) (wz 65535) a1 (wz (dl_As L + 5936)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1bc90) fc None m' (seg_rom psegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ EMG LB m' L s (tsb_hA s last) (tsb_hP s) wbb wbv.

Lemma tsb_headG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (last len : Z) (m0 : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem),
  EMG LB m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)) ->
  dlay_okG L WS HS LB -> BINV (4 * LB) s -> tsb_hP s <= 4 * LB -> 0 <= last <= 1 ->
  munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m0 m -> wmono psegs m0 m -> mem_inv psegs m ->
  a0 = wz (dl_As L) -> a2 = wz len -> a3 = wz last ->
  evt psegs (tsb_head_postG L LB s last len ra sp gp tp t0 t1 t2 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1bb88) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH LAY (RBV & RBB & RPD) ROOM RL MU WM MI -> -> ->.
  pose proof (tsb_hP_range s) as RHP.
  lay_openG LAY. open_EM EMH.
  do 5 zstep. zs. do 3 zstep.
  zstep. br_cases K.
  -
    zs. zs. zs.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LO : bv_unsigned w mod 2^16 = sb_nb s last mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
    clear Ew.
    zstep. zs. zstep. zstep. zstep. (* 1.4: + sw a4, 4(a2) = bi_valid *)
    br_cases K2.
    +
      assert (RM : ds_pending s + 1 <= 4 * LB).
      { unfold tsb_hP in ROOM. rewrite (proj2 (Z.leb_le _ _)) in ROOM by lia. lia. }
      zstep. br_false.
      do 5 zstep.
      pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (sb_nb s last)) ltac:(apply lo8_wrap8; exact LO).
      zstep.
      apply evt_done. unfold tsb_head_postG. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      unfold tsb_hA, tsb_hP. rewrite (proj2 (Z.leb_le _ _)) by lia. cbv zeta.
      close_EMG GA GD Gpend.
    +
      assert (RM : ds_pending s + 2 <= 4 * LB).
      { unfold tsb_hP in ROOM. rewrite (proj2 (Z.leb_gt _ _)), (proj2 (Z.leb_le _ _)) in ROOM by lia. lia. }
      do 5 zstep.
      pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255)) ltac:(apply lo8_wrap8_land; exact LO).
      do 2 zstep. rd_c2 GD 55%nat 1. zstep. do 3 zstep.
      pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
               (wrap8 (Z.shiftr (wrap16 (sb_nb s last)) 8)) ltac:(apply hi8_lo16; exact LO).
      apply evt_done. unfold tsb_head_postG. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
      unfold tsb_hA, tsb_hP. rewrite (proj2 (Z.leb_gt _ _)), (proj2 (Z.leb_le _ _)) by lia. cbv zeta.
      close_EMG GA GD Gpend.
  -
    assert (RM : ds_pending s + 3 <= 4 * LB).
    { unfold tsb_hP in ROOM. rewrite !(proj2 (Z.leb_gt _ _)) in ROOM by lia. lia. }
    zs. do 2 zstep. zs. zs.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LO : bv_unsigned w mod 2^16 = sb_nb s last mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
    clear Ew.
    do 4 zstep.
    pb_store Gpend (ds_pending_buf s) (4 * LB) (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    do 2 zstep. rd_c2 GD 55%nat 1. zstep. do 3 zstep.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255))) (4 * LB) (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s last)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs. zs. zs. zs. zs. rewrite srlw_val by lia.
    pose proof (shiftr_wrap16_range last (16 - ds_bi_valid s) ltac:(lia)) as RSH.
    zstep. zs. zstep. zstep. zstep. (* 1.4: + sw a4, 4(a2) = bi_valid *)
    br_false.
    zstep. br_false.
    do 5 zstep.
    pb_store Gpend (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s last)) 8)))
             (4 * LB) (dl_Ab L) (ds_pending s + 1 + 1) (wrap8 (Z.shiftr (wrap16 last) (16 - ds_bi_valid s))) ltac:(apply lo8_wz_wrap8; lia).
    zstep.
    apply evt_done. unfold tsb_head_postG. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    unfold tsb_hA, tsb_hP. rewrite !(proj2 (Z.leb_gt _ _)) by lia. cbv zeta. unfold Buf_size.
    close_EMG GA GD Gpend.
Qed.

Lemma tr_stored_block_specG : tr_stored_block_stmtG.
Proof.
  unfold tr_stored_block_stmtG.
  intros until m. intros ST SZ MI STK LO BEL BI ROOM NZ BOK RLEN RL -> -> -> ->. unfold Z_TR_STORED.
  pose proof BI as (RBV & RBB & RPD).
  rewrite tr_stored_block_eq in ROOM by lia. rewrite tsb_tail_pending in ROOM.
  pose proof (tsb_hP_range s) as RHP.
  pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST)) as (Rgw & Rgh & Rgl).
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] m) as MUf.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs.
  pose proof ST as ST0. open_DSTG ST. rewrite SZw, SZh, SZl in LAY. lay_openG LAY. below_openG BEL. pose proof (lng_pend _ LENS) as LNP.
  carve_frame 32%nat STK.
  do 4 zstep.
  mv_group dsA_munch GA MUs WM. mv_group dsD_munch GD MUs WM. mv_groupG dpendG_munch Gpend MUs WM. clear MUs.
  pose proof (EMG_of_groups LB _ _ _ GA GD Gpend LNP SZl) as EMH. clear GA GD Gpend.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => call (tsb_headG L WS HS LB s last len mc) end.
  1:{ exact EMH. } 1:{ exact LAY. } 1:{ exact BI. } 1:{ lia. } 1:{ exact RL. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ eassumption. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  clear EMH. open_EM POST.
  do 8 zstep. do 4 zstep. (* 1.4 bi_windup: bi_used = ((bi_valid - 1) & 7) + 1 stored at 5944 *)
  remember (tsb_hA s last) as A1 eqn:EA1. remember (tsb_hP s) as P1 eqn:EP1.
  assert (LA1 : arr_len A1 = 4 * LB) by (rewrite EA1, tsb_hA_len, LNP, SZl; reflexivity).
  pb_store Gpend A1 (4 * LB) (dl_Ab L) P1 (wrap8 (Z.land (wrap16 len) 255)) ltac:(apply lenb0).
  do 6 zstep.
  pb_store Gpend (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) (4 * LB) (dl_Ab L) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)) ltac:(apply lenb1).
  do 6 zstep.
  pb_store Gpend (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (4 * LB) (dl_Ab L) (P1 + 1 + 1)
           (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)) ltac:(apply lenb2).
  do 6 zstep.
  pb_store Gpend (arr_set (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (P1 + 1 + 1)
                          (wrap8 (Z.land (wrap16 (Z.lnot len)) 255))) (4 * LB) (dl_Ab L) (P1 + 1 + 1 + 1)
           (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)) ltac:(apply lenb3).
  fold (tsb_lenA A1 P1 len) in *.
  assert (LA2 : arr_len (tsb_lenA A1 P1 len) = 4 * LB) by (unfold tsb_lenA; rewrite !arr_len_set; exact LA1).
  assert (LA2s : arr_len (tsb_lenA A1 P1 len) = 4 * ds_lit_bufsize s) by (rewrite SZl; exact LA2).
  zstep. br_cases K.
  -
    do 3 zstep. do 5 zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tr_stored_block_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. rewrite <- EA1, <- EP1.
    replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact K).
    tr_groupsG MUf WM.
    lazymatch type of GA with rw_cells _ ?mc _ _ =>
      assert (EMF : EMG LB mc L s (tsb_lenA A1 P1 len) (P1 + 1 + 1 + 1 + 1 + len) (wz 0) (wz 0)) by close_EMG GA GD Gpend end.
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl SZl) as (HA & HD & HP).
    split; [| unfold dszG, upd4; dsred; exact SZ].
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact (stg_lay _ _ _ _ ST0)| exact GEO].
  -
    destruct buf as [off|]; [|exfalso; apply NZ; [exact K| reflexivity]]. cbn [fb_buf_okG tsb_buf_ptr] in *.
    do 5 zstep.
    mv_groupG dwinG_munch Gwin MUf WM. open_winG Gwin.
    pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat len) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window s) off len)) = Z.to_nat len) by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_Ab L) _ (Z.to_nat (P1 + 4)) (Z.to_nat len) Gpend ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3).
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
    assert (LO1 : length (firstn (Z.to_nat (P1 + 4)) (av8 (tsb_lenA A1 P1 len) (4 * LB))) = Z.to_nat (P1 + 4)) by (rewrite length_firstn, av8_length; lia).
    assert (LO3 : length (skipn (Z.to_nat (P1 + 4) + Z.to_nat len) (av8 (tsb_lenA A1 P1 len) (4 * LB)))
                  = (Z.to_nat (4 * LB) - (Z.to_nat (P1 + 4) + Z.to_nat len))%nat)
      by (rewrite length_skipn, av8_length; reflexivity).
    clear Gpend.
    call (memcpy_Z (dl_Ab L + (P1 + 4)) (dl_Aw L + off) len).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsepG. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join3z _ (dl_Ab L) _ _ _ (P1 + 4) len ltac:(lia) ltac:(lia) LO1 O1 PC O3) as Gpend.
    rewrite av8_blit' in Gpend by lia.
    pose proof (av8_zlength (arr_blit (tsb_lenA A1 P1 len) (P1 + 4) (ds_window s) off len) (4 * LB) ltac:(lia)) as LPBf.
    clear O1 O3 PC POST SRC LSRC LO1 LO3.
    do 3 zstep. do 5 zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tr_stored_block_postG. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. rewrite <- EA1, <- EP1.
    replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact K).
    replace (P1 + 1 + 1 + 1 + 1) with (P1 + 4) by lia.
    lazymatch type of Gwin with u8arr _ ?mc _ _ => fold (dwinG mc L s) in Gwin end. tr_groupsG MUf WM.
    lazymatch type of GA with rw_cells _ ?mc _ _ =>
      assert (EMF : EMG LB mc L s (arr_blit (tsb_lenA A1 P1 len) (P1 + 4) (ds_window s) off len) (P1 + 4 + len) (wz 0) (wz 0)) by close_EMG GA GD Gpend end.
    destruct (EMG_to_groups _ _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl SZl) as (HA & HD & HP).
    split; [| unfold dszG, upd4; dsred; exact SZ].
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact (stg_lay _ _ _ _ ST0)| exact GEO].
Qed.
