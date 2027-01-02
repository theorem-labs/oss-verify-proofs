                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)



(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit Z_trees_iface Z_tr_kit Z_tr_rod Z_tr_emit Z_ukit Z_tr_windup.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees SendModel BitsModel BitsModel2 FillWinModel TrSmallModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Z_tr_stored: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).



Definition tsb_send_post (L : dlay) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3 a4 a5 a6 wbb m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L + 5936)) a1 a2 a3 a4 a5 a6 a7 s2 (wz 65535) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1bc14) fc None m' (seg_rom usegs)
    /\ munch (Wem L) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EM m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.





Definition Z_TR_STORED : Z := 0x1bae4.
Definition buf_ptr (L : dlay) (buf : option Z) : Z := match buf with Some off => dl_Aw L + off | None => 0 end.

Definition tr_stored_block_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (s : deflate_state) (buf : option Z) (len last : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m m'
         (wmono usegs m m') (mem_inv usegs m'))
       (stk usegs m' lo (bv_unsigned sp) /\
        DST m' L (tr_stored_block s buf len last)).

Definition tsb_head_post (L : dlay) (s : deflate_state) (last : Z)
    (ra sp gp tp s0 s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 wbb m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz 0x1bc14) fc None m' (seg_rom usegs)
    /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ s3 = wz 65535
    /\ EM m' L s (ds_pending_buf (send_bits s last 3)) (ds_pending (send_bits s last 3)) wbb (wz (ds_bi_valid (send_bits s last 3)))
    /\ bv_unsigned wbb mod 2^16 = ds_bi_buf (send_bits s last 3) mod 2^16.

Lemma ltu_add_self_f : forall A x, 0 <= x -> 0 <= A -> A + x < 2^64 ->
  bv_ltu (wz (A + x)) (wz A) = false.
Proof.
  intros A x Hx HA Hb. unfold bv_ltu.
  rewrite (unsigned_lit (A + x)) by lia. rewrite (unsigned_lit A) by lia.
  apply Z.ltb_ge. lia.
Qed.

Lemma carry_ok_f : forall A x, 0 < A -> 0 <= x -> A + x < 2^64 ->
  bv_eqb (wz (Z.lxor (Z.b2z (0 <? A)) (Z.b2z (A + x <? 1)))) (wz 0) = false.
Proof.
  intros A x HA Hx Hb.
  assert (E1 : (0 <? A) = true) by (apply Z.ltb_lt; lia).
  assert (E2 : (A + x <? 1) = false) by (apply Z.ltb_ge; lia).
  rewrite E1, E2. vm_compute. reflexivity.
Qed.

Local Ltac bz := zstep; first [br_false | idtac].
Local Ltac bf := first [br_false | idtac].

Lemma tsb_head : forall (L : dlay) (s : deflate_state) (last len : Z) (m0 : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem),
  EM m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)) ->
  dlay_ok L -> BINV 65536 s -> tsb_hP s <= 65536 -> 0 <= last <= 1 ->
  munch [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m0 m -> wmono usegs m0 m -> mem_inv usegs m ->
  a2 = wz len -> a3 = wz last -> s1 = wz (dl_As L) ->
  evt usegs (tsb_head_post L s last ra sp gp tp s0 s1 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz 0x1bb14) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH LAY (RBV & RBB & RPD) ROOM RL MU WM MI -> -> ->.
  lay_open LAY. open_EM EMH.
  do 5 zstep. zs. zstep. zstep. br_cases K.
  -
    zs. bz. zs. zs. zs.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LO : bv_unsigned w mod 2^16 = sb_nb s last mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
    clear Ew.
    zstep. zs. zstep.
    apply evt_done. unfold tsb_head_post. do 14 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [reflexivity|].
    assert (SB : send_bits s last 3 = upd4 s (ds_pending_buf s) (ds_pending s) (sb_nb s last) (ds_bi_valid s + 3)) by (apply send_bits_keep_eq; unfold Buf_size; lia).
    rewrite SB.
    unfold upd4. cbv zeta.
    split; [close_EM GA GD Gpend|].
    cbn. exact LO.
  -
    assert (RM : ds_pending s + 3 <= 65536).
    { unfold tsb_hP in ROOM. rewrite !(proj2 (Z.leb_gt _ _)) in ROOM by lia. lia. }
    zs. bz.
    zs. zs. zs. zs.
    assert (B3 : ds_bi_valid s = 14 \/ ds_bi_valid s = 15 \/ ds_bi_valid s = 16) by lia.
    assert (KK : Z.lxor (ds_bi_valid s) 18446744073709551615 mod 32 = 31 - ds_bi_valid s) by (destruct B3 as [B|[B|B]]; rewrite B; reflexivity).
    assert (C01 : last = 0 \/ last = 1) by lia.
    assert (SZ : bv_swrap 32 (bv_wrap 32 (Z.land last 65535) ≫ (31 - ds_bi_valid s)) = 0) by (destruct B3 as [B|[B|B]]; rewrite B; destruct C01 as [C|C]; rewrite C; reflexivity).
    rewrite KK. rewrite SZ.
    replace (negb (bv_eqb (wz 0) (wz 0))) with false by (vm_compute; reflexivity). cbv iota.
    zs. zs. zs. zs. zs. zs. zs. zs.
    match goal with |- context [wz (Z.lor ?a ?b)] => remember (wz (Z.lor a b)) as w eqn:Ew end.
    assert (LO : bv_unsigned w mod 2^16 = sb_nb s last mod 2^16) by (rewrite Ew, sb_nb_canon by lia; apply or_lh_sllw; lia).
    clear Ew.
    zs. zstep.
    replace (bv_ltu (wz (dl_Ab L + ds_pending s)) (wz (dl_Ab L))) with false by (symmetry; apply ltu_add_self_f; [ lia | lia | destruct RPD as [RP1 RP2]; destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
    zs. zs. zs. zstep.
    replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + ds_pending s <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | lia | destruct RPD as [RP1 RP2]; destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
    bz.
    pb_store Gpend (ds_pending_buf s) 65536 (dl_Ab L) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zstep. zs. zs. zs. zstep.
    bf.
    zs. zs. zs. zstep.
    replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + (ds_pending s + 1) <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | lia | destruct RPD as [RP1 RP2]; destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
    bz.
    pb_store Gpend (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255))) 65536 (dl_Ab L) (ds_pending s + 1)
             (wrap8 (Z.shiftr (wrap16 (sb_nb s last)) 8)) ltac:(apply hi8_lo16; exact LO).
    zs. zs. zs. zs. bz.
    zs. zs. bz.
    zs. zs. zs.
    zstep. br_true.
    zs.
    apply evt_done. unfold tsb_head_post. do 14 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [reflexivity|].
    assert (PB2 : ds_pending_buf (send_bits s last 3) = arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (Z.land (sb_nb s last) 255))) (ds_pending s + 1) (wrap8 (Z.shiftr (wrap16 (sb_nb s last)) 8))) by (rewrite (send_bits_flush_eq s last 3) by (unfold Buf_size; lia); reflexivity).
    assert (PD2 : ds_pending (send_bits s last 3) = ds_pending s + 1 + 1) by (rewrite (send_bits_flush_eq s last 3) by (unfold Buf_size; lia); reflexivity).
    assert (PV2 : ds_bi_valid (send_bits s last 3) = ds_bi_valid s + 3 - Buf_size) by (rewrite (send_bits_flush_eq s last 3) by (unfold Buf_size; lia); reflexivity).
    rewrite PB2, PD2, PV2. replace (ds_bi_valid s + 3 - Buf_size) with (ds_bi_valid s + -13) by (unfold Buf_size; lia).
    split; [close_EM GA GD Gpend|].
    assert (PBB2 : ds_bi_buf (send_bits s last 3) = Z.shiftr (wrap16 last) (Buf_size - ds_bi_valid s)) by (rewrite (send_bits_flush_eq s last 3) by (unfold Buf_size; lia); reflexivity).
    rewrite PBB2.
    pose proof (shiftr_wrap16_range last (16 - ds_bi_valid s) ltac:(lia)) as RSH.
    rewrite (srlw_val last (16 - ds_bi_valid s)) by lia.
    rewrite (unsigned_lit (Z.shiftr (wrap16 last) (16 - ds_bi_valid s))) by lia.
    unfold Buf_size. reflexivity.
Qed.

Lemma tsb_wu_eq : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  wuF_PB (ds_pending_buf (send_bits s last 3)) (ds_pending (send_bits s last 3)) (ds_bi_buf (send_bits s last 3)) (ds_bi_valid (send_bits s last 3)) = tsb_hA s last /\
  wuF_PD (ds_pending (send_bits s last 3)) (ds_bi_valid (send_bits s last 3)) = tsb_hP s.
Proof.
  intros s last Hv Hb.
  pose proof (tsb_head_eq s last Hv Hb) as H1.
  pose proof (bi_windup_wuF (send_bits s last 3) (ds_pending_buf (send_bits s last 3)) (ds_pending (send_bits s last 3)) (ds_bi_buf (send_bits s last 3)) (ds_bi_valid (send_bits s last 3))) as H2.
  rewrite upd4_self, H1 in H2.
  split.
  - pose proof (f_equal ds_pending_buf H2) as E. rewrite !upd4_pending_buf in E. symmetry. exact E.
  - pose proof (f_equal ds_pending H2) as E. rewrite !upd4_pending in E. symmetry. exact E.
Qed.

Lemma tsb_s_facts : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s ->
  0 <= ds_bi_valid (send_bits s last 3) <= 16 /\ 0 <= ds_pending (send_bits s last 3).
Proof.
  intros s last Hv Hp. destruct (Z.leb_spec (ds_bi_valid s) 13) as [C|C].
  - rewrite (send_bits_keep_eq s last 3) by (unfold Buf_size; lia).
    rewrite upd4_bi_valid, upd4_pending. split; lia.
  - rewrite (send_bits_flush_eq s last 3) by (unfold Buf_size; lia).
    rewrite upd4_bi_valid, upd4_pending. unfold Buf_size. split; lia.
Qed.

Lemma lxor65535_lo8 : forall len, Z.land (Z.lxor len 65535) 255 = Z.land (Z.lnot len) 255.
Proof.
  intros len. apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, !Z.lxor_spec, Z.lnot_spec by lia.
  destruct (Z.ltb_spec n 8) as [H|H].
  - replace (Z.testbit 255 n) with true by (symmetry; change 255 with (Z.ones 8); rewrite Z.testbit_ones_nonneg by lia; apply Z.ltb_lt; lia).
    replace (Z.testbit 65535 n) with true by (symmetry; change 65535 with (Z.ones 16); rewrite Z.testbit_ones_nonneg by lia; apply Z.ltb_lt; lia).
    reflexivity.
  - replace (Z.testbit 255 n) with false by (symmetry; change 255 with (Z.ones 8); rewrite Z.testbit_ones_nonneg by lia; apply Z.ltb_ge; lia).
    rewrite !Bool.andb_false_r. reflexivity.
Qed.

Lemma lenb3f : forall len, 0 <= len < 2^64 ->
  bv_swrap 32 (bv_wrap 32 (Z.lxor len 65535) ≫ 8) mod 2^8 = wrap8 (wrap16 (wrap16 (Z.lnot len)) ≫ 8) mod 2^8.
Proof.
  intros len Hl.
  rewrite (swrap_mod 32%N _ 8) by (cbn; lia).
  assert (W : forall x, bv_wrap 32 x = x mod 2^32) by (intro x; unfold bv_wrap, bv_modulus; reflexivity).
  rewrite W.
  unfold wrap8, wrap16.
  change 255 with (Z.ones 8); change 65535 with (Z.ones 16).
  rewrite <- ?Z.land_ones by lia.
  apply Z.bits_inj'; intros n Hn.
  repeat first [ rewrite Z.land_spec | rewrite Z.lxor_spec | rewrite Z.shiftr_spec by lia | rewrite Z.lnot_spec by lia
               | rewrite Z.testbit_ones_nonneg by lia ].
  destruct (Z.ltb_spec n 8); cbn [andb]; rewrite ?andb_false_r; try reflexivity.
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b); try lia end.
  cbn [andb xorb negb]; rewrite ?andb_true_r, ?xorb_true_r, ?xorb_false_r; try reflexivity.
Qed.

Lemma tr_stored_block_spec : forall (L : dlay) (s : deflate_state) (buf : option Z) (len last lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST m L s -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> dlay_below L lo (bv_unsigned sp) ->
  BINV 65536 s -> ds_pending (tr_stored_block s buf len last) <= 65536 -> (len <> 0 -> buf <> None) ->
  fb_buf_ok buf len -> 0 <= len < 2^64 -> 0 <= last <= 1 ->
  a0 = wz (dl_As L) -> a1 = wz (buf_ptr L buf) -> a2 = wz len -> a3 = wz last ->
  evt usegs (tr_stored_block_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s buf len last lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_TR_STORED) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros ST MI STK LO BEL BI ROOM NZ BOK RLEN RL -> -> -> ->. unfold Z_TR_STORED.
  pose proof BI as (RBV & RBB & RPD).
  rewrite tr_stored_block_eq in ROOM by lia. rewrite tsb_tail_pending in ROOM.
  pose proof (tsb_hP_range s) as RHP.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + DS_PEND)] m) as MUf.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs.
  open_DST ST. lay_open LAY. below_open BEL. pose proof (ln_pend _ LENS) as LNP.
  pose proof (lo_s _ LAY) as (_ & AM16 & _).
  assert (AL7 : Z.land (dl_As L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; replace (2^3) with 8 by reflexivity; lia).
  carve_frame 48%nat STK.
  do 6 zstep.
  zstep. br_false.
  zstep. zstep.
  zstep.
  replace (negb (bv_eqb (wz (Z.land (dl_As L) 7)) (wz 0))) with false by (rewrite AL7; vm_compute; reflexivity). cbv iota.
  zstep. zstep.
  mv_group dsA_munch GA MUs WM. mv_group dsD_munch GD MUs WM. mv_group dpend_munch Gpend MUs WM. clear MUs.
  pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) => call (tsb_head L s last len mc) end.
  1:{ exact EMH. } 1:{ exact LAY. } 1:{ exact BI. } 1:{ lia. } 1:{ exact RL. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ eassumption. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. }
  clear EMH.
  zstep.
  zstep.
  pose proof (tsb_s_facts s last RBV (proj1 RPD)) as SF.
  pose proof (tsb_wu_eq s last RBV RBB) as WUE.
  lazymatch goal with H : EM ?M ?L ?S ?PB ?PD ?WBB ?WBV |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    call (bi_windup_spec L S PB PD (ds_bi_buf (send_bits s last 3)) (ds_bi_valid (send_bits s last 3)) WBB) end.
  all: try first [ eassumption | reflexivity | exact (proj1 SF) | exact (proj2 SF) | (rewrite (proj2 WUE); lia) | lia ].
  rewrite (proj1 WUE), (proj2 WUE) in *.
  lazymatch goal with H : EM _ _ _ _ _ _ _ |- _ => open_EM H end.
  do 5 zstep.
  zstep.
  replace (bv_ltu (wz (dl_Ab L + tsb_hP s)) (wz (dl_Ab L))) with false by (symmetry; apply ltu_add_self_f; [ lia | destruct RHP as [RH1 RH2]; lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  zs. zs. zs. zstep.
  replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + tsb_hP s <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | destruct RHP as [RH1 RH2]; lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  bz.
  repeat match goal with H : ?x = wz 65535 |- _ => subst x end.
  remember (tsb_hA s last) as A1 eqn:EA1. remember (tsb_hP s) as P1 eqn:EP1.
  assert (LA1 : arr_len A1 = 65536) by (rewrite EA1, tsb_hA_len; exact LNP).
  pb_store Gpend A1 65536 (dl_Ab L) P1 (wrap8 (Z.land (wrap16 len) 255)) ltac:(apply lenb0).
  do 5 zstep.
  zstep.
  replace (bv_ltu (wz (dl_Ab L + (P1 + 1))) (wz (dl_Ab L))) with false by (symmetry; apply ltu_add_self_f; [ lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  zs. zs. zs. zstep.
  replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + (P1 + 1) <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  bz.
  zs.
  pb_store Gpend (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) 65536 (dl_Ab L) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8)) ltac:(apply lenb1).
  do 5 zstep.
  zstep.
  replace (bv_ltu (wz (dl_Ab L + (P1 + 2))) (wz (dl_Ab L))) with false by (symmetry; apply ltu_add_self_f; [ lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  zs. zs. zs. zstep.
  replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + (P1 + 2) <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  bz.
  zs.
  pb_store Gpend (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) 65536 (dl_Ab L) (P1 + 1 + 1) (wrap8 (Z.land (wrap16 (Z.lnot len)) 255)) ltac:(apply lenb2).
  do 5 zstep.
  zstep.
  replace (bv_ltu (wz (dl_Ab L + (P1 + 3))) (wz (dl_Ab L))) with false by (symmetry; apply ltu_add_self_f; [ lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  zs. zs. zs. zstep.
  replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (dl_Ab L + (P1 + 3) <? 1)))) (wz 0)) with false by (symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | lia | destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
  bz.
  zs.
  pb_store Gpend (arr_set (arr_set (arr_set A1 P1 (wrap8 (Z.land (wrap16 len) 255))) (P1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 len)) 8))) (P1 + 1 + 1) (wrap8 (Z.land (wrap16 (Z.lnot len)) 255))) 65536 (dl_Ab L) (P1 + 1 + 1 + 1) (wrap8 (Z.shiftr (wrap16 (wrap16 (Z.lnot len))) 8)) ltac:(rewrite lo8_unsigned_wz; apply lenb3f; lia).
  fold (tsb_lenA A1 P1 len) in *.
  assert (LA2 : arr_len (tsb_lenA A1 P1 len) = 65536) by (unfold tsb_lenA; rewrite !arr_len_set; exact LA1).
  zstep. br_cases K.
  -
    do 3 zstep. tr_groups MUf WM.
    assert (EMF : EM m1 L s (tsb_lenA A1 P1 len) (P1 + 4 + len) (wz 0) (wz 0)).
      { unfold EM. split.
        - eexists hA1, hA2, hA3, hA4, hA5. unfold eA_cells. exact GA.
        - split.
          + eexists _, _, _, _, _. unfold eD_cells. close_cells GD.
          + split.
            * exact Gpend.
            * unfold tsb_lenA. rewrite !arr_len_set. exact LA1. }
    destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl) as (HA & HD & HP).
    try replace (P1 + 4 + len) with (P1 + 1 + 1 + 1 + 1 + len) in HA by lia.
    try replace (P1 + 4 + len) with (P1 + 1 + 1 + 1 + 1 + len) in HD by lia.
    try replace (P1 + 4 + len) with (P1 + 1 + 1 + 1 + 1 + len) in HP by lia.
    clear MUf.
    do 4 zstep. zstep. zstep. zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tr_stored_block_post. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. rewrite <- EA1, <- EP1.
    replace (negb (len =? 0)) with false by (symmetry; apply negb_false_iff, Z.eqb_eq; exact K).
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
  -
    destruct buf as [off|]; [|exfalso; apply NZ; [exact K| reflexivity]]. cbn [fb_buf_ok buf_ptr] in *.
    zs. zs. zs. zstep.
    replace (bv_ltu (wz (P1 + 4 + dl_Ab L)) (wz (dl_Ab L))) with false by (rewrite (Z.add_comm (P1 + 4) (dl_Ab L)); symmetry; apply ltu_add_self_f; [ destruct RHP as [RH1 RH2]; lia | lia | destruct RHP as [RH1 RH2]; destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
    zs. zs. zs. zstep.
    replace (bv_eqb (wz (Z.lxor (Z.b2z (0 <? dl_Ab L)) (Z.b2z (P1 + 4 + dl_Ab L <? 1)))) (wz 0)) with false by (rewrite (Z.add_comm (P1 + 4) (dl_Ab L)); symmetry; apply carry_ok_f; [ destruct Rb as [Rb1 Rb2]; lia | destruct RHP as [RH1 RH2]; lia | destruct RHP as [RH1 RH2]; destruct Rb as [Rb1 Rb2]; lia ]). cbv iota.
    bz. zs. zs.
    mv_group dwin_munch Gwin MUf WM. open_win Gwin.
    pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat off) (Z.to_nat len) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
    assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window s) off len)) = Z.to_nat len) by (rewrite length_map; apply arr_slice_length').
    destruct (u8arr_split3 _ (dl_Ab L) _ (Z.to_nat (P1 + 4)) (Z.to_nat len) Gpend ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3).
    rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
    assert (LO1 : length (firstn (Z.to_nat (P1 + 4)) (av8 (tsb_lenA A1 P1 len) 65536)) = Z.to_nat (P1 + 4)) by (rewrite length_firstn, av8_length; lia).
    assert (LO3 : length (skipn (Z.to_nat (P1 + 4) + Z.to_nat len) (av8 (tsb_lenA A1 P1 len) 65536)) = (Z.to_nat 65536 - (Z.to_nat (P1 + 4) + Z.to_nat len))%nat)
      by (rewrite length_skipn, av8_length; reflexivity).
    clear Gpend.
    replace (P1 + 4 + dl_Ab L) with (dl_Ab L + (P1 + 4)) by lia.
    call (memcpy_Z (dl_Ab L + (P1 + 4)) (dl_Aw L + off) len).
    1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ zsep. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    pose proof (u8arr_join3z _ (dl_Ab L) _ _ _ (P1 + 4) len ltac:(lia) ltac:(lia) LO1 O1 PC O3) as Gpend.
    rewrite av8_blit' in Gpend by lia.
    pose proof (av8_zlength (arr_blit (tsb_lenA A1 P1 len) (P1 + 4) (ds_window s) off len) 65536 ltac:(lia)) as LPBf.
    clear O1 O3 PC POST SRC LSRC LO1 LO3.
    do 3 zstep. do 5 zstep. zstep. zstep.
    release_frame FR STK (bv_unsigned sp).
    apply evt_done. unfold tr_stored_block_post. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    rewrite tr_stored_block_eq by lia. unfold tsb_tail. cbv zeta. rewrite <- EA1, <- EP1.
    replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact K).
    replace (P1 + 1 + 1 + 1 + 1) with (P1 + 4) by lia.
    lazymatch type of Gwin with u8arr _ ?mc _ _ => fold (dwin mc L s) in Gwin end. tr_groups MUf WM.
    lazymatch type of GA with rw_cells _ ?mc _ _ =>
      assert (EMF : EM mc L s (arr_blit (tsb_lenA A1 P1 len) (P1 + 4) (ds_window s) off len) (P1 + 4 + len) (wz 0) (wz 0)) by close_EM GA GD Gpend end.
    destruct (EM_to_groups _ _ _ _ _ _ _ 0 0 EMF eq_refl eq_refl) as (HA & HD & HP).
    constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact HP| close_lens_with LENS ltac:(unfold upd4)| exact LAY].
Qed.
