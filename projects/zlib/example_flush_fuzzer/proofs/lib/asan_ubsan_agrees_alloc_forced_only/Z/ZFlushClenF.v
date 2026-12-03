(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate DeflateSafe ZApiInst ZApiInstC HarnessCompress DeflateTaintTop.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintCall ZTaintC.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5 RefDeflSafeI6 DeflateTaintBits.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require HarnessSmall.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require ZApiInstF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ---------- one deflate call over the buffer convention ---------- *)

Lemma zfc_len_firstn_skipn : forall (n k : Z) (l : list Z),
  Z.of_nat (length (zfirstn n (zskipn k l))) <= Z.of_nat (length l).
Proof.
  intros n k l. unfold zfirstn, zskipn. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma zd_deflate_facts : forall d x ain aout flush x' ai' ao' bs rc,
  zd_deflate d x ain aout flush = (x', ai', ao', bs, rc) ->
  dreach (dz_s x) -> zstrm_okP (dz_z x) -> 0 <= aout < 2 ^ 32 -> Z.of_nat (length d) < 2 ^ 32 -> bytes_okP d ->
  0 <= flush < 16 ->
  dreach (dz_s x') /\ zstrm_okP (dz_z x') /\ 0 <= Z.of_nat (length bs) <= aout /\ ao' = aout - Z.of_nat (length bs)
  /\ zs_total_out (dz_z x') = wrap64 (zs_total_out (dz_z x) + Z.of_nat (length bs)) /\ Forall (fun b => 0 <= b < 256) bs.
Proof.
  intros d x ain aout flush x' ai' ao' bs rc E Hr Hz Ha Hd Hb Hf.
  unfold zd_deflate in E.
  assert (WF : dcall_wf (zd_zcall d x ain aout)).
  { unfold dcall_wf, zd_zcall. cbn [zc_strm zc_avail_out zc_input].
    split; [exact Hz|]. split; [exact Ha|]. split.
    - pose proof (zfc_len_firstn_skipn ain (zs_total_in (dz_z x)) d). unfold ZIface.zlength. lia.
    - apply bytes_okP_zfirstn. apply bytes_okP_zskipn'. exact Hb. }
  pose proof (deflate_m_facts (dz_s x) (zd_zcall d x ain aout) flush Hr WF Hf) as F. cbv zeta in F.
  destruct (deflate_m (dz_s x) (zd_zcall d x ain aout) flush) as [s' zr] eqn:Em.
  cbn [snd] in F. destruct F as (F1 & F2 & F3 & F4 & F5).
  injection E as <- <- <- <- <-. cbn [dz_s dz_z].
  unfold ZIface.zlength in F2, F4.
  split; [exact (DR_deflate _ _ _ _ _ Hr WF Hf Em)|].
  split; [exact F1|]. split; [cbn in F2; lia|]. split; [unfold ZIface.zlength; reflexivity|].
  split; [rewrite F4; reflexivity | exact F5].
Qed.

(* ---------- the initial state: compress's deflateInit at level -1 ---------- *)

(* deflateInit at Z_DEFAULT_COMPRESSION (-1) is the level-6 init state, which ZTaintC's DCALL_initC shows reachable *)
Lemma zfc_dsC_m1 : dsC (-1) = dsC 6.
Proof. vm_compute. reflexivity. Qed.

Lemma zfc_dreach0 : dreach (dz_s (zdc_init (-1))).
Proof.
  cbn [zdc_init dz_s]. rewrite zfc_dsC_m1, (dsC_of 6 ltac:(lia)).
  destruct (DCALL_initC (fun _ => HarnessSmall.g0) (fun _ => HarnessSmall.g0) 6 ltac:(lia)) as (_ & _ & _ & R & _). exact R.
Qed.

Lemma zfc_z0 : zstrm_okP (dz_z (zdc_init (-1))) /\ zs_total_out (dz_z (zdc_init (-1))) = 0.
Proof.
  cbn [zdc_init dz_z]. split; [| vm_compute; reflexivity].
  unfold zstrm_okP. repeat split; vm_compute; first [reflexivity | discriminate].
Qed.

(* ---------- the 2-byte header of the first call ---------- *)

(* deflate_blocks at Z_FULL_FLUSH only adds output: run_compress_func by BFPOST's OUTLE, the block_done tail by
   bdone_facts (the stored block and CLEAR_HASH leave the stream alone) and DC_flush_pending's OUTLE *)
Lemma zfc_blocks_out_mono : forall c0 s0 h, C0OK' c0 -> ST c0 s0 h -> ds_pending h = 0 ->
  ds_status h <> FINISH_STATE -> cs_avail_in (ds_strm h) <> 0 ->
  (length (cs_out_rev (ds_strm h)) <= length (cs_out_rev (ds_strm (fst (deflate_blocks h 3)))))%nat.
Proof.
  intros c0 s0 h HC0 HS Hp Hst Hai.
  destruct (bf_call _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok)
              c0 s0 HC0 h 3 HS Hp Hst ltac:(lia)) as [_ POST].
  unfold deflate_blocks.
  replace (negb (cs_avail_in (ds_strm h) =? 0) || negb (ds_lookahead h =? 0) || (negb (3 =? Z_NO_FLUSH) && negb (ds_status h =? FINISH_STATE)))
    with true by (rewrite (proj2 (Z.eqb_neq _ _) Hai); reflexivity).
  destruct (run_compress_func h 3) as [s1 bst] eqn:ER.
  unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (D1 & K1 & O1 & Pbd & Pfin & Pfd).
  pose proof (OUTLE_len _ _ O1) as L1.
  destruct bst; cbn [block_state_eqb orb fst snd].
  - match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end;
      cbn [fst ds_strm set_last_flush set_status]; exact L1.
  - destruct (Pbd eq_refl) as (Hp1 & _ & Hma1).
    destruct (bdone_facts c0 s1 3 D1 Hp1 Hma1) as (B1 & _ & B3 & _).
    destruct (DC_flush_pending c0 (bdone_st s1 3) (c0'_ok _ HC0) B1) as (_ & _ & O2 & _).
    pose proof (OUTLE_len _ _ O2) as L2. rewrite B3 in L2.
    match goal with |- context [flush_pending ?X] => replace X with (bdone_st s1 3) by reflexivity end.
    (* the flushed state as a variable: kernel conversion of the cbn below never unfolds flush_pending *)
    revert L2. generalize (flush_pending (bdone_st s1 3)) as S3. intros S3 L2.
    destruct (cs_avail_out (ds_strm S3) =? 0); cbn [fst ds_strm set_last_flush]; lia.
  - match goal with |- context [if (?x =? 0) then _ else _] => destruct (x =? 0) end;
      cbn [fst ds_strm set_last_flush set_status]; exact L1.
  - cbn [fst ds_strm set_status]. exact L1.
Qed.

Lemma zfc_putShortMSB_strm : forall s b, ds_strm (putShortMSB s b) = ds_strm s.
Proof. intros s b. reflexivity. Qed.

Lemma zfc_putShortMSB_strstart : forall s b, ds_strstart (putShortMSB s b) = ds_strstart s.
Proof. intros s b. reflexivity. Qed.

(* the header step from INIT at strstart 0: 2 pending bytes, all flushed when avail_out >= 2 *)
Lemma zfc_hdr_out2 : forall s, ds_pending s = 0 -> ds_strstart s = 0 -> cs_out_rev (ds_strm s) = [] ->
  2 <= cs_avail_out (ds_strm s) < 2 ^ 32 ->
  (2 <= length (cs_out_rev (ds_strm (flush_pending (zhdr_st s)))))%nat.
Proof.
  intros s Hp Hss Hor Hao.
  assert (PZ : ds_pending (zhdr_st s) = 2 /\ ds_strm (zhdr_st s) = cset_adler (ds_strm s) adler32_init).
  { unfold zhdr_st. cbv zeta. rewrite zfc_putShortMSB_strstart, Hss. cbn [Z.eqb negb].
    split; [cbn [ds_pending set_status set_strm]; rewrite putShortMSB_pending, Hp; reflexivity|].
    cbn [ds_strm set_status set_strm]. rewrite zfc_putShortMSB_strm. reflexivity. }
  destruct PZ as (PZ & SZ).
  assert (AZ : cs_avail_out (ds_strm (zhdr_st s)) = cs_avail_out (ds_strm s)) by (rewrite SZ; reflexivity).
  assert (OZ : cs_out_rev (ds_strm (zhdr_st s)) = []) by (rewrite SZ; cbn; exact Hor).
  destruct (flush_pending_shape (zhdr_st s) ltac:(lia) ltac:(lia) ltac:(lia)) as (po & st & EF & _ & _ & _ & _ & ZL & _).
  pose proof (bi_flush_pending_le (zhdr_st s)) as BF.
  rewrite EF. cbn [ds_strm set_pending_out set_pending set_strm].
  rewrite OZ in ZL. unfold ZIface.zlength in ZL. cbn [length] in ZL.
  rewrite AZ in ZL. lia.
Qed.

(* the first deflate call from an INIT state (pending 0, strstart 0, zlib wrap) with Z_FULL_FLUSH, avail_in > 0 and
   avail_out >= 2: its output has at least the 2 header bytes *)
Lemma zfc_core_first_out2 : forall c0 s0,
  C0OK' c0 -> ds_strm s0 = c0 -> DC c0 s0 ->
  ds_status s0 = INIT_STATE -> ds_pending s0 = 0 -> ds_strstart s0 = 0 -> ds_wrap s0 = 1 ->
  cs_avail_in c0 <> 0 -> 2 <= cs_avail_out c0 < 2 ^ 32 -> cs_out_rev c0 = [] ->
  (2 <= length (cs_out_rev (ds_strm (fst (deflate_core s0 3)))))%nat.
Proof.
  intros c0 s0 HC0 Hs0 HDC Hst Hp Hss Hw Hai Hao Hor.
  pose proof HDC as [[D0 X0] V0].
  assert (HS0 : ST c0 s0 s0) by (split; [exact HDC | reflexivity]).
  set (s1 := set_last_flush s0 3).
  assert (HS1 : ST c0 s0 s1) by (apply ST_set_last_flush; [exact HS0 | lia]).
  assert (St1 : ds_status s1 = INIT_STATE) by exact Hst.
  assert (P1 : ds_pending s1 = 0) by exact Hp.
  assert (Ss1 : ds_strstart s1 = 0) by exact Hss.
  assert (W1 : ds_wrap s1 = 1) by exact Hw.
  assert (Sm1 : ds_strm s1 = c0) by exact Hs0.
  destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s1 HS1 P1 St1) as (_ & HSh & Sth & _ & AIh & _ & _).
  pose proof (zfc_hdr_out2 s1 P1 Ss1 ltac:(rewrite Sm1; exact Hor) ltac:(rewrite Sm1; exact Hao)) as Lh.
  set (h := flush_pending (zhdr_st s1)) in *.
  unfold deflate_core.
  replace (deflateStateCheck s0 || (Z_BLOCK <? 3) || (3 <? 0)) with false
    by (unfold deflateStateCheck; rewrite Hst; reflexivity).
  replace ((ds_status s0 =? FINISH_STATE) && negb (3 =? Z_FINISH)) with false by (rewrite Hst; reflexivity).
  replace (cs_avail_out (ds_strm s0) =? 0) with false by (rewrite Hs0; symmetry; apply Z.eqb_neq; lia).
  cbv iota beta zeta. change (set_last_flush s0 3) with s1.
  replace (negb (ds_pending s1 =? 0)) with false by (rewrite P1; reflexivity).
  replace ((cs_avail_in (ds_strm s1) =? 0) && (RANK 3 <=? RANK (ds_last_flush s0)) && negb (3 =? Z_FINISH)) with false
    by (rewrite Sm1, (proj2 (Z.eqb_neq _ _) Hai); reflexivity).
  cbv iota beta zeta.
  replace ((ds_status s1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s1) =? 0)) with false by (rewrite St1; reflexivity).
  replace ((ds_status s1 =? INIT_STATE) && (ds_wrap s1 =? 0)) with false by (rewrite St1, W1; reflexivity).
  cbv iota beta zeta.
  replace (ds_status s1 =? INIT_STATE) with true by (rewrite St1; reflexivity).
  cbv iota beta zeta.
  rewrite deflate_zlib_header_eq. cbv zeta. change (flush_pending (zhdr_st s1)) with h.
  (* each case in its own abstract: the kernel check of the whole term at Qed stalls without it (measured; each
     abstracted case checks in seconds) *)
  destruct (negb (ds_pending h =? 0)) eqn:EP; cbv iota beta zeta.
  - abstract (cbn [fst]; exact Lh).
  - abstract (assert (Ph : ds_pending h = 0) by (destruct (Z.eqb_spec (ds_pending h) 0); [assumption | discriminate EP]);
    replace (ds_status h =? GZIP_STATE) with false by (rewrite Sth; reflexivity);
    cbv iota beta zeta;
    pose proof (zfc_blocks_out_mono c0 s0 h HC0 HSh Ph ltac:(rewrite Sth; unfold BUSY_STATE, FINISH_STATE; lia)
                  ltac:(rewrite AIh, Sm1; exact Hai)) as M;
    destruct (deflate_blocks h 3) as [F r] eqn:EB; cbn [fst] in M;
    destruct r as [rc|]; [cbn [fst]; lia|];
    replace (negb (3 =? Z_FINISH)) with true by reflexivity; cbn [fst]; lia).
Qed.

(* zd_deflate's output is the deflate_core output of the call's stream, for any stream x.  Proved over a variable x:
   destructing deflate_core of the concrete initial stream (zdc_init (-1)) in place made first_call_out2's Qed kernel
   check stall (measured by cut probes: the prefix through that destruct did not check in 180 s, the prefix before it
   checked in 12 s). *)
Lemma zfc_zd_deflate_out : forall d x ain aout fl x' ai' ao' bs rc,
  zd_deflate d x ain aout fl = (x', ai', ao', bs, rc) ->
  bs = cs_output (ds_strm (fst (deflate_core (set_strm (dz_s x) (cstrm_of_call (zd_zcall d x ain aout))) fl))).
Proof.
  intros d x ain aout fl x' ai' ao' bs rc E.
  unfold zd_deflate, deflate_m in E. cbv zeta in E.
  destruct (deflate_core (set_strm (dz_s x) (cstrm_of_call (zd_zcall d x ain aout))) fl) as [sF rcF] eqn:EC.
  injection E as _ _ _ Ebs _. rewrite <- Ebs. reflexivity.
Qed.

(* flush = 3 is Z_FULL_FLUSH (Spec/ZApiF's and the model's) *)
Lemma first_call_out2 : forall d cl x' ai' ao' bs rc,
  zd_deflate d (zdc_init (-1)) 3 cl 3 = (x', ai', ao', bs, rc) ->
  100 <= cl < 2 ^ 32 -> 3 <= Z.of_nat (length d) < 2 ^ 32 -> bytes_okP d ->
  2 <= Z.of_nat (length bs).
Proof.
  intros d cl x' ai' ao' bs rc E Hcl Hd Hb.
  apply zfc_zd_deflate_out in E. subst bs.
  destruct zfc_z0 as (Z0 & T0).
  assert (TI0 : zs_total_in (dz_z (zdc_init (-1))) = 0) by (abstract (vm_compute; reflexivity)).
  set (zc := zd_zcall d (zdc_init (-1)) 3 cl).
  assert (WF : dcall_wf zc).
  { abstract (unfold dcall_wf, zc, zd_zcall; cbn [zc_strm zc_avail_out zc_input];
    split; [exact Z0|]; split; [lia|]; split;
    [ pose proof (zfc_len_firstn_skipn 3 (zs_total_in (dz_z (zdc_init (-1)))) d); unfold ZIface.zlength; lia
    | apply bytes_okP_zfirstn; apply bytes_okP_zskipn'; exact Hb ]). }
  set (c0 := cstrm_of_call zc). set (s0 := set_strm (dz_s (zdc_init (-1))) c0).
  assert (AI0 : cs_avail_in c0 = 3).
  { abstract (unfold c0, zc, cstrm_of_call, zd_zcall; cbn [cs_avail_in zc_input]; rewrite TI0;
    unfold ZIface.zlength, zfirstn, zskipn; rewrite length_firstn, length_skipn; lia). }
  (* the premises of zfc_core_first_out2 one by one, each in its own abstract (kernel cost kept per premise) *)
  assert (A0 : ds_strm s0 = c0) by (abstract reflexivity).
  assert (A1 : DC c0 s0) by (abstract (split; [apply DD_set_strm; apply dreach_DD; exact zfc_dreach0 | apply SV_entry; exact WF])).
  assert (A2 : ds_status s0 = INIT_STATE) by (abstract (vm_compute; reflexivity)).
  assert (A3 : ds_pending s0 = 0) by (abstract (vm_compute; reflexivity)).
  assert (A4 : ds_strstart s0 = 0) by (abstract (vm_compute; reflexivity)).
  assert (A5 : ds_wrap s0 = 1) by (abstract (vm_compute; reflexivity)).
  assert (A6 : cs_avail_in c0 <> 0) by (abstract (rewrite AI0; lia)).
  assert (A7 : 2 <= cs_avail_out c0 < 2 ^ 32) by (abstract (unfold c0, zc; cbn; lia)).
  assert (A8 : cs_out_rev c0 = []) by (abstract reflexivity).
  pose proof (zfc_core_first_out2 c0 s0 (C0OK'_of_call zc WF) A0 A1 A2 A3 A4 A5 A6 A7 A8) as L.
  clearbody s0 c0 zc.
  abstract (unfold cs_output; rewrite rev_append_rev, app_nil_r, length_rev; lia).
Qed.

(* ---------- the harness side: Spec's names from here on (Z_OK, Z_FINISH, zlength, zrepeat are Spec's) ---------- *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZHarness ZApiC ZApiF ZHarnessF ZHarnessFok ZInstF.

(* ---------- the compr buffer ---------- *)

Lemma zfc_upd_nat_bytes : forall l i v, Forall (fun b => 0 <= b < 256) l -> 0 <= v < 256 ->
  Forall (fun b => 0 <= b < 256) (upd_nat l i v).
Proof.
  induction l as [|h t IH]; intros [|i] v H Hv; cbn; auto.
  - inversion H; subst. constructor; assumption.
  - inversion H; subst. constructor; [assumption | apply IH; assumption].
Qed.

Lemma zfc_zstore_bytes : forall bs buf o, Forall (fun b => 0 <= b < 256) buf -> Forall (fun b => 0 <= b < 256) bs ->
  Forall (fun b => 0 <= b < 256) (zstore buf o bs).
Proof.
  induction bs as [|b bs IH]; intros buf o Hbuf Hbs; cbn; [exact Hbuf|].
  inversion Hbs; subst. apply IH; [| assumption].
  unfold zupd. destruct (o <? 0); [exact Hbuf | apply zfc_upd_nat_bytes; assumption].
Qed.

Lemma zfc_zrepeat_bytes : forall n, Forall (fun b => 0 <= b < 256) (zrepeat 0 n).
Proof.
  intros n. unfold zrepeat. induction (Z.to_nat n) as [|k IH]; cbn; constructor; [lia | exact IH].
Qed.

Lemma zfc_zrepeat_len : forall n, 0 <= n -> Prelim.zlength (zrepeat 0 n) = n.
Proof. intros n Hn. unfold Prelim.zlength, zrepeat. rewrite repeat_length. lia. Qed.

(* ---------- compressBound on the harness's sizes ---------- *)

Lemma zfc_bound : forall n, 0 <= n <= ZF_MAX -> 0 <= compressBound_m n <= 2 * n + 100.
Proof.
  intros n Hn. unfold compressBound_m, sat_bound64, ZF_MAX in *.
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (A1 : n / 2 ^ 12 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (A2 : n / 2 ^ 14 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (A3 : n / 2 ^ 25 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (A4 : 0 <= n / 2 ^ 12) by (apply Z.div_pos; lia).
  assert (A5 : 0 <= n / 2 ^ 14) by (apply Z.div_pos; lia).
  assert (A6 : 0 <= n / 2 ^ 25) by (apply Z.div_pos; lia).
  assert (A7 : n / 2 ^ 12 <= 256) by (apply Z.div_le_upper_bound; lia).
  assert (A8 : n / 2 ^ 14 <= 64) by (apply Z.div_le_upper_bound; lia).
  assert (A9 : n / 2 ^ 25 = 0) by (apply Z.div_small; lia).
  unfold wrap64. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
  destruct (Z.ltb_spec (n + n / 2 ^ 12 + n / 2 ^ 14 + n / 2 ^ 25 + 13) n); lia.
Qed.

(* ---------- the theorem ---------- *)

Theorem zf_clen_ok_inst : zf_clen_ok the_zapiF.
Proof.
  unfold zf_clen_ok. intros d Hn Hb. cbv zeta.
  unfold test_flush_pure, CLENF, the_zapiF, ZApiInstF.zinstF.
  cbn [zf_bound df_init df_deflate df_total_out df_end]. cbv beta.
  assert (Hd : Z.of_nat (length d) < 2 ^ 32) by (unfold Prelim.zlength, ZF_MAX in Hn; lia).
  assert (Hd3 : 3 <= Z.of_nat (length d)) by (unfold Prelim.zlength, ZF_MIN in Hn; lia).
  assert (Hcl : 100 <= 100 + 2 * compressBound_m (Prelim.zlength d) < 2 ^ 32)
    by (pose proof (zfc_bound (Prelim.zlength d)) as BB; unfold ZF_MIN, ZF_MAX in *; specialize (BB ltac:(lia)); lia).
  set (n := Prelim.zlength d) in *. set (cl := 100 + 2 * compressBound_m n) in *.
  pose proof zfc_dreach0 as R0. destruct zfc_z0 as (Z0 & T0).
  destruct (zd_deflate d (zdc_init (-1)) 3 cl Z_FULL_FLUSH) as [[[[x1 ai1] ao1] bs1] rc1] eqn:E1. cbv beta iota.
  pose proof (first_call_out2 d cl x1 ai1 ao1 bs1 rc1 E1 Hcl ltac:(lia) Hb) as L1.
  destruct (zd_deflate_facts _ _ _ _ _ _ _ _ _ _ E1 R0 Z0 ltac:(lia) Hd Hb ltac:(unfold Z_FULL_FLUSH; lia))
    as (R1 & Z1 & B1 & A1 & T1 & Y1).
  rewrite T0 in T1.
  assert (W1 : zs_total_out (dz_z x1) = Z.of_nat (length bs1)).
  { rewrite T1. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    rewrite Z.mod_small by lia. lia. }
  set (buf1 := zstore (zrepeat 0 cl) (zs_total_out (dz_z (zdc_init (-1)))) bs1).
  assert (LB1 : Prelim.zlength buf1 = cl) by (subst buf1; rewrite zstore_length; apply zfc_zrepeat_len; lia).
  assert (YB1 : Forall (fun b => 0 <= b < 256) buf1) by (apply zfc_zstore_bytes; [apply zfc_zrepeat_bytes | exact Y1]).
  destruct (negb (rc1 =? Z_OK)); cbv beta iota.
  { split; [lia|]. split; [exact LB1 | exact YB1]. }
  set (buf1' := zstore buf1 3 [(znth buf1 3 + 1) mod 256]).
  assert (LB1' : Prelim.zlength buf1' = cl) by (subst buf1'; rewrite zstore_length; exact LB1).
  assert (YB1' : Forall (fun b => 0 <= b < 256) buf1').
  { apply zfc_zstore_bytes; [exact YB1|]. constructor; [apply Z.mod_pos_bound; lia | constructor]. }
  destruct (zd_deflate d x1 (n - 3) ao1 Z_FINISH) as [[[[x2 ai2] ao2] bs2] rc2] eqn:E2. cbv beta iota.
  destruct (zd_deflate_facts _ _ _ _ _ _ _ _ _ _ E2 R1 Z1 ltac:(lia) Hd Hb ltac:(unfold Z_FINISH; lia))
    as (R2 & Z2 & B2 & A2 & T2 & Y2).
  assert (W2 : zs_total_out (dz_z x2) = Z.of_nat (length bs1) + Z.of_nat (length bs2)).
  { rewrite T2, W1. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    rewrite Z.mod_small by lia. lia. }
  set (buf2 := zstore buf1' (zs_total_out (dz_z x1)) bs2).
  assert (LB2 : Prelim.zlength buf2 = cl) by (subst buf2; rewrite zstore_length; exact LB1').
  assert (YB2 : Forall (fun b => 0 <= b < 256) buf2) by (apply zfc_zstore_bytes; [exact YB1' | exact Y2]).
  destruct (negb (rc2 =? Z_STREAM_END) && negb (rc2 =? Z_OK)); cbv beta iota.
  { split; [lia|]. split; [exact LB2 | exact YB2]. }
  match goal with |- context [if negb (?e =? Z_OK) then _ else _] => destruct (negb (e =? Z_OK)) end; cbv beta iota.
  { split; [lia|]. split; [exact LB2 | exact YB2]. }
  rewrite W2. split; [lia|]. split; [exact LB2 | exact YB2].
Qed.
