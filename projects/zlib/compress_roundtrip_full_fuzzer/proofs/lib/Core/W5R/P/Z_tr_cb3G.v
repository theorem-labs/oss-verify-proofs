(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_cb3G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_cb3.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 0ab56c22fd6d54ccb23fd59abae7a5ac *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb2G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.CompressModel
  ubsan_halts.Z.RefCompressBlk1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition bytG (a : arr) : Prop := forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256.

Lemma byt_setG : forall a i v, bytG a -> 0 <= v < 256 -> bytG (arr_set a i v).
Proof.
  intros a i v H Hv j Hj. rewrite arr_len_set in Hj. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [exact Hv| apply H; exact Hj].
Qed.
Lemma wrap8_rangeG : forall z, 0 <= wrap8 z < 256.
Proof. intros. rewrite wrap8_mod. apply Z.mod_pos_bound. lia. Qed.
Lemma byt_sbFG : forall PB PD BB BV V l, bytG PB -> bytG (sbF_PB PB PD BB BV V l).
Proof. intros. unfold sbF_PB. destruct (16 - l <? BV); [|assumption]. apply byt_setG; [apply byt_setG; [assumption|]|]; apply wrap8_rangeG. Qed.

Lemma sbF_BV_rangeG : forall BV l, 0 <= BV <= 16 -> 0 <= l <= 16 -> 0 <= sbF_BV BV l <= 16.
Proof. intros BV l H1 H2. unfold sbF_BV. destruct (Z.ltb_spec (16 - l) BV); lia. Qed.
Lemma sbF_PD_rangeG : forall PD BV l, 0 <= PD -> PD <= sbF_PD PD BV l <= PD + 2.
Proof. intros PD BV l H. unfold sbF_PD. destruct (16 - l <? BV); lia. Qed.
Lemma sbF_PB_lenG : forall PB PD BB BV V l, arr_len (sbF_PB PB PD BB BV V l) = arr_len PB.
Proof. intros. unfold sbF_PB. destruct (16 - l <? BV); rewrite ?arr_len_set; reflexivity. Qed.

Lemma upd4_sym_buf_getG : forall s PB PD BB BV i, sym_buf_get (upd4 s PB PD BB BV) i = arr_get PB (ds_lit_bufsize s + i).
Proof. reflexivity. Qed.
Lemma upd4_sym_nextG : forall s PB PD BB BV, ds_sym_next (upd4 s PB PD BB BV) = ds_sym_next s.
Proof. reflexivity. Qed.
Lemma upd4_lit_bufsizeG : forall s PB PD BB BV, ds_lit_bufsize (upd4 s PB PD BB BV) = ds_lit_bufsize s.
Proof. reflexivity. Qed.

Lemma land255_smallG : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x H. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma lor_shl8_addG : forall a b, 0 <= a < 256 -> 0 <= b < 256 -> Z.lor (Z.shiftl b 8) a = a + Z.shiftl b 8.
Proof.
  intros a b Ha Hb. rewrite Z.add_comm. symmetry. apply Z.add_nocarry_lor.
  apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0, Z.shiftl_spec by lia.
  destruct (Z.ltb_spec n 8).
  - rewrite (Z.testbit_neg_r b (n - 8)) by lia. reflexivity.
  - rewrite (Z.bits_above_log2 a n); [apply andb_false_r| lia|].
    destruct (Z.eq_dec a 0) as [->|NE]; [cbn; lia|]. apply Z.log2_lt_pow2; [lia|]. eapply Z.lt_le_trans; [apply Ha|]. apply (Z.pow_le_mono_r 2 8 n); lia.
Qed.

Definition cb_S6_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 a0 a1 a2 a3 a4 a5 a6 a7 wbb m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x434)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma cb_S6G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get lfc 256 -> l = arr_get ldl 256 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 < LT -> LT + 4 * 286 < 2^63 ->
  0 <= V < 65536 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (cb_S6_postG L WS HS LB s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l)
                        ra sp gp tp t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz BV) t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz LT) a2 (wz (dl_As L + 5888)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz BV) t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s_compress_block + 0x3b8)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDL RLT1 RLT2 RV Rl RBV RPD ROOM.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI 256 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  clear EV El.
  zs2. rewrite (zx16_small l) by lia. zs2. rewrite (zx16_small V) by lia.
  zs2. zs2. zs2. zs2. zs2.
  sb_or w LO BB (rewrite lo16_sx16; exact HBB).
  zs2. zstep. br_cases K.
  -
    zs2. zs2.
    apply evt_done. unfold cb_S6_postG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact LO].
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. zs2. zs2. reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cb_S6_postG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Lemma sub_fp_reflG : forall W, sub_fp W W.
Proof. intros W x H. exact H. Qed.

Lemma sbs_ok_cons_flatG : forall P s PB PD BB BV v l r, sbs_ok P (upd4 s PB PD BB BV) ((v, l) :: r) ->
  0 <= l <= 16 /\ (16 - l < BV -> PD + 2 <= P) /\ sbs_ok P (upd4 s (sbF_PB PB PD BB BV v l) (sbF_PD PD BV l) (sbF_BB BB BV v l) (sbF_BV BV l)) r.
Proof.
  intros P s PB PD BB BV v l r H. cbn [sbs_ok] in H. destruct H as (H1 & H2 & H3). rewrite send_bits_sbF in H3.
  unfold sb_room, Buf_size in H2. rewrite upd4_bi_valid, upd4_pending in H2. auto.
Qed.
Lemma sbs_run_cons_flatG : forall s PB PD BB BV v l r,
  sbs_run (upd4 s PB PD BB BV) ((v, l) :: r) = sbs_run (upd4 s (sbF_PB PB PD BB BV v l) (sbF_PD PD BV l) (sbF_BB BB BV v l) (sbF_BV BV l)) r.
Proof. intros. cbn [sbs_run]. rewrite send_bits_sbF. reflexivity. Qed.

Definition dist_callsG (dfc ddl : arr) (dist : Z) : list (Z * Z) :=
  let dcode := d_code (dist - 1) in
  [(arr_get dfc dcode, arr_get ddl dcode)]
  ++ (if negb (arr_get extra_dbits_a dcode =? 0) then [(wrap32 (dist - 1 - arr_get base_dist_a dcode), arr_get extra_dbits_a dcode)] else []).

Definition cb_dist_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (dfc ddl : arr) (LT DT sx dist : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s0 s1 s2 s3 s4 s5 t4 t5 t6 wbb PB' PD' BB' BV' m',
    ms' = MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz BV') t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x60)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ sbs_run (upd4 s PB PD BB BV) (dist_callsG dfc ddl dist) = upd4 s PB' PD' BB' BV'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ bytG PB'.

Lemma wrap32_smallG : forall z, 0 <= z < 2^32 -> wrap32 z = z.
Proof. intros z H. rewrite wrap32_mod. apply Z.mod_small. exact H. Qed.

Lemma cb_dist_partG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (dfc ddl : arr) (LT DT sx dist : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> bv_unsigned w mod 2^16 = BB mod 2^16 ->
  mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m DT dfc ddl 30 -> 1 <= dist <= 32768 -> 0 < DT -> DT + 4 * 30 < 2^63 ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD -> bytG PB ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (dist_callsG dfc ddl dist) ->
  evt psegs (cb_dist_postG L WS HS LB s dfc ddl LT DT sx dist PB PD BB BV ra sp gp tp s6 s7 s8 s9 s10 s11 F fc m)
      (MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz dist) w (wz BV) t6) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x26c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB HW MI LAY RDD Rdist RDT1 RDT2 RDf RBV RPD BYT HSB.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold dist_callsG in HSB. cbv zeta in HSB.
  remember (d_code (dist - 1)) as dcode eqn:Edc.
  pose proof (dist_base_le (dist - 1) ltac:(lia)) as (Rdc & RVlo). rewrite <- Edc in Rdc, RVlo.
  pose proof (extra_dbits_facts dcode Rdc) as (Rex & Rbase & EXB).
  cbn [app] in HSB. apply sbs_ok_cons_flatG in HSB. destruct HSB as (Rl & ROOM & HSB2).
  call (cb_S4G L WS HS LB s dfc ddl LT DT sx dist dcode (arr_get dfc dcode) (arr_get ddl dcode) PB PD BB BV wbb w).
  1:{ exact Edc. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact LAY. }
  1:{ exact RDD. } 1:{ exact Rdist. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ apply RDf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
  set (V1 := arr_get dfc dcode) in *. set (l1 := arr_get ddl dcode) in *.
  pose proof (sbF_BV_rangeG BV l1 RBV Rl) as RBV1. pose proof (sbF_PD_rangeG PD BV l1 RPD) as RPD1. pose proof (byt_sbFG PB PD BB BV V1 l1 BYT) as BYT1.
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X4]|[-> X4]] end.
  -
    apply evt_done. unfold cb_dist_postG. do 15 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|].
    split. { unfold dist_callsG. cbv zeta. rewrite <- Edc. rewrite EXB. rewrite (proj2 (Z.leb_gt _ _)) by lia. cbn [app]. rewrite sbs_run_cons_flatG. reflexivity. }
    split; [exact RBV1|]. split; [lia| exact BYT1].
  -
    rewrite EXB, (proj2 (Z.leb_le _ _)) in HSB2 by lia. rewrite wrap32_smallG in HSB2 by lia.
    apply sbs_ok_cons_flatG in HSB2. destruct HSB2 as (Rl2 & ROOM2 & _).
    match goal with H : EMG LB ?mm _ _ _ _ ?wb _, HB : bv_unsigned ?wb mod _ = _, HWr : bv_unsigned ?wr mod _ = _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (cb_S5G L WS HS LB s LT DT sx dist dcode (dist - 1 - arr_get base_dist_a dcode) (arr_get extra_dbits_a dcode) _ _ _ _ wb wr);
      [exact Edc| reflexivity| reflexivity| exact H| exact HB| exact HWr| eassumption| exact LAY| exact Rdist| exact RBV1| lia| exact ROOM2|]
    end.
    apply evt_done. unfold cb_dist_postG. do 15 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|].
    split. { unfold dist_callsG. cbv zeta. rewrite <- Edc. rewrite EXB. rewrite (proj2 (Z.leb_le _ _)) by lia. cbn [app]. rewrite wrap32_smallG by lia.
             rewrite !sbs_run_cons_flatG. reflexivity. }
    split; [apply sbF_BV_rangeG; assumption|]. split; [|apply byt_sbFG; exact BYT1].
    match goal with |- 0 <= sbF_PD ?p ?b ?l => pose proof (sbF_PD_rangeG p b l ltac:(lia)); lia end.
Qed.

Lemma sym_calls_litG : forall X lfc ldl dfc ddl sx, sym_dist X sx = 0 ->
  sym_calls X lfc ldl dfc ddl sx = [(arr_get lfc (sym_lc X sx), arr_get ldl (sym_lc X sx))].
Proof. intros X lfc ldl dfc ddl sx Hd. unfold sym_calls. cbv zeta. rewrite (proj2 (Z.eqb_eq _ _) Hd). reflexivity. Qed.

Lemma sym_calls_matchG : forall X lfc ldl dfc ddl sx, sym_dist X sx <> 0 -> 0 <= sym_lc X sx < 256 ->
  sym_calls X lfc ldl dfc ddl sx =
  (arr_get lfc (arr_get length_code_a (sym_lc X sx) + 257), arr_get ldl (arr_get length_code_a (sym_lc X sx) + 257))
  :: (if (8 <=? arr_get length_code_a (sym_lc X sx)) && (arr_get length_code_a (sym_lc X sx) <=? 27)
      then [(sym_lc X sx - arr_get base_length_a (arr_get length_code_a (sym_lc X sx)), arr_get extra_lbits_a (arr_get length_code_a (sym_lc X sx)))] else [])
     ++ dist_callsG dfc ddl (sym_dist X sx).
Proof.
  intros X lfc ldl dfc ddl sx Hd Hlc. unfold sym_calls, dist_callsG. cbv zeta. rewrite (proj2 (Z.eqb_neq _ _) Hd).
  destruct (extra_lbits_facts _ (length_code_range _ Hlc)) as (_ & _ & E). rewrite E.
  replace (arr_get length_code_a (sym_lc X sx) + LITERALS + 1) with (arr_get length_code_a (sym_lc X sx) + 257) by (unfold LITERALS; lia).
  reflexivity.
Qed.

Definition cb_body_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s0 s1 s2 s3 s4 s5 t4 t5 t6 wbb PB' PD' BB' BV' m',
    ms' = MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz BV') t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x60)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ sbs_run (upd4 s PB PD BB BV) (sym_calls (upd4 s PB PD BB BV) lfc ldl dfc ddl sx) = upd4 s PB' PD' BB' BV'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ bytG PB'.

Lemma cb_bodyG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> ct_readable (WemG L LB) m DT dfc ddl 30 ->
  0 < LT -> LT + 4 * 286 < 2^63 -> 0 < DT -> DT + 4 * 30 < 2^63 ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 65536) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD -> bytG PB -> 0 <= ds_lit_bufsize s -> sx < 2^31 ->
  sym_ok (4 * LB) (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ->
  evt psegs (cb_body_postG L WS HS LB s lfc ldl dfc ddl LT DT sx PB PD BB BV ra sp gp tp s6 s7 s8 s9 s10 s11 F fc m)
      (MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x6c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB MI LAY RDL RDD RLT1 RLT2 RDT1 RDT2 RLf RDf RBV RPD BYT Rlb Rsx (Hsx & Hlb & Hdist & HSB). unfold cbRG.
  rewrite upd4_lit_bufsizeG in Hlb.
  pose proof EMH as (_ & _ & _ & LNPB).
  set (lb := ds_lit_bufsize s) in *.
  remember (arr_get PB (lb + sx)) as b0 eqn:Eb0. remember (arr_get PB (lb + (sx + 1))) as b1 eqn:Eb1. remember (arr_get PB (lb + (sx + 1 + 1))) as lc eqn:Elc.
  assert (Rb0 : 0 <= b0 < 256) by (rewrite Eb0; apply BYT; lia).
  assert (Rb1 : 0 <= b1 < 256) by (rewrite Eb1; apply BYT; lia).
  assert (Rlc : 0 <= lc < 256) by (rewrite Elc; apply BYT; lia).
  assert (Edist : sym_dist (upd4 s PB PD BB BV) sx = b0 + Z.shiftl b1 8).
  { unfold sym_dist, sym_d0, sym_d1. rewrite !upd4_sym_buf_getG. fold lb. rewrite <- Eb0, <- Eb1, !land255_smallG by lia. reflexivity. }
  assert (Elc' : sym_lc (upd4 s PB PD BB BV) sx = lc) by (unfold sym_lc; rewrite upd4_sym_buf_getG; fold lb; rewrite <- Elc; reflexivity).
  assert (Rsh : 0 <= Z.shiftl b1 8 <= 65280) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  rewrite Edist in Hdist.
  set (dist := b0 + Z.shiftl b1 8) in *.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY.

  pose proof EMH as EMH'. open_EMG EMH'.
  pose proof (u8arr_read psegs m (dl_Ab L) (av8 PB (4 * LB)) (lb + sx) _ (wa (dl_Ab L + (lb + sx))) Gpend (av8_nth PB (4 * LB) (lb + sx) ltac:(lia)) ltac:(lia) eq_refl) as RD0.
  pose proof (u8arr_read psegs m (dl_Ab L) (av8 PB (4 * LB)) (lb + (sx + 1)) _ (wa (dl_Ab L + (lb + (sx + 1)))) Gpend (av8_nth PB (4 * LB) (lb + (sx + 1)) ltac:(lia)) ltac:(lia) eq_refl) as RD1.
  pose proof (u8arr_read psegs m (dl_Ab L) (av8 PB (4 * LB)) (lb + (sx + 1 + 1)) _ (wa (dl_Ab L + (lb + (sx + 1 + 1)))) Gpend (av8_nth PB (4 * LB) (lb + (sx + 1 + 1)) ltac:(lia)) ltac:(lia) eq_refl) as RD2.
  rewrite <- Eb0 in RD0. rewrite <- Eb1 in RD1. rewrite <- Elc in RD2.
  do 10 zs2. rewrite ?Z.mod_small by lia.
  zsb. rewrite (bv8_small b0) by lia. zsb. rewrite (bv8_small b1) by lia.
  zs2. rewrite ?Z.mod_small by lia. zs2. zsb. rewrite (bv8_small lc) by lia.
  zs2. zs2. rewrite (lor_shl8_addG b0 b1) by lia. fold dist.
  clear GA GD Gpend RD0 RD1 RD2 LPB LNP.
  assert (Rdist : 0 <= dist < 65536) by (unfold dist; lia).
  zstep. br_cases K.
  -
    assert (SC := sym_calls_litG (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ltac:(rewrite Edist; exact K)). rewrite Elc' in SC.
    rewrite SC in HSB. apply sbs_ok_cons_flatG in HSB. destruct HSB as (Rl & ROOM & _).
    call (cb_S1G L WS HS LB s lfc ldl LT DT sx lc PB PD BB BV wbb).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ assumption. } 1:{ exact RDL. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
    apply evt_done. unfold cb_body_postG. do 15 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|].
    split. { rewrite SC. rewrite sbs_run_cons_flatG. reflexivity. }
    split; [apply sbF_BV_rangeG; assumption|]. split; [pose proof (sbF_PD_rangeG PD BV (arr_get ldl lc) RPD); lia| apply byt_sbFG; exact BYT].
  -
    assert (SC := sym_calls_matchG (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ltac:(rewrite Edist; exact K) ltac:(rewrite Elc'; exact Rlc)).
    rewrite Edist, Elc' in SC. fold dist in SC.
    pose proof HSB as HSB'. rewrite SC in HSB'. clear HSB.
    remember (arr_get length_code_a lc) as code eqn:Ecode.
    pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
    apply sbs_ok_cons_flatG in HSB'. destruct HSB' as (Rl & ROOM & HSB2).
    call (cb_S2G L WS HS LB s lfc ldl LT DT sx lc dist code (arr_get lfc (code + 257)) (arr_get ldl (code + 257)) PB PD BB BV wbb).
    1:{ exact Ecode. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ assumption. } 1:{ exact RDL. }
    1:{ exact Rlc. } 1:{ lia. } 1:{ lia. } 1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
    set (V1 := arr_get lfc (code + 257)) in *. set (l1 := arr_get ldl (code + 257)) in *.
    pose proof (sbF_BV_rangeG BV l1 RBV Rl) as RBV1. pose proof (sbF_PD_rangeG PD BV l1 RPD) as RPD1. pose proof (byt_sbFG PB PD BB BV V1 l1 BYT) as BYT1.
    assert (Rd2 : 1 <= dist <= 32768) by lia.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X2]|[-> X2]] end.
    +
      rewrite (proj2 (andb_true_iff _ _)) in HSB2 by (rewrite !Z.leb_le; lia). cbn [app] in HSB2.
      apply sbs_ok_cons_flatG in HSB2. destruct HSB2 as (Rl2 & ROOM2 & HSB3).
      match goal with H : EMG LB ?mm _ _ _ _ ?wb _, HB : bv_unsigned ?wb mod _ = _, HWr : bv_unsigned ?wr mod _ = _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (cb_S3G L WS HS LB s LT DT sx lc dist code (lc - arr_get base_length_a code) (arr_get extra_lbits_a code) _ _ _ _ wb wr);
        [exact Ecode| reflexivity| reflexivity| exact H| exact HB| exact HWr| eassumption| assumption| exact Rlc| exact RBV1| lia| exact ROOM2|]
      end.
      set (V2 := lc - arr_get base_length_a code) in *. set (l2 := arr_get extra_lbits_a code) in *.
      call (cb_dist_partG L WS HS LB s dfc ddl LT DT sx dist).
      1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ assumption. }
      1:{ eapply ct_readable_rebase; [exact RDD| exact MU| exact WM| apply sub_fp_reflG]. } 1:{ exact Rd2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact RDf. }
      1:{ apply sbF_BV_rangeG; assumption. } 1:{ pose proof (sbF_PD_rangeG (sbF_PD PD BV l1) (sbF_BV BV l1) l2 ltac:(lia)); lia. } 1:{ apply byt_sbFG; exact BYT1. } 1:{ exact HSB3. }
      apply evt_done. unfold cb_body_postG. do 15 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|].
      split. { rewrite SC. rewrite (proj2 (andb_true_iff _ _)) by (rewrite !Z.leb_le; lia). cbn [app]. rewrite !sbs_run_cons_flatG. eassumption. }
      split; [assumption|]. split; assumption.
    +
      rewrite (proj2 (andb_false_iff _ _)) in HSB2 by (rewrite !Z.leb_gt; lia). cbn [app] in HSB2.
      call (cb_dist_partG L WS HS LB s dfc ddl LT DT sx dist).
      1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ eassumption. } 1:{ assumption. }
      1:{ eapply ct_readable_rebase; [exact RDD| exact MU| exact WM| apply sub_fp_reflG]. } 1:{ exact Rd2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact RDf. }
      1:{ exact RBV1. } 1:{ lia. } 1:{ exact BYT1. } 1:{ exact HSB2. }
      apply evt_done. unfold cb_body_postG. do 15 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|].
      split. { rewrite SC. rewrite (proj2 (andb_false_iff _ _)) by (rewrite !Z.leb_gt; lia). cbn [app]. rewrite !sbs_run_cons_flatG. eassumption. }
      split; [assumption|]. split; assumption.
Qed.