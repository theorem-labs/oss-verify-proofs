(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_cb1G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_cb1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 10b74555b0f1289a53d2d5f4932cddfd *)
                                               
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition cbRG (L : dlay) (LT DT sx : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  mkR ra sp gp tp (wz 65535) (wz Z_LENGTH_CODE) (wz 4) s0 s1 (wz (dl_As L)) (wz LT) (wz DT) (wz (dl_As L + 5888)) (wz sx)
      (wz 16) (wz (-20)) (wz 257) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition cb_site_postG (EXIT : Z) (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s0 s1 s2 s3 s4 s5 t4 t5 t6 wbb m',
    ms' = MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz BV) t4 t5 t6) F (wz EXIT) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma cb_S1G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 <= lc < 286 -> 0 < LT -> LT + 4 * 286 < 2^63 ->
  0 <= arr_get lfc lc < 65536 -> 0 <= arr_get ldl lc <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - arr_get ldl lc < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (cb_site_postG (symaddr (Symbols.Plain.s_compress_block + 0x60)%Z) L WS HS LB s LT DT sx (sbF_PB PB PD BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_PD PD BV (arr_get ldl lc))
                          (sbF_BB BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_BV BV (arr_get ldl lc)) ra sp gp tp s6 s7 s8 s9 s10 s11 F fc m)
      (MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 (wz lc)) F (wz (symaddr (Symbols.Plain.s_compress_block + 0x144)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HBB MI LAY RDL Rlc RLT1 RLT2 RV Rl RBV RPD ROOM. unfold cbRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI lc Rlc) as [RDc RDl].
  do 2 zstep. shl_norm.
  zs. rewrite (zx16_small (arr_get lfc lc)) by lia. zs. rewrite (zx16_small (arr_get ldl lc)) by lia.
  zs. zs. zs. zs. zs.
  set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs. zstep. br_cases K.
  -
    zs2. zs2.
    apply evt_done. unfold cb_site_postG, cbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact LO].
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. zs2. zs2. reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cb_site_postG, cbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 11 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

Definition cb_site2_postG (X : Z -> Prop) (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z) (vs0 vt3 vt6 : Z)
    (ra sp gp tp s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s1 s2 s3 s4 s5 w wbb pcx m',
    ms' = MS (cbRG L LT DT sx ra sp gp tp (wz vs0) s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz vt3) w (wz BV) (wz vt6)) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16 /\ bv_unsigned w mod 2^16 = BB mod 2^16 /\ X pcx.

Lemma unsigned_wz_negG : forall z, - 2^63 <= z < 0 -> bv_unsigned (wz z) = z + 2^64.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z.mod_add z 1 (2^64)) by lia. apply Z.mod_small. lia.
Qed.

Lemma cb_range_testG : forall code, 0 <= code < 29 -> bv_ltu (wz (code + -28)) (wz (-20)) = negb ((8 <=? code) && (code <=? 27)).
Proof.
  intros code H. unfold bv_ltu. rewrite (unsigned_wz_negG (-20)) by lia.
  destruct (Z.eq_dec code 28) as [->|NE].
  - change (28 + -28) with 0. rewrite unsigned_lit by lia. reflexivity.
  - rewrite unsigned_wz_negG by lia.
    destruct (Z.leb_spec 8 code), (Z.leb_spec code 27); cbn [andb negb]; [apply Z.ltb_ge| | apply Z.ltb_lt| apply Z.ltb_lt]; lia.
Qed.

Ltac cb_fin2G MU WM GA GD Gpend LOc LOr side EXT :=
  apply evt_done; unfold cb_site2_postG, cbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV;
  rewrite ?(proj2 (Z.ltb_ge _ _)), ?(proj2 (Z.ltb_lt _ _)) by lia; do 9 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
  split; [close_EMG GA GD Gpend|]; split; [LOc|]; split; [LOr|]; side; (split; [reflexivity| EXT]).

Lemma cb_S2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc dist code V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  code = arr_get length_code_a lc -> V = arr_get lfc (code + 257) -> l = arr_get ldl (code + 257) ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 <= lc < 256 -> 0 < LT -> LT + 4 * 286 < 2^63 ->
  0 <= V < 65536 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (cb_site2_postG (fun pcx => (pcx = (symaddr (Symbols.Plain.s_compress_block + 0x1d0)%Z) /\ 8 <= code <= 27) \/ (pcx = (symaddr (Symbols.Plain.s_compress_block + 0x26c)%Z) /\ ~ (8 <= code <= 27)))
                           L WS HS LB s LT DT sx (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (code * 4) dist lc
                           ra sp gp tp s6 s7 s8 s9 s10 s11 F fc m)
      (MS (cbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz dist) t4 t5 (wz lc)) F (wz (symaddr (Symbols.Plain.s_compress_block + 0xb4)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros Ecode EV El EMH HBB MI LAY RDL Rlc RLT1 RLT2 RV Rl RBV RPD ROOM. unfold cbRG.
  pose proof (length_code_range lc Rlc) as Rcode. rewrite <- Ecode in Rcode.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI (code + 257) ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  pose proof (u8ro_read psegs m Z_LENGTH_CODE (av8 length_code_a 256) lc _ (wa (Z_LENGTH_CODE + lc)) (rod_length_code m MI)
                (av8_nth length_code_a 256 lc ltac:(lia)) ltac:(lia) eq_refl) as RDlc. rewrite <- Ecode in RDlc.
  unfold Z_LENGTH_CODE in *.
  zs2. zsb. rewrite (bv8_small code) by lia.
  zs2. shl_norm. zs2.
  zs2. rewrite (zx16_small V) by lia. zs2. rewrite (zx16_small l) by lia.
  clear Ecode EV El.
  zs2. zs2. zs2. zs2. zs2.
  sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
  zs2. zstep. br_cases K.
  -
    zs2. zs2. zs2. zstep. rewrite cb_range_testG by lia.
    destruct ((8 <=? code) && (code <=? 27)) eqn:EX; cbn [negb].
    + cb_fin2G MU WM GA GD Gpend ltac:(exact LO) ltac:(exact LO) ltac:(left) ltac:(rewrite andb_true_iff, !Z.leb_le in EX; lia).
    + cb_fin2G MU WM GA GD Gpend ltac:(exact LO) ltac:(exact LO) ltac:(right) ltac:(rewrite andb_false_iff, !Z.leb_gt in EX; lia).
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. zs2. zs2. zstep. reg_as (l + BV + -16) (BV + l - 16). rewrite cb_range_testG by lia.
    destruct ((8 <=? code) && (code <=? 27)) eqn:EX; cbn [negb].
    + cb_fin2G MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite andb_true_iff, !Z.leb_le in EX; lia).
    + zstep.
      cb_fin2G MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite andb_false_iff, !Z.leb_gt in EX; lia).
Qed.
