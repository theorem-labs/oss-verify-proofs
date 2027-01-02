(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry P4 (          ): W5B/GzCrcA/CrcB_bytes.v from live:BOBGzCrcB/CrcB_bytes.v, source md5                                 , moved md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* reloc-p4gzb 68425e00b9cec9c524525b056cafc2ec *)
(** * GzCrcB.CrcB_bytes: crc32_z's bytewise loops on gzio_fuzzer's ASan image (gzio P2a)

    The tail loop (one byte per turn,        ) and the eight-byte loop (       ).  Neither stores, so the memory
    is fixed and the posts keep it.  Each byte's load is checked against [acc] (both outcomes join), each table
    entry's against crc_table's zero shadow. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

(** the machine's table index (byte xor zext.b crc) is the model's *)
Lemma byte_idx : forall b c, 0 <= b < 256 -> Z.lxor b (Z.land c 255) = Z.land (Z.lxor b c) 255.
Proof.
  intros b c Hb. apply Z.bits_inj'. intros n Hn.
  rewrite Z.lxor_spec, !Z.land_spec, Z.lxor_spec.
  change 255 with (Z.ones 8). rewrite Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec n 8) as [H|H].
  - rewrite !andb_true_r. reflexivity.
  - rewrite !andb_false_r, xorb_false_r.
    destruct (Z.eq_dec b 0) as [->|Hb0]; [apply Z.testbit_0_l|].
    apply Z.bits_above_log2; [lia|]. apply (proj1 (Z.log2_lt_pow2 b n ltac:(lia))).
    pose proof (Z.pow_le_mono_r 2 8 n ltac:(lia) ltac:(lia)) as P. change (2 ^ 8) with 256 in P. lia.
Qed.

Lemma lxor32_range : forall x y, 0 <= x < 2^32 -> 0 <= y < 2^32 -> 0 <= Z.lxor x y < 2^32.
Proof.
  intros x y Hx Hy.
  assert (E : Z.lxor x y = (Z.lxor x y) mod 2^32).
  { apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [H|H].
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
      rewrite <- (Z.mod_small x (2^32)), <- (Z.mod_small y (2^32)) by lia.
      rewrite !Z.mod_pow2_bits_high by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. lia.
Qed.

Lemma shiftr8_range : forall c, 0 <= c < 2^32 -> 0 <= Z.shiftr c 8 < 2^32.
Proof.
  intros c Hc. rewrite Z.shiftr_div_pow2 by lia.
  split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma crc_byte_range : forall c b, 0 <= c < 2^32 -> 0 <= ubsan_halts.GzW.S1.cks.CkModel.crc_byte c b < 2^32.
Proof.
  intros c b Hc. unfold ubsan_halts.GzW.S1.cks.CkModel.crc_byte. apply lxor32_range; [apply shiftr8_range; exact Hc|
    apply ctab_range].
Qed.

Lemma land255_range : forall x, 0 <= Z.land x 255 < 256.
Proof. intros x. rewrite ubsan_halts.GzW.S1.cks.CkMathCrc.land_255. apply Z.mod_pos_bound. lia. Qed.

(** crc_table's entry for (byte xor crc) & 0xff: its address as the walk computes it, and its read *)
Lemma tab_addr : forall bb c, 0 <= bb < 256 ->
  136192 + Z.shiftl (Z.lxor bb (Z.land c 255)) 2 = 136192 + 4 * Z.land (Z.lxor bb c) 255.
Proof. intros bb c Hb. rewrite byte_idx by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma tab_rd : forall m bb c, mem_inv bosegs m ->
  ov_read_bytes bosegs m (wa (136192 + 4 * Z.land (Z.lxor bb c) 255)) 4
  = Some (le4 (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land (Z.lxor bb c) 255)))).
Proof.
  intros m bb c MI. pose proof (land255_range (Z.lxor bb c)) as R.
  apply (ZA_trrod.u32ro_read m CRCB_CTAB ctab_ws _ _ _ (rod_ctab m MI) (ctab_nth _ R) ltac:(lia)).
  unfold CRCB_CTAB. reflexivity.
Qed.


Lemma land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x Hx. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Local Ltac shr3_tac := rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; cbn [Z.of_nat Nat.mul Pos.of_succ_nat];
  Z.div_mod_to_equations; lia.

Definition CRCB_TL : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xe94)).
Definition CRCB_TLX : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xf0c)).
(** the all-ones word the loops' pointer-overflow checks compare against *)
Definition M1 : Z := 18446744073709551615.

Section BYTES.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (m : mem).
Hypothesis HA : ART RT Σ m.
Hypothesis MI : mem_inv bosegs m.
Hypothesis ORc : shz_or RT Σ CRCB_CTAB 1024.

(** The tail loop: a0 = a1 = the byte, a2 = the count, a4 = -1, a5 = the CRC *)
Lemma crcB_tail_loop : forall (n : nat) (p c : Z) (bs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length bs = S n -> 0 <= c < 2^32 -> 0 < p -> p + Z.of_nat (length bs) < 2^47 ->
  bytes_at bosegs m p bs -> acc bosegs m p (Z.of_nat (length bs)) ->
  evt bosegs (fun ms' => exists a3' a6',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (p + Z.of_nat (length bs))) (wz (p + Z.of_nat (length bs))) (wz 0) a3' (wz M1)
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes c (map (fun b : byte => bv_unsigned b) bs))) a6' (wz
                      SHB) (wz CRCB_CTAB)
                    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CRCB_TLX) fc None m (seg_rom bosegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz p) (wz (Z.of_nat (length bs))) a3 (wz M1) (wz c) a6 (wz SHB) (wz CRCB_CTAB)
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCB_TL) fc None m (seg_rom bosegs)).
Proof using AF HA MI ORc.
  intros n. induction n as [n IH] using lt_wf_ind. intros p c bs; intros until fc; intros LEN RC PP PH BY ACC.
  destruct bs as [|b bs']; [discriminate|]. cbn [length] in LEN. injection LEN as LEN.
  unfold CRCB_TL, CRCB_TLX, CRCB_CTAB.
  apply (proj1 (bytes_at_app bosegs m p [b] bs')) in BY. destruct BY as (BY1 & BY2).
  pose proof (u8ro_read bosegs m p [b] 0 b (wa p) BY1 eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDb.
  pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
  cbn [length] in PH, ACC |- *.
  (* the pointer-overflow check (a1 is not all ones), then the byte's shadow: both outcomes join at         *)
  unfold M1. zstep. brF.
  zstep. zstep.
  pose proof (ACC 0 ltac:(lia)) as ACC0.
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
    az_sh ACC p 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK.
  zstep. rewrite (sxb_small _) by lia.
  join 16 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xea8)).
  { zstep. sh_cases1 OK. }
  clear OK BB RS ACC0.
  (* the table index, its shadow (zero), and the entry *)
  zstep. zstep. zstep. zstep. zstep.
  rewrite (byte_idx (bv_unsigned b) c) by lia.
  set (ix := Z.land (Z.lxor (bv_unsigned b) c) 255).
  assert (Rix : 0 <= ix < 256) by (subst ix; rewrite ubsan_halts.GzW.S1.cks.CkMathCrc.land_255; apply Z.mod_pos_bound;
    lia).
  replace (136192 + ix ≪ 2) with (136192 + 4 * ix) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zstep.
  pose proof ORc as ORc'. unfold CRCB_CTAB in ORc'.
  zstep. zstep. sl.
  pose proof (ZA_trrod.u32ro_read m CRCB_CTAB ctab_ws ix (wz (ubsan_halts.GzW.S1.cks.CkTables.ctab ix)) (wa (CRCB_CTAB +
    4 * ix)) (rod_ctab m MI)
                (ctab_nth ix Rix) ltac:(lia) eq_refl) as RDt.
  unfold CRCB_CTAB in RDt.
  pose proof (ctab_range ix) as Rt.
  zstep. rewrite zx32_wz by lia.
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (Z.lxor (Z.shiftr c 8) (ubsan_halts.GzW.S1.cks.CkTables.ctab ix)) with
    (ubsan_halts.GzW.S1.cks.CkModel.crc_byte c (bv_unsigned b)) by reflexivity.
  pose proof (crc_byte_range c (bv_unsigned b) RC) as RC'.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* more bytes: round again *)
    replace (Z.of_nat (S (length bs')) + -1) with (Z.of_nat (length bs')) by lia.
    replace (p + Z.of_nat (S (length bs'))) with (p + 1 + Z.of_nat (length bs')) by lia.
    cbn [map]. rewrite ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_cons.
    eapply (IH (length bs' - 1)%nat ltac:(lia) (p + 1) (ubsan_halts.GzW.S1.cks.CkModel.crc_byte c (bv_unsigned b)) bs');
      [lia| exact RC'| lia| lia| exact BY2|].
    exact (acc_sub bosegs m p (Z.of_nat (S (length bs'))) (p + 1) (Z.of_nat (length bs')) ACC ltac:(lia) ltac:(lia)).
  - (* the last byte: out *)
    assert (L0 : length bs' = 0%nat) by lia. destruct bs' as [|? ?]; [|discriminate].
    zstep. apply evt_done. exn_2.
    replace (Z.of_nat (S (length (@nil byte))) + -1) with 0 by reflexivity.
    replace (p + Z.of_nat (S (length (@nil byte)))) with (p + 1) by (cbn; lia).
    reflexivity.
Qed.

(** one byte of the eight-byte loop: its shadow (both outcomes join at PC, register n free), after the previous
    entry's lwu *)
Local Ltac bck ACC p k n PC :=
  zstep; zstep; zstep;
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
  az_sh ACC p k RS OK BB;
  zstep; rewrite (sxb_small _) by lia;
  zstep; rewrite zx32_wz by (apply ctab_range);
  join n PC; [zstep; sh_cases1 OK| clear OK BB RS].
(** byte 1 of the both image's loop: no address add (the head's checks made p + 1) *)
Local Ltac bck2 ACC p k n PC :=
  zstep; zstep;
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
  az_sh ACC p k RS OK BB;
  zstep; rewrite (sxb_small _) by lia;
  zstep; rewrite zx32_wz by (apply ctab_range);
  join n PC; [zstep; sh_cases1 OK| clear OK BB RS].

(** the CRC after byte b (fold the walk's xor into [crc_byte]) and its range *)
Local Ltac cfold c b c' RC' :=
  replace (Z.lxor (Z.shiftr c 8) (ubsan_halts.GzW.S1.cks.CkTables.ctab (Z.land (Z.lxor (bv_unsigned b) c) 255))) with
    (ubsan_halts.GzW.S1.cks.CkModel.crc_byte c (bv_unsigned b)) by reflexivity;
  set (c' := ubsan_halts.GzW.S1.cks.CkModel.crc_byte c (bv_unsigned b));
  assert (RC' : 0 <= c' < 2^32) by (subst c'; apply crc_byte_range; lia).

(** a table entry's index (after the walk's add), its zero shadow, and its read for the coming lwu *)
Local Ltac tchk b c :=
  rewrite (tab_addr (bv_unsigned b) c) by lia;
  pose proof (land255_range (Z.lxor (bv_unsigned b) c));
  pose proof (ctab_range (Z.land (Z.lxor (bv_unsigned b) c) 255));
  pose proof (tab_rd m (bv_unsigned b) c MI);
  zstep; zstep; zstep; sl.

Definition CRCB_L8 : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xb44)).
Definition CRCB_L8X : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xe84)).
Definition M2 : Z := 18446744073709551614.

(** The eight-byte loop: a1 = the base, a6 = the offset, t3 = the first byte's shadow address, a2 = the count,
    a5 = the CRC, t1 / t2 = -1 / -2 (the pointer-overflow checks), t4 = 7 *)
Lemma crcB_loop8 : forall (k r : nat) (B0 q c : Z) (bs : list byte)
    (ra sp gp tp t0 s0 s1 a0 a3 a4 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  length bs = (8 * S k + r)%nat -> (r < 8)%nat -> 0 <= c < 2^32 -> 0 < B0 -> 0 <= q -> B0 + q + Z.of_nat (length bs) < 2^47 ->
  bytes_at bosegs m (B0 + q) bs -> acc bosegs m (B0 + q) (Z.of_nat (length bs)) ->
  evt bosegs (fun ms' => exists a0' a3' a4' s0' t5' t6',
      ms' = MS (mkR ra sp gp tp t0 (wz M1) (wz M2) s0' s1 a0' (wz B0) (wz (Z.of_nat r)) a3' a4'
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes c (map (fun b : byte => bv_unsigned b) (firstn (8 * S
                      k) bs))))
                    (wz (q + Z.of_nat (8 * S k))) (wz SHB) (wz CRCB_CTAB) s3 s4 s5 s6 s7 s8 s9 s10 s11
                    (wz (Z.shiftr (B0 + q + Z.of_nat (8 * S k)) 3 + SHB)) (wz 7) t5' t6')
               F (wz CRCB_L8X) fc None m (seg_rom bosegs))
    (MS (mkR ra sp gp tp t0 (wz M1) (wz M2) s0 s1 a0 (wz B0) (wz (Z.of_nat (length bs))) a3 a4 (wz c) (wz q) (wz SHB)
             (wz CRCB_CTAB) s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (Z.shiftr (B0 + q) 3 + SHB)) (wz 7) t5 t6)
        F (wz CRCB_L8) fc None m (seg_rom bosegs)).
Proof using AF HA MI ORc.
  intros k. induction k as [k IH] using lt_wf_ind. intros r B0 q c bs; intros until fc; intros LEN Hr RC PB Pq PH BY ACC.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 rest]]]]]]]]; try (cbn [length] in LEN; lia).
  cbn [length] in LEN, PH, ACC |- *.
  unfold CRCB_L8, CRCB_L8X, CRCB_CTAB, M1, M2.
  pose proof ORc as ORc'. unfold CRCB_CTAB in ORc'.
  set (p := B0 + q).
  apply (proj1 (bytes_at_app bosegs m p [b0; b1; b2; b3; b4; b5; b6; b7] rest)) in BY. destruct BY as (BY8 & BYr).
  pose proof (u8ro_read bosegs m p _ 0 b0 (wa (p + 0)) BY8 eq_refl ltac:(lia) eq_refl) as RD0.
  pose proof (u8ro_read bosegs m p _ 1 b1 (wa (p + 1)) BY8 eq_refl ltac:(lia) eq_refl) as RD1.
  pose proof (u8ro_read bosegs m p _ 2 b2 (wa (p + 2)) BY8 eq_refl ltac:(lia) eq_refl) as RD2.
  pose proof (u8ro_read bosegs m p _ 3 b3 (wa (p + 3)) BY8 eq_refl ltac:(lia) eq_refl) as RD3.
  pose proof (u8ro_read bosegs m p _ 4 b4 (wa (p + 4)) BY8 eq_refl ltac:(lia) eq_refl) as RD4.
  pose proof (u8ro_read bosegs m p _ 5 b5 (wa (p + 5)) BY8 eq_refl ltac:(lia) eq_refl) as RD5.
  pose proof (u8ro_read bosegs m p _ 6 b6 (wa (p + 6)) BY8 eq_refl ltac:(lia) eq_refl) as RD6.
  pose proof (u8ro_read bosegs m p _ 7 b7 (wa (p + 7)) BY8 eq_refl ltac:(lia) eq_refl) as RD7.
  rewrite Z.add_0_r in RD0.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  pose proof (bv_unsigned_in_range 8 b4) as R4. pose proof (bv_unsigned_in_range 8 b5) as R5.
  pose proof (bv_unsigned_in_range 8 b6) as R6. pose proof (bv_unsigned_in_range 8 b7) as R7.
  unfold bv_modulus in R0, R1, R2, R3, R4, R5, R6, R7. cbn in R0, R1, R2, R3, R4, R5, R6, R7.
  (* the pointer-overflow checks of p .. p + 7: none is all ones *)
  zstep. zstep. brF. zstep. zstep. brF. zstep. zstep. brF. zstep. zstep. brF. zstep. zstep. brF.
  zstep. zstep. brF. zstep. brF. zstep. zstep. brF.
  (* byte 0: its shadow is t3's; both outcomes join at         *)
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
    az_sh ACC p 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK;
    zstep; rewrite (sxb_small _) by lia; join 31 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xb88)); [zstep; sh_cases1 OK|
      clear OK BB RS].
  change (B0 + q) with p.
  zstep. zstep. zstep. zstep. zstep. tchk b0 c.
  (* bytes 1..6 *)
  bck2 ACC p 1 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xbc0)). zstep. zstep. zstep. cfold c b0 c1 RC1. zstep. zstep.
    zstep. zstep.
  tchk b1 c1.
  bck ACC p 2 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xc04)). zstep. zstep. zstep. cfold c1 b1 c2 RC2. zstep. zstep.
    zstep. zstep. tchk b2 c2.
  bck ACC p 3 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xc48)). zstep. zstep. zstep. cfold c2 b2 c3 RC3. zstep. zstep.
    zstep. zstep. tchk b3 c3.
  bck ACC p 4 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xc8c)). zstep. zstep. zstep. cfold c3 b3 c4 RC4. zstep. zstep.
    zstep. zstep. tchk b4 c4.
  bck ACC p 5 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xcd0)). zstep. zstep. zstep. cfold c4 b4 c5 RC5. zstep. zstep.
    zstep. zstep. tchk b5 c5.
  bck ACC p 6 8 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xd14)). zstep. zstep. zstep. cfold c5 b5 c6 RC6. zstep. zstep.
    zstep. zstep. tchk b6 c6.
  (* byte 7, then the CRC and the counters *)
  bck ACC p 7 31 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0xd58)). zstep. zstep. zstep. cfold c6 b6 c7 RC7. zstep. zstep.
    zstep. zstep. tchk b7 c7.
  zstep. rewrite zx32_wz by (apply ctab_range).
  zstep. zstep. zstep. zstep. cfold c7 b7 c8 RC8. zstep. zstep.
  replace (Z.of_nat (S (S (S (S (S (S (S (S (length rest))))))))) + -8) with (Z.of_nat (length rest)) by lia.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* another eight *)
    replace (Z.shiftr p 3 + SHB + 1) with (Z.shiftr (B0 + (q + 8)) 3 + SHB) by (subst p; shr3_tac).
    replace (8 * S k)%nat with (8 + 8 * S (k - 1))%nat by lia.
    replace (p + Z.of_nat (8 + 8 * S (k - 1))) with (B0 + (q + 8) + Z.of_nat (8 * S (k - 1))) by (subst p; lia).
    replace (q + Z.of_nat (8 + 8 * S (k - 1))) with (q + 8 + Z.of_nat (8 * S (k - 1))) by lia.
    cbn [Nat.add firstn map]. rewrite !ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_cons.
    eapply (IH (k - 1)%nat ltac:(lia) r B0 (q + 8) c8 rest); [lia| lia| exact RC8| lia| lia| lia| |].
    + replace (B0 + (q + 8)) with (p + Z.of_nat (length [b0; b1; b2; b3; b4; b5; b6; b7])) by (subst p; cbn; lia). exact BYr.
    + exact (acc_sub bosegs m p _ (B0 + (q + 8)) (Z.of_nat (length rest)) ACC ltac:(subst p; lia) ltac:(subst p; lia)).
  - (* out: the count is below eight *)
    assert (Ek : k = 0%nat) by lia. subst k.
    replace (Z.shiftr p 3 + SHB + 1) with (Z.shiftr (p + Z.of_nat (8 * 1)) 3 + SHB) by (subst p; shr3_tac).
    replace (q + 8) with (q + Z.of_nat (8 * 1)) by lia.
    replace (Z.of_nat (length rest)) with (Z.of_nat r) by lia.
    zstep. apply evt_done. cbn [Nat.mul Nat.add firstn map]. rewrite !ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_cons,
      ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_nil.
    exn_6. reflexivity.
Qed.

Definition CRCB_AL : Z := (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x7c)).
Definition CRCB_ALX : Z := 0x95c18.

(** The alignment loop (len >= 23): a1 = s6 = the byte, a6 = the count, a3 = -1, a4 = 1, a5 = the CRC; S j bytes to the
    next four-byte boundary *)
Lemma crcB_align_loop : forall (j : nat) (p c : Z) (bs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  Z.of_nat (S j) = (4 - p mod 4) mod 4 -> (S j < length bs)%nat -> 0 <= c < 2^32 -> 0 < p -> p + Z.of_nat (length bs) < 2^47 ->
  bytes_at bosegs m p bs -> acc bosegs m p (Z.of_nat (length bs)) ->
  evt bosegs (fun ms' =>
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz (p + Z.of_nat (S j))) (wz (Z.of_nat (length bs) - Z.of_nat (S j))) (wz M1) (wz 1)
                    (wz (ubsan_halts.GzW.S1.cks.CkModel.crc_bytes c (map (fun b : byte => bv_unsigned b) (firstn (S j)
                      bs))))
                    (wz (Z.of_nat (length bs) - Z.of_nat (S j))) (wz SHB) (wz CRCB_CTAB) s3 s4 s5 (wz (p + Z.of_nat (S j))) s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz CRCB_ALX) fc None m (seg_rom bosegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz p) a2 (wz M1) (wz 1) (wz c) (wz (Z.of_nat (length bs))) (wz SHB) (wz CRCB_CTAB)
             s3 s4 s5 (wz p) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz CRCB_AL) fc None m (seg_rom bosegs)).
Proof using AF HA MI ORc.
  intros j. induction j as [j IH] using lt_wf_ind. intros p c bs; intros until fc; intros NA LEN RC PP PH BY ACC.
  destruct bs as [|b bs']; [cbn in LEN; lia|]. cbn [length] in LEN, PH, ACC |- *.
  unfold CRCB_AL, CRCB_ALX, CRCB_CTAB, M1.
  pose proof ORc as ORc'. unfold CRCB_CTAB in ORc'.
  apply (proj1 (bytes_at_app bosegs m p [b] bs')) in BY. destruct BY as (BY1 & BY2).
  pose proof (u8ro_read bosegs m p [b] 0 b (wa p) BY1 eq_refl ltac:(lia) ltac:(f_equal; lia)) as RDb.
  pose proof (bv_unsigned_in_range 8 b) as Rb. unfold bv_modulus in Rb. cbn in Rb.
  (* the pointer-overflow check, then the byte's shadow: both outcomes join at         *)
  zstep. brF.
  zstep. zstep.
  let RS := fresh "RS" in let OK := fresh "OK" in let BB := fresh "BB" in
    az_sh ACC p 0 RS OK BB; rewrite ?Z.add_0_r in RS, OK;
    zstep; rewrite (sxb_small _) by lia; join 12 (symaddr (Symbols.AsanUbsan.s_crc32_z + 0x90)); [zstep; sh_cases1 OK|
      clear OK BB RS].
  zstep. zstep. zstep. zstep. zstep. tchk b c.
  zstep. rewrite zx32_wz by (apply ctab_range).
  zstep. zstep. zstep. zstep. cfold c b c1 RC1. zstep.
  (* len was not 1 *)
  zstep. brF.
  zstep. zstep.
  rewrite (land3 (p + 1)) by lia.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by (Z.div_mod_to_equations; lia).
  - (* not yet aligned: round again *)
    replace (Z.of_nat (S (length bs')) + -1) with (Z.of_nat (length bs')) by lia.
    replace j with (S (j - 1)) by (Z.div_mod_to_equations; lia).
    replace (p + Z.of_nat (S (S (j - 1)))) with (p + 1 + Z.of_nat (S (j - 1))) by lia.
    replace (Z.of_nat (S (length bs')) - Z.of_nat (S (S (j - 1)))) with (Z.of_nat (length bs') - Z.of_nat (S (j - 1))) by lia.
    cbn [firstn map]. rewrite ubsan_halts.GzW.S1.cks.CkModel.crc_bytes_cons.
    eapply (IH (j - 1)%nat ltac:(Z.div_mod_to_equations; lia) (p + 1) c1 bs'); [Z.div_mod_to_equations; lia| lia| exact RC1| lia| lia| exact BY2|].
    exact (acc_sub bosegs m p (Z.of_nat (S (length bs'))) (p + 1) (Z.of_nat (length bs')) ACC ltac:(lia) ltac:(lia)).
  - (* aligned: out *)
    assert (Ej : j = 0%nat) by (Z.div_mod_to_equations; lia). subst j.
    replace ((p + 1) mod 4) with 0 by lia.
    zstep. apply evt_done. reflexivity.
Qed.
End BYTES.
