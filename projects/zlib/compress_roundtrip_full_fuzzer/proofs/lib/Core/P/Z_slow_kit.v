(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 afbb22f3906c42528055cdcb9e57ba31 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem ubsan_halts.P.Z_kit
  Core.P.Z_dview Core.P.Z_drep Core.P.Z_dkit Core.P.Z_trees_iface Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_SLOW_HEAD : Z := 0x1c0bc.
Definition Z_SLOW_LTAIL : Z := 0x1c098.
Definition Z_SLOW_TAIL : Z := 0x1c5d0.
Definition Z_SLOW_EPI : Z := 0x1c820.

Record sregs : Type := mkSR {
  r_ra : word; r_sp : word; r_gp : word; r_tp : word;
  r_s0 : word; r_s1 : word; r_s2 : word; r_s3 : word; r_s4 : word; r_s5 : word;
  r_s6 : word; r_s7 : word; r_s8 : word; r_s9 : word; r_s10 : word; r_s11 : word }.


(* 1.4 (zl14-cmp): deflate_slow keeps flush in s1 (mv s1,a1), not in a frame slot; 4097 moves to sp+8 and
   0xffffffff to sp+16; sp+0 is never written (j0: the carve's 8 junk bytes, existential in SINV). *)
Definition slow_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz 4097); C8 (wz 4294967295); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition slow_W (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + DS_WIN);
   (dl_Ap L, dl_Ap L + 2 * DS_NPREV); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD); (dl_Ab L, dl_Ab L + DS_PEND);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Definition slowR (L : dlay) (r : sregs) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 65535) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) x25 (wz 3) (wz (dl_As L + 2504)) x28 x29 x30 x31.


Inductive Box (P : Prop) : Prop := box : P -> Box P.
Lemma unbox : forall P : Prop, Box P -> P.
Proof. intros P [H]. exact H. Qed.






Definition Z_SLOW_HASH : Z := 0x1c108.

Definition Z_SLOW_DECIDE : Z := 0x1c1ec.

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).



End KIT.

Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Ltac with_mem k := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => k mm end.
Ltac name_mem id := with_mem ltac:(fun mm => rename mm into id).

Lemma le4_sx32_wz : forall v, 0 <= v < 2^32 -> le4 (sx32 (wz v)) = le4 (wz v).
Proof.
  intros v Hv. apply le4_wz_mod. unfold sx32. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 32) with 4294967296 in *. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma toofar_mach : forall ss ms, 0 <= ms < 2^32 ->
  (bv_swrap 32 (ss - bv_unsigned (sx32 (wz ms))) mod 18446744073709551616 < 4097 <-> wrap32 (ss - ms) <= 4096).
Proof.
  intros ss ms Hms. unfold sx32. rewrite !Z_to_bv_unsigned, wrap32_mod.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma Z8_eqm : forall x y, x mod 2^8 = y mod 2^8 -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros x y H. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. exact H. Qed.

Lemma le1_Z8 : forall (w : word) v, bv_unsigned w mod 2^8 = v mod 2^8 -> le1 w = [Z_to_bv 8 v].
Proof. intros w v H. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z8_eqm. exact H. Qed.





Ltac close_lens_set LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; FillWinModel.dsred; rewrite ?arr_len_set;
  [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

(* 1.4 (zl14-cmp, ported to gzio by        ): the GOT slots of _length_code / _dist_code (1.3.1 gzio:         /
          , lemma got_tables_cells) are gone; 1.4 made both tables file-static and addresses them pc-relative, so
   the walks read no GOT. *)


Definition dist_reg (ss pm : Z) : Z :=
  bv_swrap 32 (bv_unsigned (wz ss) + Z.lxor (bv_unsigned (sx32 (wz pm))) 18446744073709551615).

Lemma dist_reg_facts : forall ss pm, 0 <= ss <= 65536 -> 0 <= pm < 2^32 ->
  - 2^31 <= dist_reg ss pm < 2^31 /\ dist_reg ss pm mod 2^32 = (ss - 1 - pm) mod 2^32.
Proof.
  intros ss pm Hss Hpm. unfold dist_reg.
  assert (Rx : 0 <= bv_unsigned (sx32 (wz pm)) < 2^64) by (pose proof (bv_unsigned_in_range 64 (sx32 (wz pm))) as R; unfold bv_modulus in R; cbn in R; lia).
  rewrite (zb_lxor_ones _ Rx). rewrite unsigned_lit by lia.
  assert (E : bv_unsigned (sx32 (wz pm)) mod 2^32 = pm mod 2^32).
  { unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
    Z.div_mod_to_equations. lia. }
  remember (bv_unsigned (sx32 (wz pm))) as u eqn:Eu. clear Eu.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648. change (2^64) with 18446744073709551616 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b0 : forall dv e, dv mod 2^32 = e mod 2^32 -> bv_unsigned (wz dv) mod 2^8 = wrap8 (wrap16 (wrap32 e)) mod 2^8.
Proof.
  intros dv e E. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1 : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (Z.land dv 18446744073709551615) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. unfold wrap8, wrap16, wrap32.
  change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2^64) with 18446744073709551616. change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.

Lemma tally_dd : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land (Z.land (dv + -1) 18446744073709551615) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16). rewrite !Z.land_ones by lia.
  change (2 ^ 32) with 4294967296 in *. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_inc : forall v, 0 <= v < 65536 -> le2 (wz (bv_unsigned (sx16 (wz v)) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned. unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_swrap16_inc : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (Z.land v 18446744073709551615) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. apply le2_wz_mod. rewrite Z_to_bv_unsigned. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma le2_sx16_wz : forall v, 0 <= v < 65536 -> le2 (sx16 (wz v)) = le2 (wz v).
Proof.
  intros v Hv. apply le2_wz_mod. unfold sx16. rewrite !Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (65536 / 2) with 32768. change (2^16) with 65536. Z.div_mod_to_equations. lia.
Qed.

Lemma tally_b1_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  bv_unsigned (wz (Z.shiftr (dv mod 18446744073709551616) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros dv e E. rewrite <- (tally_b1 dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma tally_dd_mod : forall dv e, dv mod 2^32 = e mod 2^32 ->
  Z.land ((dv + -1) mod 18446744073709551616) 65535 = (e + -1) mod 2^16.
Proof.
  intros dv e E. rewrite <- (tally_dd dv e E). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma le2_swrap16_inc_mod : forall v, 0 <= v < 65536 ->
  le2 (wz (bv_swrap 16 (v mod 18446744073709551616) + 1)) = le2 (wz (wrap16 (v + 1))).
Proof.
  intros v Hv. rewrite <- (le2_swrap16_inc v Hv). change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity.
Qed.
