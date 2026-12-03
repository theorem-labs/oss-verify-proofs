(* SPDX-License-Identifier: MIT *)
(** * GzB.KitB — small pieces the gz walks on the ASan image share

    - [keep]: hides a fact from the stepper, which clears what it cannot carry across a store (GzP.GzLeaf's);
    - [if_lit] / [brf] / [br]: a branch on a literal condition, or on one [lia] decides;
    - [acc_zero_byte]: the shadow byte of an address whose whole granule lies in an addressable block is 0;
    - [sx32_wz], [mod64_int_eq_l], [gzw_wz], [gz_ok_parts]: GzP.GzLeaf's word facts, generic in the image;
    - [sb_fix] / [ls]: a byte store of a negative literal (shadow poison) by compress_fuzzer's fast store path; a file using
      them redefines the store hooks as A/Z_itabA_pro does:
      [Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.]
      [Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.]
      [Local Ltac mem_after_store ::= mem_after_store_fast.] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition keep (P : Prop) : Prop := P.
Lemma keep_intro : forall P : Prop, P -> keep P.
Proof. intros P H. exact H. Qed.

Ltac if_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

Ltac brf K := if_cases K; zify_cond K.
Ltac br K := brf K; try (exfalso; lia).

Ltac sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_lit z); mem_after_store
  end.
Ltac ls := lstep; try sb_fix.

(** A shadow byte inside an addressable block, whose granule ends inside the block, is 0. *)
Lemma acc_zero_byte : forall m p n a, acc bsegs m p n -> p <= a -> a - a mod 8 + 7 < p + n -> 0 <= a ->
  bytes_at bsegs m (Z.shiftr a 3 + 2147450880) [Z_to_bv 8 0].
Proof.
  intros m p n a H Hp Hn Ha. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. pose proof (Z.mod_pos_bound a 8 ltac:(lia)) as Hm.
  pose proof (Z.div_mod a 8 ltac:(lia)) as Hd.
  destruct (H (a - a mod 8 + 7 - p) ltac:(lia)) as (b & B & S).
  replace (p + (a - a mod 8 + 7 - p)) with (8 * (a / 8) + 7) in B, S by lia.
  unfold shad, SHB in B. replace ((8 * (a / 8) + 7) / 8) with (a / 8) in B.
  2:{ apply Z.div_unique with (r := 7); lia. }
  unfold sh_ok in S. replace ((8 * (a / 8) + 7) mod 8) with 7 in S.
  2:{ apply Z.mod_unique with (q := a / 8); lia. }
  assert (Eb : b = Z_to_bv 8 0).
  { apply bv_eq. destruct S as [S|(S1 & S2)]; [rewrite S; reflexivity| lia]. }
  subst b. exact B.
Qed.

(** The empty cell list at an address (A/Z_infl_proA5's). *)
Lemma rw_cells_CB0 : forall (m0 : mem) a, 0 <= a -> a <= 2^64 -> rw_cells bsegs m0 a [CB 0 []].
Proof.
  intros m0 a H0 H1. unfold rw_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize app length Z.of_nat Nat.add].
  split; [split; [split; [reflexivity| exact I]|]|].
  - unfold bytes_at. cbn [length Z.of_nat]. split; [lia|]. split; [lia|]. intros i Hi. cbn in Hi. lia.
  - unfold wr_at. split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma sx32_wz : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> sx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold sx32. rewrite unsigned_lit_wrap. apply Z_to_bv_eqm. f_equal.
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) by (apply Z.mod_unique with (-1); lia).
    replace (v + 2 ^ 64 + 2 ^ 31) with ((v + 2 ^ 31) + 2 ^ 32 * 2 ^ 32) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite (Z.mod_small v) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Lemma mod64_int_eq_l : forall v k, v mod 2 ^ 64 = k -> - 2 ^ 31 <= v < 2 ^ 31 -> 0 <= k < 2 ^ 31 -> v = k.
Proof.
  intros v k E Hv Hk. destruct (Z_lt_le_dec v 0) as [Hn|Hp].
  - replace (v mod 2 ^ 64) with (v + 2 ^ 64) in E by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small in E by lia. lia.
Qed.

Lemma signed_wz : forall z, - 2 ^ 63 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_signed. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
Qed.

Lemma rt_after_f_of : forall (RT : rt_sig) (Σ : rts RT) (sp lo : Z) (m m' : mem),
  rt_after RT Σ sp lo m m' -> rt_after_f RT Σ sp lo m m'.
Proof. intros RT Σ sp lo m m' (H1 & H2 & _ & H4). exact (conj H1 (conj H2 H4)). Qed.

Lemma gzw_wz : forall v, gzw v = Z_to_bv 64 v.
Proof. intros v. unfold gzw. apply Z_to_bv_mod64. Qed.

Ltac gz_ok_parts H :=
  let Hhave := fresh "Hhave" in let Hnext := fresh "Hnext" in let Hpos := fresh "Hpos" in
  let Hmode := fresh "Hmode" in let Hfd := fresh "Hfd" in let Hsize := fresh "Hsize" in
  let Hwant := fresh "Hwant" in let Hdirect := fresh "Hdirect" in let Hhow := fresh "Hhow" in
  let Hstart := fresh "Hstart" in let Heof := fresh "Heof" in let Hpast := fresh "Hpast" in
  let Hlevel := fresh "Hlevel" in let Hstrat := fresh "Hstrat" in let Hreset := fresh "Hreset" in
  let Hskip := fresh "Hskip" in let Hseek := fresh "Hseek" in let Herr := fresh "Herr" in
  let Hain := fresh "Hain" in let Hnout := fresh "Hnout" in let Haout := fresh "Haout" in
  let Hinlen := fresh "Hinlen" in let Houtlen := fresh "Houtlen" in let Hpath := fresh "Hpath" in
  let Hplen := fresh "Hplen" in let Hagain := fresh "Hagain" in
  (* 1.4: gz_ok's 26th conjunct, in_int again, gets its own name (Hplen is again [zlen path < 32] alone). *)
  pose proof H as (Hhave & Hnext & Hpos & Hmode & Hfd & Hsize & Hwant & Hdirect & Hhow & Hstart & Heof & Hpast &
                   Hlevel & Hstrat & Hreset & Hskip & Hseek & Herr & Hain & Hnout & Haout & Hinlen & Houtlen & Hpath &
                   Hplen & Hagain);
  unfold in_int in *.
