(*                      (               helper, owner          ;                   ): D17b/DUAU/Tr2/D6A/RoBytes6a.v is
   the AU twin of the PLACED DUA r2 text                              md5                                  (            ),
   ported BY MEANING: its data is the AU image's bytes. relabel_au r12 (                 , TOOLS         ) did the paths
   and AddrA -> AddrAU; by hand, the image module Tgt_checksum_fuzzer_dsl_asan -> Tgt_checksum_fuzzer_dsl_asan_ubsan
   (seg0 / seg1 = its segments 000 / 001, the ones AImg.a_find_segment_1 maps [AddrAU.seg0_lo, AddrAU.seg0_hi) and
   [AddrAU.seg1_lo, AddrAU.seg1_hi) to). The AU r-- and r-x segments have the same byte counts as the ASan ones
   (AddrAU.seg0_hi - AddrAU.seg0_lo, AddrAU.seg1_hi - AddrAU.seg1_lo), so the size literals keep their values:        /
          bytes, hex lengths        /        , 624 / 2432 digit blocks, 312 / 1216 byte blocks. Each is checked again by
   vm_compute against the AU segment (seg0_bytes / seg1_bytes, chunk0_len / chunk1_len, chunk0_hex, chunk1_hex_p0..p7,
   lt_chunk0 / lt_chunk1). r12 REVIEW
   lines: 16 REVIEW-DEC, all of them these size literals (values, kept).             's 13-primitive fixes (no of_Z_small,
   no PrimString.make, RB6Dflt.empty) and speed cuts (chunk1_hex_p0..p7) are kept. Statements: as the DUA text, with
   AddrA -> AddrAU and the AU image module. The DUA text's own header follows. *)
(* r2 port (            ,               phase 3 VSN,           ): from 11-15         D17b/D6A/RoBytes6a.v by meaning.
   The image module and its segment names are the same in r2. Address bounds are AddrA's segment notations
   (AddrAU.seg0_lo / seg0_hi / seg1_lo / seg1_hi, the literals AImg.a_find_segment_1 unfolds to); segment bases are
   Z.to_N of them. seg0 (r--) has the same size in r2; seg1 (r-x) ends at r2's AddrAU.seg1_hi, so its byte count, hex
   length and 512-digit block count are r2's (each checked by vm_compute against the r2 segment).
   Proof changes for r2's allowed assumptions and speed (no statement of an 11-15 lemma changed): the chunk defaults are an
   empty string literal (not PrimString.make); the helper of_Z_small is dropped (it needs the Uint63Axioms specification
   axioms) and hex_byte_at's index bound is checked by computation (ltall); the digit check's walkers are top-level and
   the r-x segment's check is cut into 8 pieces. *)
(* zlib 1.4 layout (                 ): made from the 1.3.1 text by                    *)
(* mmap-port ((d), printf on ASan): every byte of the ASan image's read-only segments [AddrAU.seg0_lo, AddrAU.seg1_hi) is
   a read-only image byte (Lib/Mem.ro_byte), so any range there is bytes_at under mem_inv. Each segment is one hex chunk;
   a blockwise check (computed once) shows every hex digit valid. Used for the word musl's strnlen reads past a %s
   argument's NUL. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Uint63.
From Stdlib Require PrimString.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
Import ListNotations.
Open Scope Z_scope.

(* r2 port: the chunk definitions' unused default is an empty string literal, not PrimString.make (a kernel primitive
   outside the allowed thirteen). PrimString is imported only inside this module, so its names do not shadow List's. *)
Module RB6Dflt.
  Import PrimString.
  Definition empty : PrimString.string := ""%pstring.
End RB6Dflt.

Definition seg0 : Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_000.
Definition chunk0 : PrimString.string := match seg_bytes seg0 with [c] => c | _ => RB6Dflt.empty end.

Lemma seg0_bytes : seg_bytes seg0 = [chunk0].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk0_len : PrimString.length chunk0 = 319488%uint63.
Proof. vm_compute. reflexivity. Qed.
Lemma seg0_readable : seg_readable seg0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma seg0_base : seg_base seg0 = Z.to_N AddrAU.seg0_lo.
Proof. vm_compute. reflexivity. Qed.
Global Opaque chunk0.

(** blockwise validity of the hex digits *)
Fixpoint chk_block (s : PrimString.string) (base : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S k => (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N && chk_block s base k
  end.
Fixpoint chk_all (s : PrimString.string) (nb : nat) : bool :=
  match nb with
  | O => true
  | S b => chk_block s (Z.of_nat b * 512) 512 && chk_all s b
  end.

Lemma chk_block_ok : forall s base n, chk_block s base n = true ->
  forall k, (k < n)%nat -> (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s base n. induction n as [|n IH]; intros H k Hk; [lia|].
  cbn [chk_block] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Nat.eq_dec k n) as [->|NE]; [exact H1|]. apply IH; [exact H2|lia].
Qed.
Lemma chk_all_ok : forall s nb, chk_all s nb = true ->
  forall b k, (b < nb)%nat -> (k < 512)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (Z.of_nat b * 512 + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s nb. induction nb as [|nb IH]; intros H b k Hb Hk; [lia|].
  cbn [chk_all] in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct (Nat.eq_dec b nb) as [->|NE]; [exact (chk_block_ok _ _ _ H1 k Hk)|]. apply IH; [exact H2|lia|lia].
Qed.

(* (C)                    the check by a twin that walks a binary-integer index (z, z+1, ..) in place of
   base + Z.of_nat k with k a unary number; the digit test is the laid one; houter_chk carries its answer back to chk_all.
   No primitive-integer fact is cited. r2 port: the 11-15 proofs' LOCAL walkers and their asserts (BLK, OUT, CB, BR) are
   top-level here (hblk, houter, hblk_ok, houter_ok, houter_chk), so the r-x segment's check can be cut into pieces
   (houter_add) whose vm_compute and Qed each stay short. *)
Fixpoint hblk (s : PrimString.string) (n : nat) (z : Z) {struct n} : bool :=
  match n with
  | O => true
  | S k => andb (hex_nybble (PrimString.get s (Uint63Axioms.of_Z z)) <? 16)%N (hblk s k (z + 1))
  end.
Fixpoint houter (s : PrimString.string) (nb : nat) (z : Z) {struct nb} : bool :=
  match nb with O => true | S b => andb (hblk s 512%nat z) (houter s b (z + 512)) end.

Lemma hblk_ok : forall s n z, hblk s n z = true -> forall k, (k < n)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (z + Z.of_nat k))) <? 16)%N = true.
Proof.
  intros s n. induction n as [|n IH]; intros z H k Hk; [lia|].
  change (hblk s (S n) z)
    with (andb (hex_nybble (PrimString.get s (Uint63Axioms.of_Z z)) <? 16)%N (hblk s n (z + 1))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct k as [|k].
  - replace (z + Z.of_nat 0) with z by lia. exact H1.
  - replace (z + Z.of_nat (S k)) with (z + 1 + Z.of_nat k) by lia. exact (IH (z + 1) H2 k ltac:(lia)).
Qed.

Lemma houter_ok : forall s nb z, houter s nb z = true -> forall b, (b < nb)%nat -> forall k, (k < 512)%nat ->
  (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (z + (Z.of_nat b * 512 + Z.of_nat k)))) <? 16)%N = true.
Proof.
  intros s nb. induction nb as [|nb IH]; intros z H b Hb k Hk; [lia|].
  change (houter s (S nb) z) with (andb (hblk s 512%nat z) (houter s nb (z + 512))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct b as [|b].
  - replace (z + (Z.of_nat 0 * 512 + Z.of_nat k)) with (z + Z.of_nat k) by lia. exact (hblk_ok s 512%nat z H1 k Hk).
  - replace (z + (Z.of_nat (S b) * 512 + Z.of_nat k)) with (z + 512 + (Z.of_nat b * 512 + Z.of_nat k)) by lia.
    exact (IH (z + 512) H2 b ltac:(lia) k Hk).
Qed.

Lemma houter_chk : forall s nb, houter s nb 0 = true -> chk_all s nb = true.
Proof.
  assert (CB : forall s base n,
            (forall k, (k < n)%nat -> (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (base + Z.of_nat k))) <? 16)%N = true) ->
            chk_block s base n = true).
  { intros s base n. induction n as [|n IH]; intros H; [reflexivity|].
    cbn [chk_block]. apply andb_true_iff. split; [apply H; lia | apply IH; intros k Hk; apply H; lia]. }
  intros s nb HO.
  assert (P : forall b k, (b < nb)%nat -> (k < 512)%nat ->
            (hex_nybble (PrimString.get s (Uint63Axioms.of_Z (Z.of_nat b * 512 + Z.of_nat k))) <? 16)%N = true).
  { intros b k Hb Hk. exact (houter_ok s nb 0 HO b Hb k Hk). }
  clear HO. induction nb as [|nb IH]; [reflexivity|].
  cbn [chk_all]. apply andb_true_iff. split.
  - apply CB. intros k Hk. apply P; lia.
  - apply IH. intros b k Hb Hk. apply P; lia.
Qed.

Lemma houter_add : forall s a b z z', z' = z + Z.of_nat a * 512 ->
  houter s a z = true -> houter s b z' = true -> houter s (a + b) z = true.
Proof.
  intros s a. induction a as [|a IH]; intros b z z' EZ HA HB.
  - change (0 + b)%nat with b. replace z with z' by lia. exact HB.
  - change (S a + b)%nat with (S (a + b)).
    change (houter s (S a) z) with (andb (hblk s 512%nat z) (houter s a (z + 512))) in HA.
    apply andb_true_iff in HA. destruct HA as [H1 H2].
    change (houter s (S (a + b)) z) with (andb (hblk s 512%nat z) (houter s (a + b) (z + 512))).
    apply andb_true_iff. split; [exact H1|]. exact (IH b (z + 512) z' ltac:(lia) H2 HB).
Qed.

Lemma chunk0_hex : chk_all chunk0 624 = true.
Proof. Transparent chunk0.
  apply houter_chk. vm_compute. reflexivity.
Qed.

Lemma chunk0_nyb : forall j, 0 <= j < 319488 ->
  (hex_nybble (PrimString.get chunk0 (Uint63Axioms.of_Z j)) <? 16)%N = true.
Proof.
  intros j Hj. pose proof (chk_all_ok _ _ chunk0_hex (Z.to_nat (j / 512)) (Z.to_nat (j mod 512))) as H.
  replace (Z.of_nat (Z.to_nat (j / 512)) * 512 + Z.of_nat (Z.to_nat (j mod 512))) with j in H
    by (rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  apply H; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
          | apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia].
Qed.

(* r2 port: the 11-15 helper of_Z_small (to_Z (of_Z z) = z below 2^62) is dropped. Its proof cites Uint63.of_Z_spec,
   and with ltb_spec at its users that pulls the Uint63Axioms specification axioms. hex_byte_at's index bound
   (of_Z (2 i + 1) <? the chunk length) is checked instead by computation for every byte index of the chunk, blockwise
   like the digit check (ltblk, ltall, ltall_idx; lt_chunk0 / lt_chunk1). *)
Fixpoint ltblk (bnd : PrimInt63.int) (n : nat) (z : Z) {struct n} : bool :=
  match n with
  | O => true
  | S k => andb (Uint63Axioms.of_Z (2 * z + 1) <? bnd)%uint63 (ltblk bnd k (z + 1))
  end.
Fixpoint ltall (bnd : PrimInt63.int) (nb : nat) (z : Z) {struct nb} : bool :=
  match nb with O => true | S b => andb (ltblk bnd 512%nat z) (ltall bnd b (z + 512)) end.

Lemma ltblk_ok : forall bnd n z, ltblk bnd n z = true -> forall k, (k < n)%nat ->
  (Uint63Axioms.of_Z (2 * (z + Z.of_nat k) + 1) <? bnd)%uint63 = true.
Proof.
  intros bnd n. induction n as [|n IH]; intros z H k Hk; [lia|].
  change (ltblk bnd (S n) z) with (andb (Uint63Axioms.of_Z (2 * z + 1) <? bnd)%uint63 (ltblk bnd n (z + 1))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct k as [|k].
  - replace (z + Z.of_nat 0) with z by lia. exact H1.
  - replace (z + Z.of_nat (S k)) with (z + 1 + Z.of_nat k) by lia. exact (IH (z + 1) H2 k ltac:(lia)).
Qed.

Lemma ltall_ok : forall bnd nb z, ltall bnd nb z = true -> forall b, (b < nb)%nat -> forall k, (k < 512)%nat ->
  (Uint63Axioms.of_Z (2 * (z + (Z.of_nat b * 512 + Z.of_nat k)) + 1) <? bnd)%uint63 = true.
Proof.
  intros bnd nb. induction nb as [|nb IH]; intros z H b Hb k Hk; [lia|].
  change (ltall bnd (S nb) z) with (andb (ltblk bnd 512%nat z) (ltall bnd nb (z + 512))) in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  destruct b as [|b].
  - replace (z + (Z.of_nat 0 * 512 + Z.of_nat k)) with (z + Z.of_nat k) by lia. exact (ltblk_ok bnd 512%nat z H1 k Hk).
  - replace (z + (Z.of_nat (S b) * 512 + Z.of_nat k)) with (z + 512 + (Z.of_nat b * 512 + Z.of_nat k)) by lia.
    exact (IH (z + 512) H2 b ltac:(lia) k Hk).
Qed.

Lemma ltall_idx : forall bnd nb (i : N), ltall bnd nb 0 = true -> Z.of_N i < Z.of_nat nb * 512 ->
  (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? bnd)%uint63 = true.
Proof.
  intros bnd nb i H Hi.
  assert (Hb : (Z.to_nat (Z.of_N i / 512) < nb)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  assert (Hk : (Z.to_nat (Z.of_N i mod 512) < 512)%nat)
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  pose proof (ltall_ok bnd nb 0 H _ Hb _ Hk) as L.
  replace (Z.of_N (2 * i + 1))
    with (2 * (0 + (Z.of_nat (Z.to_nat (Z.of_N i / 512)) * 512 + Z.of_nat (Z.to_nat (Z.of_N i mod 512)))) + 1)
    by (rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  exact L.
Qed.

Lemma lt_chunk0 : ltall 319488%uint63 312 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma lt_chunk1 : ltall 1245184%uint63 1216 0 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hex_byte_at_chunk0 : forall i, (i < 159744)%N -> exists b, hex_byte_at chunk0 i = Some b.
Proof.
  intros i Hi. unfold hex_byte_at. cbv zeta. rewrite !chunk0_len.
  assert (L1 : (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? 319488)%uint63 = true).
  { apply (ltall_idx _ 312 i lt_chunk0). assert (E : Z.of_nat 312 = 312) by reflexivity. lia. }
  rewrite L1. cbn [orb].
  pose proof (chunk0_nyb (Z.of_N (2 * i)) ltac:(lia)) as N1. pose proof (chunk0_nyb (Z.of_N (2 * i + 1)) ltac:(lia)) as N2.
  rewrite N1, N2. cbn [andb]. eexists. reflexivity.
Qed.

(** the read-only data segment's bytes *)
Lemma ro_byte_seg0 : forall x, AddrAU.seg0_lo <= x < AddrAU.seg0_hi -> exists b, ro_byte asegs x b.
Proof.
  intros x Hx. unfold ro_byte.
  assert (WX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
  assert (RA : ro_addr asegs (wa x) = true) by (rewrite a_ro_addr, WX; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold seg_rom, memory_read. rewrite WX.
  change (Z.of_N 1) with 1. rewrite a_find_segment_1 by lia.
  replace ((AddrAU.seg0_lo <=? x) && (x + 1 <=? AddrAU.seg0_hi))%bool with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  fold seg0. rewrite seg0_readable, seg0_base, seg0_bytes.
  cbn [segment_read_bytes N.to_nat Pos.to_nat Pos.iter_op Nat.add segment_byte_at].
  set (off := Z.to_N (x - Z.of_N (Z.to_N AddrAU.seg0_lo))).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at].
  rewrite chunk0_len. change (Z.to_N (Uint63Axioms.to_Z 319488%uint63 / 2)) with 159744%N.
  assert (OFF : (off < 159744)%N) by (subst off; lia).
  rewrite (proj2 (N.ltb_lt _ _) OFF).
  destruct (hex_byte_at_chunk0 off OFF) as [b Hb]. rewrite Hb.
  exists b. split; [reflexivity | exact RA].
Qed.

(** the text segment [AddrAU.seg1_lo, AddrAU.seg1_hi), likewise (one hex chunk) *)
Definition seg1 : Segment := Tgt_checksum_fuzzer_dsl_asan_ubsan.Tgt_checksum_fuzzer_dsl_asan_ubsan_segment_001.
Definition chunk1 : PrimString.string := match seg_bytes seg1 with [c] => c | _ => RB6Dflt.empty end.
Lemma seg1_bytes : seg_bytes seg1 = [chunk1].
Proof. vm_compute. reflexivity. Qed.
Lemma chunk1_len : PrimString.length chunk1 = 1245184%uint63.
Proof. vm_compute. reflexivity. Qed.
Lemma seg1_readable : seg_readable seg1 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma seg1_base : seg_base seg1 = Z.to_N AddrAU.seg1_lo.
Proof. vm_compute. reflexivity. Qed.
Global Opaque chunk1.
(* r2 port: the r-x segment's digit check in 8 pieces of 304 blocks (one vm_compute of 2432 blocks took 4.7 s, its
   Qed 4.9 s); houter_add joins them; the statement is unchanged. *)
Lemma chunk1_hex_p0 : houter chunk1 304 (0 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p1 : houter chunk1 304 (1 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p2 : houter chunk1 304 (2 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p3 : houter chunk1 304 (3 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p4 : houter chunk1 304 (4 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p5 : houter chunk1 304 (5 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p6 : houter chunk1 304 (6 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex_p7 : houter chunk1 304 (7 * 304 * 512) = true.
Proof. Transparent chunk1. vm_compute. reflexivity. Qed.
Lemma chunk1_hex : chk_all chunk1 2432 = true.
Proof.
  apply houter_chk.
  apply (houter_add chunk1 304 _ (0 * 304 * 512) (1 * 304 * 512) eq_refl chunk1_hex_p0).
  apply (houter_add chunk1 304 _ (1 * 304 * 512) (2 * 304 * 512) eq_refl chunk1_hex_p1).
  apply (houter_add chunk1 304 _ (2 * 304 * 512) (3 * 304 * 512) eq_refl chunk1_hex_p2).
  apply (houter_add chunk1 304 _ (3 * 304 * 512) (4 * 304 * 512) eq_refl chunk1_hex_p3).
  apply (houter_add chunk1 304 _ (4 * 304 * 512) (5 * 304 * 512) eq_refl chunk1_hex_p4).
  apply (houter_add chunk1 304 _ (5 * 304 * 512) (6 * 304 * 512) eq_refl chunk1_hex_p5).
  apply (houter_add chunk1 304 _ (6 * 304 * 512) (7 * 304 * 512) eq_refl chunk1_hex_p6).
  exact chunk1_hex_p7.
Qed.
Lemma chunk1_nyb : forall j, 0 <= j < 1245184 ->
  (hex_nybble (PrimString.get chunk1 (Uint63Axioms.of_Z j)) <? 16)%N = true.
Proof.
  intros j Hj. pose proof (chk_all_ok _ _ chunk1_hex (Z.to_nat (j / 512)) (Z.to_nat (j mod 512))) as H.
  replace (Z.of_nat (Z.to_nat (j / 512)) * 512 + Z.of_nat (Z.to_nat (j mod 512))) with j in H
    by (rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
  apply H; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
          | apply Nat2Z.inj_lt; rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia].
Qed.
Lemma hex_byte_at_chunk1 : forall i, (i < 622592)%N -> exists b, hex_byte_at chunk1 i = Some b.
Proof.
  intros i Hi. unfold hex_byte_at. cbv zeta. rewrite !chunk1_len.
  assert (L1 : (Uint63Axioms.of_Z (Z.of_N (2 * i + 1)) <? 1245184)%uint63 = true).
  { apply (ltall_idx _ 1216 i lt_chunk1). assert (E : Z.of_nat 1216 = 1216) by reflexivity. lia. }
  rewrite L1. cbn [orb].
  pose proof (chunk1_nyb (Z.of_N (2 * i)) ltac:(lia)) as N1. pose proof (chunk1_nyb (Z.of_N (2 * i + 1)) ltac:(lia)) as N2.
  rewrite N1, N2. cbn [andb]. eexists. reflexivity.
Qed.
Lemma ro_byte_seg1 : forall x, AddrAU.seg1_lo <= x < AddrAU.seg1_hi -> exists b, ro_byte asegs x b.
Proof.
  intros x Hx. unfold ro_byte.
  assert (WX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
  assert (RA : ro_addr asegs (wa x) = true) by (rewrite a_ro_addr, WX; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold seg_rom, memory_read. rewrite WX.
  change (Z.of_N 1) with 1. rewrite a_find_segment_1 by lia.
  replace ((AddrAU.seg0_lo <=? x) && (x + 1 <=? AddrAU.seg0_hi))%bool with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace ((AddrAU.seg1_lo <=? x) && (x + 1 <=? AddrAU.seg1_hi))%bool with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  fold seg1. rewrite seg1_readable, seg1_base, seg1_bytes.
  set (off := Z.to_N (x - Z.of_N (Z.to_N AddrAU.seg1_lo))).
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes segment_byte_at].
  rewrite chunk1_len. change (Z.to_N (Uint63Axioms.to_Z 1245184%uint63 / 2)) with 622592%N.
  assert (OFF : (off < 622592)%N) by (subst off; lia).
  rewrite (proj2 (N.ltb_lt _ _) OFF).
  destruct (hex_byte_at_chunk1 off OFF) as [b Hb]. rewrite Hb.
  exists b. split; [reflexivity | exact RA].
Qed.

(** the whole read-only part [AddrAU.seg0_lo, AddrAU.seg1_hi) *)
Lemma ro_byte_img : forall x, AddrAU.seg0_lo <= x < AddrAU.seg1_hi -> exists b, ro_byte asegs x b.
Proof. intros x Hx. destruct (Z.lt_ge_cases x AddrAU.seg1_lo); [apply ro_byte_seg0 | apply ro_byte_seg1]; lia. Qed.

Lemma ro_bytes_img : forall n x, AddrAU.seg0_lo <= x -> x + Z.of_nat n <= AddrAU.seg1_hi -> exists bs, ro_bytes asegs x bs /\ length bs = n.
Proof.
  induction n as [|n IH]; intros x H1 H2; [exists []; split; [exact I | reflexivity]|].
  destruct (ro_byte_img x ltac:(lia)) as [b Hb]. destruct (IH (x + 1) ltac:(lia) ltac:(lia)) as (bs & Hbs & L).
  exists (b :: bs). split; [split; [exact Hb | exact Hbs] | cbn; lia].
Qed.

Lemma bytes_at_img : forall m n x, mem_inv asegs m -> AddrAU.seg0_lo <= x -> x + Z.of_nat n <= AddrAU.seg1_hi ->
  exists bs, bytes_at asegs m x bs /\ length bs = n.
Proof.
  intros m n x MI H1 H2. destruct (ro_bytes_img n x H1 H2) as (bs & R & L).
  exists bs. split; [apply ro_bytes_at; [exact MI | lia | rewrite L; lia | exact R] | exact L].
Qed.
