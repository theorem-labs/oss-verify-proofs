(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * I3bL1.DecBytes — the lax deflate decoder's output is bytes (              ,           ;        I3b link 1). NEW.

    [dec_stream_fuel_bytes]: from a byte accumulator, every block the lax decoder walks appends bytes: a stored
    block's payload is read 8 bits at a time, a literal symbol is below 256, and a back-reference copies bytes
    already out. RT's trailer lemmas need the checksum of the output in range, which needs the output to be bytes. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec.
Local Open Scope Z_scope.

Definition zbytes (l : list Z) : Prop := Forall (fun b => 0 <= b < 256) l.

Definition lit_ok (s : lz_sym) : Prop := match s with LzLit b => 0 <= b < 256 | _ => True end.

Lemma lz_copy_bytes : forall acc len dist, zbytes acc -> zbytes (lz_copy acc len dist).
Proof.
  intros acc len dist H. unfold zbytes, lz_copy in *. rewrite Forall_forall in *.
  intros x Hx. apply in_map_iff in Hx. destruct Hx as (i & <- & _).
  destruct (Nat.lt_ge_cases (length acc - dist + i mod dist) (length acc)) as [L|L].
  - apply H. apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.

Lemma resolve_lz_bytes : forall syms acc out,
  Forall lit_ok syms -> zbytes acc -> resolve_lz syms acc = Some out -> zbytes out.
Proof.
  induction syms as [|s syms IH]; intros acc out HS HA H.
  - cbn [resolve_lz] in H. injection H as <-. exact HA.
  - inversion HS as [|s' syms' Hs HS' Es]; subst s' syms'.
    destruct s as [b|len dist|]; cbn [resolve_lz] in H.
    + apply (IH (acc ++ [b]) out HS'); [|exact H].
      unfold zbytes in *. apply Forall_app. split; [exact HA|]. constructor; [exact Hs | constructor].
    + destruct ((dist =? 0)%nat || (length acc <? dist)%nat); [discriminate H|].
      apply (IH (acc ++ lz_copy acc len dist) out HS'); [|exact H].
      unfold zbytes in *. apply Forall_app. split; [exact HA|]. exact (lz_copy_bytes acc len dist HA).
    + injection H as <-. exact HA.
Qed.

Lemma decode_lit_len_ok : forall ll dl bits s r, decode_lit_len ll dl bits = Some (s, r) -> lit_ok s.
Proof.
  intros ll dl bits s r H. unfold decode_lit_len in H.
  destruct (hdecode (code_table ll 15%nat) bits) as [[sym r1]|]; [|discriminate H].
  destruct (Nat.ltb sym 256) eqn:E.
  - injection H as <- _. cbn [lit_ok]. apply Nat.ltb_lt in E. lia.
  - destruct (Nat.eqb sym 256); [injection H as <- _; exact I|].
    destruct (read_extra length_base length_extra (sym - 257)%nat r1) as [[len r2]|]; [|discriminate H].
    destruct (hdecode (code_table dl 15%nat) r2) as [[dsym r3]|]; [|discriminate H].
    destruct (read_extra dist_base dist_extra dsym r3) as [[dist r4]|]; [|discriminate H].
    injection H as <- _. exact I.
Qed.

Lemma decode_symbols_fuel_ok : forall f ll dl bits syms r,
  decode_symbols_fuel f ll dl bits = Some (syms, r) -> Forall lit_ok syms.
Proof.
  induction f as [|f IH]; intros ll dl bits syms r H; [discriminate H|].
  cbn [decode_symbols_fuel] in H.
  destruct (decode_lit_len ll dl bits) as [[s r1]|] eqn:E; [|discriminate H].
  pose proof (decode_lit_len_ok ll dl bits s r1 E) as Hs.
  destruct (lz_is_end s).
  - injection H as <- _. constructor; [exact Hs | constructor].
  - destruct (decode_symbols_fuel f ll dl r1) as [[syms' r']|] eqn:E2; [|discriminate H].
    injection H as <- _. constructor; [exact Hs | exact (IH ll dl r1 syms' r' E2)].
Qed.

(* generic in the lengths: never unify against decode_symbols at the concrete fixed lengths (that whnf's the
   fixed code table) *)
Lemma decode_symbols_ok : forall ll dl bits syms r,
  decode_symbols ll dl bits = Some (syms, r) -> Forall lit_ok syms.
Proof.
  intros ll dl bits syms r H. unfold decode_symbols in H.
  exact (decode_symbols_fuel_ok (S (length bits)) ll dl bits syms r H).
Qed.

Lemma decode_stored_bytes : forall bits payload r, decode_stored bits = Some (payload, r) -> zbytes payload.
Proof.
  intros bits payload r H. unfold decode_stored in H.
  destruct (read_bits 16%nat (align_byte bits)) as [[len r1]|]; [|discriminate H].
  destruct (read_bits 16%nat r1) as [[nlen r2]|]; [|discriminate H].
  destruct (Z.eqb (Z.lxor len nlen) 65535); [|discriminate H].
  exact (read_bytes_u8 _ _ _ _ H).
Qed.

Lemma dec_blk_bytes : forall bits acc fin out r,
  zbytes acc -> dec_blk bits acc = Some (fin, out, r) -> zbytes out.
Proof.
  intros bits acc fin out r HA H. unfold dec_blk in H.
  destruct (read_bits 1%nat bits) as [[bf r1]|]; [|discriminate H].
  destruct (read_bits 2%nat r1) as [[bt r2]|]; [|discriminate H].
  cbv zeta in H.
  destruct (Z.eqb bt 0).
  { destruct (decode_stored r2) as [[payload r3]|] eqn:E3; [|discriminate H].
    injection H as _ <- _. unfold zbytes in *. apply Forall_app. split; [exact HA|].
    exact (decode_stored_bytes r2 payload r3 E3). }
  destruct (Z.eqb bt 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2) as [[syms r3]|] eqn:E3; [|discriminate H].
    destruct (resolve_lz syms acc) as [o|] eqn:E4; [|discriminate H].
    injection H as _ <- _.
    exact (resolve_lz_bytes syms acc o (decode_symbols_ok fixed_lit_lengths fixed_dist_lengths r2 syms r3 E3) HA E4). }
  destruct (Z.eqb bt 2); [|discriminate H].
  destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|]; [|discriminate H].
  destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4; [|discriminate H].
  destruct (resolve_lz syms acc) as [o|] eqn:E5; [|discriminate H].
  injection H as _ <- _.
  exact (resolve_lz_bytes syms acc o (decode_symbols_ok lit dst r3 syms r4 E4) HA E5).
Qed.

Lemma dec_stream_fuel_bytes : forall f bits acc X rem,
  zbytes acc -> dec_stream_fuel f bits acc = Some (X, rem) -> zbytes X.
Proof.
  induction f as [|f IH]; intros bits acc X rem HA H; [discriminate H|].
  cbn [dec_stream_fuel] in H.
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:EB; [|discriminate H].
  pose proof (dec_blk_bytes bits acc fin acc' r HA EB) as HA'.
  destruct fin.
  - injection H as <- _. exact HA'.
  - exact (IH r acc' X rem HA' H).
Qed.

Lemma dec_stream_rem_bytes : forall bits X rem, dec_stream_rem bits = Some (X, rem) -> zbytes X.
Proof.
  intros bits X rem H. unfold dec_stream_rem, dec_stream_from in H.
  exact (dec_stream_fuel_bytes _ bits [] X rem (Forall_nil _) H).
Qed.
