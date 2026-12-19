(** * GzI.IInstRU — the inflate state relation on minigzip's UBSan image (pc-inflate U5 (b), 2026-11-04): the UBSan twin
      of GzI/IInstRS (       , plain), GzI/IRepS's [srepS] at DU/DUImg.psegs (= Tgt_minigzip_fuzzer_ubsan's segments; the
      same body as MgU.Lib.ImageU.usegs)

    - [LF_U] / [DF_U]: inffixed.h's lenfix / distfix (DU/AddrU's d_fixedtables__*, addrtab gen on        's r2s twin);
    - [msgaU]: inflate's message strings (DU/AddrU's d_lit_imsg_*, each found once in the image by addrtab's literal pass),
      codes 10..27 in IInstRS's order;
    - [placedU a n]: above 0 and outside the ubsan image [0x10000, 0x42000) (DU/AddrU img_lo / img_hi);
    - zalloc / zfree: DU/AddrU's f_zcalloc / f_zcfree;
    - [zriSU] / [zriSU_fp] / [zriSU_keep] / [zriSU_frame]: IInstRS's text at these constants. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Cells Mem Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DMU Require AddrU DUImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** inffixed.h's fixed tables in minigzip-ubsan *)
Definition LF_U : Z := AddrU.d_fixedtables__lenfix.
Definition DF_U : Z := AddrU.d_fixedtables__distfix.

(** the inflate messages' strings (codes 10..27) *)
Definition msgaU (c : Z) : Z :=
  match c with
  | 10 => AddrU.d_lit_imsg_incorrect_header_check | 11 => AddrU.d_lit_imsg_unknown_compression_method
  | 12 => AddrU.d_lit_imsg_invalid_window_size | 13 => AddrU.d_lit_imsg_unknown_header_flags_set
  | 14 => AddrU.d_lit_imsg_header_crc_mismatch | 15 => AddrU.d_lit_imsg_invalid_block_type
  | 16 => AddrU.d_lit_imsg_invalid_stored_block_lengths | 17 => AddrU.d_lit_imsg_too_many_length_or_distance_symbols
  | 18 => AddrU.d_lit_imsg_invalid_code_lengths_set | 19 => AddrU.d_lit_imsg_invalid_bit_length_repeat
  | 20 => AddrU.d_lit_imsg_invalid_code_missing_end_of_block | 21 => AddrU.d_lit_imsg_invalid_literal_lengths_set
  | 22 => AddrU.d_lit_imsg_invalid_distances_set | 23 => AddrU.d_lit_imsg_invalid_literal_length_code
  | 24 => AddrU.d_lit_imsg_invalid_distance_code | 25 => AddrU.d_lit_imsg_invalid_distance_too_far_back
  | 26 => AddrU.d_lit_imsg_incorrect_data_check | 27 => AddrU.d_lit_imsg_incorrect_length_check
  | _ => 0
  end.

(** strm->msg for code [c]: NULL for MSG_NULL, else the code's string *)
Definition msgokU (c P : Z) : Prop := (c = MSG_NULL /\ P = 0) \/ (10 <= c <= 27 /\ P = msgaU c).

(** minigzip-ubsan's image is [0x10000, 0x42000) *)
Definition IMG_LO_U : Z := AddrU.img_lo.
Definition IMG_HI_U : Z := AddrU.img_hi.
Definition placedU (a n : Z) : Prop := 0 < a /\ (a + n <= IMG_LO_U \/ IMG_HI_U <= a).

Section InstRU.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

Definition zriSU (m : mem) (pv : Z) (z : zstrm) (s : inflate_state) (S W : Z) : Prop :=
  srepS DUImg.psegs LF_U DF_U AddrU.f_zcalloc AddrU.f_zcfree placedU msgokU m pv z s S W.

(** the footprint GzContracts' laws name: the stream's private part, the block, the window once allocated *)
Definition zriSU_fp (pv S W : Z) (s : inflate_state) : list (Z * Z) :=
  (pv + GzRel.ZSTREAM_PUB, pv + GzRel.ZSTREAM_SIZE) :: (S, S + IS_SIZE_S)
  :: (if Z.eqb W 0 then [] else [(W, W + arr_len (is_window s))]).

Lemma zriSU_keep : forall m m' pv z s S W, zriSU m pv z s S W ->
  GzContracts.keeps DUImg.psegs (zriSU_fp pv S W s) m m' -> zriSU m' pv z s S W.
Proof.
  intros m m' pv z s S W H K. unfold zriSU, zriSU_fp, GzRel.ZSTREAM_PUB, GzRel.ZSTREAM_SIZE in *.
  eapply srepS_keep; [exact H| exact K| left; reflexivity| right; left; reflexivity|].
  intros NZ. apply Z.eqb_neq in NZ. rewrite NZ. right; right; left; reflexivity.
Qed.

Lemma zriSU_frame : forall Wf m m' pv z s S W, zriSU m pv z s S W -> munch Wf m m' ->
  Forall (fun iv => disjoint_from Wf (fst iv) (snd iv - fst iv)) (zriSU_fp pv S W s) ->
  zriSU m' pv z s S W.
Proof.
  intros Wf m m' pv z s S W H M D. unfold zriSU, zriSU_fp, GzRel.ZSTREAM_PUB, GzRel.ZSTREAM_SIZE in *.
  inversion D as [|? ? D1 D23]; subst. inversion D23 as [|? ? D2 D3]; subst. cbn [fst snd] in D1, D2.
  eapply srepS_frame; [exact H| exact M| | |].
  - replace 64 with (pv + 112 - (pv + 48)) by lia. exact D1.
  - replace IS_SIZE_S with (S + IS_SIZE_S - S) by lia. exact D2.
  - intros NZ. apply Z.eqb_neq in NZ. rewrite NZ in D3. inversion D3 as [|? ? D4 _]; subst. cbn [fst snd] in D4.
    replace (arr_len (is_window s)) with (W + arr_len (is_window s) - W) by lia. exact D4.
Qed.

End InstRU.
