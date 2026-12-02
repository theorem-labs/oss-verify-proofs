(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Mem Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require Import IRepS IRepSK.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** inffixed.h's fixed tables in gzio's plain link *)
Definition LF_P : Z := 0x1291a.
Definition DF_P : Z := 0x1311a.

(** the inflate messages' strings in the plain link's .rodata (codes 10..27, each string found once) *)
Definition msgaP (c : Z) : Z :=
  match c with
  | 10 => 0x1058e | 11 => 0x1067a | 12 => 0x10526 | 13 => 0x10401 | 14 => 0x106d5 | 15 => 0x104f2
  | 16 => 0x1030a | 17 => 0x10469 | 18 => 0x106e9 | 19 => 0x102c7 | 20 => 0x105a5 | 21 => 0x103b4
  | 22 => 0x1061c | 23 => 0x10572 | 24 => 0x1033a | 25 => 0x102e1 | 26 => 0x10695 | 27 => 0x1053a
  | _ => 0
  end.

(** strm->msg for code [c]: NULL for MSG_NULL, else the code's string *)
Definition msgokP (c P : Z) : Prop := (c = MSG_NULL /\ P = 0) \/ (10 <= c <= 27 /\ P = msgaP c).

(** gzio's plain image is [0x10000, 0x3f000) (GzR / GzP's L_img) *)
Definition IMG_LO_P : Z := 0x10000.
Definition IMG_HI_P : Z := 0x60000.
Definition placedP (a n : Z) : Prop := 0 < a /\ (a + n <= IMG_LO_P \/ IMG_HI_P <= a).

Section InstRS.
Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

Definition zriSP (m : mem) (pv : Z) (z : zstrm) (s : inflate_state) (S W : Z) : Prop :=
  srepS psegs LF_P DF_P Z_drep.Z_ZCALLOC Z_drep.Z_ZCFREE placedP msgokP m pv z s S W.

(** the footprint GzContracts' laws name: the stream's private part, the block, the window once allocated *)
Definition zriSP_fp (pv S W : Z) (s : inflate_state) : list (Z * Z) :=
  (pv + GzRel.ZSTREAM_PUB, pv + GzRel.ZSTREAM_SIZE) :: (S, S + IS_SIZE_S)
  :: (if Z.eqb W 0 then [] else [(W, W + arr_len (is_window s))]).

Lemma zriSP_keep : forall m m' pv z s S W, zriSP m pv z s S W ->
  GzContracts.keeps psegs (zriSP_fp pv S W s) m m' -> zriSP m' pv z s S W.
Proof.
  intros m m' pv z s S W H K. unfold zriSP, zriSP_fp, GzRel.ZSTREAM_PUB, GzRel.ZSTREAM_SIZE in *.
  eapply srepS_keep; [exact H| exact K| left; reflexivity| right; left; reflexivity|].
  intros NZ. apply Z.eqb_neq in NZ. rewrite NZ. right; right; left; reflexivity.
Qed.

Lemma zriSP_frame : forall Wf m m' pv z s S W, zriSP m pv z s S W -> munch Wf m m' ->
  Forall (fun iv => disjoint_from Wf (fst iv) (snd iv - fst iv)) (zriSP_fp pv S W s) ->
  zriSP m' pv z s S W.
Proof.
  intros Wf m m' pv z s S W H M D. unfold zriSP, zriSP_fp, GzRel.ZSTREAM_PUB, GzRel.ZSTREAM_SIZE in *.
  inversion D as [|? ? D1 D23]; subst. inversion D23 as [|? ? D2 D3]; subst. cbn [fst snd] in D1, D2.
  eapply srepS_frame; [exact H| exact M| | |].
  - replace 64 with (pv + 112 - (pv + 48)) by lia. exact D1.
  - replace IS_SIZE_S with (S + IS_SIZE_S - S) by lia. exact D2.
  - intros NZ. apply Z.eqb_neq in NZ. rewrite NZ in D3. inversion D3 as [|? ? D4 _]; subst. cbn [fst snd] in D4.
    replace (arr_len (is_window s)) with (W + arr_len (is_window s) - W) by lia. exact D4.
Qed.

End InstRS.
