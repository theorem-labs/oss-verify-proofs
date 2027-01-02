(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/Lib/StoreFast.v, SHA-256
   4f424bcb6d07c384006eaa8b3c860bac373c69c452544bcdc1006e280b3dcbe7: new forms of its tactics lia3, tlia and
   transport_after_call_fast, over lia_fast; wf_munch_call is new. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/Core/Lib/WalkStore.v, SHA-256
   0a0dc6153e98ecd4a10f759af030595984e2fc6612423ac154be33b303cb053a: it loads the files of this folder. *)
(** * WalkStore: [WalkFast], and faster arithmetic for the tactics of [Lib/StoreFast.v].

    A file that imports this one gets the forms of [WalkFast] and these three; a file that only loads it keeps its own:
    - [lia3]: is [lia_fast] (see [WalkLia]);
    - [tlia]: is [lia_fast], first without and then with the hypotheses that the store tactics hide;
    - [transport_after_call_fast]: the footprint facts go first, with a quick [lia]. *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_ubsan_agrees_alloc_forced_only.Lib.Frame
  asan_ubsan_agrees_alloc_forced_only.Lib.Tac asan_ubsan_agrees_alloc_forced_only.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Export asan_ubsan_agrees_alloc_forced_only.Lib.WalkFast.

(** At a call with footprint [W]: each footprint fact [munch V m0 m] becomes one about the memory [m'] after the call.
    That [W] lies in [V] is asked with the plain facts of the context only; [transport_after_call_with] takes the facts
    for which that is not enough. *)
Ltac wf_munch_call W m m' MU :=
  repeat match goal with
  | H : munch ?V ?m0 m |- _ =>
      apply (munch_trans V m0 m m') in H;
      [ | apply (fun S => munch_weaken W V m m' S MU); unfold sub_fp; cbn [outside]; wf_keep_plain; intros; lia_fast ]
  end.

#[export] Ltac lia3 ::= lia_fast.
#[export] Ltac tlia ::=
  first [ lia_fast | match goal with _ : sf_hide _ |- _ => idtac end; sf_unhide; lia_fast ].
#[export] Ltac transport_after_call_fast segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  zh_gc;
  sf_hide_poison;
  wf_munch_call W m m' MU;
  transport_after_call_with segs m m' MU WM;
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
