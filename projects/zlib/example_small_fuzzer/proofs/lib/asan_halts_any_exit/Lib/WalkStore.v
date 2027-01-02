(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/asan_agrees/Lib/StoreFast.v, SHA-256
   4f424bcb6d07c384006eaa8b3c860bac373c69c452544bcdc1006e280b3dcbe7: new forms of its tactics lia3, tlia and
   transport_after_call_fast, over lia_fast; wf_munch_call is new. *)
(* Modified by Theorem Labs, 2027-01: made from
   projects/zlib/compress_roundtrip_full_fuzzer/proofs/lib/Core/Lib/WalkStore.v, SHA-256
   0a0dc6153e98ecd4a10f759af030595984e2fc6612423ac154be33b303cb053a and
   projects/zlib/example_small_fuzzer/proofs/lib/asan_halts_any_exit/Lib/StoreFast.v, SHA-256
   81b6d2b7a8cef2190fa2d327e04b7c49d16906a3f92d11f5e0adb2a42c01ef9c: the first one's text over the files of this
   folder; transport_after_call_with is the loop of transport_after_call_fast of the second one. *)
(** * WalkStore: [WalkFast], and faster arithmetic for the tactics of [Lib/StoreFast.v].

    A file that imports this one gets the forms of [WalkFast] and these three; a file that only loads it keeps its own:
    - [lia3]: is [lia_fast] (see [WalkLia]);
    - [tlia]: is [lia_fast], first without and then with the hypotheses that the store tactics hide;
    - [transport_after_call_fast]: the footprint facts go first, with a quick [lia]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib Require Import asan_halts_any_exit.Lib.Frame
  asan_halts_any_exit.Lib.Tac asan_halts_any_exit.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib Require Export asan_halts_any_exit.Lib.WalkFast.

(** The loop of [transport_after_call_fast] of [Lib/StoreFast.v], as a tactic of its own. *)
Ltac transport_after_call_with segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H;
              [ | eapply (munch_weaken W Wq m m');
                [ unfold sub_fp; cbn [outside];
                  first [ intros; Zify.zify; xlia zchecker
                        | sf_unhide; zify_prune_plain; intros; Zify.zify; xlia zchecker
                        | intros; tslia ]
                | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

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
