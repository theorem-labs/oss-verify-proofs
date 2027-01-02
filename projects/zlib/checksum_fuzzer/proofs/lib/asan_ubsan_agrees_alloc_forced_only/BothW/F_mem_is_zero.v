(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; mem_is_zero_spec proved from the shared walk
   zshared/MizPShared.v; the lemmas no other file uses removed; the walk's image range given as arguments (MizPShared);
   its .rodata data addresses written as the build's .rodata section start (Symbols.v) plus an offset; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 2 section lemmas. Addresses of this build written as names of its
   symbol module, Symbols.AsanUbsan; 2 duplicate tactics deleted (one copy of each is kept in
   asan_agrees_alloc_forced_only/AsanW/ShadowTac.v and asan_agrees_alloc_forced_only/Lib/Step.v). *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg RtCells.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt MizPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.
Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  end.

Section CANSEC1. Context {rc : runConstT}.
Lemma _ZN11__sanitizer11mem_is_zeroEPKcm_code_AU : OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_ok
  bsegs Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm
    (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items
  (Symbols.AsanUbsan.Sec.s_rodata + 0x31e6)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x811e)%Z
    Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.

Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_at ?sg ?x (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.CodeAt.code_okb_sound sg x l ltac:(vm_compute; reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.


Section CANSEC2. Context {rc : runConstT}.
Definition mem_is_zero_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z).
  Notation B := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 16)%Z.
  Hypothesis SB : shadow_bytes m B (B + n) (fun _ => 0%Z).
  Hypothesis BLO : (0x5f7000 <= B)%Z.
  Hypothesis SEP : (B + n <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B)%Z.
  Hypothesis SZ : (n <= 2^40)%Z.
  Hypothesis BHI : (B + n + 8 <= 2^64)%Z.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG B n.

  Notation POST := (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m).



  Section Loops.
    Variables (m1 : word -> option byte) (junk8 : list byte).
    Hypothesis FR : rw_cells bsegs m1 (bv_unsigned sp + -16) [CB 8 junk8; C8 ra].
    Hypothesis ST1 : stk bsegs m1 lo (bv_unsigned sp + -16).
    Hypothesis MU1 : munch [(bv_unsigned sp + -16, bv_unsigned sp)]%Z m m1.
    Hypothesis WM1 : wmono bsegs m m1.
    Hypothesis MI1 : mem_inv bsegs m1.
    Hypothesis SB1 : shadow_bytes m1 B (B + n) (fun _ => 0%Z).
    Variables (AB AE : Z).
    Hypothesis RAB : (B <= AB <= B + 7 /\ AB mod 8 = 0)%Z.
    Hypothesis RAE : (B + n - 7 <= AE <= B + n /\ AE mod 8 = 0)%Z.
    Hypothesis BB : (0 <= B /\ B + n <= 2^64 /\ 0 <= n)%Z.
    Hypothesis LO0 : (0 <= lo)%Z.

    Notation AT pc x10 x11 x12 x13 x14 x15 x16 :=
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 x15 x16 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 pc) fc None m1 (seg_rom bsegs)).












  End Loops.


End Proofs.

Lemma mem_is_zero_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z),
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) ->
  (lo <= bv_unsigned sp - 16)%Z ->
  shadow_bytes m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a1) (fun _ => 0%Z) ->
  (0x5f7000 <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a1 <= 2^40)%Z ->
  (bv_unsigned a0 + bv_unsigned a1 + 8 <= 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a0) (bv_unsigned a1) ->
  evtF bsegs RNG (mem_is_zero_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared.MizPShared.mem_is_zero_spec bsegs 0x5f7000
    Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm
    (Symbols.AsanUbsan.Sec.s_rodata + 0x31e6)%Z (Symbols.AsanUbsan.Sec.s_rodata + 0x811e)%Z
      Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy (proj1
    _ZN11__sanitizer11mem_is_zeroEPKcm_code_AU) (proj2 _ZN11__sanitizer11mem_is_zeroEPKcm_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
