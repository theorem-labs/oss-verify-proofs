(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/RT_init_img.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 8 of its 42 lines of code are new or changed and 5 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/RT_init_img.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import HandoffImage R_intalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_asan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanAcct AsanPlanImages.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_init_img () := KReplay.lz_vm "##,BK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A<HandoffImage9seg_rw_ok!t,i3Lib6!t$$A5asegsC56Stdlib6ZArith6BinInt1Z3add!uIk:R_int!s?$3IAP!w&,7Numbers7BinNums1Z02!sD=8positive!sKI3!sKG1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma seg_rw_byte_win : forall z, 0xc5000 <= z < 0x624000 -> seg_rw_byte asegs z = true.
Proof.
  intros z Hz. assert (Hu : bv_unsigned (wa z) = z) by (apply wa_unsigned; lia).
  pose proof (asan_rw_window (fun _ => None) (wa z) ltac:(rewrite Hu; lia)) as W.
  unfold wview in W. change ASEGS with asegs in W. rewrite Hu in W. cbv beta iota in W. unfold seg_rw_byte.
  destruct (find_segment asegs z 1) as [s|] eqn:F; [|exfalso; apply W; reflexivity].
  destruct (seg_writable s) eqn:Ew; [|exfalso; apply W; reflexivity].
  destruct (segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s)))) eqn:Eb; [|exfalso; apply W; reflexivity].
  assert (Er : seg_readable s = true).
  { apply find_segment_some_spec in F as (Hin & _). change asegs with ASEGS in Hin. rewrite asan_segs_eq in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_readable seg_writable seg_perms string_has Ascii.eqb Tgt_gzio_fuzzer_asan_segment_000 Tgt_gzio_fuzzer_asan_segment_001
           Tgt_gzio_fuzzer_asan_segment_002 Tgt_gzio_fuzzer_asan_segment_003] in Ew |- *; first [reflexivity | discriminate]. }
  rewrite Er. reflexivity.
Qed.

Lemma seg_rw_go_win : forall f a, 0xc5000 <= a -> a + Z.of_nat f <= 0x624000 -> seg_rw_go asegs a f = true.
Proof.
  induction f as [|f IH]; intros a H1 H2; cbn [seg_rw_go]; [reflexivity|].
  rewrite (seg_rw_byte_win a ltac:(lia)), (IH (a + 1) ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Lemma seg_rw_ok_win : forall a n, 0xc5000 <= a -> 0 <= n -> a + n <= 0x624000 -> seg_rw_ok asegs a n = true.
Proof.
  intros a n H1 H2 H3. unfold seg_rw_ok. rewrite (seg_rw_go_win (Z.to_nat n) a H1 ltac:(rewrite Z2Nat.id by lia; lia)).
  rewrite (proj2 (Z.leb_le 0 a) ltac:(lia)), (proj2 (Z.leb_le 0 n) H2), (proj2 (Z.leb_le (a + n) (2 ^ 64)) ltac:(lia)). reflexivity.
Qed.

Lemma seg_rw_IAP1 : seg_rw_ok asegs (IAP + 8) 0x40000 = true.
Proof.
ltac2:(KReplay.run1z (kr_t_RT_init_img ()) [] "##%1p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Cg004Zg0057g006NS12g006lS13Q!s%$g007QO1O1O1S14O1O2Q12Q!sD'!s%I4!sf%!s$>3Q11O3do").
Qed.
Lemma seg_rw_IAP2 : seg_rw_ok asegs (IAP + 0x40040) 0xd80 = true.
Proof.
vm_compute. reflexivity. Qed.
Lemma seg_rw_IAP3 : seg_rw_ok asegs (IAP + 0x40dc0) 0x40248 = true.
Proof.
ltac2:(KReplay.run1z (kr_t_RT_init_img ()) [] "##%rp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Cg004Zg0057g006NS12g006lS13Q!s%1g0086S14Q!s%&3!s/-!sO37QO1!s$,S15!s5/!s$22Q12!se-4!s/=!sl?3Q11O3do").
Qed.
