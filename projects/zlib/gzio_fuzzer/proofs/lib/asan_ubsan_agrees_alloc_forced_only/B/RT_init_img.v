(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_init_img.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 8 of its 42 lines of code are new or changed and 52 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/RT_init_img.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import HandoffImage R_intalloc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct AsanPlanImagesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_init_img () := KReplay.lz_vm "##,TK47Corelib4Init5Logic2eq01I!s@19Datatypes4bool00K!sFA!sf3!t$,0C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B<HandoffImage9seg_rw_ok!t3o3Lib6!t-$A5bsegsC56Stdlib6ZArith6BinInt1Z3add!uUq:R_int!s?$3IAP!w<,7Numbers7BinNums1Z02!sD=8positive!sKI3!sKG1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma seg_rw_byte_win : forall z, 0xc8000 <= z < 0x627000 -> seg_rw_byte bsegs z = true.
Proof.
  intros z Hz. assert (Hu : bv_unsigned (wa z) = z) by (apply wa_unsigned; lia).
  pose proof (asan_rw_window (fun _ => None) (wa z) ltac:(rewrite Hu; lia)) as W.
  unfold wview in W. change ASEGS with bsegs in W. rewrite Hu in W. cbv beta iota in W. unfold seg_rw_byte.
  destruct (find_segment bsegs z 1) as [s|] eqn:F; [|exfalso; apply W; reflexivity].
  destruct (seg_writable s) eqn:Ew; [|exfalso; apply W; reflexivity].
  destruct (segment_byte_at (seg_bytes s) (Z.to_N (z - Z.of_N (seg_base s)))) eqn:Eb; [|exfalso; apply W; reflexivity].
  assert (Er : seg_readable s = true).
  { apply find_segment_some_spec in F as (Hin & _). change bsegs with ASEGS in Hin. rewrite asan_segs_eq in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_readable seg_writable seg_perms string_has Ascii.eqb Tgt_gzio_fuzzer_both_segment_000 Tgt_gzio_fuzzer_both_segment_001
           Tgt_gzio_fuzzer_both_segment_002 Tgt_gzio_fuzzer_both_segment_003] in Ew |- *; first [reflexivity | discriminate]. }
  rewrite Er. reflexivity.
Qed.

Lemma seg_rw_go_win : forall f a, 0xc8000 <= a -> a + Z.of_nat f <= 0x627000 -> seg_rw_go bsegs a f = true.
Proof.
  induction f as [|f IH]; intros a H1 H2; cbn [seg_rw_go]; [reflexivity|].
  rewrite (seg_rw_byte_win a ltac:(lia)), (IH (a + 1) ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Lemma seg_rw_ok_win : forall a n, 0xc8000 <= a -> 0 <= n -> a + n <= 0x627000 -> seg_rw_ok bsegs a n = true.
Proof.
  intros a n H1 H2 H3. unfold seg_rw_ok. rewrite (seg_rw_go_win (Z.to_nat n) a H1 ltac:(rewrite Z2Nat.id by lia; lia)).
  rewrite (proj2 (Z.leb_le 0 a) ltac:(lia)), (proj2 (Z.leb_le 0 n) H2), (proj2 (Z.leb_le (a + n) (2 ^ 64)) ltac:(lia)). reflexivity.
Qed.

Lemma seg_rw_IAP1 : seg_rw_ok bsegs (IAP + 8) 0x40000 = true.
Proof.
ltac2:(KReplay.run1z (kr_t_RT_init_img ()) [] "##%1p%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Ig004fg005Cg006`S12g007>S13Q!s%$g007cO1O1O1S14O1O2Q12Q!sD'!s%I4!sf%!s$>3Q11O3do").
Qed.
Lemma seg_rw_IAP2 : seg_rw_ok bsegs (IAP + 0x40040) 0xd80 = true.
Proof.
vm_compute. reflexivity. Qed.
Lemma seg_rw_IAP3 : seg_rw_ok bsegs (IAP + 0x40dc0) 0x40248 = true.
Proof.
ltac2:(KReplay.run1z (kr_t_RT_init_img ()) [] "##%rp%1g0000g000JS1!s-$jS11O2g001JQ!s8$1dg003Ig004fg005Cg006`S12g007>S13Q!s%1g008HS14Q!s%&3!s/-!sO37cO1!s$,S15!s5/!s$22Q12!se-4!s/=!sl?3Q11O3do").
Qed.
