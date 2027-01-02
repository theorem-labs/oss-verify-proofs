(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: new file for libreac/fuzz_pcap: the address of musl's ofl_head (the head of
   the open-file list) in the two ASan images, as YI16.sink_head values. They are plain Definitions, not
   instances: an ASan file names the one it uses, and the plain image's global instance (YI5b.src0_sink_head)
   must not reach an ASan file. lib/A/PcapSinkHeadCheck.v checks both values against the images' code.
   Porter ruling (fuzz_state S0's form): this file also removes YI5b.src0_sink_head, the only global
   instance of YI16.sink_head in the union, from the typeclass_instances hints, globally, so a file that loads
   this one cannot fill an implicit sink_head with the plain image's value; an ASan proof must name its head
   (asan_sink_head / asan_ubsan_sink_head). (lib/U/Reusable/YI5b.src0_sink_head is an instance of a different
   class, lib/U/Reusable/YI16.sink_head; it cannot fill a lib/Reusable/YI16.sink_head argument.) *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the carried comment above was written for libreac/fuzz_pcap's file and names lib/A/PcapSinkHeadCheck.v, which this library lacks; no file of this library checks or loads the two definitions. The other comments of this file gave fuzz_pcap's ofl_head values and measurements made on working branches for fuzz_pcap: of the files that load this one, lib/A/PcapSinkHeadCheck.v, lib/A/PcapDriver.v and lib/A/AD2o.v, of the files that loaded it before, of lib/PcapAsanTop.v as the holder of the ASan statements' guard, and of the ASan statements' top terms, which use no implicit sink instance. They now give the values the two definitions hold, asan_sink_head's being lib/A/AMemFile.v's link_asink_head, say that no file of this library loads this one and that lib/LinkAsanTop.v holds the ASan statements' own guard, and no longer give those measurements. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YI16.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YI5b.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YI5c.
Local Open Scope Z_scope.

(* These guards act only in the files that load PcapSinkHeads, and no file of this library loads it. The ASan
   statements, lib/LinkAsanTop.v, hold their own guard, which removes YI5c.src0_sink, YI5b.src0_sink_head and
   YI5c.src0_sink_laws from the typeclass_instances hints. So these lines are protection for later edits, not a fix. *)
(* Both lines are global, not Local: the G2 sink-head guard must act in every importer (ruling of 2026-10-29
   11:35Z), since a Local form would protect only this file and leave a bare sink or sink_head argument in a
   consumer elaborating to the plain image's instance. In this library no file Requires this one, directly or
   through another file. The ASan statements
   do not load this file, so this guard cannot reach them. *)
#[global] Remove Hints YI5b.src0_sink_head : typeclass_instances.
#[global] Remove Hints YI5c.src0_sink : typeclass_instances.

(* fuzz_link.asan: ofl_head = 0x652308 (ofl_lock 0x652300 + 8), the head of A/AMemFile.v's link_asink_head. *)
Definition asan_sink_head : YI16.sink_head := {| YI16.sk_ofl_head := 0x652308 |}.

(* asan-ubsan: the definition's ofl_head is 0x651888; no other file of this library records the asan-ubsan image's ofl_lock or ofl_head. *)
Definition asan_ubsan_sink_head : YI16.sink_head := {| YI16.sk_ofl_head := 0x651888 |}.
