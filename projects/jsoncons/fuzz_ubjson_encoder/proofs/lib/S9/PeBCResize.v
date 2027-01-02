(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.StoreOk S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S9.IcptIfaceAB0 S8.L5Defs S8.L5Core S8.L5CoreKit S9.L5DefsAB0 S9.asan.L5CoreAB0S9.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PeLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S9.PmSpecsA S9.PeSpecsAb S8.HeapIfaceAEx S9.PeCTxtSpecsA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.S9 Require Import PeBCResize3.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module PECRSZB.
Section WithHeap.
Context {SCFG_P : ScfgP}.
Variables (L : asan_layout) (ar : asan_run) (C : asan_statics_cells) (IL : icpt_layout) (HI : asan_iface).
Hypothesis LY : PMB.layout L C.
Hypothesis HIok : HAJ.asan_iface_okR L ar C SCFG HI.
Hypothesis ICok : aicpt_ok L ar IL SCFG HI.
Hypothesis ILY : as0_icpt_layout IL.

Theorem cstr_resize_ok : PMB.opnew_spec L ar HI -> PMB.opdel_spec L ar HI -> @PECTXSA.cstr_resize_spec SCFG_P AsanUbsan.M.loaded_segments PeCLayoutB.CADDR_B L ar HI.
Proof.
  intros OPN OPD. unfold PECTXSA.cstr_resize_spec.
  intros fx R M model K LB FF LK Aw cr o n sp r tg s HH AM K0 ENT FRM FRS A10 A11 AO O8 VS TBOK Hn1 Hn2 CR KONT.
  destruct ENT as (Rra & RAok & Rsp & Rgp & Rtp & ASTK & STKSH). change (PMSPA.pm_scr 1) with 14336 in ASTK.
  rewrite L5K.rl1 in Rra. rewrite L5K.rl2 in Rsp. rewrite L5K.rl4 in Rtp. rewrite L5K.rl10 in A10. rewrite L5K.rl11 in A11.
  cbn [pa_str_resize PeCLayoutB.CADDR_B].
  exact (PECRSZ3B.resize_entry L ar C IL HI LY HIok ICok ILY R M model K LB FF LK Aw cr o n sp r tg s Rra RAok Rsp Rtp K0 ASTK AO O8 Hn1 Hn2 OPN OPD KONT
           fx AM HH A10 A11 VS TBOK CR).
Qed.
End WithHeap.
End PECRSZB.
