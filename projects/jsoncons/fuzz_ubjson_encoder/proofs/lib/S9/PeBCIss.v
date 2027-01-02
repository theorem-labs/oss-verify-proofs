(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.AsanAcct S8.HeapIface S8.HeapIfaceA S8.HeapIfaceAEx S9.IcptIfaceAB0 S8.L5Defs S8.L5Core S8.L5CoreKit S8.L5KnA S8.L5LazyA S9.L5DefsAB0 S9.asan.L5CoreAB0S9 S9.asan.L5StepARB0S9.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PmLayout PeLayoutA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PmModel S8.PmStatics S8.PmStaticsA S8.HeapIfaceAEx S9.PmSpecsA S9.PeSpecsAb S9.PeBIssStmts S9.PeBIss1 S9.PeBIss2 S9.PeBCIss2 S9.PeBCIss3.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import PeCLayout PeCLayoutB.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S9.PeCSinkA S9.PeCModelA S8.PeCStaticsA S9.PeCSpecsA S9.PeCSpecsAb.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module PEBCISS.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Section WithHeap.
Context {SCFG_P : ScfgP}.
Variables (L : asan_layout) (ar : asan_run) (C : asan_statics_cells) (IL : icpt_layout) (HI : asan_iface).
Hypothesis LY : PMB.layout L C.
Hypothesis HIok : HAJ.asan_iface_okR L ar C SCFG HI.
Hypothesis ICok : aicpt_ok L ar IL SCFG HI.
Hypothesis ILY : as0_icpt_layout IL.

Theorem iss_ctor_c_ok : PMSPA.locale_ctor_spec RSEGS PeCLayoutB.CADDR_B L ar HI -> PMSPA.opnew_spec RSEGS PeCLayoutB.CADDR_B L ar HI -> PECSB.iss_ctor_c_spec L ar HI.
Proof.
  intros LOC' NEW'. assert (LOC : PMB.locale_ctor_spec L ar HI) by exact LOC'. assert (NEW : PMB.opnew_spec L ar HI) by exact NEW'. clear LOC' NEW'.
  unfold PECSB.iss_ctor_c_spec, PECSPA.iss_ctor_c_spec. cbn [pa_iss_ctor PeCLayoutB.CADDR_B].
  intros fx R M model K LB FF LK Aw cr ois os sp r s b l HH AM K0 ENT FRM FRS A10 A11 A12 AO AOS EOS O8 OS8 ODEF ACC VS INCL SZ LNG LEN BYT BASE LOCb CRED KONT.
  rewrite L5K.rl10 in A10. rewrite L5K.rl11 in A11. rewrite L5K.rl12 in A12.
  assert (PRE : PMBIS.pre L ar HI R M model K LB FF LK Aw cr ois os sp r s b).
  { exact (conj HH (conj AM (conj K0 (conj ENT (conj FRM (conj FRS (conj A10 (conj A11 (conj A12 (conj AO (conj AOS (conj EOS (conj O8 (conj OS8
           (conj ODEF (conj ACC (conj VS (conj INCL (conj SZ (conj LNG (conj BASE (conj LOCb CRED)))))))))))))))))))))). }
  assert (KT : PEBCIS2.kont_c L ar HI R M model K LB FF LK Aw cr ois sp r s b l) by exact KONT.
  apply (PMBIS1.head L ar C IL HI LY HIok ICok ILY LOC fx R M model K LB FF LK Aw cr ois os sp r s b PRE).
  intros fx1 R1 M1 model1 LK1 Aw1 MID.
  apply (PMBIS2.memsets L ar C HI LY HIok fx1 R M model K LB FF LK Aw cr ois os sp r s b R1 M1 model1 LK1 Aw1 PRE MID).
  intros fx2 R2 M2 model2 LK2 Aw2 MID2.
  destruct s as [n|c0 n p0].
  - exact (PEBCIS2.short_c L ar C HI LY HIok fx2 R M model K LB FF LK Aw cr ois os sp r n b R2 M2 model2 LK2 Aw2 l PRE KT LEN BYT MID2).
  - exact (PEBCIS3.long_c L ar C IL HI LY HIok ICok ILY NEW fx2 R M model K LB FF LK Aw cr ois os sp r c0 n p0 b R2 M2 model2 LK2 Aw2 l PRE KT LEN BYT MID2).
Qed.
End WithHeap.
End PEBCISS.
