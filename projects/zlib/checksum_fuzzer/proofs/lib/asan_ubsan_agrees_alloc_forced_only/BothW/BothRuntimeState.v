(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: ADepotIface named from its one definition in lib/A/Prog/AGen.v; its Require lines
   and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only)
   word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in
   two. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 30
   section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; 3
   duplicate definitions deleted (one copy of each is kept in asan_agrees_alloc_forced_only/Lib/Bytes.v and
   asan_agrees_alloc_forced_only/Lib/RunConst.v); 52 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 7
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets; 2 duplicate definitions deleted (one copy of each is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and asan_agrees_alloc_forced_only/Spec/AsanEmbed.v); a duplicate
   definition that no file uses deleted (one copy stays in asan_agrees_alloc_forced_only/AsanW/ARep.v). *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11
   section lemmas. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; 2
   duplicate definitions deleted (one copy of each is kept in asan_agrees_alloc_forced_only/Spec/AsanCtrl.v and
   asan_agrees_alloc_forced_only/Spec/AsanEmbed.v); 15 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 16
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 5 Local redefinitions of tactics from Stdlib's Zify, PreOmega and Lia and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/AsanW/AModelFacts.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 57 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; a duplicate definition deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Spec/AsanCtrl.v); 19 definitions and lemmas that only the ck/ copies used moved to
   ck/C8.v; its Require of AQConst, which leaves, dropped. *)
(* Modified by Theorem Labs, 2026-12: 8 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 5 comments are removed in the modules ADepot_iface (1), ADepot
   (1), ARep (1), AHeapP (1), ARepFrame (1); a new comment says what the modules hold; the proofs are the sources' own;
   the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADepot_iface.v,
   sha256 effffccb313ead8d8b4897e4f465094aaa5a543a40b9adeff1616d0cb3d04b91;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADepot.v,
   sha256 bf42f192f345d463ef2dcb68d0defd9259be5f7c732f52773961ba3fa929f334;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ALayout.v,
   sha256 0e4b298e248937a9acce4e2348fc8e75cee32f48650aeb6b41aaac8044d188d7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARep.v,
   sha256 f3560977c246ccde67d980a809e77aa68f3c7945dbd4b0787cbfa9186bc6d353;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AHeapP.v,
   sha256 0e40776d48cf8b11dcc5d2c2bca11b2eb16ba6544722eb285607ba42542bcec7;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepKit.v,
   sha256 09ff1afe30c097f09900dc3e2d4d614217d99655c63fce2deabfd2f8998a172b;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepFrame.v,
   sha256 f538d28e87e0621d4bf985bcdf2f9460f7132092c1e3bb3401e5fd0bdffe54a5;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepQ.v,
   sha256 7a4643ea4f06907d3d655e3d5142f4b008132ce9e0d87640d1f87c3c236b2f29. *)
(* 8 modules, each named after the file that it was; other files name them BothRuntimeState.<module>. What they hold:
   - the state of the sanitizer runtime's allocator and stack depot in the ASan+UBSan build, and lemmas about it:
     ADepot, ALayout, ARep, AHeapP, ARepKit, ARepFrame, ARepQ;
   - the statements of StackDepotPut's contract, and that writes elsewhere keep the stack depot's state, in the
     ASan+UBSan build: ADepot_iface. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Arr ITree Nodes Decode Tac InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF StepF ITreeA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg ABase ABytes
  ACanary.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require AsanCtrl STree AsanEmbed.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AModelFacts.

Module ADepot_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import ExecF StepF.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation ADEPOT_PUT := Symbols.AsanUbsan.s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE (only parsing).
Notation ADEPOT_LO := Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE (only parsing).
Notation ADEPOT_HI := Symbols.AsanUbsan.Sec.s_bss_p5255d0 (only parsing).
Notation ADEPOT_STACK := 1024 (only parsing).

Notation adepot_W L sp :=
  ([(sp - ADEPOT_STACK, sp); (ADEPOT_LO, ADEPOT_HI);
    (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z) (only parsing).

Section CANSEC1. Context {rc : runConstT}.
Definition depot_put_post (L : alayout) (ADEPOT : alayout -> amem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 id) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (adepot_W L (bv_unsigned sp)) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ 0 < id < 2^31
    /\ ADEPOT L m'.

Definition depot_put_stmt (ADEPOT : alayout -> amem -> Prop) : Prop :=
  forall (L : alayout) RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo T sz pc : Z) (tb : list word) (tr : list Z),
  stk bsegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - ADEPOT_STACK ->
  mem_inv bsegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 T -> a1 = Z_to_bv 64 sz ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  u64arr bsegs m T tb -> length tb = 255%nat ->
  map bv_unsigned (firstn (S (length tr)) tb) = pc :: tr ->
  In (pc :: tr) (al_U L) ->
  bv_unsigned sp <= T -> T + 2040 <= 2^47 ->
  ADEPOT L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  rng RNG 0x10000 0x5e7000 -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG T 2040 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  evtF bsegs RNG (depot_put_post L ADEPOT ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ADEPOT_PUT) fc None m (seg_rom bsegs)).

Definition depot_frame_stmt (ADEPOT : alayout -> amem -> Prop) : Prop :=
  forall L m m' (W : list (Z * Z)),
    ADEPOT L m -> munch W m m' -> wmono bsegs m m' ->
    Forall (fun iv => forall a, fst iv <= a < snd iv ->
                         ~ (ADEPOT_LO <= a < ADEPOT_HI) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                         /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
    ADEPOT L m'.

End CANSEC1.
Notation ADepotIface := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_ADepotIface.ADepotIfaceG depot_put_stmt depot_frame_stmt).
Notation mkADepotIface := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_ADepotIface.mkADepotIfaceG depot_put_stmt depot_frame_stmt).
Export OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_ADepotIface.
End ADepot_iface.

Module ADepot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr.
Import ExecF StepF.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  BothRuntimeState.ADepot_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.

Section CANSEC2. Context {rc : runConstT}.









Record dstate := mkD {
  dN : Z;
  dhd : Z -> Z;
  dhs : Z -> Z;
  dlk : Z -> Z;
  dsid : Z -> Z;
  dtf : Z
}.






















End CANSEC2.
End ADepot.

Module ALayout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.State.
Import AsanCtrl.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac ZifyLit.zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition al_res (L : alayout) : Z := 4096 * al_V L 221%nat.
Definition al_dtls (L : alayout) : Z := 4096 * al_V L 323%nat.
End CANSEC1.
Notation ARES_LEN := 137439023104 (only parsing).
Notation AOBJ_LO := 17594333499392 (only parsing).

Section CANSEC2. Context {rc : runConstT}.
Definition adisj (a1 n1 a2 n2 : Z) : Prop := a1 + n1 <= a2 \/ a2 + n2 <= a1.
Definition aobj (a n : Z) : Prop := a mod 4096 = 0 /\ 4096 <= a /\ a + n <= ATOP /\ sclr a n /\ iclr a n.
Lemma aobj_img : forall a n, aobj a n -> 0x10000 <= n -> AIMG_HI <= a.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros a n (_ & H1 & _ & _ & H4) Hn. unfold iclr, AIMG_LO, AIMG_HI in *.
  lia. Qed.

Record alayout_ok (L : alayout) : Prop := mkALO {
  ao_t : aobj (al_t L) 4096;  ao_ctx : aobj (al_ctx L) 65536;  ao_nodes : aobj (al_nodes L) 1048576;
  ao_store : aobj (al_store L) 8388608;  ao_fake : aobj (al_fake L) 11571200;  ao_res : aobj (al_res L) 137439023104;
  ao_ptr : aobj (al_ptr_array L) 8388608;  ao_dtls : aobj (al_dtls L) 4096;
  ao_res_hi : 0x10007fff8000 <= al_res L;
  ao_space : al_res L + 4096 <= al_space_beg L <= al_res L + 65536;  ao_space_al : al_space_beg L mod 65536 = 0;
  ad_t_res : adisj (al_t L) 4096 (al_res L) 137439023104;  ad_ctx_res : adisj (al_ctx L) 65536 (al_res L) 137439023104;
  ad_nodes_res : adisj (al_nodes L) 1048576 (al_res L) 137439023104;  ad_store_res : adisj (al_store L) 8388608 (al_res L) 137439023104;
  ad_fake_res : adisj (al_fake L) 11571200 (al_res L) 137439023104;  ad_ptr_res : adisj (al_ptr_array L) 8388608 (al_res L) 137439023104;
  ad_t_ctx : adisj (al_t L) 4096 (al_ctx L) 65536;  ad_t_nodes : adisj (al_t L) 4096 (al_nodes L) 1048576;
  ad_t_store : adisj (al_t L) 4096 (al_store L) 8388608;  ad_t_fake : adisj (al_t L) 4096 (al_fake L) 11571200;
  ad_t_ptr : adisj (al_t L) 4096 (al_ptr_array L) 8388608;
  ad_ctx_nodes : adisj (al_ctx L) 65536 (al_nodes L) 1048576;  ad_ctx_store : adisj (al_ctx L) 65536 (al_store L) 8388608;
  ad_ctx_fake : adisj (al_ctx L) 65536 (al_fake L) 11571200;  ad_ctx_ptr : adisj (al_ctx L) 65536 (al_ptr_array L) 8388608;
  ad_nodes_store : adisj (al_nodes L) 1048576 (al_store L) 8388608;  ad_nodes_fake : adisj (al_nodes L) 1048576 (al_fake L) 11571200;
  ad_nodes_ptr : adisj (al_nodes L) 1048576 (al_ptr_array L) 8388608;
  ad_store_fake : adisj (al_store L) 8388608 (al_fake L) 11571200;  ad_store_ptr : adisj (al_store L) 8388608 (al_ptr_array L) 8388608;
  ad_fake_ptr : adisj (al_fake L) 11571200 (al_ptr_array L) 8388608;
  ad_dtls_res : adisj (al_dtls L) 4096 (al_res L) 137439023104;  ad_t_dtls : adisj (al_t L) 4096 (al_dtls L) 4096;
  ad_ctx_dtls : adisj (al_ctx L) 65536 (al_dtls L) 4096;  ad_nodes_dtls : adisj (al_nodes L) 1048576 (al_dtls L) 4096;
  ad_store_dtls : adisj (al_store L) 8388608 (al_dtls L) 4096;  ad_fake_dtls : adisj (al_fake L) 11571200 (al_dtls L) 4096;
  ad_dtls_ptr : adisj (al_dtls L) 4096 (al_ptr_array L) 8388608;
  ao_stack : al_bot L + 0x800000 = al_top L /\ al_top L mod 4096 = 0 /\ al_top L <= 2^47 /\ (ATOP - 160 <= al_bot L <= ATOP + 3936);
  ao_U : (length (al_U L) <= Z.to_nat AUMAX)%nat
}.

Lemma alayout_space : forall L, alayout_ok L ->
  0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP /\ al_space_beg L mod K_ALIGN = 0
  /\ 0 <= al_space_beg L < 2^47.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L H. pose proof (ao_res L H) as R. pose proof (ao_res_hi L H) as RH. pose proof (ao_space L H) as SB. pose proof (ao_space_al L H) as SAL.
  unfold aobj, K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in *. change (2^37) with 137438953472. lia.
Qed.

Lemma alayout_slot_disj : forall L A sz, alayout_ok L ->
  al_space_beg L <= A -> A + sz <= al_space_beg L + K_SPACE_SIZE -> 0 <= sz ->
     (al_t L + 4096 <= A \/ A + sz <= al_t L)
  /\ (al_ctx L + 65536 <= A \/ A + sz <= al_ctx L)
  /\ (al_nodes L + 1048576 <= A \/ A + sz <= al_nodes L)
  /\ (al_store L + 8388608 <= A \/ A + sz <= al_store L)
  /\ (al_fake L + 11571200 <= A \/ A + sz <= al_fake L).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L A sz H LO HI SZ. pose proof (ao_space L H) as SB. unfold K_SPACE_SIZE in HI. change (2^37) with 137438953472 in HI.
  unfold adisj in *.
  split; [pose proof (ad_t_res L H) as D; unfold adisj in D; lia|].
  split; [pose proof (ad_ctx_res L H) as D; unfold adisj in D; lia|].
  split; [pose proof (ad_nodes_res L H) as D; unfold adisj in D; lia|].
  split; [pose proof (ad_store_res L H) as D; unfold adisj in D; lia|].
  pose proof (ad_fake_res L H) as D; unfold adisj in D; lia.
Qed.

Lemma alayout_t : forall L, alayout_ok L ->
  sclr (al_t L) 4096 /\ al_t L + 4096 <= ATOP /\ al_t L mod 4096 = 0 /\ iclr (al_t L) 4096.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L H. pose proof (ao_t L H) as T. unfold aobj in *. tauto. Qed.
Lemma alayout_ctx : forall L, alayout_ok L ->
  sclr (al_ctx L) 65536 /\ al_ctx L + 65536 <= ATOP /\ AIMG_HI <= al_ctx L /\ 0 < al_ctx L
  /\ (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L H. pose proof (ao_ctx L H) as C. pose proof (aobj_img _ _ C ltac:(lia)) as CI. pose proof (ad_t_ctx L H) as D.
  unfold aobj, adisj, AIMG_HI in *. repeat split; try tauto; lia.
Qed.
Lemma alayout_depot : forall L, alayout_ok L ->
  sclr (al_nodes L) 1048576 /\ al_nodes L + 1048576 <= ATOP /\ AIMG_HI <= al_nodes L
  /\ sclr (al_store L) 8388608 /\ al_store L + 8388608 <= ATOP /\ AIMG_HI <= al_store L
  /\ (al_t L + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= al_t L) /\ (al_t L + 4096 <= al_store L \/ al_store L + 8388608 <= al_t L)
  /\ (al_ctx L + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= al_ctx L) /\ (al_ctx L + 4096 <= al_store L \/ al_store L + 8388608 <= al_ctx L).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L H. pose proof (ao_nodes L H) as N. pose proof (ao_store L H) as S.
  pose proof (aobj_img _ _ N ltac:(lia)) as NI. pose proof (aobj_img _ _ S ltac:(lia)) as SI. unfold aobj, AIMG_HI in *.
  split; [tauto|]. split; [lia|]. split; [lia|]. split; [tauto|]. split; [lia|]. split; [lia|].
  split; [pose proof (ad_t_nodes L H) as D; unfold adisj in D; lia|].
  split; [pose proof (ad_t_store L H) as D; unfold adisj in D; lia|].
  split; [pose proof (ad_ctx_nodes L H) as D; unfold adisj in D; lia|].
  pose proof (ad_ctx_store L H) as D; unfold adisj in D; lia.
Qed.
Lemma alayout_stack : forall L, alayout_ok L ->
  al_bot L + 0x800000 = al_top L /\ al_top L <= 2^47 /\ (ATOP - 160 <= al_bot L <= ATOP + 3936).
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L H. pose proof (ao_stack L H). lia. Qed.
End CANSEC2.
End ALayout.

Module ARep.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import ExecF.
Import STree AsanCtrl AsanEmbed.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.
Definition AMAGIC : Z := 0xCC6E96B9CC6E96B9.
Definition ARI_STRIDE : Z := 128.
Definition ASTATS_WORDS : nat := 46%nat.


Inductive bstate :=
| BLive (p : aptr)
| BQuar
| BBatch.

Record xbusy := mkXBusy {
  xb_class : Z;
  xb_slot : Z;
  xb_n : Z;
  xb_st : bstate;
  xb_b1 : Z;
  xb_ctx : Z
}.

Record xclass := mkXClass {
  xc_free : list Z;
  xc_cache : list Z
}.

Record aconc := mkAConc {
  x_cls : Z -> xclass;
  x_busy : list xbusy
}.

Definition aregion (L : alayout) (c : Z) : Z := al_space_beg L + c * K_REGION.
Definition aslot_addr (L : alayout) (c k : Z) : Z := aregion L c + k * size_of_class c.
Definition afreearr (L : alayout) (c : Z) : Z := aregion L c + K_FREEARR_OFF.
Definition aregion_info (L : alayout) (c : Z) : Z := al_space_beg L + K_SPACE_SIZE + c * ARI_STRIDE.
Definition acompact (c k : Z) : Z := k * (size_of_class c / 16).
Definition xb_alloc (L : alayout) (b : xbusy) : Z := aslot_addr L (xb_class b) (xb_slot b).
Definition xb_user (L : alayout) (b : xbusy) : Z := xb_alloc L b + rz_size (xb_n b).
Definition xb_hdr (L : alayout) (b : xbusy) : Z := xb_user L b - 16.

Definition busy_of (X : aconc) (c k : Z) : option xbusy :=
  List.find (fun b => (xb_class b =? c) && (xb_slot b =? k)) (x_busy X).
Definition busy_slots (X : aconc) (c : Z) : list Z :=
  List.map xb_slot (List.filter (fun b => xb_class b =? c) (x_busy X)).

Definition junk_at (m : amem) (A len : Z) : Prop :=
  exists bs, rw_cells bsegs m A [CB (Z.to_nat len) bs].
Definition fill_at (m : amem) (A len v : Z) : Prop :=
  rw_cells bsegs m A [CB (Z.to_nat len) (repeat (Z_to_bv 8 v) (Z.to_nat len))].

Definition arep_rt (L : alayout) (m : amem) : Prop :=
     rw_cells bsegs m 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE)]
  /\ rw_cells bsegs m 0x998c8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv
    64 Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address);
                                C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                                  Symbols.AsanUbsan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                                  Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE)]
  /\ rw_cells bsegs m 0x998f8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN14__interception11real_memsetE)]
  /\ rw_cells bsegs m 0x9a440 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN6__asan21replace_intrin_cachedE)]
  /\ rw_cells bsegs m 0x9a530 [C8 (Z_to_bv 64 0x10)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memcpy);
    C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memset)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20 [C8 (Z_to_bv 64 (2^40)); C2 (Z_to_bv 64 16); C2
    (Z_to_bv 64 2048); C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE [C4 (Z_to_bv 64 0xffffffff); C4
    (Z_to_bv 64 256); C4 (Z_to_bv 64 1024); C4 (Z_to_bv 64 16); C4 (Z_to_bv 64 2048)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c [C4 (Z_to_bv 64 0x1000); C4
    (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p55 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE [C1 (Z_to_bv 8 1)] /\ rw_cells bsegs m
    Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0);
    C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE [C4 (Z_to_bv 64 30)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizerL23allocator_out_of_memoryE [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8
    1); C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20 [C8 (Z_to_bv 64 0x1e00010000)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p22 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78 [C8 (Z_to_bv 64
    18446744073709551615)]
  /\ rw_cells bsegs m ATP88 [C8 (Z_to_bv 64 ATSD)] /\ rw_cells bsegs m ATSD [C8 (Z_to_bv 64 (al_ctx L))]
  /\ rw_cells bsegs m 0x5d4aa0 [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (al_ctx L + 8) [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (al_ctx L + 152) [C8 (Z_to_bv 64 (al_t L))].


Definition ainstance (L : alayout) (st : astate) (m : amem) : Prop :=
     rw_cells bsegs m (AINSTANCE + 32) [C8 (Z_to_bv 64 (al_space_beg L))]
  /\ rw_cells bsegs m (AINSTANCE + 48) [C8 (Z_to_bv 64 (al_space_beg L + K_SPACE_SIZE))]
  /\ rw_cells bsegs m (AINSTANCE + 64) [C8 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m (AINSTANCE + 72) [C8 (Z_to_bv 64 (al_ptr_array L))]
  /\ rw_cells bsegs m (AINSTANCE + 112) [C8 (Z_to_bv 64 (a_nres st)); C8 (Z_to_bv 64 (a_nsec st))]
  /\ rw_cells bsegs m (AINSTANCE + 680) [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m (AINSTANCE + 984) [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m (AINSTANCE + 40) [C4 (Z_to_bv 64 4294967295)]
  /\ rw_cells bsegs m (AINSTANCE + 56) [C1 (Z_to_bv 8 0)].

Definition acache_addr (L : alayout) (c : Z) : Z := al_t L + 208 + c * 80.
Definition acache_cells (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let xc := x_cls X c in
  exists tail : list word,
     rw_cells bsegs m (acache_addr L c)
       [C4 (Z_to_bv 64 (c_count (get_cls st c))); C4 (Z_to_bv 64 (max_count st c));
        C8 (Z_to_bv 64 (if a_cinit st then size_of_class c else 0))]
  /\ u32arr bsegs m (acache_addr L c + 16) (map (fun k => Z_to_bv 64 (acompact c k)) (xc_cache xc) ++ tail)
  /\ (length (xc_cache xc) + length tail = 16)%nat.

Definition athread (L : alayout) (st : astate) (X : aconc) (m : amem) : Prop :=
     rw_cells bsegs m (al_t L) [C8 (Z_to_bv 64 (al_ctx L)); C8 (Z_to_bv 64 (al_top L)); C8 (Z_to_bv 64 (al_bot L))]
  /\ rw_cells bsegs m (al_t L + 40) [C1 (Z_to_bv 8 0)]
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> acache_cells L st X m c)
  /\ junk_at m (al_t L + 2768) 32
  /\ (exists sj, u64arr bsegs m (al_t L + 2800) sj /\ length sj = ASTATS_WORDS)
  /\ rw_cells bsegs m (al_t L + 3168) [C1 (Z_to_bv 8 0)].

Definition aregion_cells (L : alayout) (st : astate) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in
     rw_cells bsegs m (aregion_info L c) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (aregion_info L c + 16)
       [C8 (Z_to_bv 64 (c_num_freed r)); C8 (Z_to_bv 64 (c_mapped_free_array r));
        C8 (Z_to_bv 64 (c_allocated_user r)); C8 (Z_to_bv 64 0) ;
        C8 (Z_to_bv 64 (c_mapped_user r)); C8 (Z_to_bv 64 0) ]
  /\ junk_at m (aregion_info L c + 64) 4
  /\ rw_cells bsegs m (aregion_info L c + 68) [C1 (Z_to_bv 8 0)]
  /\ junk_at m (aregion_info L c + 72) 56.

Definition afreearray (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let xc := x_cls X c in
     u32arr bsegs m (afreearr L c) (map (fun k => Z_to_bv 64 (acompact c k)) (xc_free xc))
  /\ junk_at m (afreearr L c + 4 * c_num_freed r) (c_mapped_free_array r - 4 * c_num_freed r)
  /\ junk_at m (shad (afreearr L c)) (shlen (c_mapped_free_array r)).

Definition bstate_byte (s : bstate) : option Z :=
  match s with BLive _ => Some 2 | BQuar => Some 3 | BBatch => None end.

Definition aslot_busy (L : alayout) (m : amem) (b : xbusy) : Prop :=
  let c := xb_class b in let S := size_of_class c in
  let AB := xb_alloc L b in let n := xb_n b in let rz := rz_size n in let UB := AB + rz in let HB := UB - 16 in
  match xb_st b with
  | BBatch => junk_at m AB S
  | s =>
       (16 < rz -> rw_cells bsegs m AB [C8 (Z_to_bv 64 AMAGIC); C8 (Z_to_bv 64 HB)] /\ junk_at m (AB + 16) (rz - 32))
    /\ (exists stb, bstate_byte s = Some stb /\
           rw_cells bsegs m HB [C1 (Z_to_bv 8 stb); C1 (Z_to_bv 8 (xb_b1 b)); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 (xb_ctx b))])
    /\ junk_at m UB (S - rz)
  end.

Definition aslots (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
     (forall k, 0 <= k < ndist st c ->
        match busy_of X c k with
        | None => junk_at m (aslot_addr L c k) S
        | Some b => aslot_busy L m b
        end)
  /\ junk_at m (aregion L c + c_allocated_user r) (c_mapped_user r - c_allocated_user r).

Definition block_shadow_bytes (n : Z) : list byte :=
  repeat (Z_to_bv 8 0) (Z.to_nat (shlen n)) ++
  (if n mod 8 =? 0 then [] else [Z_to_bv 8 (n mod 8)]).
Definition slot_shadow_bytes (S : Z) (b : option xbusy) : list byte :=
  match b with
  | None => repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S))
  | Some b =>
      let n := xb_n b in let rz := rz_size n in
      let mid := match xb_st b with
                 | BLive _ => block_shadow_bytes n
                 | BQuar => repeat (Z_to_bv 8 0xfd) (Z.to_nat (granules n))
                 | BBatch => repeat (Z_to_bv 8 0xfa) (Z.to_nat (granules n))
                 end in
      repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen rz)) ++ mid
      ++ repeat (Z_to_bv 8 0xfa) (Z.to_nat (shlen S - shlen rz - granules n))
  end.
Definition aslot_shadow (L : alayout) (st : astate) (X : aconc) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in let S := size_of_class c in
     (forall k, 0 <= k < ndist st c ->
        rw_cells bsegs m (shad (aslot_addr L c k)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S (busy_of X c k))])
  /\ fill_at m (shad (aregion L c + c_allocated_user r)) (shlen (c_mapped_user r - c_allocated_user r)) 0xfa.

Definition awf (L : alayout) (st : astate) (X : aconc) : Prop :=
     a_space_beg st = al_space_beg L /\ a_ptr_array st = al_ptr_array L
  /\ al_space_beg L mod K_ALIGN = 0 /\ 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP
  /\ (forall c, 1 <= c < K_NUM_CLASSES ->
        let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in
           0 <= c_allocated_user r <= c_mapped_user r /\ (c_mapped_user r <= K_FREEARR_OFF /\ c_mapped_user r + 64 <= UWIN)
        /\ c_allocated_user r mod S = 0 /\ c_mapped_user r mod K_USER_MAP = 0
        /\ 0 <= c_num_freed r /\ 4 * c_num_freed r <= c_mapped_free_array r <= K_FREEARR_MAX /\ c_mapped_free_array r mod K_FREEARR_MAP = 0
        /\ Z.of_nat (length (xc_free xc)) = c_num_freed r
        /\ Z.of_nat (length (xc_cache xc)) = c_count r /\ 0 <= c_count r <= max_count st c
        /\ List.NoDup (xc_free xc ++ xc_cache xc ++ busy_slots X c)
        /\ (forall k, In k (xc_free xc ++ xc_cache xc ++ busy_slots X c) -> 0 <= k < ndist st c))
  /\ (forall c, ~ (1 <= c < K_NUM_CLASSES) -> get_cls st c = aclass0)
  /\ (forall b, In b (x_busy X) ->
        1 <= xb_class b < K_NUM_CLASSES
        /\ match xb_st b with
           | BLive p => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1
                        /\ 0 <= xb_ctx b < 2^31
                        /\ (a_live st) !! p = Some (CPrim (xb_class b) (xb_n b))
           | BQuar => 1 <= xb_n b <= AREQMAX /\ rounded_size (xb_n b) + rz_size (xb_n b) <= size_of_class (xb_class b)
                        /\ 0 <= xb_b1 b < 256 /\ Z.land (xb_b1 b) 3 = 1 /\ 0 <= xb_ctx b < 2^31
           | BBatch => xb_class b = K_BATCH_CLASS
           end)
  /\ (forall p c n, (a_live st) !! p = Some (CPrim c n) -> exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_class b = c /\ xb_n b = n)
  /\ (forall p ch, (a_live st) !! p = Some ch -> (p < a_next st)%N)
  /\ (forall b1 b2, In b1 (x_busy X) -> In b2 (x_busy X) -> xb_st b1 = xb_st b2 -> (exists p, xb_st b1 = BLive p) -> b1 = b2).

Record aholes := mkAHoles {
  ah_quar : alayout -> astate -> aconc -> amem -> Prop;
  ah_sec : alayout -> astate -> aconc -> amem -> Prop;
  ah_depot : alayout -> amem -> Prop;
  ah_fake : alayout -> list ablock -> amem -> Prop
}.

Definition arelro (m : amem) : Prop := forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None.

Definition azero (m : amem) (A n : Z) : Prop :=
  (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0)) /\ wr_at bsegs m A n.
Definition ashadow_avail (L : alayout) (st : astate) (m : amem) (c : Z) : Prop :=
  let r := get_cls st c in
     azero m (shad (aregion L c + c_mapped_user r)) (shlen (K_FREEARR_OFF - c_mapped_user r))
  /\ azero m (shad (afreearr L c + c_mapped_free_array r)) (shlen (K_FREEARR_MAX - c_mapped_free_array r)).

Definition arep_rt2 (m : amem) : Prop :=
     rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p104 [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90 [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64
    Symbols.AsanUbsan.s_memchr)].

Definition arep_rt3 (m : amem) : Prop :=
     rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE [C8 (Z_to_bv 64
       Symbols.AsanUbsan.s_vprintf); C8 (Z_to_bv 64 Symbols.AsanUbsan.s_vfprintf)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception9real_readE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_read)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_fwrite)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64
    Symbols.AsanUbsan.s_strnlen)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_memchr)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50 [C8 (Z_to_bv 64 4294967296)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 [C8 (Z_to_bv 64
    0x101010101010101)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return [C4 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60 [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m 0x998b8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE); C8 (Z_to_bv 64
    Symbols.AsanUbsan.s__ZN11__sanitizer22SecondaryAllocatorNameE)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer22SecondaryAllocatorNameE [C8 (Z_to_bv 64
    Symbols.AsanUbsan.Sec.s_rodata_p8edf)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8 [C8 (Z_to_bv 64 0x10101000100)]
  /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0 [C8 (Z_to_bv 64
    0x101000100000000)]
  /\ (exists cb : list byte, rw_cells bsegs m Symbols.AsanUbsan.s___stack_chk_guard [CB 8 cb])
  /\ rw_cells bsegs m Symbols.AsanUbsan.s___libc_p30 [C8 (Z_to_bv 64 4096)].

Definition AREP (H : aholes) (L : alayout) (st : astate) (X : aconc) (m : amem) : Prop :=
     awf L st X
  /\ arep_rt L m
  /\ ainstance L st m
  /\ athread L st X m
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> aregion_cells L st m c /\ afreearray L st X m c /\ aslots L st X m c /\ aslot_shadow L st X m c)
  /\ ah_quar H L st X m /\ ah_sec H L st X m /\ ah_depot H L m
  /\ arelro m
  /\ arep_rt2 m
  /\ (forall c, 1 <= c < K_NUM_CLASSES -> ashadow_avail L st m c)
  /\ arep_rt3 m.

Section KitStatements.
Variable H : aholes.

Definition kit_cache_pop_stmt : Prop :=
  forall L st X m c cnt, AREP H L st X m -> 1 <= c < K_NUM_CLASSES ->
  c_count (get_cls st c) = cnt -> 0 < cnt ->
  exists k chunks,
       nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k
    /\ busy_of X c k = None /\ 0 <= k < ndist st c
    /\ rw_cells bsegs m (acache_addr L c)
         [C4 (Z_to_bv 64 cnt); C4 (Z_to_bv 64 (max_count st c)); C8 (Z_to_bv 64 (size_of_class c))]
    /\ u32arr bsegs m (acache_addr L c + 16) chunks /\ length chunks = 16%nat
    /\ nth_error chunks (Z.to_nat (cnt - 1)) = Some (Z_to_bv 64 (acompact c k))
    /\ junk_at m (aslot_addr L c k) (size_of_class c)
    /\ fill_at m (shad (aslot_addr L c k)) (shlen (size_of_class c)) 0xfa.

End KitStatements.
End CANSEC1.
End ARep.

Module AHeapP.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import ExecF ITreeA.
Import STree AsanCtrl AsanEmbed.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  BothRuntimeState.ARep BothRuntimeState.ALayout.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition sec_chunks_of (st : astate) : list achunk := List.filter is_sec (achunks st).
Definition sec_ms (ch : achunk) : Z := match ch with CSec _ ms _ => ms | CPrim _ _ => 0 end.
Definition SEC_UOFF : Z := 6144.
Definition sec_clear (L : alayout) (mb ms : Z) : Prop :=
     (mb + ms <= al_t L \/ al_t L + 4096 <= mb) /\ (mb + ms <= al_ctx L \/ al_ctx L + 65536 <= mb)
  /\ (mb + ms <= al_res L \/ al_res L + 137439023104 <= mb)
  /\ (mb + ms <= al_ptr_array L \/ al_ptr_array L + 8388608 <= mb)
  /\ (mb + ms <= al_nodes L \/ al_nodes L + 1048576 <= mb) /\ (mb + ms <= al_store L \/ al_store L + 8388608 <= mb)
  /\ (mb + ms <= al_fake L \/ al_fake L + 11571200 <= mb) /\ (mb + ms <= al_dtls L \/ al_dtls L + 4096 <= mb).
Definition sec_wf1 (L : alayout) (ch : achunk) : Prop :=
  match ch with
  | CSec mb ms n => mb mod 4096 = 0 /\ ablk mb (mb + ms) /\ mb + ms <= ATOP /\ ms = sec_map_size n
                   /\ 64512 < n <= AREQMAX /\ is_primary n = false /\ sec_clear L mb ms
  | CPrim _ _ => False
  end.












Definition quar_untouched (L : alayout) (X : aconc) (W : list (Z * Z)) : Prop :=
  Forall (fun iv =>
       (snd iv <= al_t L + 80 \/ al_t L + 208 <= fst iv)
    /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 984 <= fst iv)
    /\ (snd iv <= Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE \/
      Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030 <= fst iv)
    /\ (snd iv <= Symbols.AsanUbsan.s__ZN11__sanitizerL30internal_allocator_initializedE \/
      Symbols.AsanUbsan.s__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)
    /\ (forall b, In b (x_busy X) -> match xb_st b with BLive _ => True | _ =>
          snd iv <= xb_alloc L b \/ xb_alloc L b + size_of_class (xb_class b) <= fst iv end)) W.
Definition quar_same (st st' : astate) (X X' : aconc) : Prop :=
     a_qloc st' = a_qloc st /\ a_qloc_bytes st' = a_qloc_bytes st /\ a_qglob st' = a_qglob st /\ a_qglob_bytes st' = a_qglob_bytes st
  /\ a_space_beg st' = a_space_beg st
  /\ (forall b, In b (x_busy X) -> match xb_st b with BLive _ => True | _ => In b (x_busy X') end)
  /\ (forall b, In b (x_busy X') -> match xb_st b with BLive _ => True | _ => In b (x_busy X) end).

Definition aknown (L : alayout) (a : Z) : Prop :=
     ((0 <= a < AIMG_HI /\ ~ (AINSTANCE + 72 <= a < AINSTANCE + 728)) \/ (KLS <= a < shad AIMG_HI) \/ (shad KLS <= a < 0x2008fff7000))
  \/ (shad (al_space_beg L) + 536870912 <= a < shad (al_space_beg L) + 17179869696 )
  \/ (shad (al_fake L) <= a < shad (al_fake L) + 1446400)
  \/ (shad ATOP <= a < 0x10007fff8000)
  \/ ATOP <= a
  \/ (al_t L <= a < al_t L + 4096) \/ (al_ctx L <= a < al_ctx L + 65536)
  \/ (al_res L <= a < al_res L + 137439023104 )
  \/ (al_nodes L <= a < al_nodes L + 1048576) \/ (al_store L <= a < al_store L + 8388608)
  \/ (al_fake L <= a < al_fake L + 11571200) \/ (al_dtls L <= a < al_dtls L + 4096).
Definition sec_untouched (L : alayout) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => forall a, fst iv <= a < snd iv -> aknown L a) W.
Definition sec_same (st st' : astate) : Prop :=
     a_nsec st' = a_nsec st /\ a_nres st' = a_nres st /\ a_ptr_array st' = a_ptr_array st
  /\ (forall p mb ms n, (a_live st') !! p = Some (CSec mb ms n) <-> (a_live st) !! p = Some (CSec mb ms n))
  /\ Permutation (sec_chunks_of st') (sec_chunks_of st).

Definition fake_untouched (L : alayout) (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (snd iv <= al_fake L \/ al_fake L + 11571200 <= fst iv)
                 /\ (snd iv <= shad (al_fake L) \/ shad (al_fake L) + shlen 11571200 <= fst iv)
                 /\ (snd iv <= al_dtls L \/ al_dtls L + 4096 <= fst iv)
                 /\ (snd iv <= Symbols.AsanUbsan.s__ZN14__interception19real___tls_get_addrE \/
                   Symbols.AsanUbsan.s__ZN14__interception19real___tls_get_addrE + 8 <= fst iv)
                 /\ (snd iv <= 0x5d4a88 \/ 0x5d4a88 + 16 <= fst iv)
                 /\ (snd iv <= 0x5d4a98 \/ 0x5d4a98 + 8 <= fst iv)
                 /\ (snd iv <= 0x5d4ab8 \/ 0x5d4ab8 + 8 <= fst iv)
                 /\ (snd iv <= Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p89 \/
                   Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p89 + 1 <= fst iv)
                 /\ (snd iv <= Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE \/
                   Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE + 4 <= fst iv)) W.

Record ahole_laws (H : aholes) : Prop := mkAHL {
  hq_frame : forall L st st' X X' m m' W,
      ah_quar H L st X m -> munch W m m' -> wmono bsegs m m' -> quar_untouched L X W -> quar_same st st' X X' ->
      ah_quar H L st' X' m';
  hs_frame : forall L st st' X X' m m' W,
      ah_sec H L st X m -> munch W m m' -> wmono bsegs m m' -> sec_untouched L W -> sec_same st st' ->
      ah_sec H L st' X' m';
  hd_frame : forall L m m' W,
      ah_depot H L m -> munch W m m' -> wmono bsegs m m' ->
      Forall (fun iv => forall a, fst iv <= a < snd iv ->
                           ~ (Symbols.AsanUbsan.s__ZN11__sanitizerL10stackStoreE <= a <
                             Symbols.AsanUbsan.Sec.s_bss_p5255d0) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                           /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
      ah_depot H L m';
  hf_frame : forall L LB m m' W,
      ah_fake H L LB m -> munch W m m' -> wmono bsegs m m' -> fake_untouched L W -> ah_fake H L LB m';
  hf_blocks : forall L LB LB' m,
      ah_fake H L LB m -> (forall c F n, In (mkABlock (ABFake c) F n) LB' <-> In (mkABlock (ABFake c) F n) LB) ->
      ah_fake H L LB' m
}.
End CANSEC1.
End AHeapP.

Module ARepKit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import ExecF.
Import STree AsanCtrl AsanEmbed.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  BothRuntimeState.ARep.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma busy_of_Some_In : forall X c k b, busy_of X c k = Some b -> In k (busy_slots X c).
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros X c k b H. unfold busy_of, busy_slots in *.
  apply find_some in H. destruct H as [HIn HP]. apply andb_true_iff in HP. destruct HP as [H1 H2].
  apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst.
  apply in_map_iff. exists b. split; [reflexivity|]. apply filter_In. split; [exact HIn| apply Z.eqb_refl].
Qed.

Lemma NoDup_app_disjoint : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof using . ltac2:(PinC.pin_clear []).
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x ND H1 H2; [exact H1|].
  cbn in ND. inversion ND as [|a' l' NI ND']; subst.
  destruct H1 as [<-|H1].
  - apply NI. apply in_app_iff. right. exact H2.
  - exact (IH l2 x ND' H1 H2).
Qed.


Section Kit.
Variable H : aholes.

Theorem kit_cache_pop : kit_cache_pop_stmt H.
Proof using rc H. ltac2:(PinC.pin_clear [@rc; @H]).
  unfold kit_cache_pop_stmt. intros L st X m c cnt AR HC CNT POS.
  destruct AR as (WF & RT & INST & THR & CLS & HOLES).
  destruct THR as (T0 & T40 & CACHES & CSTATS & ASTATS & UNW).
  destruct (CACHES c HC) as [tail (CR & CH & LEN)].
  destruct (CLS c HC) as (REG & FARR & SLOTS & SHADOW).
  destruct WF as (SB & PA & AL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  assert (CI : a_cinit st = true).
  { unfold max_count in CNTB. destruct (a_cinit st); [reflexivity| exfalso]. rewrite <- CNT in POS. lia. }
  assert (LT : (Z.to_nat (cnt - 1) < length (xc_cache (x_cls X c)))%nat) by lia.
  destruct (nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1))) as [k|] eqn:NK.
  2: { exfalso. apply nth_error_None in NK. lia. }
  assert (INK : In k (xc_cache (x_cls X c))) by (eapply nth_error_In; exact NK).
  assert (KR : 0 <= k < ndist st c) by (apply RANGE; apply in_app_iff; right; apply in_app_iff; left; exact INK).
  assert (NB : busy_of X c k = None).
  { destruct (busy_of X c k) as [b|] eqn:E; [|reflexivity]. exfalso.
    apply busy_of_Some_In in E. rewrite app_assoc in ND.
    eapply (NoDup_app_disjoint (xc_free (x_cls X c) ++ xc_cache (x_cls X c)) (busy_slots X c) k ND); [| exact E].
    apply in_app_iff. right. exact INK. }
  exists k, (map (fun k0 => Z_to_bv 64 (acompact c k0)) (xc_cache (x_cls X c)) ++ tail).
  split; [first [exact NK | reflexivity]|]. split; [exact NB|]. split; [exact KR|].
  split. { rewrite <- CNT. rewrite CI in CR. unfold max_count in CR |- *. rewrite CI in CR |- *. exact CR. }
  split; [exact CH|]. split; [rewrite length_app, length_map; lia|].
  split. { rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map, ?NK. reflexivity. }
  split.
  - destruct SLOTS as [SL _]. specialize (SL k KR). rewrite NB in SL. exact SL.
  - destruct SHADOW as [SH _]. specialize (SH k KR). rewrite NB in SH. unfold fill_at. cbn [slot_shadow_bytes] in SH. exact SH.
Qed.
End Kit.

End CANSEC1.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes.
Local Ltac Lia.lia ::= lia_tuned.

Section CANSEC2. Context {rc : runConstT}.
Lemma firstn_repeat' : forall {A} (x : A) k n, (k <= n)%nat -> firstn k (repeat x n) = repeat x k.
Proof using . ltac2:(PinC.pin_clear [@H]). intros A x k. induction k as [|k IH]; intros [|n] H; cbn; try reflexivity;
  [lia|]. rewrite IH by lia. reflexivity. Qed.
Lemma skipn_repeat' : forall {A} (x : A) k n, skipn k (repeat x n) = repeat x (n - k).
Proof using . ltac2:(PinC.pin_clear []). intros A x k. induction k as [|k IH]; intros [|n]; cbn; try reflexivity. apply
  IH. Qed.

Lemma junk_split : forall m A a b, junk_at m A (a + b) -> 0 <= a -> 0 <= b ->
  junk_at m A a /\ junk_at m (A + a) b.
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A a b [bs H] Ha Hb.
  pose proof (rw_cells_split_CB bsegs m A [] (Z.to_nat (a + b)) bs [] [Z.to_nat a; Z.to_nat b] H ltac:(cbn; lia)) as H2.
  cbn [app mk_CB_cells] in H2. apply (proj1 (rw_cells_app bsegs m A [_] [_])) in H2. destruct H2 as [H1 H2].
  cbn [cells_size csize Nat.add] in H2. rewrite Nat.add_0_r, Z2Nat.id in H2 by lia.
  split; [eexists; exact H1 | eexists; exact H2].
Qed.

Lemma junk_merge : forall m A a b, junk_at m A a -> junk_at m (A + a) b -> 0 <= a -> 0 <= b -> junk_at m A (a + b).
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A a b [bs1 H1] [bs2 H2] Ha Hb.
  pose proof H1 as W1. destruct W1 as [[[L1 _] _] _]. cbn in L1.
  assert (H : rw_cells bsegs m A ([CB (Z.to_nat a) bs1] ++ [CB (Z.to_nat b) bs2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact H2. }
  pose proof (rw_cells_merge bsegs m A [] ([CB (Z.to_nat a) bs1] ++ [CB (Z.to_nat b) bs2]) [] ) as M.
  rewrite !app_nil_r in M. cbn [app] in M, H. specialize (M H). cbn [cells_size cells_bytes csize cbytes Nat.add app] in M.
  rewrite app_nil_r, Nat.add_0_r in M. exists (bs1 ++ bs2). rewrite Z2Nat.inj_add by lia. exact M.
Qed.

Lemma fill_split : forall m A a b v, fill_at m A (a + b) v -> 0 <= a -> 0 <= b ->
  fill_at m A a v /\ fill_at m (A + a) b v.
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A a b v H Ha Hb. unfold fill_at in *.
  pose proof (rw_cells_split_CB bsegs m A [] (Z.to_nat (a + b)) (repeat (Z_to_bv 8 v) (Z.to_nat (a + b))) [] [Z.to_nat a; Z.to_nat b] H ltac:(cbn; lia)) as H2.
  cbn [app mk_CB_cells] in H2. apply (proj1 (rw_cells_app bsegs m A [_] [_])) in H2. destruct H2 as [H1 H2].
  cbn [cells_size csize Nat.add] in H2. rewrite Nat.add_0_r, Z2Nat.id in H2 by lia.
  rewrite firstn_repeat' in H1 by lia. rewrite skipn_repeat', firstn_repeat' in H2 by lia.
  split; assumption.
Qed.

Lemma fill_merge : forall m A a b v, fill_at m A a v -> fill_at m (A + a) b v -> 0 <= a -> 0 <= b -> fill_at m A (a + b) v.
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A a b v H1 H2 Ha Hb. unfold fill_at in *.
  assert (H : rw_cells bsegs m A ([CB (Z.to_nat a) (repeat (Z_to_bv 8 v) (Z.to_nat a))] ++ [CB (Z.to_nat b) (repeat (Z_to_bv 8 v) (Z.to_nat b))])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact H2. }
  pose proof (rw_cells_merge bsegs m A [] ([CB (Z.to_nat a) (repeat (Z_to_bv 8 v) (Z.to_nat a))] ++ [CB (Z.to_nat b) (repeat (Z_to_bv 8 v) (Z.to_nat b))]) [] ) as M.
  rewrite !app_nil_r in M. cbn [app] in M, H. specialize (M H). cbn [cells_size cells_bytes csize cbytes Nat.add app] in M.
  rewrite app_nil_r, Nat.add_0_r, <- repeat_app in M. rewrite Z2Nat.inj_add by lia. exact M.
Qed.

Lemma fill_is_junk : forall m A n v, fill_at m A n v -> junk_at m A n.
Proof using . ltac2:(PinC.pin_clear [@H]). intros m A n v H. eexists. exact H. Qed.

Lemma c8_of_junk : forall m A, junk_at m A 8 -> exists w : word, rw_cells bsegs m A [C8 w].
Proof using . ltac2:(PinC.pin_clear [@H]). intros m A [bs H]. destruct (c8_of_CB m A bs H) as [w [H' _]]. exists w.
  exact H'. Qed.
Lemma c8c8_of_junk : forall m A, junk_at m A 16 -> exists w1 w2 : word, rw_cells bsegs m A [C8 w1; C8 w2].
Proof using . ltac2:(PinC.pin_clear [@H]). intros m A [bs H]. exact (c8c8_of_CB m A bs H). Qed.
Lemma hdr_of_junk : forall m A, junk_at m A 16 ->
  exists b0 b1 szh szl ctxj : Z,
    rw_cells bsegs m A [C1 (Z_to_bv 8 b0); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 szh); C4 (Z_to_bv 64 szl); C8 (Z_to_bv 64 ctxj)]
    /\ 0 <= b0 < 256 /\ 0 <= b1 < 256.
Proof using . ltac2:(PinC.pin_clear [@H]). intros m A [bs H]. exact (hdr_of_CB m A bs H). Qed.
Lemma c1_of_fill : forall m A v, 0 <= v < 256 -> fill_at m A 1 v -> rw_cells bsegs m A [C1 (Z_to_bv 8 v)].
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A v Hv H. unfold fill_at in H. cbn [Z.to_nat Pos.to_nat repeat Pos.iter_op] in H.
  eapply InitMem.rw_cells_recast; [exact H | cbn; tauto | reflexivity | reflexivity].
Qed.
Lemma junk_of_cells : forall m A cs, rw_cells bsegs m A cs -> junk_at m A (Z.of_nat (cells_size cs)).
Proof using . ltac2:(PinC.pin_clear [@H]).
  intros m A cs H. destruct (rw_cells_forget bsegs m A cs H) as [junk H']. exists junk. rewrite Nat2Z.id. exact H'.
Qed.


Lemma shadow_carve : forall m SA gS grz g (room : Z),
  fill_at m SA gS 0xfa -> 2 <= grz -> 0 <= g -> grz + g + room <= gS -> 0 <= room <= 1 ->
     rw_cells bsegs m SA [C1 (Z_to_bv 8 0xfa)]
  /\ fill_at m (SA + 1) (grz - 1) 0xfa
  /\ (exists sj, rw_cells bsegs m (SA + grz) [CB (Z.to_nat g) sj])
  /\ (room = 1 -> rw_cells bsegs m (SA + grz + g) [C1 (Z_to_bv 8 0xfa)])
  /\ fill_at m (SA + grz + g + room) (gS - grz - g - room) 0xfa.
Proof using . ltac2:(PinC.pin_clear []).
  intros m SA gS grz g room F GRZ G FIT ROOM.
  destruct (fill_split m SA 1 (gS - 1) 0xfa ltac:(replace (1 + (gS - 1)) with gS by lia; exact F) ltac:(lia) ltac:(lia)) as [F0 R1].
  destruct (fill_split m (SA + 1) (grz - 1) (gS - grz) 0xfa ltac:(replace (grz - 1 + (gS - grz)) with (gS - 1) by lia; exact R1) ltac:(lia) ltac:(lia)) as [F1 R2].
  replace (SA + 1 + (grz - 1)) with (SA + grz) in R2 by lia.
  destruct (fill_split m (SA + grz) g (gS - grz - g) 0xfa ltac:(replace (g + (gS - grz - g)) with (gS - grz) by lia; exact R2) ltac:(lia) ltac:(lia)) as [F2 R3].
  destruct (fill_split m (SA + grz + g) room (gS - grz - g - room) 0xfa ltac:(replace (room + (gS - grz - g - room)) with (gS - grz - g) by lia; exact R3) ltac:(lia) ltac:(lia)) as [F3 R4].
  split; [apply c1_of_fill; [lia| exact F0]|]. split; [exact F1|]. split; [eexists; exact F2|].
  split; [| exact R4]. intros ->. apply c1_of_fill; [lia| exact F3].
Qed.
End CANSEC2.
End ARepKit.

Module ARepFrame.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac InitMem.
Import ExecF.
Import STree AsanCtrl AsanEmbed.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ACanary.
Import AModelFacts.
Import BothRuntimeState.ARep BothRuntimeState.ALayout BothRuntimeState.AHeapP BothRuntimeState.ARepKit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma get_cls_put_cls_eq : forall c r st, get_cls (put_cls c r st) c = r.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite
  lookup_insert_eq. reflexivity. Qed.
Lemma get_cls_put_cls_ne : forall c c' r st, c' <> c -> get_cls (put_cls c r st) c' = get_cls st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_ne
  by congruence. reflexivity. Qed.
Lemma get_cls_set_next : forall v st c, get_cls (set_next v st) c = get_cls st c. Proof using . ltac2:(PinC.pin_clear
  [@MU; @WM]). reflexivity. Qed.
Lemma get_cls_set_live : forall v st c, get_cls (set_live v st) c = get_cls st c. Proof using . ltac2:(PinC.pin_clear
  [@MU; @WM]). reflexivity. Qed.
Lemma max_count_eq : forall st st' c, a_cinit st' = a_cinit st -> max_count st' c = max_count st c.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros st st' c E. unfold max_count. rewrite E. reflexivity. Qed.

Definition st_fast (st : astate) (c n cnt : Z) : astate :=
  set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
    (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)).

Lemma st_fast_fields : forall st c n cnt,
     a_space_beg (st_fast st c n cnt) = a_space_beg st /\ a_ptr_array (st_fast st c n cnt) = a_ptr_array st
  /\ a_nres (st_fast st c n cnt) = a_nres st /\ a_nsec (st_fast st c n cnt) = a_nsec st
  /\ a_cinit (st_fast st c n cnt) = a_cinit st
  /\ a_live (st_fast st c n cnt) = <[ a_next st := CPrim c n ]> (a_live st)
  /\ a_next (st_fast st c n cnt) = N.succ (a_next st)
  /\ a_qloc (st_fast st c n cnt) = a_qloc st /\ a_qloc_bytes (st_fast st c n cnt) = a_qloc_bytes st
  /\ a_qglob (st_fast st c n cnt) = a_qglob st /\ a_qglob_bytes (st_fast st c n cnt) = a_qglob_bytes st.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. repeat split; reflexivity. Qed.

Lemma st_fast_cls : forall st c n cnt c',
  get_cls (st_fast st c n cnt) c' = if c' =? c then cls_set_count (cnt - 1) (get_cls st c) else get_cls st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros. unfold st_fast. rewrite get_cls_set_next, get_cls_set_live.
  destruct (Z.eqb_spec c' c) as [->|NE]; [apply get_cls_put_cls_eq | apply get_cls_put_cls_ne; exact NE].
Qed.

Lemma st_fast_counters : forall st c n cnt c',
     c_mapped_user (get_cls (st_fast st c n cnt) c') = c_mapped_user (get_cls st c')
  /\ c_allocated_user (get_cls (st_fast st c n cnt) c') = c_allocated_user (get_cls st c')
  /\ c_num_freed (get_cls (st_fast st c n cnt) c') = c_num_freed (get_cls st c')
  /\ c_mapped_free_array (get_cls (st_fast st c n cnt) c') = c_mapped_free_array (get_cls st c')
  /\ c_count (get_cls (st_fast st c n cnt) c') = (if c' =? c then cnt - 1 else c_count (get_cls st c')).
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite st_fast_cls. destruct (Z.eqb_spec c' c) as [->|NE];
  repeat split; reflexivity. Qed.

Lemma st_fast_max_count : forall st c n cnt c', max_count (st_fast st c n cnt) c' = max_count st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. apply max_count_eq. reflexivity. Qed.
Lemma st_fast_ndist : forall st c n cnt c', ndist (st_fast st c n cnt) c' = ndist st c'.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold ndist. rewrite (proj1 (proj2 (st_fast_counters st c n
  cnt c'))). reflexivity. Qed.

Lemma size_of_class_facts : forall c, 1 <= c < K_NUM_CLASSES ->
  16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros c Hc. unfold K_NUM_CLASSES in Hc.
  enough (B : (16 <=? size_of_class c) && (size_of_class c <=? 65536) && (size_of_class c mod 16 =? 0) = true).
  { apply andb_prop in B. destruct B as [B B3]. apply andb_prop in B. destruct B as [B1 B2].
    apply Z.leb_le in B1. apply Z.leb_le in B2. apply Z.eqb_eq in B3. lia. }
  assert (E : exists i, (0 <= i < 31)%nat /\ c = Z.of_nat i + 1).
  { exists (Z.to_nat (c - 1)). split; lia. }
  destruct E as (i & Hi & ->).
  do 31 (destruct i as [|i]; [vm_compute; reflexivity|]). lia.
Qed.

Lemma shlen_div : forall d, shlen d = d / 8.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  Qed.
Lemma shad_div : forall a, shad a = a / 8 + ASHOFF.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3)
  with 8. lia. Qed.
Lemma shad_add : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + d / 8.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a d H. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add_shlen : forall a d, a mod 8 = 0 -> shad (a + d) = shad a + shlen d.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite shlen_div. apply shad_add. assumption. Qed.
Lemma shad_sep : forall a1 n1 a2, a1 + n1 <= a2 -> a1 mod 8 = 0 -> shad a1 + shlen n1 <= shad a2.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a1 n1 a2 H M. rewrite !shad_div, shlen_div.
  Z.div_mod_to_equations. lia. Qed.
Lemma shlen_nonneg : forall a, 0 <= a -> 0 <= shlen a.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. rewrite shlen_div. apply Z.div_pos; lia. Qed.
Lemma granules_eq : forall n, 0 <= n -> granules n = shlen (n - n mod 8) + (if n mod 8 =? 0 then 0 else 1).
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n H. unfold granules. rewrite !shlen_div. destruct (Z.eqb_spec
  (n mod 8) 0); Z.div_mod_to_equations; lia. Qed.
Lemma shlen_floor : forall n, shlen (n - n mod 8) = shlen n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n. rewrite !shlen_div. Z.div_mod_to_equations. lia. Qed.

Lemma aregion_mod : forall L c, al_space_beg L mod K_ALIGN = 0 -> aregion L c mod 65536 = 0.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]). intros L c H. unfold aregion, K_REGION, K_ALIGN in *. change (2^32)
  with (65536 * 65536). Z.div_mod_to_equations. lia. Qed.

Lemma regions_sep : forall L c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]). intros L c1 c2 H. unfold aregion, K_REGION. nia. Qed.

Lemma slots_sep : forall L c k1 k2, 0 <= k1 -> k1 < k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]). intros L c k1 k2 H1 H2 HS. unfold aslot_addr. nia. Qed.

Lemma slots_disjoint : forall L c k1 k2, 0 <= k1 -> 0 <= k2 -> k1 <> k2 -> 0 <= size_of_class c ->
  aslot_addr L c k1 + size_of_class c <= aslot_addr L c k2 \/ aslot_addr L c k2 + size_of_class c <= aslot_addr L c k1.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]).
  intros L c k1 k2 H1 H2 NE HS. destruct (Z.lt_ge_cases k1 k2).
  - left. apply slots_sep; lia.
  - right. apply slots_sep; lia.
Qed.

Lemma slot_in_region : forall L st c k, let r := get_cls st c in let S := size_of_class c in
  0 < S -> 0 <= c_allocated_user r -> 0 <= k < ndist st c ->
  aregion L c <= aslot_addr L c k /\ aslot_addr L c k + S <= aregion L c + c_allocated_user r /\ 0 <= k * S.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]).
  intros L st c k r S HS HA HK. unfold ndist in HK. subst r S. unfold aslot_addr.
  set (A := c_allocated_user (get_cls st c)) in *. set (S := size_of_class c) in *.
  assert (P0 : 0 <= k * S) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M1 : (k + 1) * S <= A / S * S) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof (Z.mul_div_le A S ltac:(lia)) as M2. rewrite Z.mul_comm in M2.
  split; [lia|]. split; [| exact P0]. rewrite Z.mul_add_distr_r, Z.mul_1_l in M1. lia.
Qed.

Lemma slot_aligned : forall L c k, al_space_beg L mod K_ALIGN = 0 -> 1 <= c < K_NUM_CLASSES ->
  aslot_addr L c k mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear [@L; @MU; @WM]).
  intros L c k H Hc. pose proof (size_of_class_facts c Hc) as [_ M]. pose proof (aregion_mod L c H) as R.
  unfold aslot_addr. set (S := size_of_class c) in *. set (R0 := aregion L c) in *.
  replace (k * S) with ((k * (S / 16)) * 16) by (Z.div_mod_to_equations; nia).
  rewrite Z.add_mod, Z_mod_mult, Z.add_0_r, Z.mod_mod by lia. Z.div_mod_to_equations. lia.
Qed.


Lemma busy_slots_cons : forall b bs X c,
  busy_slots (mkAConc X (b :: bs)) c = (if xb_class b =? c then [xb_slot b] else []) ++ busy_slots (mkAConc X bs) c.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. unfold busy_slots. cbn. destruct (xb_class b =? c);
  reflexivity. Qed.


Lemma cache_split_last : forall (l : list Z) k,
  nth_error l (length l - 1) = Some k -> l = removelast l ++ [k].
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros l k H. destruct l as [|a l'] eqn:E; [cbn in H; discriminate|]. rewrite <- E in *.
  assert (NE : l <> []) by (subst; discriminate).
  rewrite (app_removelast_last k NE) at 1. f_equal. f_equal.
  rewrite (app_removelast_last k NE) in H.
  rewrite length_app in H. cbn [length] in H. rewrite nth_error_app2 in H by lia.
  replace (length (removelast l) + 1 - 1 - length (removelast l))%nat with 0%nat in H by lia. cbn in H. congruence.
Qed.

Lemma length_removelast : forall {A} (l : list A), l <> [] -> length (removelast l) = (length l - 1)%nat.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros A l NE. induction l as [|a l IH]; [congruence|]. destruct l as [|b l'].
  - reflexivity.
  - cbn [removelast length]. cbn [removelast length] in IH. rewrite IH by discriminate. cbn. lia.
Qed.

Lemma disjoint_from_sub : forall W A n A' n', disjoint_from W A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from W A' n'.
Proof using . ltac2:(PinC.pin_clear [@W; @MU; @WM]).
  induction W as [|[lo hi] W IH]; intros A n A' n' H H1 H2 H3; cbn in *; [exact I|].
  destruct H as [D H]. split; [lia|]. eapply IH; eauto.
Qed.

Lemma junk_frame : forall W m m' A n, junk_at m A n -> munch W m m' -> wmono bsegs m m' ->
  (0 < n -> disjoint_from W A n) -> junk_at m' A n.
Proof using . ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM; @L]).
  intros W m m' A n [bs H] MU WM D. exists bs.
  pose proof H as H0. destruct H0 as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transport; [exact H | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - assert (bs = []) as -> by (destruct bs; [reflexivity| cbn in L; lia]).
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma fill_frame : forall W m m' A n v, fill_at m A n v -> munch W m m' -> wmono bsegs m m' ->
  (0 < n -> disjoint_from W A n) -> fill_at m' A n v.
Proof using . ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM; @L]).
  intros W m m' A n v H MU WM D. unfold fill_at in *.
  destruct (Z.lt_ge_cases 0 n).
  - eapply rw_cells_transport; [exact H | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r.
    rewrite Z2Nat.id by lia. exact (D ltac:(lia)).
  - pose proof H as HH. destruct HH as [[[L _] [B0 [B1 B]]] [W0 [W1 WR]]]. cbn in L, B1, W1.
    replace (Z.to_nat n) with 0%nat in * by lia. cbn [repeat] in *.
    split; [split; [cbn; lia|]|]; unfold bytes_at, wr_at; cbn.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
    + split; [lia|]. split; [lia|]. intros i Hi. lia.
Qed.

Lemma cells_frame : forall W m m' A cs, rw_cells bsegs m A cs -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells bsegs m' A cs.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. eapply rw_cells_transport; eauto. Qed.

Lemma u64arr_frame : forall W m m' A ws, u64arr bsegs m A ws -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr bsegs m' A ws.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. eapply u64arr_transport; eauto. Qed.
Lemma u32arr_frame : forall W m m' A ws, u32arr bsegs m A ws -> munch W m m' -> wmono bsegs m m' ->
  disjoint_from W A (4 * Z.of_nat (length ws)) -> u32arr bsegs m' A ws.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros. eapply u32arr_transport; eauto. Qed.


Lemma cb_app : forall m A n1 bs1 n2 bs2,
  rw_cells bsegs m A [CB n1 bs1] -> rw_cells bsegs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells bsegs m A [CB (n1 + n2) (bs1 ++ bs2)].
Proof using . ltac2:(PinC.pin_clear [@m; @MU; @WM]).
  intros m A n1 bs1 n2 bs2 H1 H2.
  assert (H : rw_cells bsegs m A ([CB n1 bs1] ++ [CB n2 bs2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  pose proof (rw_cells_merge bsegs m A [] ([CB n1 bs1] ++ [CB n2 bs2]) []) as M.
  rewrite !app_nil_r in M. cbn [app] in M, H. specialize (M H). cbn [cells_size cells_bytes csize cbytes app] in M.
  rewrite app_nil_r, Nat.add_0_r in M. exact M.
Qed.

Lemma cb_of_C1 : forall m A (b : byte), rw_cells bsegs m A [C1 b] -> rw_cells bsegs m A [CB 1 [b]].
Proof using . ltac2:(PinC.pin_clear [@m; @MU; @WM]). intros m A b H. eapply rw_cells_recast; [exact H | cbn; tauto |
  reflexivity | reflexivity]. Qed.



End CANSEC1.
Ltac dforall H :=
  lazymatch type of H with
  | Forall _ (_ :: _) => let A := fresh "D" in pose proof (Forall_inv H) as A; cbn [fst snd] in A;
                         apply Forall_inv_tail in H; dforall H
  | _ => clear H
  end.

Section CANSEC2. Context {rc : runConstT}.
Section Frames.
Variables (L : alayout) (W : list (Z * Z)) (m m' : amem).
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono bsegs m m'.

Ltac xcell := eapply cells_frame; [eassumption | exact MU | exact WM | cbn -[Z.add Z.mul]; assumption].

Definition rt_hulls : list (Z * Z) :=
  [(0x998b8, 8); (0x998c8, 48); (0x998f8, 8); (0x9a440, 8); (0x9a530, 8);
    (Symbols.AsanUbsan.s__ZN14__interception11real_memcpyE, 16);
   (Symbols.AsanUbsan.s__ZN6__asanL8instanceE_pe20, 13); (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE,
     20); (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p2c, 12);
     (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p55, 1);
     (Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address, 8);
     (Symbols.AsanUbsan.s__ZN6__asanL17can_poison_memoryE, 1);
   (Symbols.AsanUbsan.s__ZN6__asanL14tsd_key_initedE, 1); (Symbols.AsanUbsan.s__ZN6__asanL7tsd_keyE, 4);
     (Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE, 2); (Symbols.AsanUbsan.s__ZN6__asan11kHighMemEndE, 24);
     (Symbols.AsanUbsan.s__ZN6__asanL19malloc_context_sizeE, 4);
     (Symbols.AsanUbsan.s__ZN11__sanitizerL23allocator_out_of_memoryE, 3);
   (Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE, 8); (Symbols.AsanUbsan.s__ZN11__sanitizerL7MFHooksE, 16);
     (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p20, 8);
     (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p22, 1);
     (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p78, 8); (ATP88, 8); (ATSD, 8);
   (0x5d4aa0, 4); (al_ctx L + 8, 4); (al_ctx L + 152, 8)]%Z.

Lemma arep_rt_frame : arep_rt L m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt_hulls -> arep_rt L m'.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros RT CLR. unfold rt_hulls in CLR. dforall CLR.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  unfold arep_rt. repeat lazymatch goal with |- _ /\ _ => split end; xcell.
Qed.

Lemma arelro_frame : arelro m -> disjoint_from W ARELRO_LO (ARELRO_HI - ARELRO_LO) -> arelro m'.
Proof using W m m' MU. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]).
  intros R D i Hi. unfold arelro in R. rewrite <- (R i Hi).
  pose proof (MU (wa i)) as E. rewrite wa_unsigned in E by (unfold ARELRO_LO, ARELRO_HI in Hi; lia).
  apply E. eapply disjoint_outside; [exact D| lia].
Qed.

Lemma azero_frame : forall A n, azero m A n -> munch W m m' -> wmono bsegs m m' ->
  (0 < n -> disjoint_from W A n) -> azero m' A n.
Proof using W m m'. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]).
  intros A n [Z0 WR] MU' WM' D. split.
  - intros i Hi. rewrite <- (Z0 i Hi). pose proof WR as (W0 & W1 & _).
    pose proof (MU' (wa (A + i))) as E. rewrite wa_unsigned in E by lia. apply E.
    eapply disjoint_outside; [apply D; lia | lia].
  - eapply wr_at_transport; [exact WR | exact WM'].
Qed.

Lemma ashadow_avail_frame : forall st st' c,
  ashadow_avail L st m c ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  (0 < shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)) ->
     disjoint_from W (shad (aregion L c + c_mapped_user (get_cls st c))) (shlen (K_FREEARR_OFF - c_mapped_user (get_cls st c)))) ->
  (0 < shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) ->
     disjoint_from W (shad (afreearr L c + c_mapped_free_array (get_cls st c))) (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)))) ->
  ashadow_avail L st' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' c [Z1 Z2] E1 E2 D1 D2. unfold ashadow_avail. cbv zeta. rewrite E1, E2.
  split; [eapply azero_frame; [exact Z1 | exact MU | exact WM | exact D1] | eapply azero_frame; [exact Z2 | exact MU | exact WM | exact D2]].
Qed.

Lemma arep_rt2_frame : arep_rt2 m -> disjoint_from W Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p104 1
  -> disjoint_from W Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90 8 -> disjoint_from W
  Symbols.AsanUbsan.s__ZN14__interception11real_memchrE 8 -> arep_rt2 m'.
Proof using W m m' MU WM. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]). intros (R1 & R2 & R3) D1 D2 D3. split;
  [xcell|]. split; xcell. Qed.

Definition rt3_hulls : list (Z * Z) :=
  [(Symbols.AsanUbsan.s__ZN14__interception12real_vprintfE, 16); (Symbols.AsanUbsan.s__ZN14__interception9real_readE,
    8); (Symbols.AsanUbsan.s__ZN14__interception11real_fwriteE, 8);
    (Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE, 8); (Symbols.AsanUbsan.s__ZN14__interception11real_memchrE,
    8); (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p50, 8);
    (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8, 8);
   (Symbols.AsanUbsan.s___asan_option_detect_stack_use_after_return, 4);
     (Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p60, 1);
     (Symbols.AsanUbsan.s__ZN11__sanitizer17current_verbosityE, 4);
   (0x998b8, 16); (Symbols.AsanUbsan.s__ZN11__sanitizer22SecondaryAllocatorNameE, 8);
     (Symbols.AsanUbsan.s__ZN11__sanitizer14PageSizeCachedE, 8);
     (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pd8, 8);
     (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf0, 8); (Symbols.AsanUbsan.s___libc_p30, 8)]%Z.
Lemma arep_rt3_frame : arep_rt3 m -> Forall (fun p => disjoint_from W (fst p) (snd p)) rt3_hulls -> arep_rt3 m'.
Proof using W m m' MU WM. ltac2:(PinC.pin_clear [@W; @m; @m'; @MU; @WM]).
  intros RT CLR. unfold rt3_hulls in CLR. dforall CLR.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17).
  unfold arep_rt3. repeat lazymatch goal with |- _ /\ _ => split end; first [apply premap_canary_any | xcell].
Qed.

Lemma ainstance_frame : forall st st',
  ainstance L st m -> a_nres st' = a_nres st -> a_nsec st' = a_nsec st ->
  disjoint_from W (AINSTANCE + 32) 96 -> disjoint_from W (AINSTANCE + 680) 1 -> disjoint_from W (AINSTANCE + 984) 1 ->
  ainstance L st' m'.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9) E1 E2 D1 D2 D3. unfold ainstance. rewrite E1, E2.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 40) 4 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Df.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 56) 1 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dg.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 32) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 48) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 64) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 72) 8 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (AINSTANCE + 112) 16 D1 ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  repeat lazymatch goal with |- _ /\ _ => split end; xcell.
Qed.

Lemma aregion_cells_frame : forall st st' c,
  aregion_cells L st m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  disjoint_from W (aregion_info L c) 128 ->
  aregion_cells L st' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' c RC E1 E2 E3 E4 D. unfold aregion_cells in *. cbv zeta in *. rewrite E1, E2, E3, E4.
  destruct RC as (A1 & A2 & A3 & A4 & A5).
  pose proof (disjoint_from_sub W _ _ (aregion_info L c) 16 D ltac:(lia) ltac:(lia) ltac:(lia)) as Da.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 16) 48 D ltac:(lia) ltac:(lia) ltac:(lia)) as Db.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 64) 4 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dc.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 68) 1 D ltac:(lia) ltac:(lia) ltac:(lia)) as Dd.
  pose proof (disjoint_from_sub W _ _ (aregion_info L c + 72) 56 D ltac:(lia) ltac:(lia) ltac:(lia)) as De.
  split; [xcell|]. split; [xcell|]. split; [eapply junk_frame; [exact A3 | exact MU | exact WM | intros _; exact Dc]|].
  split; [xcell|]. eapply junk_frame; [exact A5 | exact MU | exact WM | intros _; exact De].
Qed.

Lemma afreearray_frame : forall st st' X X' c,
  afreearray L st X m c ->
  c_num_freed (get_cls st' c) = c_num_freed (get_cls st c) ->
  c_mapped_free_array (get_cls st' c) = c_mapped_free_array (get_cls st c) ->
  xc_free (x_cls X' c) = xc_free (x_cls X c) ->
  Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed (get_cls st c) -> 0 <= c_num_freed (get_cls st c) ->
  disjoint_from W (afreearr L c) (c_mapped_free_array (get_cls st c)) ->
  4 * c_num_freed (get_cls st c) <= c_mapped_free_array (get_cls st c) ->
  disjoint_from W (shad (afreearr L c)) (shlen (c_mapped_free_array (get_cls st c))) ->
  afreearray L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' X X' c FA E1 E2 E3 LEN POS D LE DS. unfold afreearray in *. cbv zeta in *. rewrite E1, E2, E3.
  destruct FA as (A1 & A2 & A3).
  split; [| split].
  - eapply u32arr_frame; [exact A1 | exact MU | exact WM |]. rewrite length_map.
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact A2 | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact A3 | exact MU | exact WM | intros _; exact DS].
Qed.

Lemma acache_cells_frame : forall st st' X X' c,
  acache_cells L st X m c ->
  c_count (get_cls st' c) = c_count (get_cls st c) -> a_cinit st' = a_cinit st ->
  xc_cache (x_cls X' c) = xc_cache (x_cls X c) ->
  disjoint_from W (acache_addr L c) 80 ->
  acache_cells L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' X X' c [tail (A1 & A2 & A3)] E1 E2 E3 D. unfold acache_cells. cbv zeta.
  rewrite E1, E3, (max_count_eq st st' c E2), E2. exists tail.
  split; [| split; [| exact A3]].
  - eapply cells_frame; [exact A1 | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply u32arr_frame; [exact A2 | exact MU | exact WM |]. rewrite length_app, length_map.
    eapply disjoint_from_sub; [exact D | unfold acache_addr; lia | lia | lia].
Qed.

Definition xb_fits (b : xbusy) : Prop :=
  match xb_st b with
  | BBatch => True
  | _ => 0 <= xb_n b /\ 16 <= rz_size (xb_n b) /\ rz_size (xb_n b) + xb_n b <= size_of_class (xb_class b)
  end.

Lemma aslot_busy_frame : forall b,
  aslot_busy L m b -> xb_fits b ->
  disjoint_from W (xb_alloc L b) (size_of_class (xb_class b)) ->
  aslot_busy L m' b.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros b SB FIT D. unfold aslot_busy, xb_fits in *. cbv zeta in *. unfold xb_hdr, xb_user in *.
  set (AB := xb_alloc L b) in *. set (S := size_of_class (xb_class b)) in *. set (n := xb_n b) in *. set (rz := rz_size n) in *.
  destruct (xb_st b).
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_frame; [exact UJ | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - destruct FIT as (N & RZ & FIT). destruct SB as (LH & [stb [E HDR]] & UJ). split; [| split].
    + intros H16. destruct (LH H16) as [LC J]. split.
      * eapply cells_frame; [exact LC | exact MU | exact WM |]. cbn [cells_size csize Nat.add]. eapply disjoint_from_sub; [exact D | lia | lia | lia].
      * eapply junk_frame; [exact J | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + exists stb. split; [exact E|]. eapply cells_frame; [exact HDR | exact MU | exact WM |]. cbn [cells_size csize Nat.add].
      eapply disjoint_from_sub; [exact D | lia | lia | lia].
    + eapply junk_frame; [exact UJ | exact MU | exact WM |]. intros Hp. eapply disjoint_from_sub; [exact D | lia | lia | lia].
  - eapply junk_frame; [exact SB | exact MU | exact WM | intros _; exact D].
Qed.

Lemma aslots_update : forall st st' X X' c k0,
  aslots L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> k <> k0 ->
       busy_of X' c k = busy_of X c k /\ disjoint_from W (aslot_addr L c k) (size_of_class c)
    /\ (forall b, busy_of X c k = Some b -> xb_class b = c /\ xb_slot b = k /\ xb_fits b)) ->
  (0 < c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c) ->
   disjoint_from W (aregion L c + c_allocated_user (get_cls st c)) (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c))) ->
  (0 <= k0 < ndist st c ->
     match busy_of X' c k0 with None => junk_at m' (aslot_addr L c k0) (size_of_class c) | Some b => aslot_busy L m' b end) ->
  aslots L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' X X' c k0 [SL UND] E0 E1 E2 OTH DU NEW. unfold aslots. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (Z.eq_dec k k0) as [->|NE]; [exact (NEW Hk)|].
    destruct (OTH k Hk NE) as (EB & D & WFB). rewrite EB. specialize (SL k Hk).
    destruct (busy_of X c k) as [b|].
    + destruct (WFB b eq_refl) as (C1' & K1 & FIT1).
      eapply aslot_busy_frame; [exact SL | exact FIT1 |].
      unfold xb_alloc. rewrite C1', K1. exact D.
    + eapply junk_frame; [exact SL | exact MU | exact WM | intros _; exact D].
  - eapply junk_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.

Lemma aslot_shadow_update : forall st st' X X' c k0,
  aslot_shadow L st X m c ->
  ndist st' c = ndist st c ->
  c_allocated_user (get_cls st' c) = c_allocated_user (get_cls st c) ->
  c_mapped_user (get_cls st' c) = c_mapped_user (get_cls st c) ->
  (forall k, 0 <= k < ndist st c -> k <> k0 ->
       busy_of X' c k = busy_of X c k /\ disjoint_from W (shad (aslot_addr L c k)) (shlen (size_of_class c))) ->
  (0 < shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)) ->
   disjoint_from W (shad (aregion L c + c_allocated_user (get_cls st c))) (shlen (c_mapped_user (get_cls st c) - c_allocated_user (get_cls st c)))) ->
  (0 <= k0 < ndist st c ->
     rw_cells bsegs m' (shad (aslot_addr L c k0)) [CB (Z.to_nat (shlen (size_of_class c))) (slot_shadow_bytes (size_of_class c) (busy_of X' c k0))]) ->
  0 <= shlen (size_of_class c) ->
  aslot_shadow L st' X' m' c.
Proof using L W m m' MU WM. ltac2:(PinC.pin_clear [@L; @W; @m; @m'; @MU; @WM]).
  intros st st' X X' c k0 [SL UND] E0 E1 E2 OTH DU NEW POS. unfold aslot_shadow. cbv zeta. rewrite E0, E1, E2. split.
  - intros k Hk. destruct (Z.eq_dec k k0) as [->|NE]; [exact (NEW Hk)|].
    destruct (OTH k Hk NE) as [EB D]. rewrite EB. specialize (SL k Hk).
    eapply cells_frame; [exact SL | exact MU | exact WM |]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by exact POS. exact D.
  - eapply fill_frame; [exact UND | exact MU | exact WM | exact DU].
Qed.
End Frames.

Lemma azero_cb : forall m A n k, azero m A n -> 0 <= k <= n ->
  rw_cells bsegs m A [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))].
Proof using . ltac2:(PinC.pin_clear [@m; @MU; @WM]).
  intros m A n k [Z0 (W0 & W1 & WR)] Hk. split; [split|].
  - cbn. split; [apply repeat_length| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. rewrite repeat_length. split; [lia|].
    intros i Hi. unfold mrd. rewrite Z0 by lia. symmetry. apply nth_error_repeat. exact Hi.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. intros i Hi. apply WR. lia.
Qed.
Lemma azero_split : forall m A n k, azero m A n -> 0 <= k <= n -> azero m (A + k) (n - k).
Proof using . ltac2:(PinC.pin_clear [@m; @MU; @WM]).
  intros m A n k [Z0 (W0 & W1 & WR)] Hk. split.
  - intros i Hi. replace (A + k + i) with (A + (k + i)) by lia. apply Z0. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. replace (A + k + i) with (A + (k + i)) by lia. apply WR. lia.
Qed.

Lemma busy_of_Some_facts : forall X c k b, busy_of X c k = Some b -> In b (x_busy X) /\ xb_class b = c /\ xb_slot b = k.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros X c k b Hb. unfold busy_of in Hb. apply find_some in Hb. destruct Hb as [HIn HP].
  apply andb_true_iff in HP. destruct HP as [H1 H2]. apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. auto.
Qed.

Lemma rz_size_ge16 : forall n, 16 <= rz_size n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros n. rewrite rz_size_eq. assert (0 <= rz_log n) by (unfold rz_log; repeat (destruct (_ <=? _)); lia).
  assert (1 <= 2 ^ rz_log n) by (apply Z.pow_le_mono_r with (a := 2) in H; [| lia]; rewrite Z.pow_0_r in H; lia). lia.
Qed.

Lemma rounded_size_ge : forall n, n <= rounded_size n.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. lia. Qed.

Lemma awf_fits : forall L st X b, awf L st X -> In b (x_busy X) -> xb_fits b.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @MU; @WM]).
  intros L st X b WF Hb. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY b Hb) as [_ M]. unfold xb_fits.
  pose proof (rz_size_ge16 (xb_n b)) as R. pose proof (rounded_size_ge (xb_n b)) as RS.
  destruct (xb_st b); [| | exact I]; destruct M as (N & FIT & _); (split; [clear -N; lia|]); split; clear -R RS FIT; lia.
Qed.

Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]). intros a b H. rewrite !shad_div. apply Z.add_le_mono_r. apply
  Z.div_le_mono; lia. Qed.

Lemma mod16_of_class : forall a s, a mod s = 0 -> s mod 16 = 0 -> 0 < s -> a mod 8 = 0.
Proof using . ltac2:(PinC.pin_clear [@MU; @WM]).
  intros a s H1 H2 Hs. apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia]. apply Z.mod_divide; [lia|].
  eapply Z.divide_trans; [| exact H1]. eapply Z.divide_trans; [| exact H2]. exists 2. reflexivity.
Qed.

End CANSEC2.
End ARepFrame.

Module ARepQ.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode.
Import ExecF.
Import STree AsanCtrl AsanEmbed.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  BothRuntimeState.ARep.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.


Section CANSEC1. Context {rc : runConstT}.


Record qbatchc := mkQB {
  qb_slot : Z;
  qb_ks : list Z
}.
Record qconc := mkQConc {
  q_loc : list qbatchc;
  q_glob : list qbatchc;
  q_ia : bool;
  q_pend : list (Z * Z)
}.
















End CANSEC1.
End ARepQ.
