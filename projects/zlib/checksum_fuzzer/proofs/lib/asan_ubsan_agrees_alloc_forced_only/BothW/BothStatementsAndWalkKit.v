(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: AMallocIface named from its one definition in lib/A/Prog/AGen.v; its Require lines
   and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only)
   word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in
   two; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 3 section lemmas; a duplicate definition deleted
   (one copy is kept in asan_agrees_alloc_forced_only/Lib/Nodes.v). *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 30
   section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of AProto and RtCells, which it does not
   use. Addresses of this build written as names of its symbol module, Symbols.AsanUbsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 1 comment is removed in the module AHarness_iface; a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AMalloc_iface.v,
   sha256 162e462925c06f0f21bec2b44ba50f51fc6d17eb1b0baf08634ddd28e752ebe4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AUri_kit.v,
   sha256 dfdd456eb7a0561dc1c46f64a1fa2efbdc8b2e7e75cb785282e7a3832f6c4785;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AHarness_iface.v,
   sha256 66af487682a34bc52cc5d90bf0ae0a63487c798a00f01bd8960fb0634c1c4971. *)
(* 3 modules, each named after the file that it was; other files name them BothStatementsAndWalkKit.<module>. What
   they hold:
   - statements about functions of the ASan+UBSan build, with the definitions that they use: AMalloc_iface,
     AHarness_iface;
   - definitions, lemmas and tactics that the walks share: AUri_kit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require ITree Nodes Decode SysStep
  Tac Image MachineStepsAndNumberGoals Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl Prelim Monad
  AsanEmbed AsanProgDeps ProgA.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg AProto ABase
  Stdio_kit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require SysStepF ExecF ITreeA
  Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel Symbols.

Module AMalloc_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import STree AsanCtrl.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AProto.
Export OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import SysStepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.



Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Section Client.
Variable CI : list (Z * Z).

Definition aclient_addr (LB : list ablock) (SP : Z) (a : Z) : Prop :=
  (SP <= a < 2^47)
  \/ in_ranges CI a
  \/ in_block LB a
  \/ (exists a', ((ATOP <= a' < 2^47) \/ in_ranges CI a' \/ in_fake LB a') /\ a = shad a').

Definition aheap_pres (LB : list ablock) (SP : Z) (m m' : amem) : Prop :=
  forall a, 0 <= a < 2^64 -> aclient_addr LB SP a ->
    m' (wa a) = m (wa a) /\ (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None).


Lemma aheap_pres_trans : forall LB SP m1 m2 m3,
  aheap_pres LB SP m1 m2 -> aheap_pres LB SP m2 m3 -> aheap_pres LB SP m1 m3.
Proof using rc CI. ltac2:(PinC.pin_clear [@rc; @CI]).
  intros LB SP m1 m2 m3 H1 H2 a Ha Hc. destruct (H1 a Ha Hc) as [E1 W1]. destruct (H2 a Ha Hc) as [E2 W2].
  split; [congruence| auto].
Qed.


Definition aclient_app_range (LB : list ablock) (SP : Z) (A n : Z) : Prop :=
  (SP <= A /\ A + n <= 2^47)
  \/ (exists iv, In iv CI /\ fst iv <= A /\ A + n <= snd iv)
  \/ (exists cls FA fn, In (mkABlock (ABFake cls) FA fn) LB /\ FA <= A /\ A + n <= FA + fn).

Definition aclient_range (LB : list ablock) (SP : Z) (A n : Z) : Prop :=
  aclient_app_range LB SP A n
  \/ (exists b, In b LB /\ ab_addr b <= A /\ A + n <= ab_addr b + ab_size b)
  \/ aclient_app_range LB ATOP (8 * (A - ASHOFF)) (8 * n).

Lemma shad_unshad : forall a, shad (8 * (a - ASHOFF)) = a.
Proof using . ltac2:(PinC.pin_clear []). intros a. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  rewrite Z.mul_comm, Z.div_mul by lia. lia. Qed.







End Client.


Definition aresv_ok (L : alayout) (RESV : list (Z * Z)) : Prop :=
     pcov RESV 0x10000 AIMG_HI
  /\ pcov RESV 0x7fff7000 0x10007fff8000
  /\ pcov RESV (4096 * al_V L 221%nat) (4096 * al_V L 221%nat + 137439023104)
  /\ pcov RESV (al_ptr_array L) (al_ptr_array L + 0x800000)
  /\ pcov RESV (al_t L) (al_t L + 4096) /\ pcov RESV (al_ctx L) (al_ctx L + 65536)
  /\ pcov RESV (al_nodes L) (al_nodes L + 1048576) /\ pcov RESV (al_store L) (al_store L + 8388608)
  /\ pcov RESV (al_fake L) (al_fake L + 11571200) /\ pcov RESV (4096 * al_V L 323%nat) (4096 * al_V L 323%nat + 4096)
  /\ pcov RESV (4096 * al_V L 91%nat) (4096 * al_V L 91%nat + 0x10000)
  /\ pcov RESV (4096 * al_V L 220%nat) (4096 * al_V L 220%nat + 0x38e000)
  /\ pcov RESV (4096 * al_V L 258%nat) (4096 * al_V L 258%nat + 4096)
  /\ pcov RESV (4096 * al_V L 503%nat) (4096 * al_V L 503%nat + 4096)
  /\ pcov RESV (4096 * al_V L 584%nat) (4096 * al_V L 584%nat + 4096).

Lemma pcov_clear : forall RESV lo hi a n,
  pcov RESV lo hi -> avoids_all a n RESV = true -> lo < hi -> 0 < n -> a + n <= lo \/ hi <= a.
Proof using . ltac2:(PinC.pin_clear []).
  intros RESV lo hi a n PC AV LH N.
  destruct (Z_lt_le_dec a hi) as [L1|]; [| right; lia]. destruct (Z_lt_le_dec lo (a + n)) as [L2|]; [| left; lia]. exfalso.
  destruct (PC (Z.max a lo) ltac:(lia)) as (iv & Hin & R).
  unfold avoids_all in AV. rewrite forallb_forall in AV. specialize (AV iv Hin). unfold iv_clear in AV.
  apply orb_prop in AV. destruct AV as [AV|AV]; apply Z.leb_le in AV; lia.
Qed.

Section Stmts.
Variable CI : list (Z * Z).
Variable AHEAP : alayout -> footprint -> astate -> list ablock -> amem -> Prop.

Definition aunw (m : amem) (L : alayout) (RNG : footprint) (lo PC : Z) (sp s0 ra : word) (tr : list Z) : Prop :=
     (bv_unsigned sp + 16 < al_top L
      /\ uchain m (al_top L) PC (bv_unsigned sp) (bv_unsigned s0) UDEPTH tr /\ (length tr <= 28)%nat
      /\ In (PC :: bv_unsigned ra :: tr) (al_U L)
      /\ rng RNG lo (al_top L - lo))
  \/ (al_top L <= bv_unsigned sp + 16 /\ bv_unsigned sp < 2^47 /\ In [PC] (al_U L)).

Definition amalloc_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (n lo : Z) (m : amem)
    (r : astate * option aptr) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aheap_pres CI LB (bv_unsigned sp) m m'
    /\ match snd r with
       | None => False
       | Some p => exists A junk,
           a0 = Z_to_bv 64 A /\ ablock_range A n
           /\ AHEAP L RNG' (fst r) (HB p A n :: LB) m'
           /\ rw_cells bsegs m' A [CB (Z.to_nat n) junk]
           /\ rng RNG' A n /\ rng RNG' (shad A) (shlen (n + 7))
           /\ (is_primary n = false -> A = aptr_addr (fst r) p)
       end.

Definition amalloc_stmt : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem)
         (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  AHEAP L RNG st LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw m L RNG lo AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  aresv_ok L RESV ->
  implS bsegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (amalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).

Definition afree_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (p : aptr) (lo : Z) (m : amem)
    (r : astate) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m'
    /\ AHEAP L RNG' r (lb_remove p LB) m'.

Definition afree_stmt : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem)
         (st : astate) (LB : list ablock) (p : aptr) (A n lo : Z) (tr : list Z),
  AHEAP L RNG st LB m -> In (HB p A n) LB ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 A ->
  aunw m L RNG lo AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  implS bsegs RNG (aembed ATOP (afree st (Some p)))
        (epostF (afree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

Definition afree_null_post (L : alayout) (RNG : footprint)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
    /\ aheap_pres CI LB (bv_unsigned sp) m m'
    /\ AHEAP L RNG st LB m'.

Definition afree_null_stmt : Prop :=
  forall (L : alayout) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem)
         (st : astate) (LB : list ablock) (lo : Z) (tr : list Z),
  AHEAP L RNG st LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 0 ->
  aunw m L RNG lo AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  evtF bsegs RNG (afree_null_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
End Stmts.


End CANSEC1.
Notation AMallocIface := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_AMallocIface.AMallocIfaceG bsegs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt).
Notation mkAMallocIface := (OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_AMallocIface.mkAMallocIfaceG bsegs AIMG_HI aclient_range AREQMAX ablock_range ablock_shadow hb_ids al_top al_bot al_space_beg al_fake AUMAX ARELRO_LO ARELRO_HI artcells amalloc_stmt afree_stmt afree_null_stmt).
Export OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AGen.G_AMallocIface.
End AMalloc_iface.

Module AUri_kit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP Bytes InitMem.
Import DrvAgree.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree AsanCtrl
  AsanEmbed AsanProgDeps.
Import ExecF ITreeA SysStepF.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AProto
  BothStatementsAndWalkKit.AMalloc_iface.
Import Shadow.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation MA := (Monad.M APS).

Section CANSEC1. Context {rc : runConstT}.
Definition implMA {A} (RNG : footprint) (c : MA A) (s : APS)
    (Q : A -> APS -> footprint -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms.

Section ImplMA.

Lemma implMA_fold : forall {A} RNG (c : MA A) s Q ms,
  implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms -> implMA RNG c s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros. exact H. Qed.
Lemma implMA_unfold : forall {A} RNG (c : MA A) s Q ms,
  implMA RNG c s Q ms -> implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms.
Proof using . ltac2:(PinC.pin_clear []). intros. exact H. Qed.

Lemma implMA_ret : forall {A} RNG (a : A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q a s RNG) ms -> implMA RNG (mret a) s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros A RNG a s Q ms H. unfold implMA, mret. apply implF_ret_ok. exact H. Qed.

Lemma implMA_unr : forall {A} RNG (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG (munr (A:=A)) s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold implMA, munr. apply implF_ret_unr. Qed.

Lemma implMA_bind : forall {A B} RNG (ma : MA A) (f : A -> MA B) (s : APS)
    (Q1 : A -> APS -> footprint -> machine_state -> Prop) (Q : B -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG ma s Q1 ms ->
  (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMA RNG' (f a) s' Q ms') ->
  implMA RNG (mbind ma f) s Q ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros A B RNG ma f s Q1 Q ms Hm Hf. unfold implMA, mbind in *.
  eapply implF_ebind; [exact Hm|]. intros [a s'] RNG' ms' H. cbn in *. apply Hf. exact H.
Qed.

Lemma implMA_mono : forall {A} RNG (ma : MA A) (s : APS) (Q Q' : A -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG ma s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') -> implMA RNG ma s Q' ms.
Proof using . ltac2:(PinC.pin_clear []).
  intros A RNG ma s Q Q' ms H HQ. unfold implMA in *. eapply implF_epost_mono; [exact H|]. intros [a s'] RNG' ms'; cbn; auto.
Qed.

Lemma implMA_evtF : forall {A} RNG (ma : MA A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) P ms,
  evtF bsegs RNG P ms -> (forall ms', P ms' -> implMA RNG ma s Q ms') -> implMA RNG ma s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros A RNG ma s Q P ms H K. unfold implMA in *. eapply implF_evtF; eauto.
  Qed.

Lemma implMA_from_evtF : forall {A} RNG (ma : MA A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (fun ms' => implMA RNG ma s Q ms') ms -> implMA RNG ma s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros A RNG ma s Q ms H. eapply implMA_evtF; [exact H|]. cbv beta. intros ms'
  H'; exact H'. Qed.


Lemma implMA_get : forall RNG (s : APS) (Q : APS -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q s s RNG) ms -> implMA RNG mget s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold implMA, mget. apply implF_ret_ok. exact H. Qed.
Lemma implMA_upd : forall RNG f (s : APS) (Q : unit -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q tt (f s) RNG) ms -> implMA RNG (mupd f) s Q ms.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold implMA, mupd. apply implF_ret_ok. exact H. Qed.



Lemma implMA_alift : forall {R} RNG (t : AM R) (s : APS) (Q : R -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP t) (epostF (fun r RNG' ms' => Q r s RNG' ms')) ms ->
  implMA RNG (alift t) s Q ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros R RNG t s Q ms AT H. unfold implMA, alift. rewrite AT. eapply implF_ebind; [exact H|].
  intros r RNG' ms' HQ. apply implF_ret_ok. cbn. apply evtF_done. exact HQ.
Qed.

Lemma implMA_amalloc : forall RNG n (s : APS) (Q : option AsanCtrl.aptr -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP (AsanCtrl.amalloc ATOP (aps_resv s) (aps_m s) n))
        (epostF (fun (r : astate * option AsanCtrl.aptr) RNG' ms' => Q (snd r) (aset_m (fst r) s) RNG' ms')) ms ->
  implMA RNG (amalloc_M n) s Q ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros RNG n s Q ms AT H. unfold amalloc_M.
  eapply (implMA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  { apply implMA_get. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros s0 s' RNG1 ms1 (-> & -> & -> & ->).
  eapply (implMA_bind RNG (alift _) _ s (fun x s' RNG' ms' => s' = s /\ Q (snd x) (aset_m (fst x) s) RNG' ms')).
  { apply implMA_alift; [exact AT|]. rewrite AT. eapply implF_epost_mono; [exact H|]. cbv beta. intros; split; [reflexivity| assumption]. }
  cbv beta. intros x s2 RNG2 ms2 [-> H2].
  eapply (implMA_bind RNG2 (mupd _) _ s (fun _ s' RNG' ms' => s' = aset_m (fst x) s /\ RNG' = RNG2 /\ ms' = ms2)).
  { apply implMA_upd. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros [] s3 RNG3 ms3 (-> & -> & ->).
  apply implMA_ret. apply evtF_done. exact H2.
Qed.

Lemma implMA_afree : forall RNG p (s : APS) (Q : unit -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP (AsanCtrl.afree (aps_m s) (Some p)))
        (epostF (fun (st' : astate) RNG' ms' => Q tt (aset_m st' s) RNG' ms')) ms ->
  implMA RNG (afree_M p) s Q ms.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros RNG p s Q ms AT H. unfold afree_M.
  eapply (implMA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  { apply implMA_get. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros s0 s' RNG1 ms1 (-> & -> & -> & ->).
  eapply (implMA_bind RNG (alift _) _ s (fun x s' RNG' ms' => s' = s /\ Q tt (aset_m x s) RNG' ms')).
  { apply implMA_alift; [exact AT|]. eapply implF_epost_mono; [exact H|]. cbv beta. intros; split; [reflexivity| assumption]. }
  cbv beta. intros x s2 RNG2 ms2 [-> H2].
  apply implMA_upd. apply evtF_done. exact H2.
Qed.


Definition aps_rest (s : APS) := (aps_so s, aps_resv s, aps_atop s).
Lemma aps_so_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_so s' = aps_so s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal (fun x => fst (fst x)) H). Qed.
Lemma aps_resv_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_resv s' = aps_resv s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal (fun x => snd (fst x)) H). Qed.
Lemma aps_atop_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_atop s' = aps_atop s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal snd H). Qed.
Definition aps_ok (L : alayout) (s : APS) : Prop := aresv_ok L (aps_resv s) /\ aps_atop s = ATOP.
Lemma aps_ok_rest : forall L s' s, aps_rest s' = aps_rest s -> aps_ok L s -> aps_ok L s'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros L s' s H [R A]. split; [rewrite (aps_resv_of_rest _ _ H); exact R|
  rewrite (aps_atop_of_rest _ _ H); exact A]. Qed.

End ImplMA.



Lemma ablock_shadow_block : forall m A n,
  ablock_shadow m A n -> A mod 8 = 0 -> 0 <= A -> 0 <= n -> A + n <= 2^64 -> shadow_block m A n.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n H HA A0 N0 AN. split; [exact HA|]. split; [exact A0|]. split; [exact N0|]. split; [exact AN|].
  split. { rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  split. { rewrite shad_div, nshad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  intros s Hs. unfold ablock_shadow in H.
  specialize (H (s - shad A) ltac:(lia) ltac:(rewrite nshad_div in Hs; Z.div_mod_to_equations; lia)).
  replace (shad A + (s - shad A)) with s in H by lia. rewrite H. reflexivity.
Qed.

Lemma ablock_unpoisoned : forall m A n,
  ablock_shadow m A n -> A mod 8 = 0 -> 0 <= A -> 0 <= n -> A + n <= 2^64 -> unpoisoned m A (A + n).
Proof using . ltac2:(PinC.pin_clear []). intros. apply shadow_block_unpoisoned. apply ablock_shadow_block; assumption.
  Qed.


Definition hull_lo (A : Z) : Z := A - A mod 64 - 64.
Definition hull_hi (A n : Z) : Z := A + n + (- (A + n)) mod 64 + 64.

Lemma hull_props : forall A n, 0 <= n ->
  hull_lo A <= A /\ A + n <= hull_hi A n /\ hull_lo A mod 64 = 0 /\ hull_hi A n mod 64 = 0
  /\ A - 128 < hull_lo A /\ hull_hi A n < A + n + 128.
Proof using . ltac2:(PinC.pin_clear []). intros A n Hn. unfold hull_lo, hull_hi. Z.div_mod_to_equations. lia. Qed.

Lemma hull_in_arena : forall A n RLO RHI, 0 <= n ->
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= A -> A + n + 64 <= RHI ->
  RLO <= hull_lo A /\ hull_hi A n <= RHI.
Proof using . ltac2:(PinC.pin_clear []). intros A n RLO RHI Hn R1 R2 R3 R4. unfold hull_lo, hull_hi.
  Z.div_mod_to_equations. lia. Qed.

Lemma shad_sub_range : forall RLO RHI lo hi,
  RLO <= lo -> lo <= hi -> hi <= RHI -> RLO mod 8 = 0 -> lo mod 8 = 0 -> hi mod 8 = 0 -> RHI mod 8 = 0 ->
  shad RLO <= shad lo /\ shad hi <= shad RHI /\ shad lo <= shad hi
  /\ shad hi - shad lo = (hi - lo) / 8 /\ shad RHI - shad RLO = (RHI - RLO) / 8.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.

Lemma shlen_div : forall L, shlen L = L / 8.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma wr_at_sub : forall m s n s' n', wr_at bsegs m s n -> s <= s' -> 0 <= n' -> s' + n' <= s + n -> wr_at bsegs m s' n'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m s n s' n' (A & B & W) H1 H2 H3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (s' + i) with (s + (s' - s + i)) by lia. apply W. lia.
Qed.

Lemma block_hull : forall (RNG : footprint) m A n RLO RHI,
  0 <= n -> RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= A -> A + n + 64 <= RHI -> 64 <= A ->
  rng RNG (shad RLO) (shlen (RHI - RLO)) -> wr_at bsegs m (shad RLO) (shlen (RHI - RLO)) ->
  rng RNG (shad (hull_lo A)) (shad (hull_hi A n) - shad (hull_lo A))
  /\ wr_at bsegs m (shad (hull_lo A)) (shad (hull_hi A n) - shad (hull_lo A))
  /\ hull_lo A <= A /\ A + n <= hull_hi A n /\ hull_lo A mod 64 = 0 /\ hull_hi A n mod 64 = 0 /\ 0 <= hull_lo A /\ hull_hi A n <= RHI.
Proof using . ltac2:(PinC.pin_clear []).
  intros RNG m A n RLO RHI Hn R1 R2 R3 R4 A64 RR WR.
  pose proof (hull_props A n Hn) as (P1 & P2 & P3 & P4 & P5 & P6).
  pose proof (hull_in_arena A n RLO RHI Hn R1 R2 R3 R4) as [Q1 Q2].
  pose proof (shad_sub_range RLO RHI (hull_lo A) (hull_hi A n) Q1 ltac:(lia) Q2
                ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia))
    as (S1 & S2 & S3 & S4 & S5).
  rewrite shlen_div in RR, WR.
  split; [| split; [| repeat split; lia]].
  - eapply rng_sub'; [exact RR| lia].
  - eapply wr_at_sub; [exact WR| lia| lia| lia].
Qed.


Section AllocCalls.
Variable AI : AMallocIface.









Lemma aheap_pres_of_munch : forall CI LB SP W m m',
  munch W m m' -> wmono bsegs m m' ->
  (forall a, aclient_addr CI LB SP a -> outside W a) ->
  aheap_pres CI LB SP m m'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros CI LB SP W m m' MU WM HO a Ha Hc. split; [apply MU; rewrite wa_unsigned by lia; apply HO; exact Hc| intros Hw; apply WM; exact Hw].
Qed.

Lemma aheap_pres_stack_writes : forall (CI : list (Z * Z)) L RNG st LB m0 W m m' SP lo,
  AHEAP AI L RNG st LB m0 ->
  (forall b, In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP) ->
  (forall iv, In iv CI -> snd iv <= AIMG_HI) ->
  munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= SP) W -> ATOP <= lo ->
  aheap_pres CI LB SP m m'.
Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
  intros CI L RNG st LB m0 W m m' SP lo AH BB CIB MU WM FW CL.
  assert (OUT : forall a, a < lo \/ SP <= a -> outside W a).
  { clear MU WM. intros a HA. induction W as [|[wlo whi] W IH]; [exact I|]. cbn. inversion FW as [|x l [F1 F2] FW']; subst. cbn in F1, F2.
    split; [lia| apply IH; exact FW']. }
  eapply aheap_pres_of_munch; [exact MU| exact WM|].
  intros a Hc. apply OUT. unfold AIMG_HI in *.
  assert (HA : a < lo \/ SP <= a).
  { destruct Hc as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
    - right; lia.
    - left. pose proof (CIB iv Hiv). lia.
    - left. pose proof (BB b Hb). lia.
    - left. rewrite shad_div. unfold ASHOFF.
      assert (A47 : a' < 2^47) by (destruct Ha' as [H|[(iv & Hiv & Hr)|(c & FA & fn & Hb & Hr)]]; [lia| pose proof (CIB iv Hiv); lia| pose proof (BB _ Hb); cbn in *; lia]).
      clear - A47 CL. Z.div_mod_to_equations. lia. }
  exact HA.
Qed.

End AllocCalls.



Lemma lb_remove_notin : forall p LB, ~ In p (hb_ids LB) -> lb_remove p LB = LB.
Proof using . ltac2:(PinC.pin_clear []).
  intros p LB. induction LB as [|b LB IH]; intros NI; [reflexivity|].
  unfold lb_remove in *. rewrite filter_cons. unfold hb_ids in NI. cbn [flat_map] in NI. rewrite in_app_iff in NI.
  destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H; apply NI; right; exact H.
  - exfalso. apply N. destruct b as [[q|c] bA bn]; cbn [ab_kind abkind_eqb negb] in *; [| exact I].
    destruct (N.eqb_spec q p); [| exact I]. exfalso. apply NI. left. left. exact e.
Qed.

Lemma lb_remove_headA : forall p A n LB, List.NoDup (hb_ids (HB p A n :: LB)) -> lb_remove p (HB p A n :: LB) = LB.
Proof using . ltac2:(PinC.pin_clear []).
  intros p A n LB ND. unfold hb_ids in ND. cbn [flat_map ab_kind app] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
  unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  - exfalso. revert Y. cbn [ab_kind abkind_eqb]. rewrite N.eqb_refl. cbn. intros Y; exact Y.
  - apply lb_remove_notin. exact NI.
Qed.

Lemma lb_remove_secondA : forall p A n b0 LB, List.NoDup (hb_ids (b0 :: HB p A n :: LB)) -> lb_remove p (b0 :: HB p A n :: LB) = b0 :: LB.
Proof using . ltac2:(PinC.pin_clear []).
  intros p A n b0 LB ND.
  assert (ND' : List.NoDup (hb_ids (HB p A n :: LB)) /\ ~ (exists q, ab_kind b0 = ABHeap q /\ q = p)).
  { unfold hb_ids in *. cbn [flat_map] in ND |- *. destruct b0 as [[q|c] bA bn]; cbn [ab_kind app] in *.
    - apply NoDup_cons_iff in ND. destruct ND as [NI ND]. split; [exact ND|]. intros (q' & E & ->). inversion E; subst. apply NI. left. reflexivity.
    - split; [exact ND|]. intros (q' & E & _). discriminate. }
  destruct ND' as [ND1 NB0].
  unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply lb_remove_headA. exact ND1.
  - exfalso. apply N. destruct b0 as [[q|c] bA bn]; cbn [ab_kind abkind_eqb negb] in *; [| exact I].
    destruct (N.eqb_spec q p); [| exact I]. exfalso. apply NB0. exists q. auto.
Qed.











End CANSEC1.
End AUri_kit.

Module AHarness_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad STree AsanCtrl
  AsanEmbed ProgA AsanProgDeps.
Import ExecF ITreeA SysStepF Shadow.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  BothStatementsAndWalkKit.AMalloc_iface BothStatementsAndWalkKit.AUri_kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xbce00).

Section CANSEC1. Context {rc : runConstT}.
Definition AFUZZ_ENTRY : Z := Symbols.AsanUbsan.s_LLVMFuzzerTestOneInput.
Definition ATRUN_RET : Z := Symbols.AsanUbsan.s_target_run_pcc.
Definition AEMPTY : Z := 0x5d4160.

Definition AHARNESS_STACK : Z := 16384.

Definition harness_invA (m : amem) : Prop :=
     shadow_bytes m (shad Symbols.AsanUbsan.s_crc_table) (shad Symbols.AsanUbsan.s_crc_table + 128) (fun _ => 0)
  /\ shadow_bytes m (shad Symbols.AsanUbsan.s_crc_braid_table) (shad Symbols.AsanUbsan.s_crc_braid_table + 512) (fun _
    => 0)
  /\ shadow_bytes m (shad Symbols.AsanUbsan.Sec.s_rodata_p12600) (shad Symbols.AsanUbsan.Sec.s_rodata_p12600 + 16) (fun
    _ => 0).

Definition HU (L : alayout) : Prop := True.

Section FuzzOneA.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Definition astk_shadow_pres (SP : Z) (m m' : amem) : Prop :=
    forall a, shad ATOP <= a < shad SP -> m' (wa a) = m (wa a).

  Definition payload_atA (LB : list ablock) (D : Z) (payload : list Z) : Prop :=
    (exists p, In (HB p D (zlength payload)) LB /\ 0 < zlength payload) \/ (payload = [] /\ D = AEMPTY).

  Definition fuzz_oneA_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : APS) (LB : list ablock) (lo : Z) (m : amem)
      (r : Z) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ -2^31 <= r < 2^31
      /\ mem_inv bsegs m' /\ frm0 fc'
      /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m'
      /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' (aps_m s') LB m'
      /\ harness_invA m'
      /\ aps_rest s' = aps_rest s.

  Definition fuzz_oneA_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem)
           (s : APS) (LB : list ablock) (D : Z) (payload : list Z) (lo : Z) (rstk : region),
      AHEAP AI L RNG (aps_m s) LB m ->
      (forall b, In b LB -> exists p A n, b = HB p A n) ->
      payload_atA LB D payload ->
      bytes_at bsegs m D (map (Z_to_bv 8) payload) -> Forall (fun c => 0 <= c < 256) payload ->
      D mod 16 = 0 -> zlength payload < 2^26 ->
      harness_invA m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AHARNESS_STACK ->
      bv_unsigned sp + 208 = al_sp0 L -> bv_unsigned sp mod 16 = 0 ->
      rclean m rstk -> r_lo rstk <= lo -> bv_unsigned sp <= r_hi rstk -> ATOP <= r_rlo rstk ->
      s0 = Z_to_bv 64 (zlength payload) ->
      mem_inv bsegs m -> frm0 fc ->
      tp = Z_to_bv 64 ATP ->
      a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 (zlength payload) -> ra = Z_to_bv 64 ATRUN_RET ->
      HU L ->
      rng RNG lo (al_top L - lo) -> rng_aimg RNG -> rng_aimg_sh RNG -> rng_fs L RNG -> rrng RNG rstk ->
      aps_ok L s ->
      implMA RNG (fuzz_oneA AAllocAsan payload) s
             (fuzz_oneA_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB lo m)
             (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AFUZZ_ENTRY) fc None m (seg_rom bsegs)).
End FuzzOneA.
End CANSEC1.
End AHarness_iface.
