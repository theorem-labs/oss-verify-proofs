(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: AMallocIface named from its one definition in lib/A/Prog/AGen.v; lia's entry
   points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof
   using lines that clear unused section variables on 3 section lemmas; a duplicate definition deleted (one copy is kept
   in asan_agrees_alloc_forced_only/Lib/Nodes.v). *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 30 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: addresses of this build written as names of its symbol module, Symbols.Asan, with
   offsets. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; lines that got too long are broken; 1 comment is removed in the module AHarness_iface; a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMalloc_iface.v,
   sha256 27af6a87288a41810be771072353191a390fb6ea5e9e2377415b559ce7115a55;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AUri_kit.v,
   sha256 da4804ff252c07de83d235157fcb2121c522b6c57a28d3981664ae8308858f1c;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AHarness_iface.v,
   sha256 7fda0ed835d63f9c69bf143a6c9f9f5e6276dba9a58d0cac6af4d13716d8dda6. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AsanStatementsAndWalkKit.v, SHA-256
   091968ab9d0960498c9c2df469b7e20dff08ffbcc5bb96552e7f6956f86d3dd8; items without data of
   asan_agrees_alloc_forced_only/AsanW/AsanStatementsAndWalkKit.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AsanStatementsAndWalkKit_general.v, SHA-256
   8e2e4b484dbff04495a975f7671d8b9ef82aacf707e424fcbf4536d6f2673f08; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from AsanStatementsAndWalkKit
   (AMalloc_iface, AUri_kit, AHarness_iface). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Nodes LiaTuning
  MemAnd3More RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  StdioAnd5More AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_Iface_general KitCore_general.

Module AMalloc_iface.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu Lib.Nodes
  AsanCtrl BothRuntimeState_general2And3More.ABase_general.ABase NodesAAndSysStepF.NodesA ZifyLit
    asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import ATypes AsanEmbed.
Lemma shad_unshad : forall a, shad (8 * (a - ASHOFF)) = a.
Proof using . ltac2:(PinC.pin_clear []). intros a. unfold shad. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  rewrite Z.mul_comm, Z.div_mul by lia. lia. Qed.
Lemma pcov_clear : forall RESV lo hi a n,
  pcov RESV lo hi -> avoids_all a n RESV = true -> lo < hi -> 0 < n -> a + n <= lo \/ hi <= a.
Proof using . ltac2:(PinC.pin_clear []).
  intros RESV lo hi a n PC AV LH N.
  destruct (Z_lt_le_dec a hi) as [L1|]; [| right; lia]. destruct (Z_lt_le_dec lo (a + n)) as [L2|]; [| left; lia]. exfalso.
  destruct (PC (Z.max a lo) ltac:(lia)) as (iv & Hin & R).
  unfold avoids_all in AV. rewrite forallb_forall in AV. specialize (AV iv Hin). unfold iv_clear in AV.
  apply orb_prop in AV. destruct AV as [AV|AV]; apply Z.leb_le in AV; lia.
Qed.
Section Client.
Context {rc : runConstT}.
Variable CI : list (Z * Z).
Definition aclient_addr (LB : list ablock) (SP : Z) (a : Z) : Prop :=
  (SP <= a < 2^47)
  \/ in_ranges CI a
  \/ in_block LB a
  \/ (exists a', ((ATOP <= a' < 2^47) \/ in_ranges CI a' \/ in_fake LB a') /\ a = shad a').
Definition aclient_app_range (LB : list ablock) (SP : Z) (A n : Z) : Prop :=
  (SP <= A /\ A + n <= 2^47)
  \/ (exists iv, In iv CI /\ fst iv <= A /\ A + n <= snd iv)
  \/ (exists cls FA fn, In (mkABlock (ABFake cls) FA fn) LB /\ FA <= A /\ A + n <= FA + fn).
Definition aclient_range (LB : list ablock) (SP : Z) (A n : Z) : Prop :=
  aclient_app_range LB SP A n
  \/ (exists b, In b LB /\ ab_addr b <= A /\ A + n <= ab_addr b + ab_size b)
  \/ aclient_app_range LB ATOP (8 * (A - ASHOFF)) (8 * n).
End Client.
End AMalloc_iface.

Module AUri_kit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem StdioAnd5More.Monad AsanEmbed AsanProgDepsAnd2More.AsanProgDeps ZifyLit
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast
    BothRuntimeState_general2And3More.ABase_general.ABase
  C8_Iface_general.ABase Shadow STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation MA := (StdioAnd5More.Monad.M APS).
Import ATypes.
Definition aps_rest (s : APS) := (aps_so s, aps_resv s, aps_atop s).
Lemma aps_so_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_so s' = aps_so s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal (fun x => fst (fst x)) H). Qed.
Lemma aps_resv_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_resv s' = aps_resv s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal (fun x => snd (fst x)) H). Qed.
Lemma aps_atop_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_atop s' = aps_atop s.
Proof using . ltac2:(PinC.pin_clear []). intros s' s H. exact (f_equal snd H). Qed.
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
End AUri_kit.

Module AHarness_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu
  LinuxProcessSemantics.Riscv.Sem AsanEmbed MemAnd3More.Mem KitCore_general.ABase RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition AHARNESS_STACK : Z := 16384.
Section FuzzOneA.
Context {rc : runConstT}.
Definition astk_shadow_pres (SP : Z) (m m' : amem) : Prop :=
    forall a, shad ATOP <= a < shad SP -> m' (wa a) = m (wa a).
End FuzzOneA.
End AHarness_iface.
