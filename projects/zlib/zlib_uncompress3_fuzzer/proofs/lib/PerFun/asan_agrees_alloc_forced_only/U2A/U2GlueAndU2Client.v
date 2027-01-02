(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AClient.v, SHA-256
   ffdb7f540caf1f3d5b0eb8cbef8e1aec284b7d2811093a1fd4db89aafa2caf02 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AGlue.v, SHA-256
   35213beea07d57711c64d33ed104528bf4359f6d4e3ea961b05618b16c601865; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AGlueAndU2AClient.v, SHA-256
   73fcf8930d2f28ab534aa71d5e1bd94d1afe2b008a3b80ffc8caa18328e545f1; 2 modules of that file joined in this one; lemmas,
   definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2GlueAndU2Client.v, SHA-256
   f0e9f531a508bf5641dc48ecad69d20a42e5ba2ed441a10780f85e885cd4c436; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them U2GlueAndU2Client.<module>: U2AClient,
   U2AGlue. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals Arr MemAnd3More LiaTuning ZifyLit MachineSteps_FastStepsAndStepDiet SysStepAndMonadX
  ITree Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  Shadow NodesAAndSysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells ABase MonadFAndAProto AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general
  BothRuntimeState_general2And3More AsanStatementsAndWalkKit_general C8_Iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw SFW1_lemmasAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept Require ABase
  AMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2IfaceAnd2More.

Module U2AClient.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import Arr MemAnd3More.Bytes MemAnd3More.FP.
Import StepFAndExecF.ExecF ITreeA Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import KitCore_general.ABase C7_Iface.ABase.
Import STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.ABase.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma shad_band : forall lo hi, 0 <= lo -> lo <= hi -> hi <= KEND ->
  KLS <= shad lo /\ shad lo + (shad (hi - 1) + 1 - shad lo) <= 0x10007fff8000.
Proof.
  intros lo hi A B C. rewrite !shad_div. unfold ASHOFF, KLS, KEND in *. Z.div_mod_to_equations. lia.
Qed.

Lemma unpoisoned_munch_wclr : forall W m m' lo hi,
  unpoisoned m lo hi -> munch W m m' -> Forall wclr W -> hi <= KEND -> unpoisoned m' lo hi.
Proof.
  intros W m m' lo hi U MU FW TOP. pose proof U as (A & B & _).
  destruct (Z.leb_spec0 lo hi) as [LE|GT].
  - destruct (shad_band lo hi A LE TOP) as [L H].
    eapply unpoisoned_munch; [exact U| exact MU|]. apply wclr_disjoint_band; [exact FW| exact L| exact H].
  - destruct U as (A' & B' & _). split; [exact A'|]. split; [exact B'|]. intros G H0 H1 H2. exfalso. lia.
Qed.

Lemma shadow_bytes_munch_wclr : forall W m m' s1 s2 f,
  shadow_bytes m s1 s2 f -> munch W m m' -> Forall wclr W -> KLS <= s1 -> s2 <= 0x10007fff8000 -> shadow_bytes m' s1 s2 f.
Proof.
  intros W m m' s1 s2 f SB MU FW L H.
  destruct (Z.leb_spec0 s1 s2) as [LE|GT].
  - eapply shadow_bytes_munch; [exact SB| exact MU|]. apply wclr_disjoint_band; [exact FW| exact L| lia].
  - eapply shadow_bytes_agree; [exact SB|]. intros s Hs. exfalso. lia.
Qed.

Lemma rw_cells_transport_band : forall W m m' A cs,
  rw_cells asegs m A cs -> munch W m m' -> wmono asegs m m' -> Forall wclr W ->
  KLS <= A -> A + Z.of_nat (cells_size cs) <= 0x10007fff8000 -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs RW MU WM FW L H.
  eapply rw_cells_transport; [exact RW| exact MU| exact WM|]. apply wclr_disjoint_band; [exact FW| exact L| exact H].
Qed.

Lemma ablk_ind : forall lo hi, ablk lo hi ->
  exists b : Z, 0 <= b <= 1 /\ hi <= KLS + b * 0x7FFFFF800000 /\ 0x10007fff8000 * b <= lo.
Proof.
  intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in *. destruct H as [(A & B)|(A & B)].
  - exists 0. lia.
  - exists 1. lia.
Qed.

End CANSEC1.

Ltac band_ind H b :=
  let b0 := fresh b "r" in let b1 := fresh b "hi" in let b2 := fresh b "lo" in
  destruct (ablk_ind _ _ H) as (b & b0 & b1 & b2); unfold KLS in b1.
End U2AClient.

Module U2AGlue.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import BothRuntimeState_general2And3More.ABase_general.ABase C8_Iface_general.ABase KitCore_general.ABase
  AsanStatementsAndWalkKit_general.AMalloc_iface
  AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
Import U2IfaceAnd2More.U2AIface.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.ABase
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.AMalloc_iface.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma shadE : forall a, shad a = Z.shiftr a 3 + 2147450880.
Proof. intros a. unfold shad, ASHOFF. lia. Qed.

Lemma ablock_sh0 : forall m A n, ablock_shadow m A n -> n mod 8 = 0 -> 0 <= n -> 0 <= A -> A + n <= 2^47 ->
  shadow_bytes m (Z.shiftr A 3 + 2147450880) (Z.shiftr A 3 + 2147450880 + n / 8) (fun _ => 0).
Proof.
  intros m A n H N8 N0 A0 AN. rewrite <- shadE.
  assert (0 <= shad A) by (rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
  split; [lia|]. split. { rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  intros s Hs. specialize (H (s - shad A) ltac:(lia) ltac:(Z.div_mod_to_equations; lia)).
  replace (shad A + (s - shad A)) with s in H by lia. rewrite H. f_equal. f_equal.
  destruct (Z.leb_spec (8 * (s - shad A) + 8) n); [reflexivity|]. exfalso. Z.div_mod_to_equations. lia.
Qed.

Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).

Lemma fake_sh_pres : forall LB SP m m' c F n X N f,
  aheap_pres CI LB SP m m' -> In (mkABlock (ABFake c) F n) LB ->
  X mod 8 = 0 -> 0 <= X -> F <= X -> X + 8 * N <= F + n -> X + 8 * N <= 2^47 ->
  shadow_bytes m (Z.shiftr X 3 + 2147450880) (Z.shiftr X 3 + 2147450880 + N) f ->
  shadow_bytes m' (Z.shiftr X 3 + 2147450880) (Z.shiftr X 3 + 2147450880 + N) f.
Proof.
  intros LB SP m m' c F n X N f HP HIN X8 X0 FX XN X47 (A & B & H). split; [exact A|]. split; [exact B|].
  intros s Hs. rewrite <- (H s Hs).
  rewrite Z.shiftr_div_pow2 in Hs by lia. change (2^3) with 8 in Hs.
  set (a' := 8 * (s - 2147450880)).
  assert (E : s = shad a') by (subst a'; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia).
  rewrite E. apply (aheap_pres_shadow CI LB SP m m' a' HP).
  - right. right. exists c, F, n. split; [exact HIN|]. subst a'. Z.div_mod_to_equations. lia.
  - rewrite <- E. lia.
Qed.

Lemma fake_shwr_pres : forall LB SP m m' c F n,
  aheap_pres CI LB SP m m' -> In (mkABlock (ABFake c) F n) LB -> F mod 8 = 0 -> 0 <= F -> n mod 8 = 0 -> 0 <= n ->
  wr_at asegs m (shad F) (n / 8) -> wr_at asegs m' (shad F) (n / 8).
Proof.
  intros LB SP m m' c F n HP HIN F8 F0 N8 N0 W. eapply aheap_pres_wr_at; [exact HP| exact W|].
  right. right. right. right. exists c, F, n. split; [exact HIN|].
  rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia.
Qed.

Lemma client_agree_munch : forall LB SP WR W m m',
  munch W m m' -> wmono asegs m m' ->
  (forall a, 0 <= a < 2^64 -> aclient_addr CI LB SP a -> ~ in_ranges WR a -> outside W a) ->
  client_agree AI LB SP WR m m'.
Proof.
  intros LB SP WR W m m' MU WM H a Ha [HC HN].
  exact (magree_of_munch asegs W m m' MU WM a Ha (H a Ha HC HN)).
Qed.
Lemma client_agree_pres : forall LB LB' SP SP' WR m m',
  aheap_pres CI LB' SP' m m' -> SP' <= SP -> (forall b, In b LB -> In b LB') -> client_agree AI LB SP WR m m'.
Proof.
  intros LB LB' SP SP' WR m m' HP HS HL a Ha [HC _].
  exact (aheap_pres_weaken CI LB' LB SP' SP m m' HP HS HL a Ha HC).
Qed.
Lemma client_agree_trans : forall LB SP WR m1 m2 m3,
  client_agree AI LB SP WR m1 m2 -> client_agree AI LB SP WR m2 m3 -> client_agree AI LB SP WR m1 m3.
Proof. intros LB SP WR m1 m2 m3. apply magree_trans. Qed.

Lemma aclient_addr_cases : forall L RNG st LB m SP a,
  AHEAP AI L RNG st LB m -> aclient_addr CI LB SP a ->
  SP <= a \/ a < AIMG_HI \/ (exists b, In b LB /\ ab_addr b <= a < ab_addr b + ab_size b) \/ KLS <= a < 0x10007fff8000.
Proof.
  intros L RNG st LB m SP a AH [H|[(iv & Hiv & H)|[H|(a' & Ha' & ->)]]].
  - left. lia.
  - right. left. pose proof (AI_aci_img AI iv Hiv). lia.
  - right. right. left. exact H.
  - right. right. right. atop_facts.
    assert (0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & X)|(c & A & n & Hb & X)]].
      - lia.
      - pose proof (AI_aci_img AI iv Hiv). pose proof (AI_aci_lo AI iv Hiv). unfold AIMG_HI in *. lia.
      - pose proof (AI_block_bounds AI _ _ _ _ _ _ AH Hb) as (B1 & B2 & B3). cbn in B1, B2, B3. unfold AIMG_HI in *. lia. }
    pose proof (shad_in_band a' H0). unfold KLS in *. lia.
Qed.

Lemma acr_stack : forall LB lo hi, ATOP + 4096 <= lo -> hi <= 2^47 -> aclient_range CI LB (ATOP + 4096) lo (hi - lo).
Proof. intros. left. left. lia. Qed.
Lemma acr_block : forall LB b lo hi, In b LB -> ab_addr b <= lo -> hi <= ab_addr b + ab_size b -> aclient_range CI LB (ATOP + 4096) lo (hi - lo).
Proof. intros LB b lo hi H A B. right. left. exists b. split; [exact H| lia]. Qed.
Lemma acr_fake : forall LB c F n lo hi, In (mkABlock (ABFake c) F n) LB -> F <= lo -> hi <= F + n -> aclient_range CI LB (ATOP + 4096) lo (hi - lo).
Proof. intros LB c F n lo hi H A B. left. right. right. exists c, F, n. split; [exact H| lia]. Qed.
Lemma acr_fake_sh : forall LB c F n X N,
  In (mkABlock (ABFake c) F n) LB -> X mod 8 = 0 -> 0 <= X -> F <= X -> X + 8 * N <= F + n ->
  aclient_range CI LB (ATOP + 4096) (Z.shiftr X 3 + 2147450880) (Z.shiftr X 3 + 2147450880 + N - (Z.shiftr X 3 + 2147450880)).
Proof.
  intros LB c F n X N H X8 X0 A B. right. right. right. right. exists c, F, n. split; [exact H|].
  unfold ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma in_hb_ids : forall LB p A n, In (HB p A n) LB -> In p (hb_ids LB).
Proof.
  intros LB p A n H. unfold hb_ids. apply in_flat_map. exists (HB p A n). split; [exact H| left; reflexivity].
Qed.
Lemma hb_same_id : forall LB p A n A' n', List.NoDup (hb_ids LB) -> In (HB p A n) LB -> In (HB p A' n') LB -> HB p A n = HB p A' n'.
Proof.
  induction LB as [|b LB IH]; intros p A n A' n' ND H1 H2; [destruct H1|].
  unfold hb_ids in ND. cbn [flat_map] in ND. fold (hb_ids LB) in ND.
  destruct H1 as [->|H1], H2 as [E2|H2].
  - exact E2.
  - cbn [ab_kind app] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. exfalso. apply NI. eapply in_hb_ids; exact H2.
  - subst b. cbn [ab_kind app] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _]. exfalso. apply NI. eapply in_hb_ids; exact H1.
  - apply (IH p A n A' n'); [| exact H1| exact H2]. destruct (ab_kind b); [cbn [app] in ND; apply NoDup_cons_iff in ND; tauto| exact ND].
Qed.
Lemma in_lb_remove : forall p LB b, In b LB -> ab_kind b <> ABHeap p -> In b (lb_remove p LB).
Proof.
  intros p LB b H NE. induction LB as [|c LB IH]; [destruct H|].
  unfold lb_remove in *. rewrite filter_cons. destruct (decide _) as [Y|N].
  - destruct H as [->|H]; [left; reflexivity| right; apply IH; exact H].
  - destruct H as [->|H]; [| apply IH; exact H]. exfalso. apply N.
    destruct b as [[q|cc] bA bn]; cbn [ab_kind abkind_eqb negb] in *; [| exact I].
    destruct (N.eqb_spec q p) as [->|]; [exfalso; apply NE; reflexivity| exact I].
Qed.
Lemma lb_remove_sub : forall p LB b, In b (lb_remove p LB) -> In b LB.
Proof.
  intros p LB b. induction LB as [|c LB IH]; intros H; [exact H|].
  unfold lb_remove in *. rewrite filter_cons in H. destruct (decide _) as [Y|N].
  - destruct H as [->|H]; [left; reflexivity| right; apply IH; exact H].
  - right. apply IH. exact H.
Qed.

Lemma uchain_munch : forall W m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr -> munch W m m' ->
  (forall a, frame - 16 <= a < top -> outside W a) -> 0 <= frame - 16 -> top <= 2^64 ->
  uchain m' top pc prev frame k tr.
Proof.
  intros W m m' top pc prev frame k tr U MU H F0 T. eapply uchain_frame; [exact U|].
  intros a Ha. specialize (MU (wa a)). unfold wa in *. rewrite Z_to_bv_unsigned in MU.
  rewrite bv_wrap_small in MU by (unfold bv_modulus; change (2 ^ Z.of_N 64) with (2^64); lia).
  apply MU. apply H. exact Ha.
Qed.

End AI.
End CANSEC1.
End U2AGlue.
