(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_inv.v, SHA-256
   ffe6eb0d838bf5264424ecc12073ec97c7cc10023837f3e9eeec61893ed10827 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_loopA.v, SHA-256
   4812ba02ec7a2b42ffde6eb16906c33d217e40a00100404ec0d79a2d8cf11437 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_tail.v, SHA-256
   3226f6bafeb0594a3184b3e59ff7648bc8304347ffb3b255f8a55a9a9e67f693; 3 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; a Proof using
   line keeps the premises of some lemmas as they were; names the joined files without a walk for the modules that stand
   there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2cA_invAnd2More.v, SHA-256
   587b8866430a4f7d59c67e15222e0e5cf9dbedae85887bfc6d48ade8ba863539; 3 modules of that file joined in this one; repeated
   notations left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2c_invAnd2More.v, SHA-256
   9cbd0a0af7b16fb8afbd7e6ba6e4cece2a50dac8ffdd9685b926c0b4ae988e41,
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U3A/U2cA_inv.v, SHA-256
   df88bd5878c5a412276d5542ecb556eed48044e60340ce5939bc05bc9f90323b,
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U3A/U2cA_loopA.v, SHA-256
   fa3d36204a573fdbb126515cd8eb3a67cf225f97c738ff352126af15e4a55b3f, and
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U3A/U2cA_tail.v, SHA-256
   378511c848b8135b77729adb128f36b494af35db6f56eb7a9ea0ed3d96a4ece7; with the module paths and addresses of this target;
   the room for the output is a variable of 0 to 262,144 bytes and the compressed data may begin behind the start of its
   block, since this harness reads the length from its first bytes; as in the second, the third and the fourth file. *)
(* 3 modules, each named after the file that it was; other files name them U2c_invAnd2More.<module>: U2cA_inv,
   U2cA_loopA, U2cA_tail. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Logic.FunctionalExtensionality.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More InitMem LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  STree AsanCtrl AsanEmbed AsanProgDepsAnd2More Harness.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells MonadFAndAProto ABase ABytes AsanStatementsAndWalkKit AsanStatementsAndWalkKit_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStatementsAndWalkKit_general
  C8_Iface_general KitCore_general BothRuntimeState_general2And3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow
  U2AArrAnd3More U2cA_glue U2AObj U2GlueAndU2Client U2IfaceAnd2More InfABase InfGlueEAnd3More U2cA_pre
  U2cA_loopAndInfA_leave_adl U2cA_epi.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept Require ABase AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module U2cA_inv.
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
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes InitMem.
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
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import C8_Iface_general.ABase KitCore_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface
  AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2cA_glue.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIfaceS InfABase
  InfGlueEAnd3More.InfAIface U2cA_pre.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.ABase.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section AI.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB1 F := (mkABlock (ABFake 1) F 128).
Notation FB2 F := (mkABlock (ABFake 2) F 256).

Lemma client_outside_blk : forall L RNG st LB LB0 m b SP a,
  AHEAP AI L RNG st LB m -> In b LB -> ~ In b LB0 -> (forall b', In b' LB0 -> In b' LB) ->
  ablk (ab_addr b) (ab_addr b + ab_size b) -> ATOP <= SP ->
  aclient_addr CI LB0 SP a -> ~ (ab_addr b <= a < ab_addr b + ab_size b).
Proof.
  intros L RNG st LB LB0 m b SP a AH HB NB SUB BK LOSP Ha.
  pose proof (ablk_lin _ _ BK) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AI_aci_img AI iv Hiv) as X. unfold AIMG_HI in *. lia.
  - assert (NE : b <> b') by (intros ->; exact (NB Hb')).
    pose proof (AI_blocks_disjoint AI _ _ _ _ _ b b' AH HB (SUB _ Hb') NE) as D. lia.
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    pose proof (shad_in_band a' A47) as SB. apply (ablk_clear_band _ _ (shad a') BK). lia.
Qed.

Lemma client_outside_fsh : forall L RNG st LB LB0 m c F N SP a,
  AHEAP AI L RNG st LB m -> In (mkABlock (ABFake c) F N) LB -> ~ In (mkABlock (ABFake c) F N) LB0 -> (forall b', In b' LB0 -> In b' LB) ->
  (forall b', In b' LB0 -> ablk (ab_addr b') (ab_addr b' + ab_size b')) ->
  ablk F (F + N) -> F mod 8 = 0 -> N mod 8 = 0 -> 0 <= N -> ATOP <= SP ->
  aclient_addr CI LB0 SP a -> ~ (Z.shiftr F 3 + 2147450880 <= a < Z.shiftr F 3 + 2147450880 + N / 8).
Proof.
  intros L RNG st LB LB0 m c F N SP a AH HB NB SUB LBH BK F8 N8 N0 LOSP Ha.
  pose proof (ablk_lin _ _ BK) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  assert (SHB : KLS <= Z.shiftr F 3 + 2147450880 /\ Z.shiftr F 3 + 2147450880 + N / 8 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - pose proof (AI_aci_img AI iv Hiv) as X. unfold AIMG_HI, KLS in *. lia.
  - intros X. eapply (ablk_clear_band _ _ a (LBH _ Hb')); [unfold KLS in *; lia| exact Hr].
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    assert (OUTF : ~ (F <= a' < F + N)).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); unfold AIMG_HI in *; lia|].
      assert (NE : mkABlock (ABFake c) F N <> mkABlock (ABFake c') FA fn) by (intros E; apply NB; rewrite E; exact Hb').
      pose proof (AI_blocks_disjoint AI _ _ _ _ _ _ _ AH HB (SUB _ Hb') NE) as D. cbn [ab_addr ab_size] in D. lia. }
    rewrite shad_div in *. unfold ASHOFF in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    clear - A47 OUTF F8 N8 N0 K1 K2. Z.div_mod_to_equations. lia.
Qed.

Lemma client_outside_flag : forall L RNG st LB LB0 m FLG SP a,
  AHEAP AI L RNG st LB m -> (forall b', In b' LB0 -> In b' LB) ->
  ablk FLG (FLG + 1) -> (forall b, In b LB -> FLG + 1 <= ab_addr b \/ ab_addr b + ab_size b <= FLG) -> ~ in_ranges CI FLG ->
  ATOP <= SP ->
  aclient_addr CI LB0 SP a -> a <> FLG.
Proof.
  intros L RNG st LB LB0 m FLG SP a AH SUB GB GBL GCI LOSP Ha.
  pose proof (ablk_lin _ _ GB) as (K1 & K2 & K3 & K4). unfold AIMG_HI in K1.
  assert (BB : forall b', In b' LB0 -> AIMG_HI <= ab_addr b' /\ 0 <= ab_size b' /\ ab_addr b' + ab_size b' <= ATOP).
  { intros b' Hb'. apply (AI_block_bounds AI _ _ _ _ _ b' AH). apply SUB. exact Hb'. }
  atop_facts.
  destruct Ha as [HSP|[(iv & Hiv & Hr)|[(b' & Hb' & Hr)|(a' & Ha' & ->)]]].
  - lia.
  - intros ->. apply GCI. exists iv. split; [exact Hiv| exact Hr].
  - pose proof (GBL b' (SUB _ Hb')). lia.
  - assert (A47 : 0 <= a' < 2^47).
    { destruct Ha' as [X|[(iv & Hiv & Hr)|(c' & FA & fn & Hb' & Hr)]];
        [lia| pose proof (AI_aci_img AI iv Hiv); pose proof (AI_aci_lo AI iv Hiv); unfold AIMG_HI in *; lia
        | pose proof (BB _ Hb') as BX; cbn [ab_addr ab_size] in BX; unfold AIMG_HI in *; lia]. }
    pose proof (shad_in_band a' A47) as SB. intros X. apply (ablk_clear_band _ _ (shad a') GB); lia.
Qed.

Lemma aclient_addr_weaken : forall LB LB0 SP SP0 a,
  (forall b, In b LB0 -> In b LB) -> SP <= SP0 -> aclient_addr CI LB0 SP0 a -> aclient_addr CI LB SP a.
Proof.
  intros LB LB0 SP SP0 a SUB LE [H|[H|[(b & Hb & Hr)|(a' & [H|[H|(c & FA & fn & Hb & Hr)]] & ->)]]].
  - left. lia.
  - right. left. exact H.
  - right. right. left. exists b. split; [apply SUB; exact Hb| exact Hr].
  - right. right. right. exists a'. split; [left; exact H| reflexivity].
  - right. right. right. exists a'. split; [right; left; exact H| reflexivity].
  - right. right. right. exists a'. split; [right; right; exists c, FA, fn; split; [apply SUB; exact Hb| exact Hr]| reflexivity].
Qed.

Lemma u2_img_of_aheap : forall L RNG st LB m, AHEAP AI L RNG st LB m -> u2_img m.
Proof.
  intros L RNG st LB m AH. pose proof (AI_relro AI L RNG st LB m AH) as R. unfold u2_img, AGOT_SUAR, AGOT_ZCALLOC, ASUAR, A_ZCALLOC, A_ZCFREE.
  split.
  - eapply rw_cells_recast; [apply (rw_cells_image0 asegs m 0xd01e8 (le8 (Z_to_bv 64 887168)));
      [ intros a Ha; rewrite <- (Z_to_bv_bv_unsigned a); apply R; rewrite length_le8 in Ha; unfold ARELRO_LO, ARELRO_HI; lia
      | vm_compute; reflexivity | lia | rewrite length_le8; lia ]
      | cbn; split; exact I | reflexivity | reflexivity].
  - (* 1.4: the second conjunct is True (no GOT words for zcalloc / zcfree, U2AIface) *) exact I.
Qed.

Lemma shadow_bytes_magree : forall P m m' s1 s2 f,
  magree asegs P m m' -> shadow_bytes m s1 s2 f -> (forall a, s1 <= a < s2 -> P a) -> shadow_bytes m' s1 s2 f.
Proof.
  intros P m m' s1 s2 f HP SB HR. pose proof SB as (A & B & _). eapply shadow_bytes_agree; [exact SB|].
  intros s Hs. destruct (HP s ltac:(lia) (HR s Hs)) as [E _]. exact E.
Qed.

(* a chain whose frame is not above prev stops at once, in every memory. *)
Lemma uchain_low : forall m m' top pc prev frame k tr,
  uchain m top pc prev frame k tr -> frame <= prev -> uchain m' top pc prev frame k tr.
Proof.
  intros m m' top pc prev frame k tr H LE. inversion H; subst; [apply uc_stop; assumption| lia| lia].
Qed.

Section Keep.
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG : Z).
Notation SP := (bv_unsigned sp).
Variable SL : Z.
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).   (* 1.4: &got in the 64-byte uncompress2 frame *)
Notation SHF := (Z.shiftr Fu 3 + 2147450880).

Definition uc_keep (a : Z) : Prop :=
     SPA <= a < 2^47
  \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256
  \/ SHF <= a < SHF + 32
  \/ DL <= a < DL + 8 \/ SL <= a < SL + 8
  \/ a = Z.shiftr DL 3 + 2147450880 \/ a = Z.shiftr SL 3 + 2147450880.

(* n0: *sourceLen, dl: *destLen, at most the 262,144 bytes of the output buffer *)
Definition uc_frame (j8 j16 : list byte) (n0 dl : Z) (trc : list Z) (m : amem) : Prop :=
     rw_cells asegs m SPA (UFRA sp Fu j8 j16)
  /\ rw_cells asegs m (SP + -104) (UFRB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
  /\ stk asegs m (SPA + 56) (SP + -104)
  /\ rw_cells asegs m Fu UFHD /\ rw_cells asegs m (Fu + 248) [C8 (Z_to_bv 64 FLG)]
  /\ rw_cells asegs m SHF UFSH
  /\ rw_cells asegs m DL [C8 (Z_to_bv 64 dl)] /\ rw_cells asegs m SL [C8 (Z_to_bv 64 n0)]
  /\ shadow_bytes m (Z.shiftr DL 3 + 2147450880) (Z.shiftr DL 3 + 2147450880 + 1) (fun _ => 0)
  /\ shadow_bytes m (Z.shiftr SL 3 + 2147450880) (Z.shiftr SL 3 + 2147450880 + 1) (fun _ => 0)
  /\ (forall k, (2 <= k)%nat -> uchain m (al_top L) AMALLOC_PC SP (bv_unsigned s0) k trc).

Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP <= 2^47.
Hypothesis TOP : al_top L <= 2^47.
Hypothesis S0SP : bv_unsigned s0 <= SP.   (* 1.4: uncompress2 hands its s0 = destLen (a fake-frame address) through *)

Lemma uc_frame_agree : forall j8 j16 n0 dl trc m m',
  magree asegs uc_keep m m' -> uc_frame j8 j16 n0 dl trc m -> uc_frame j8 j16 n0 dl trc m'.
Proof using SPAB SPT TOP S0SP.
  intros j8 j16 n0 dl trc m m' AG (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11). unfold uc_frame.
  split; [eapply rw_cells_magree; [exact AG| exact A1|]; unfold UFRA; cbn [cells_size csize Nat.add]; intros a Ha; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A2|]; unfold UFRB; cbn [cells_size csize Nat.add]; intros a Ha; left; lia|].
  split; [eapply stk_magree; [exact AG| exact A3|]; intros a Ha; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A4|]; unfold UFHD; cbn [cells_size csize Nat.add]; intros a Ha; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A5|]; cbn [cells_size csize Nat.add]; intros a Ha; right; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A6|]; unfold UFSH; cbn [cells_size csize Nat.add]; intros a Ha; right; right; right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A7|]; cbn [cells_size csize Nat.add]; intros a Ha; do 4 right; left; lia|].
  split; [eapply rw_cells_magree; [exact AG| exact A8|]; cbn [cells_size csize Nat.add]; intros a Ha; do 5 right; left; lia|].
  split; [eapply shadow_bytes_magree; [exact AG| exact A9|]; intros a Ha; do 6 right; left; lia|].
  split; [eapply shadow_bytes_magree; [exact AG| exact A10|]; intros a Ha; do 7 right; lia|].
  intros k Hk. eapply uchain_low; [exact (A11 k Hk)| exact S0SP].
Qed.
End Keep.

Section Inv.
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG lo : Z).
Variables (S D n dl : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
Variables (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m0 : amem) (RNG0 : footprint) (sR : APS).
Notation SP := (bv_unsigned sp).
Variable SL : Z.
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).   (* 1.4: &got in the 64-byte uncompress2 frame *)
Notation Zs := (Fu + 32).
Notation OB := A_OUTBUF.

Definition LBn : list ablock := HB ps S 7176 :: FB2 Fu :: LB0.
Definition ucx (Wd : Z) (st : ist) : ictx :=
  icx_of S D n OB dl Wd (t_cin st) (t_cout st) (8 * (n - t_cin st) + t_bits st + (dl - t_cout st)).
Definition umu (st : ist) : Z := (8 * (n - t_cin st) + t_bits st + (dl - t_cout st)) * 134217728 + (n - t_cin st).

Definition uc_WRf : list (Z * Z) := [(OB, OB + 262144); (DL, DL + 8); (SL, SL + 8); (0, 32768)].
Definition uc_PF (a : Z) : Prop := aclient_addr CI LB0 SP a /\ ~ in_ranges uc_WRf a.

Record uvw := UVW { v_lf : Z -> Z; v_cf : Z -> Z; v_wf : Z -> Z; v_fo : Z -> Z;
  v_zti : word; v_zto : word; v_zmsg : word; v_zopq : word; v_zdt : word; v_zadl : word; v_zres : word; v_zp1 : word; v_zp2 : word; v_zp3 : word;
  v_havedict : word; v_dmax : word; v_check : word; v_total : word; v_back : word; v_was : word; v_pad : word }.

Definition uc_emem (Wd : Z) (st : ist) (v : uvw) (m : amem) : Prop :=
  inf_emem (ucx Wd st) Zs st (v_lf v) (v_cf v) (v_wf v) (v_fo v) payload (v_zti v) (v_zto v) (v_zmsg v) (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v)
           (v_zp1 v) (v_zp2 v) (v_zp3 v) (v_havedict v) (v_dmax v) (v_check v) (v_total v) (v_back v) (v_was v) (v_pad v) m.

Definition uc_shape (Wd : Z) (LB : list ablock) : Prop :=
  (Wd = 0 /\ LB = LBn) \/ (exists pw, LB = HB pw Wd 32768 :: LBn /\ Wd mod 16 = 0 /\ ablk Wd (Wd + 32768)).

Definition uc_inv (Wd : Z) (RNG : footprint) (s : APS) (LB : list ablock) (st : ist) (v : uvw) (m : amem) : Prop :=
     AHEAP AI L RNG (aps_m s) LB m
  /\ inf_objs AI RNG LB (ucx Wd st) Fu Zs payload m
  /\ ainv (ucx Wd st) st (v_lf v) (v_cf v) /\ t_mode st <> MEM
  /\ uc_emem Wd st v m
  /\ stk asegs m lo SPA /\ mem_inv asegs m
  /\ uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 dl trc m
  /\ magree asegs uc_PF m0 m
  /\ aps_ok L s /\ aps_rest s = aps_rest sR /\ fp_le RNG0 RNG
  /\ uc_shape Wd LB.

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOSPA : lo <= SPA.
Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPT : SP + 48 <= 2^47.
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 128 = 0.
Hypothesis F1B : ablk F1 (F1 + 128).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis OBC : exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv.
Hypothesis DLR : 0 <= dl <= 262144.

Lemma uc_shape_facts : forall Wd RNG st LB m,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB ->
     (forall b, In b LB0 -> In b LB)
  /\ In (FB2 Fu) LB /\ ~ In (FB2 Fu) LB0 /\ In (HB ps S 7176) LB /\ ~ In (HB ps S 7176) LB0
  /\ (Wd = 0 \/ exists pw, In (HB pw Wd 32768) LB /\ ~ In (HB pw Wd 32768) LB0 /\ ablk Wd (Wd + 32768)
                           /\ HB pw Wd 32768 <> FB2 Fu /\ HB pw Wd 32768 <> FB1 F1).
Proof.
  intros Wd RNG st LB m AH SH. pose proof (AI_blocks_nodup AI _ _ _ _ _ AH) as ND.
  destruct SH as [(-> & ->)|(pw & -> & W16 & WB)]; unfold LBn in *.
  - inversion ND as [|x1 l1 N1 ND1]; subst. inversion ND1 as [|x2 l2 N2 ND2]; subst.
    split; [intros b Hb; right; right; exact Hb|].
    split; [right; left; reflexivity|]. split; [exact N2|]. split; [left; reflexivity|].
    split; [intros X; apply N1; right; exact X|]. left. reflexivity.
  - inversion ND as [|x0 l0 N0 ND0]; subst. inversion ND0 as [|x1 l1 N1 ND1]; subst. inversion ND1 as [|x2 l2 N2 ND2]; subst.
    split; [intros b Hb; right; right; right; exact Hb|].
    split; [right; right; left; reflexivity|]. split; [exact N2|]. split; [right; left; reflexivity|].
    split; [intros X; apply N1; right; exact X|]. right. exists pw.
    split; [left; reflexivity|]. split; [intros X; apply N0; right; right; exact X|]. split; [exact WB|].
    split; discriminate.
Qed.

Lemma uc_pf_step : forall Wd RNG st LB m a,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB -> uc_PF a ->
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + dl); (Wd, Wd + 32768); (0, 32768)]
    a.
Proof.
  intros Wd RNG st LB m a AH SH [HC HN].
  destruct (uc_shape_facts Wd RNG st LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  assert (TSP : ATOP <= SP) by lia.
  split; [eapply aclient_addr_weaken; [exact SUB| | exact HC]; lia|].
  intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd] in Hr.
  5: { apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr]. }
  - apply (client_outside_blk L RNG st LB LB0 m (FB2 Fu) SP a AH FIN FNI SUB FUB TSP HC). cbn [ab_addr ab_size]. lia.
  - apply (client_outside_blk L RNG st LB LB0 m (HB ps S 7176) SP a AH SIN SNI SUB SBK TSP HC). cbn [ab_addr ab_size]. lia.
  - apply HN. exists (OB, OB + 262144). split; [left; reflexivity| cbn [fst snd]; lia].
  - destruct WIN as [->|(pw & WI & WNI & WB & _)].
    + apply HN. exists (0, 32768). split; [right; right; right; left; reflexivity| exact Hr].
    + apply (client_outside_blk L RNG st LB LB0 m (HB pw Wd 32768) SP a AH WI WNI SUB WB TSP HC). cbn [ab_addr ab_size]. lia.
Qed.

Lemma uc_keep_step : forall Wd RNG st LB m a,
  AHEAP AI L RNG st LB m -> uc_shape Wd LB -> uc_keep sp SPA Fu SL a ->
  aclient_addr CI LB SPA a /\ ~ in_ranges [(Zs, Zs + 112); (S, S + 7176); (OB, OB + dl); (Wd, Wd + 32768); (0, 32768)]
    a.
Proof.
  intros Wd RNG st LB m a AH SH KP.
  destruct (uc_shape_facts Wd RNG st LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ F1B) as (GL1 & GL2 & GL3 & GL4).
  pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in *.
  assert (F1IN' : In (FB1 F1) LB) by (apply SUB; exact F1IN).
  assert (F8 : Fu mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (G8 : F1 mod 8 = 0) by (Z.div_mod_to_equations; lia).
  atop_facts.
  assert (LOCa : (SPA <= a < 2^47) \/ ((Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256) \/ (F1 <= a < F1 + 128)
                  \/ (KLS <= a < 0x10007fff8000))).
  { unfold uc_keep in KP. destruct KP as [K|[K|[K|[K|[K|[K|[K|K]]]]]]]; [left; lia| right; left; lia| right; left; lia| | left; lia| left; lia | |].
    - right. right. right. unfold KLS. revert K. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. intros K. Z.div_mod_to_equations. lia.
    - right. right. right. unfold KLS. subst a. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
    - right. right. right. unfold KLS. subst a. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  split.
  - unfold uc_keep in KP. destruct KP as [K|[K|[K|[K|[K|[K|[K|K]]]]]]].
    + left. lia.
    + right. right. left. exists (FB2 Fu). split; [exact FIN| cbn [ab_addr ab_size]; lia].
    + right. right. left. exists (FB2 Fu). split; [exact FIN| cbn [ab_addr ab_size]; lia].
    + right. right. right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right. right. exists 2, Fu, 256. split; [exact FIN|]. unfold ASHOFF. revert K. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      intros K. Z.div_mod_to_equations. lia.
    + left. lia.
    + left. lia.
    + right. right. right. exists DL. split; [| rewrite shadE; exact K]. left. lia.
    + right. right. right. exists SL. split; [| rewrite shadE; exact K]. left. lia.
  - assert (SEPSF : S + 7176 <= Fu \/ Fu + 256 <= S).
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB2 Fu) AH SIN FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
    assert (SEPSG : S + 7176 <= F1 \/ F1 + 128 <= S).
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB1 F1) AH SIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
    assert (SEPFG : Fu + 256 <= F1 \/ F1 + 128 <= Fu).
    { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (FB2 Fu) (FB1 F1) AH FIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
    intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [fst snd] in Hr.
    5: { unfold KLS in *. destruct LOCa as [K|[K|[K|K]]]; lia. }
    + destruct LOCa as [K|[K|[K|K]]]; [lia| lia| lia|]. apply (ablk_clear_band _ _ a FUB K). lia.
    + destruct LOCa as [K|[K|[K|K]]]; [lia| lia| lia|]. apply (ablk_clear_band _ _ a SBK K). lia.
    + unfold A_OUTBUF, KLS in *. destruct LOCa as [K|[K|[K|K]]]; lia.
    + destruct WIN as [->|(pw & WI & WNI & WB & NE1 & NE2)].
      * unfold KLS in *. destruct LOCa as [K|[K|[K|K]]]; lia.
      * pose proof (ablk_lin _ _ WB) as (WL1 & WL2 & WL3 & WL4).
        assert (SEPWF : Wd + 32768 <= Fu \/ Fu + 256 <= Wd).
        { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw Wd 32768) (FB2 Fu) AH WI FIN NE1) as X. cbn [ab_addr ab_size] in X. lia. }
        assert (SEPWG : Wd + 32768 <= F1 \/ F1 + 128 <= Wd).
        { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw Wd 32768) (FB1 F1) AH WI F1IN' NE2) as X. cbn [ab_addr ab_size] in X. lia. }
        destruct LOCa as [K|[K|[K|K]]]; [lia| lia| lia|]. apply (ablk_clear_band _ _ a WB K). lia.
Qed.

Lemma inf_objs_wclr : forall W RNG st LB cx m m',
  AHEAP AI L RNG st LB m ->
  inf_objs AI RNG LB cx Fu Zs payload m -> munch W m m' -> wmono asegs m m' -> Forall wclr W ->
  inf_objs AI RNG LB cx Fu Zs payload m'.
Proof.
  intros W RNG st LB cx m m' AH IO MU WM FW. unfold inf_objs in *.
  destruct IO as (SHM & (SS1 & SS2 & SS3 & SS4) & PB & WB & NL & EOB & OSZ & OBCL & SHOB & R1 & R2 & D1 & NR & D16 & PF & PL & UNP & R3 & R4 & TSH & REST).
  pose proof SHM as (FIN & EZ & F256 & FBK). pose proof (ablk_lin _ _ FBK) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in FL1.
  assert (KZ : KLS <= Z.shiftr Zs 3 + 2147450880 /\ Z.shiftr Zs 3 + 2147450880 + 14 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  split; [exact SHM|]. split.
  { split; [eapply shadow_bytes_munch_wclr; [exact SS1| exact MU| exact FW| lia| lia]|]. split; [exact SS2|].
    split; [eapply wr_at_transport; [exact SS3| exact WM]| exact SS4]. }
  split; [exact PB|]. split; [exact WB|]. split; [exact NL|]. split; [exact EOB|]. split; [exact OSZ|]. split; [exact OBCL|].
  split. { rewrite EOB in *. unfold A_OUTBUF in *. assert (E8 : Z.shiftr 6336512 3 = 792064) by reflexivity. rewrite E8
    in *.
          eapply shadow_bytes_munch_wclr; [exact SHOB| exact MU| exact FW| unfold KLS; lia| lia]. }
  split; [exact R1|]. split; [exact R2|]. split; [exact D1|]. split; [exact NR|]. split; [exact D16|]. split; [exact PF|]. split; [exact PL|].
  split.
  { eapply unpoisoned_munch_wclr; [exact UNP| exact MU| exact FW|].
    destruct PB as (ps' & _ & [(pd & PDI & _)|(N0 & DE)]).
    - pose proof (AI_block_bounds AI _ _ _ _ _ _ AH PDI) as (_ & _ & X). cbn [ab_addr ab_size] in X. atop_facts. unfold KEND. lia.
    - unfold KEND. lia. }
  split; [exact R3|]. split; [exact R4|].
  split; [| exact REST]. unfold u2_tabsh in *. destruct TSH as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10).
  split; [eapply shadow_bytes_munch_wclr; [exact T1| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T2| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T3| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T4| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T5| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T6| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T7| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T8| exact MU| exact FW| unfold KLS; lia| lia]|].
  split; [eapply shadow_bytes_munch_wclr; [exact T9| exact MU| exact FW| unfold KLS; lia| lia]|].
  eapply shadow_bytes_munch_wclr; [exact T10| exact MU| exact FW| unfold KLS; lia| lia].
Qed.

Lemma uc_emem_strm : forall Wd RNG st' LB st v m m',
  AHEAP AI L RNG st' LB m -> uc_shape Wd LB ->
  inf_objs AI RNG LB (ucx Wd st) Fu Zs payload m ->
  uc_emem Wd st v m -> munch [(Zs, Zs + 112)] m m' -> wmono asegs m m' ->
  rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (dl - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64
                                     A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_emem Wd st v m'.
Proof using F1 FU256 FUB SBK.
  intros Wd RNG st' LB st v m m' AH SH IO EM MU WM STRM.
  destruct (uc_shape_facts Wd RNG st' LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in *.
  assert (SEPSF : S + 7176 <= Fu \/ Fu + 256 <= S).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB2 Fu) AH SIN FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  unfold inf_objs in IO. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in IO.
  destruct IO as (_ & _ & (ps' & _ & PD) & _ & _ & _ & OSZR & _ & _ & _ & _ & D1 & NR & _ & _ & PL & _).
  assert (SEPD : D + n <= Fu \/ Fu + 256 <= D).
  { destruct PD as [(pd & PDI & _)|(N0 & DE)].
    - pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pd D n) (FB2 Fu) AH PDI FIN ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia.
    - left. lia. }
  unfold uc_emem, inf_emem in *. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in *.
  destruct EM as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & (obr & E10) & E11).
  split; [exact STRM|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM|]; rewrite istate_cells_size; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f16arr_transport; [exact E3| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f16arr_transport; [exact E4| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply f32arr_transport; [exact E5| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply rw_cells_transport; [exact E6| exact MU| exact WM|]; cbn [disjoint_from cells_size csize itail_cells Nat.add]; split; [lia| exact I]|].
  split; [eapply f8arr_transport; [exact E7| exact MU| exact WM|]; unfold A_OUTBUF; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [eapply bytes_at_transport; [exact E8| exact MU|]; rewrite length_map; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [exact E9|].
  split; [exists obr; eapply rw_cells_transport; [exact E10| exact MU| exact WM|]; unfold A_OUTBUF; cbn [disjoint_from cells_size csize Nat.add]; split; [lia| exact I]|].
  intros WNZ. destruct (E11 WNZ) as (fw & FWA). exists fw.
  destruct WIN as [W0|(pw & WI & _ & WB & NE1 & _)]; [exfalso; exact (WNZ W0)|].
  pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw Wd 32768) (FB2 Fu) AH WI FIN NE1) as X. cbn [ab_addr ab_size] in X.
  eapply f8arr_transport; [exact FWA| exact MU| exact WM|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.

Hypothesis S0SP : bv_unsigned s0 <= SP.   (* 1.4: uncompress2 hands its s0 = destLen (a fake-frame address) through *)

Lemma not_in_ranges_hd : forall lo' hi' W a, ~ in_ranges ((lo', hi') :: W) a -> ~ (lo' <= a < hi').
Proof. intros lo' hi' W a H X. apply H. exists (lo', hi'). split; [left; reflexivity| exact X]. Qed.

Lemma uc_inv_strm : forall Wd RNG s LB st v m m',
  uc_inv Wd RNG s LB st v m -> munch [(Fu + 32, Fu + 144)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' Zs (strm_cells (Z_to_bv 64 (D + t_cin st)) (Z_to_bv 64 (n - t_cin st)) (v_zti v) (Z_to_bv 64 (OB + t_cout st))
                                   (Z_to_bv 64 (dl - t_cout st)) (v_zto v) (v_zmsg v) (Z_to_bv 64 S) (Z_to_bv 64
                                     A_ZCALLOC) (Z_to_bv 64 A_ZCFREE)
                                   (v_zopq v) (v_zdt v) (v_zadl v) (v_zres v) (v_zp1 v) (v_zp2 v) (v_zp3 v)) ->
  uc_inv Wd RNG s LB st v m'.
Proof.
  intros Wd RNG s LB st v m m' (AH & IO & AV & MD & EM & ST & MI & FR & PFA & OK & RS & FP & SH) MU WM MI' STRM.
  destruct (uc_shape_facts Wd RNG _ LB m AH SH) as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in FL1.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  assert (MU' : munch [(Zs, Zs + 112)] m m') by (replace (Zs + 112) with (Fu + 144) by lia; exact MU).
  pose proof (magree_of_munch asegs _ m m' MU WM) as AG.
  unfold uc_inv.
  split; [eapply (AI_frame AI _ _ _ _ m m' _ AH MU WM); constructor; [cbn [fst snd]; eapply (acr_fake AI _ 2 Fu 256); [exact FIN| lia| lia]| constructor]|].
  split; [eapply inf_objs_wclr; [exact AH| exact IO| exact MU| exact WM|]; constructor; [eapply wclr_ablk; [exact FUB| lia| lia]| constructor]|].
  split; [exact AV|]. split; [exact MD|].
  split; [eapply uc_emem_strm; [exact AH| exact SH| exact IO| exact EM| exact MU'| exact WM| exact STRM]|].
  split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]; cbn [disjoint_from]; split; [lia| exact I]|].
  split; [exact MI'|].
  split.
  { eapply (uc_frame_agree ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL SPAB ltac:(lia) TOP S0SP); [| exact FR].
    eapply magree_mono; [exact AG|]. intros a KP. cbn [outside]. split; [| exact I].
    destruct (uc_keep_step Wd RNG _ LB m a AH SH KP) as [_ NW]. pose proof (not_in_ranges_hd _ _ _ _ NW). lia. }
  split.
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact AG|]. intros a PA. cbn [outside]. split; [| exact I].
    destruct (uc_pf_step Wd RNG _ LB m a AH SH PA) as [_ NW]. pose proof (not_in_ranges_hd _ _ _ _ NW). lia. }
  split; [exact OK|]. split; [exact RS|]. split; [exact FP| exact SH].
Qed.

Lemma uc_inv_ret : forall Wd0 Wd RNG RNG' s s' LB LB' st v m st' v' m',
  uc_inv Wd0 RNG s LB st v m -> fp_le RNG RNG' -> aps_rest s' = aps_rest s -> uc_shape Wd LB' ->
  mem_inv asegs m' -> stk asegs m' lo SPA ->
  AHEAP AI L RNG' (aps_m s') LB' m' ->
  client_agree AI LB' SPA (inf_WR (ucx Wd st) (ILAY SPA 0 Zs 0 lo)) m m' ->
  inf_objs AI RNG' LB' (ucx Wd st) Fu Zs payload m' ->
  ainv (ucx Wd st) st' (v_lf v') (v_cf v') -> t_mode st' <> MEM ->
  inf_emem (ucx Wd st) Zs st' (v_lf v') (v_cf v') (v_wf v') (v_fo v') payload (v_zti v') (v_zto v') (v_zmsg v') (v_zopq v') (v_zdt v') (v_zadl v') (v_zres v')
           (v_zp1 v') (v_zp2 v') (v_zp3 v') (v_havedict v') (v_dmax v') (v_check v') (v_total v') (v_back v') (v_was v') (v_pad v') m' ->
  uc_inv Wd RNG' s' LB' st' v' m'.
Proof.
  intros Wd0 Wd RNG RNG' s s' LB LB' st v m st' v' m' (AH & IO & AV & MD & EM & ST & MI & FR & PFA & OK & RS & FP & SH)
         FPL RS' SH' MI' ST' AH' CA IO' AV' MD' EM'.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  unfold client_agree in CA.
  unfold uc_inv.
  split; [exact AH'|]. split; [exact IO'|].
  split; [exact (ainv_rebase _ _ _ _ (8 * (n - t_cin st') + t_bits st' + (dl - t_cout st')) (fun _ => 0) AV')|].
  split; [exact MD'|]. split; [exact EM'|]. split; [exact ST'|]. split; [exact MI'|].
  split.
  { eapply (uc_frame_agree ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL SPAB ltac:(lia) TOP S0SP); [| exact FR].
    eapply magree_mono; [exact CA|]. intros a KP. exact (uc_keep_step Wd RNG' _ LB' m' a AH' SH' KP). }
  split.
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact CA|]. intros a PA. exact (uc_pf_step Wd RNG' _ LB' m' a AH' SH' PA). }
  split; [eapply aps_ok_rest; [exact RS'| exact OK]|]. split; [rewrite RS'; exact RS|].
  split; [eapply fp_le_trans; [exact FP| exact FPL]| exact SH'].
Qed.

Lemma uc_link : forall m k prev,
  uc_frame ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG SL j8 j16 n0 dl trc m ->
  prev < SP -> SP < al_top L - 16 -> SP mod 8 = 0 -> (3 <= k)%nat ->
  4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  uchain m (al_top L) AMALLOC_PC prev SP k (bv_unsigned ra :: trc).
Proof using rc ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo dl j8 j16 n0 trc SL LOC LOSPA SPAB.
  intros m k prev (_ & FRB & _ & _ & _ & _ & _ & _ & _ & _ & UC) PV TP S8 K3 RA4 RANE.
  unfold UFRB in FRB. rw_split FRB 11%nat FRx FRsr. clear FRx.
  destruct FRsr as [[_ BSR] _]. cbn [cells_bytes cbytes app] in BSR. rewrite app_nil_r in BSR.
  apply bytes_at_app in BSR. destruct BSR as [BS0 BRA]. rewrite length_le8 in BRA.
  replace (SP + -16 + Z.of_nat 8) with (SP - 8) in BRA by lia.
  replace (SP + -16) with (SP - 16) in BS0 by lia.
  pose proof (bv_unsigned_in_range 64 ra) as RRA. pose proof (bv_unsigned_in_range 64 s0) as RS0. unfold bv_modulus in *. cbn in RRA, RS0.
  replace (bv_unsigned ra :: trc) with ((if bv_unsigned ra =? AMALLOC_PC then [] else [bv_unsigned ra]) ++ trc)
    by (replace (bv_unsigned ra =? AMALLOC_PC) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
  eapply (uc_step m (al_top L) AMALLOC_PC prev SP k (bv_unsigned s0) (bv_unsigned ra) trc); try lia.
  - rewrite Z_to_bv_bv_unsigned. exact BS0.
  - rewrite Z_to_bv_bv_unsigned. exact BRA.
  - replace (bv_unsigned ra =? AMALLOC_PC) with false by (symmetry; apply Z.eqb_neq; lia). apply UC. lia.
Qed.
End Inv.
End AI.
End CANSEC1.
End U2cA_inv.

Module U2cA_loopA.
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
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes InitMem.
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
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import C8_Iface_general.ABase KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_facts.AUri_kit AsanStatementsAndWalkKit_general.AUri_kit
  AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIfaceS InfABase
  InfGlueEAnd3More.InfAIface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2cA_glue.
Import U2cA_pre U2cA_loopAndInfA_leave_adl.U2cA_loop U2cA_inv.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.AUri_kit.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section Loop.
Variable AI : AMallocIface.
Notation FB1 F := (mkABlock (ABFake 1) F 128).
Variable rng_fs : alayout -> footprint -> Prop.
Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
Hypothesis INF_W : inflate_stmtA AI rng_fs true.
Hypothesis INF_N : inflate_stmtA AI rng_fs false.
Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32).
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG lo : Z).
Variables (S D n dl : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
Variables (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m0 : amem) (RNG0 : footprint) (sR : APS).
Notation SP := (bv_unsigned sp).
Variable SL : Z.
Hypothesis ESL : SL = SP + 8.
Notation Zs := (Fu + 32).
Notation SHF := (Z.shiftr Fu 3 + 2147450880).

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOS : lo <= SP - UC_STACK.
Hypothesis SPAB : SP - 176 <= SPA <= SP - 160.
Hypothesis SPA32 : SPA mod 32 = 0.
Hypothesis SP16 : SP mod 16 = 0.
Hypothesis SPTOP : SP + 48 < al_top L.
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 128 = 0.
Hypothesis F1B : ablk F1 (F1 + 128).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis S0SP : bv_unsigned s0 <= SP.
Hypothesis TPE : tp = Z_to_bv 64 ATP.
Hypothesis RAOK : 4096 <= bv_unsigned ra /\ bv_unsigned ra <> AMALLOC_PC.
Hypothesis TRL : (length trc <= 26)%nat.
Hypothesis UIN1 : In (AMALLOC_PC :: RA_UW_ZALLOC :: 0x8d1e8 :: bv_unsigned ra :: trc) (al_U L).
Hypothesis UIN2 : In (AMALLOC_PC :: RA_UW_ZALLOC :: 0x8d22c :: bv_unsigned ra :: trc) (al_U L).
Hypothesis RFU0 : rng RNG0 Fu 256.
Hypothesis RSFU0 : rng RNG0 SHF 32.
Hypothesis RSTK0 : rng RNG0 lo (al_top L - lo).
Hypothesis RIMG0 : rng_aimg RNG0.
Hypothesis RISH0 : rng_aimg_sh RNG0.
Hypothesis RFS0 : rng_fs L RNG0.
Hypothesis N26 : 0 <= n < 67108864.
Hypothesis DLR : 0 <= dl <= 262144.

Notation UINV := (uc_inv AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG lo S D n dl payload ps LB0 j8 j16
  n0 trc m0 RNG0 sR SL).
Notation LBN := (LBn Fu S ps LB0).

Notation LOOP pc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 len v10 left x28 x29 x30 x31 mm :=
  (MS (mkR x1 (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) x10 x11 x12 x13 x14 x15 x16 x17
           (Z_to_bv 64 Fu) (Z_to_bv 64 left) (Z_to_bv 64 SL) (Z_to_bv 64 (Z.shiftr SL 3 + 2147450880)) v10 (Z_to_bv 64 Zs)
           (Z_to_bv 64 (Z.shiftr Fu 3 + 2147450880)) (Z_to_bv 64 Fu) (Z_to_bv 64 2147450880) (Z_to_bv 64 len) x28 x29 x30 x31)
      FR (Z_to_bv 64 pc) fc None mm (seg_rom asegs)).

Definition uc_end (Wd : Z) (RNG : footprint) (s : APS) (LB : list ablock) : machine_state -> Prop :=
  fun ms' => exists (site rcode : Z) (st : ist) (v : uvw) (m : amem) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    ms' = LOOP 0x8d23c (Z_to_bv 64 site) x5 x6 x7 (Z_to_bv 64 rcode) x11 x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64
      4294967295) 0 x28 x29 x30 x31 m
    /\ 0 <= rcode < 2^64 /\ UINV Wd RNG s LB st v m.

Lemma uspa : bv_unsigned (Z_to_bv 64 SPA) = SPA.
Proof using rc sp SPA Fu F1 lo trc LOC LOS SPAB TRL SPA32 SP16.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R. atop_facts. apply unsigned_lit. unfold
    UC_STACK in LOS. lia. Qed.

Lemma site_ret : forall site, site = 0x8d1e8 \/ site = 0x8d22c -> ret_pc (Z_to_bv 64 site) = Z_to_bv 64 site.
Proof using rc. clear. intros site [->| ->]; apply ret_pc_even; try lia; reflexivity. Qed.

Lemma uc_loopW : forall (k : nat) Wd RNG s LB st v m site (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  Wd <> 0 -> umu n dl st < Z.of_nat k -> site = 0x8d1e8 \/ site = 0x8d22c ->
  UINV Wd RNG s LB st v m ->
  evtF asegs RNG (uc_end Wd RNG s LB)
    (LOOP A_INFLATE (Z_to_bv 64 site) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
Proof using DLR ESL F1128 F1B F1IN FU256 FUB INF_W LOC LOS N26 RFS0 RFU0 RIMG0 RISH0 RSFU0 RSTK0 S0SP SBK SP16 SPA32
  SPAB
  SPTOP TPE TRL rng_fs_mono.
  induction k as [|k IH]; intros Wd RNG s LB st v m site x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 WNZ MU SITE INV.
  { exfalso. destruct INV as (_ & _ & AV & _). pose proof (M2_nonneg _ _ _ _ AV) as X. unfold umu in MU. cbn [ucx icx_of c_n c_osz Wm] in X. unfold Wm in X. cbn in X. lia. }
  pose proof INV as (AH & IO & AV & MD & EM & ST & MI & FRM & PFA & OK & RS & FP & SH).
  pose proof uspa as USPA.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  assert (RFU : rng RNG Fu 256) by (eapply rng_fp_le; [exact FP| exact RFU0]).
  assert (RSFU : rng RNG SHF 32) by (eapply rng_fp_le; [exact FP| exact RSFU0]).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. atop_facts.
  eapply evtF_cut.
  { eapply (INF_W L RNG (Z_to_bv 64 site) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 Zs) (Z_to_bv 64 0)
                  x12 x13 x14 x15 x16 x17 _ _ _ _ _ _ _ _ _ _ x28 x29 x30 x31 FR fc m s LB (ucx S D n dl Wd st) Fu Zs lo
                    payload st
                  (v_lf v) (v_cf v) (v_wf v) (v_fo v) (bv_unsigned ra :: trc));
      [exact AH| exact IO| exact WNZ| exact AV| exact MD| reflexivity| reflexivity| reflexivity| exact EM
      | exact (u2_img_of_aheap AI _ _ _ _ _ AH)| rewrite USPA; exact ST| exact LOC| rewrite USPA; unfold INF_STACK, UC_STACK in *; lia
      | rewrite USPA; Z.div_mod_to_equations; lia| rewrite USPA; lia| exact MI| exact TPE| reflexivity| reflexivity
      | destruct SITE as [->| ->]; rewrite unsigned_lit by lia; lia
      | destruct SITE as [->| ->]; rewrite unsigned_lit by lia; unfold AMALLOC_PC; lia
      | intros X; discriminate X
      | eapply rng_fp_le; [exact FP| exact RSTK0]| eapply rng_fp_le; [exact FP| exact RIMG0]| eapply rng_fp_le; [exact FP| exact RISH0]| eapply rng_fs_mono; [exact FP| exact RFS0]| exact OK]. }
  cbv beta. intros ms1 [RET|(X & _)]; [| discriminate X].
  unfold inf_ret in RET. rewrite USPA in RET.
  destruct RET as (rcode & st' & lf' & cf' & wf' & fo' & zti & zto & zmsg & zopq & zdt & zadl & zres & zp1 & zp2 & zp3 & havedict & dmax & check & total & back & was & pad
                   & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & RC & MI' & ST' & AH' & CA & IO' & AV' & MD' & EM' & DEC & WLE).
  set (v' := UVW lf' cf' wf' fo' zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad).
  assert (INV' : UINV Wd RNG s LB st' v' m').
  { eapply (uc_inv_ret AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8 j16
    n0 trc m0 RNG0 sR SL ESL
                       LOC ltac:(unfold UC_STACK in LOS; lia) SPAB ltac:(lia) FU256 FUB F1128 F1B F1IN SBK DLR S0SP Wd
                         Wd RNG RNG s s LB LB st v m st' v' m');
      [exact INV| apply fp_le_refl| reflexivity| exact SH| exact MI'| exact ST'| exact AH'| exact CA| exact IO'| exact AV'| exact MD'| exact EM']. }
  rewrite (site_ret site SITE).
  destruct (Z.eq_dec rcode 0) as [->|RNZ].
  -
    specialize (DEC eq_refl).
    eapply evtF_cut; [eapply (uc_ret0 gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU site); exact SITE|].
    cbv beta. intros ms2 ->.
    pose proof INV' as (_ & _ & AV2 & _ & EM2 & _).
    unfold uc_emem, inf_emem in EM2. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in EM2. destruct EM2 as (STRM2 & _).
    destruct AV2 as (RG2 & _). unfold IDefs.RNG in RG2. cbn [ucx icx_of c_n c_osz] in RG2. destruct RG2 as (G1 & G2 & G3 & G4 & _).
    eapply evtF_cut.
    { eapply (uc_next gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU); [exact MI'| exact STRM2| lia| lia]. }
    cbv beta. intros ms3 (m3 & site' & y10 & SITE' & -> & MU3 & WM3 & MI3 & STRM3).
    eapply (IH Wd RNG s LB st' v' m3 site'); [exact WNZ| | exact SITE'|].
    + unfold M2, M2e in DEC. cbn [ucx icx_of c_n c_osz c_W0 c_cin0 Wm] in DEC. unfold Wm in DEC. cbn [ucx icx_of c_n c_osz] in DEC. unfold umu in *. lia.
    + eapply (uc_inv_strm AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8
      j16 n0 trc m0 RNG0 sR SL ESL
                          LOC ltac:(unfold UC_STACK in LOS; lia) SPAB ltac:(lia) FU256 FUB F1128 F1B F1IN SBK DLR S0SP);
        [exact INV'| exact MU3| exact WM3| exact MI3| exact STRM3].
  -
    eapply evtF_mono; [eapply (uc_retN gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU site rcode); [exact SITE| exact RNZ| lia]|].
    cbv beta. intros ms2 ->. unfold uc_end. exists site, rcode, st', v', m'. do 14 eexists.
    split; [reflexivity|]. split; [lia| exact INV'].
Qed.

Definition uc_postW (RNG : footprint) (s : APS) (r : option AsanCtrl.aptr) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG RNG' /\ aps_rest s' = aps_rest s /\
    match r with None => False | Some pw => exists Wd, Wd <> 0 /\ uc_end Wd RNG' s' (HB pw Wd 32768 :: LBN) ms' end.

Lemma uc_after_ret : forall Wd RNG s LB st' v' m' site rcode (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (P : machine_state -> Prop),
  site = 0x8d1e8 \/ site = 0x8d22c -> 0 <= rcode < 18446744073709551616 ->
  UINV Wd RNG s LB st' v' m' ->
  (forall ms, uc_end Wd RNG s LB ms -> P ms) ->
  (rcode = 0 -> forall m3 site' (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
     site' = 0x8d1e8 \/ site' = 0x8d22c -> UINV Wd RNG s LB st' v' m3 ->
     evtF asegs RNG P (LOOP A_INFLATE (Z_to_bv 64 site') x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m3)) ->
  evtF asegs RNG P
    (LOOP site (Z_to_bv 64 site) t0 t1 t2 (Z_to_bv 64 rcode) a1 a2 a3 a4 a5 a6 a7 0 (Z_to_bv 64 4294967295) 0 t3 t4 t5 t6 m').
Proof using rc AI gp tp FR fc ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8
  j16
  n0 trc m0 RNG0 sR SL ESL LOC LOS SPAB SPTOP FU256 FUB F1128 F1B F1IN SBK DLR S0SP TRL RFU0 RSFU0 N26 SPA32 SP16.
  intros Wd RNG s LB st' v' m' site rcode t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 P SITE RC INV' KE KNEXT.
  pose proof INV' as (AH & IO & AV & MD & EM & ST & MI & FRM & PFA & OK & RS & FP & SH).
  assert (RFU : rng RNG Fu 256) by (eapply rng_fp_le; [exact FP| exact RFU0]).
  assert (RSFU : rng RNG SHF 32) by (eapply rng_fp_le; [exact FP| exact RSFU0]).
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  destruct (Z.eq_dec rcode 0) as [->|RNZ].
  - eapply evtF_cut; [eapply (uc_ret0 gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU site); exact SITE|].
    cbv beta. intros ms2 ->.
    unfold uc_emem, inf_emem in EM. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in EM. destruct EM as (STRM2 & _).
    destruct AV as (RG2 & _). unfold IDefs.RNG in RG2. cbn [ucx icx_of c_n c_osz] in RG2. destruct RG2 as (G1 & G2 & G3 & G4 & _).
    eapply evtF_cut.
    { eapply (uc_next gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU); [exact MI| exact STRM2| lia| lia]. }
    cbv beta. intros ms3 (m3 & site' & y10 & SITE' & -> & MU3 & WM3 & MI3 & STRM3).
    eapply (KNEXT eq_refl m3 site'); [exact SITE'|].
    eapply (uc_inv_strm AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8 j16
      n0 trc m0 RNG0 sR SL ESL
                        LOC ltac:(unfold UC_STACK in LOS; lia) SPAB ltac:(lia)
                        FU256 FUB F1128 F1B F1IN SBK DLR S0SP);
      [exact INV'| exact MU3| exact WM3| exact MI3| exact STRM3].
  - eapply evtF_mono; [eapply (uc_retN gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU site rcode); [exact SITE| exact RNZ| lia]|].
    cbv beta. intros ms2 ->. apply KE. unfold uc_end. exists site, rcode, st', v', m'. do 14 eexists.
    split; [reflexivity|]. split; [lia| exact INV'].
Qed.

Lemma uc_loopN : forall (k : nat) RNG s st v m site (x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
  umu n dl st < Z.of_nat k -> site = 0x8d1e8 \/ site = 0x8d22c ->
  UINV 0 RNG s LBN st v m ->
  evtF asegs RNG (fun ms1 => uc_end 0 RNG s LBN ms1 \/ implMA RNG (amalloc_M 32768) s (uc_postW RNG s) ms1)
    (LOOP A_INFLATE (Z_to_bv 64 site) x5 x6 x7 (Z_to_bv 64 Zs) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17 0 (Z_to_bv 64 4294967295) 0 x28 x29 x30 x31 m).
Proof.
  induction k as [|k IH]; intros RNG s st v m site x5 x6 x7 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 MU SITE INV.
  { exfalso. destruct INV as (_ & _ & AV & _). pose proof (M2_nonneg _ _ _ _ AV) as X. unfold umu in MU. cbn [ucx icx_of c_n c_osz Wm] in X. unfold Wm in X. cbn in X. lia. }
  pose proof INV as (AH & IO & AV & MD & EM & ST & MI & FRM & PFA & OK & RS & FP & SH).
  pose proof uspa as USPA.
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. atop_facts.
  destruct RAOK as [RA4 RANE].
  eapply evtF_cut.
  { eapply (INF_N L RNG (Z_to_bv 64 site) (Z_to_bv 64 SPA) gp tp x5 x6 x7 sp (Z_to_bv 64 SPA) (Z_to_bv 64 Zs) (Z_to_bv 64 0)
                  x12 x13 x14 x15 x16 x17 _ _ _ _ _ _ _ _ _ _ x28 x29 x30 x31 FR fc m s LBN (ucx S D n dl 0 st) Fu Zs lo
                    payload st
                  (v_lf v) (v_cf v) (v_wf v) (v_fo v) (bv_unsigned ra :: trc));
      [exact AH| exact IO| reflexivity| exact AV| exact MD| reflexivity| reflexivity| reflexivity| exact EM
      | exact (u2_img_of_aheap AI _ _ _ _ _ AH)| rewrite USPA; exact ST| exact LOC| rewrite USPA; unfold INF_STACK, UC_STACK in *; lia
      | rewrite USPA; Z.div_mod_to_equations; lia| rewrite USPA; lia| exact MI| exact TPE| reflexivity| reflexivity
      | destruct SITE as [->| ->]; rewrite unsigned_lit by lia; lia
      | destruct SITE as [->| ->]; rewrite unsigned_lit by lia; unfold AMALLOC_PC; lia
      |
      | eapply rng_fp_le; [exact FP| exact RSTK0]| eapply rng_fp_le; [exact FP| exact RIMG0]| eapply rng_fp_le; [exact FP| exact RISH0]| eapply rng_fs_mono; [exact FP| exact RFS0]| exact OK].
    intros _. rewrite USPA. split; [| split; [cbn [length]; lia| split; [| lia]]].
    - refine (uc_link ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo dl j8 j16 n0 trc SL LOC _ SPAB m _
      _ FRM _ _ _ _ RA4 RANE);
        [unfold UC_STACK in LOS; lia| lia| lia| Z.div_mod_to_equations; lia| unfold UDEPTH; cbn; lia].
    - destruct SITE as [->| ->]; rewrite unsigned_lit by lia; [exact UIN1| exact UIN2]. }
  cbv beta. intros ms1 [RET|(_ & IMPL)].
  -
    unfold inf_ret in RET. rewrite USPA in RET.
    destruct RET as (rcode & st' & lf' & cf' & wf' & fo' & zti & zto & zmsg & zopq & zdt & zadl & zres & zp1 & zp2 & zp3 & havedict & dmax & check & total & back & was & pad
                     & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & RC & MI' & ST' & AH' & CA & IO' & AV' & MD' & EM' & DEC & WLE).
    set (v' := UVW lf' cf' wf' fo' zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad).
    assert (INV' : UINV 0 RNG s LBN st' v' m').
    { eapply (uc_inv_ret AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8
      j16 n0 trc m0 RNG0 sR SL ESL
                         LOC ltac:(unfold UC_STACK in LOS; lia) SPAB ltac:(lia) FU256 FUB F1128 F1B F1IN SBK DLR S0SP 0
                           0 RNG RNG s s LBN LBN st v m st' v' m');
        [exact INV| apply fp_le_refl| reflexivity| exact SH| exact MI'| exact ST'| exact AH'| exact CA| exact IO'| exact AV'| exact MD'| exact EM']. }
    rewrite (site_ret site SITE).
    eapply (uc_after_ret 0 RNG s LBN st' v' m' site rcode); [exact SITE| exact RC| exact INV'| intros ms HE; left; exact HE|].
    intros R0 m3 site' y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 SITE' INV3.
    eapply (IH RNG s st' v' m3 site'); [| exact SITE'| exact INV3].
    specialize (DEC R0). unfold M2, M2e in DEC. cbn [ucx icx_of c_n c_osz c_W0 c_cin0 Wm] in DEC. unfold Wm in DEC. cbn [ucx icx_of c_n c_osz] in DEC. unfold umu in *. lia.
  -
    apply evtF_done. right.
    eapply implMA_post_evtF; [exact IMPL|].
    intros r s' RNG' ms' PW. unfold inf_retW in PW. destruct PW as (FPL & RS' & PW).
    destruct r as [pw|]; [| contradiction]. destruct PW as (Wd & W16 & WBK & RET).
    pose proof (ablk_lin _ _ WBK) as (WL1 & _). unfold AIMG_HI in WL1.
    unfold inf_ret in RET. rewrite USPA in RET.
    destruct RET as (rcode & st' & lf' & cf' & wf' & fo' & zti & zto & zmsg & zopq & zdt & zadl & zres & zp1 & zp2 & zp3 & havedict & dmax & check & total & back & was & pad
                     & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & RC & MI' & ST' & AH' & CA & IO' & AV' & MD' & EM' & DEC & WLE).
    set (v' := UVW lf' cf' wf' fo' zti zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total back was pad).
    assert (INV' : UINV Wd RNG' s' (HB pw Wd 32768 :: LBN) st' v' m').
    { eapply (uc_inv_ret AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu F1 FLG lo S D n dl payload ps LB0 j8
      j16 n0 trc m0 RNG0 sR SL ESL
                         LOC ltac:(unfold UC_STACK in LOS; lia) SPAB ltac:(lia) FU256 FUB F1128 F1B F1IN SBK DLR S0SP 0
                           Wd RNG RNG' s s' LBN (HB pw Wd 32768 :: LBN) st v m st' v' m');
        [exact INV| exact FPL| exact RS'| right; exists pw; split; [reflexivity| split; [exact W16| exact WBK]]
        | exact MI'| exact ST'| exact AH'| exact CA| exact IO'| exact AV'| exact MD'| exact EM']. }
    rewrite (site_ret site SITE).
    eapply (uc_after_ret Wd RNG' s' (HB pw Wd 32768 :: LBN) st' v' m' site rcode); [exact SITE| exact RC| exact INV'| |].
    + intros ms HE. unfold uc_postW. split; [exact FPL|]. split; [exact RS'|]. exists Wd. split; [lia| exact HE].
    + intros R0 m3 site' y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 SITE' INV3.
      eapply evtF_mono; [eapply (uc_loopW (Datatypes.S (Z.to_nat (umu n dl st'))) Wd RNG' s' (HB pw Wd 32768 :: LBN) st'
        v' m3 site'); [lia| lia| exact SITE'| exact INV3]|].
      cbv beta. intros ms HE. unfold uc_postW. split; [exact FPL|]. split; [exact RS'|]. exists Wd. split; [lia| exact HE].
Qed.
End Loop.
End CANSEC1.
End U2cA_loopA.

Module U2cA_tail.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Stdlib.Logic.FunctionalExtensionality.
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
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  MemAnd3More.Bytes InitMem.
Import Prelim StdioAnd5More.Monad STree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.AsanProgDeps
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
Import MonadFAndAProto.AProto
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.

Import C7_Iface.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes.
Import BothRuntimeState_general2And3More.ABase_general.ABase C8_Iface_general.ABase KitCore_general.ABase
  AsanStatementsAndWalkKit_general.AMalloc_iface
  AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_facts.AUri_kit AsanStatementsAndWalkKit_general.AUri_kit
  AsanStatementsAndWalkKit.AUri_kit.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
Import IDefs.
Import U2AShadow U2AArrAnd3More.U2AArr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2IfaceAnd2More.U2AIface U2GlueAndU2Client.U2AGlue U2IfaceAnd2More.U2AIfaceS InfABase
  InfGlueEAnd3More.InfAIface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2cA_glue.
Import U2cA_pre U2cA_loopAndInfA_leave_adl.U2cA_loop U2cA_epi U2cA_inv U2cA_loopA.
Import SFW1_lemmasAnd2More.DrvAgree STRW_memsetAndRunDraw.RunDraw.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.ABase
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Kept.AUri_kit.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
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
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Notation in_ranges := NodesAAndSysStepF.NodesA.in_ranges.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

Lemma uc_byte_of_c1 : forall m s b, rw_cells asegs m s [C1 b] -> 0x67e000 <= s -> m (wa s) = Some b.
Proof.
  intros m s b [[_ (A & B & H)] _] Hs. cbn [cells_bytes cbytes app length] in B, H.
  specialize (H 0%nat ltac:(lia)). cbn in H. rewrite Z.add_0_r in H.
  rewrite <- (mrd_no_image asegs m s (s + 1) s (no_image_asan s (s + 1) Hs)) by lia.
  rewrite H. cbn. reflexivity.
Qed.
Lemma uc_mem_eq_single : forall (mp m' : amem) A b, 0 <= A -> A + 1 <= 2^64 ->
  munch [(A, A + 1)] mp m' -> m' (wa A) = Some b -> m' = write_to_mem mp (wa A) [b].
Proof.
  intros mp m' A b HA HB MU Hb. apply functional_extensionality. intros x.
  rewrite write_to_mem_spec by (cbn; lia). cbn [length]. change (Z.of_nat 1) with 1.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  destruct (Z.eq_dec (bv_unsigned x) A) as [E|NE].
  - replace x with (wa A) by (rewrite <- E; unfold wa; apply Z_to_bv_bv_unsigned). rewrite Hb, wa_unsigned by lia.
    replace (A <=? A) with true by (symmetry; apply Z.leb_le; lia). replace (A <? A + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn. rewrite Z.sub_diag. reflexivity.
  - rewrite MU by (cbn; lia).
    destruct (Z.leb_spec0 A (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (A + 1)); cbn [andb]; try reflexivity. exfalso; lia.
Qed.

Lemma lb_remove_hd : forall p A n LB, ~ In p (hb_ids LB) -> lb_remove p (HB p A n :: LB) = LB.
Proof.
  intros p A n LB NI. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  { exfalso. cbn [ab_kind abkind_eqb] in Y. rewrite N.eqb_refl in Y. exact Y. }
  clear N. induction LB as [|b LB IH]; [reflexivity|].
  unfold hb_ids in NI. cbn [flat_map] in NI. fold (hb_ids LB) in NI.
  rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros X. apply NI. apply in_or_app. right. exact X.
  - exfalso. apply N. destruct b as [[q|c] bA bn]; cbn [ab_kind abkind_eqb] in *; [| exact I].
    destruct (N.eqb_spec q p) as [->|NE]; [exfalso; apply NI; left; reflexivity| exact I].
Qed.

Lemma f8arr_blob : forall m A n f, f8arr asegs m A n f -> exists bs, rw_cells asegs m A [CB n bs].
Proof.
  intros m A n f [HB HW]. exists (map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 n)).
  rewrite length_map, length_seq in HW.
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

(* two blocks of bytes side by side are one *)
Lemma blob_join2_uc : forall m A (a b : nat) b1 b2,
  rw_cells asegs m A [CB a b1] -> rw_cells asegs m (A + Z.of_nat a) [CB b b2] -> rw_cells asegs m A [CB (a + b) (b1 ++
    b2)].
Proof.
  intros m A a b b1 b2 H1 H2.
  pose proof H1 as [[[WF1 _] _] _]. pose proof H2 as [[[WF2 _] _] _]. cbn in WF1, WF2.
  assert (H : rw_cells asegs m A ([CB a b1] ++ [CB b b2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact H| | |].
  - cbn. split; [rewrite length_app; lia| exact I].
  - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [app cells_size csize]. lia.
Qed.

Section Tail.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB1 F := (mkABlock (ABFake 1) F 128).
Notation FB2 F := (mkABlock (ABFake 2) F 256).
Variable fflag : alayout -> Z -> Z -> Z.
Hypothesis AI_fake_flag : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
  rw_cells asegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
  /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
  /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
  /\ ~ in_ranges CI (fflag L cls F).
Hypothesis AI_fake_release : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
  AHEAP AI L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).
Hypothesis END : forall withwin, inflateEnd_stmtA AI withwin.

Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32).
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG lo : Z).
Variables (S D n dl : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
Variables (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m0 : amem) (RNG0 : footprint) (sR : APS).
Notation SP := (bv_unsigned sp).
Variable SL : Z.
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).
Notation Zs := (Fu + 32).
Notation SHF := (Z.shiftr Fu 3 + 2147450880).
Notation OB := A_OUTBUF.

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOS : lo <= SP - UC_STACK.
Hypothesis ESPA : SPA = SP - 160 - SP mod 32.
Hypothesis SP16 : SP mod 16 = 0.
Hypothesis SPTOP : SP + 48 < al_top L.
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 128 = 0.
Hypothesis F1B : ablk F1 (F1 + 128).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis OBC : exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv.
Hypothesis DLR : 0 <= dl <= 262144.
Hypothesis S0SP : bv_unsigned s0 <= SP.
Hypothesis TPE : tp = Z_to_bv 64 ATP.
Hypothesis EFLG : FLG = fflag L 2 Fu.
Hypothesis UF1 : In [AFREE_PC; RA_END_ZFREE_W] (al_U L).
Hypothesis UF2 : In [AFREE_PC; RA_END_ZFREE_S] (al_U L).
Hypothesis RFU0 : rng RNG0 Fu 256.
Hypothesis RSFU0 : rng RNG0 SHF 32.
Hypothesis RF10 : rng RNG0 F1 128.
Hypothesis RSDL0 : rng RNG0 (Z.shiftr DL 3 + 2147450880) 1.
Hypothesis RSSL0 : rng RNG0 (Z.shiftr SL 3 + 2147450880) 1.
Hypothesis RSTK0 : rng RNG0 lo (al_top L - lo).
Hypothesis RIMG0 : rng_aimg RNG0.
Hypothesis N26 : 0 <= n < 67108864.
Hypothesis N0R : 0 <= n0 < 67108864.

Notation LBN := (LBn Fu S ps LB0).
Notation UEND := (uc_end AI gp tp FR fc ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG lo S D n dl payload ps
  LB0 j8 j16 n0 trc m0 RNG0 sR SL).
Notation UPF := (uc_PF AI sp LB0 SL).

Lemma uspa_facts : SP - 176 <= SPA <= SP - 160 /\ SPA mod 32 = 0.
Proof. rewrite ESPA. Z.div_mod_to_equations. lia. Qed.

Definition uc_final (u : unit) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG0 RNG' /\ exists (av q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp q5 q6 q7 s0 s1 av q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31)
             FR (ret_pc ra) fc None m' (seg_rom asegs)
    /\ mem_inv asegs m' /\ stk asegs m' lo SP /\ aps_rest s' = aps_rest sR
    /\ AHEAP AI L RNG' (aps_m s') LB0 m'
    /\ magree asegs UPF m0 m'
    /\ (exists obr, rw_cells asegs m' OB [CB (Z.to_nat 262144) obr])
    /\ (exists slv, rw_cells asegs m' SL [C8 slv]) /\ (exists dlv, rw_cells asegs m' DL [C8 dlv]).

Lemma uc_keep2_client : forall a,
  In (FB2 Fu) (FB2 Fu :: LB0) ->
  (SPA <= a < 2^47 \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256 \/ SHF <= a < SHF + 32) ->
  aclient_addr CI (FB2 Fu :: LB0) SPA a /\ ~ in_ranges [(Zs, Zs + 112)] a.
Proof.
  intros a FIN KP. pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). unfold AIMG_HI in *.
  pose proof uspa_facts as (SPAB & _). atop_facts. unfold UC_STACK in LOS.
  assert (F8 : Fu mod 8 = 0) by (Z.div_mod_to_equations; lia).
  split.
  - destruct KP as [K|[K|[K|K]]].
    + left. lia.
    + right. right. left. exists (FB2 Fu). split; [exact FIN| cbn [ab_addr ab_size]; lia].
    + right. right. left. exists (FB2 Fu). split; [exact FIN| cbn [ab_addr ab_size]; lia].
    + right. right. right. exists (8 * (a - ASHOFF)). split; [| symmetry; apply shad_unshad].
      right. right. exists 2, Fu, 256. split; [exact FIN|]. unfold ASHOFF. revert K. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      intros K. Z.div_mod_to_equations. lia.
  - intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[]]. cbn [fst snd] in Hr.
    destruct KP as [K|[K|[K|K]]]; [lia| lia| lia|].
    apply (ablk_clear_band _ _ a FUB); [| lia]. unfold KLS. revert K. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. intros K. Z.div_mod_to_equations. lia.
Qed.

Lemma uc_tail : forall (withwin : bool) Wd RNG s LB pw ms,
  (if withwin then LB = HB pw Wd 32768 :: LBN else LB = LBN /\ Wd = 0) ->
  UEND Wd RNG s LB ms ->
  implMA RNG (free_all afree_M (if withwin then [pw; ps] else [ps])) s uc_final ms.
Proof.
  intros withwin Wd RNG s LB pw ms SHW (site & rcode & st & v & m & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & -> & RC & INV).
  pose proof INV as (AH & IO & AV & MD & EM & ST & MI & FRM & PFA & OK & RS & FP & SH).
  destruct (uc_shape_facts AI L Fu F1 S ps LB0 Wd RNG _ LB m AH SH)
    as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof uspa_facts as (SPAB & SPA32).
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. atop_facts.
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ F1B) as (GL1 & GL2 & GL3 & GL4).
  pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in FL1, GL1, SL1.
  assert (F1IN' : In (FB1 F1) LB) by (apply SUB; exact F1IN).
  assert (SEPF : F1 + 128 <= Fu \/ Fu + 256 <= F1).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (FB2 Fu) (FB1 F1) AH FIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  assert (SEPSG : S + 7176 <= F1 \/ F1 + 128 <= S).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB1 F1) AH SIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  assert (USPA : bv_unsigned (Z_to_bv 64 SPA) = SPA) by (apply unsigned_lit; unfold UC_STACK in LOS; lia).
  assert (RFU : rng RNG Fu 256) by (eapply rng_fp_le; [exact FP| exact RFU0]).
  assert (RSFU : rng RNG SHF 32) by (eapply rng_fp_le; [exact FP| exact RSFU0]).
  assert (RF1 : rng RNG F1 128) by (eapply rng_fp_le; [exact FP| exact RF10]).
  assert (RDLCp : rng RNG DL 8) by (eapply rng_sub'; [eapply rng_fp_le; [exact FP| exact RSTK0]| unfold UC_STACK in LOS; lia]).
  assert (RSDL : rng RNG (Z.shiftr DL 3 + 2147450880) 1) by (eapply rng_fp_le; [exact FP| exact RSDL0]).
  assert (RSSL : rng RNG (Z.shiftr SL 3 + 2147450880) 1) by (eapply rng_fp_le; [exact FP| exact RSSL0]).
  assert (RSTK : rng RNG lo (al_top L - lo)) by (eapply rng_fp_le; [exact FP| exact RSTK0]).
  assert (RFRM : rng RNG SPA 56) by (eapply rng_sub'; [exact RSTK| unfold UC_STACK in LOS; lia]).
  assert (RSLCp : rng RNG SL 8) by (eapply rng_sub'; [exact RSTK| unfold UC_STACK in LOS; lia]).
  assert (SLRp : SL mod 8 = 0 /\ SPA + 56 <= SL /\ SL + 8 <= 2^47) by (rewrite ESL; unfold UC_STACK in LOS; Z.div_mod_to_equations; lia).
  unfold uc_emem, inf_emem in EM. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in EM.
  destruct EM as (STRM & ISTC & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  destruct FRM as (FRA & FRB & STG & FH & FFL & FSH & DLC & SLC & SHD & SHS & UC).
  (* the output buffer: the dl bytes for the output and the rest *)
  destruct (f8arr_blob _ _ _ _ E7) as (obr1 & OBBa).
  destruct E10 as ((obr2 & OBBb) & E10).
  assert (OBB : rw_cells asegs m OB [CB (Z.to_nat 262144) (obr1 ++ obr2)]).
  { replace (Z.to_nat 262144) with (Z.to_nat dl + Z.to_nat (262144 - dl))%nat by lia.
    apply blob_join2_uc; [exact OBBa| rewrite Z2Nat.id by lia; exact OBBb]. }
  set (obr := obr1 ++ obr2) in *.
  pose proof AV as (RG2 & _). unfold IDefs.RNG in RG2. cbn [ucx icx_of c_n c_osz] in RG2. destruct RG2 as (G1 & G2 & G3 & G4 & _).
  pose proof (mode_range _ _ _ _ AV) as MR.
  eapply implMA_evtF.
  { eapply (uc_exit gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU RSDL RSSL RFRM ltac:(unfold UC_STACK in LOS; lia)
                    ltac:(unfold UC_STACK in LOS; lia) SP16 RSLCp RDLCp);
      [exact MI| exact FRA| exact STRM| exact DLC| exact SLC| exact SHD| exact SHS| exact RC]. }
  cbv beta. intros ms1 (m1 & slv & dlv & y11 & y12 & q27 & -> & MU1 & WM1 & MI1 & DLC1 & SLC1).
  pose proof LOS as LOS'. unfold UC_STACK in LOS'.
  assert (FW1 : Forall wclr [(DL, DL + 8); (SL, SL + 8)]).
  { constructor; [apply wclr_high; lia|]. constructor; [apply wclr_high; lia | constructor]. }
  assert (AH1 : AHEAP AI L RNG (aps_m s) LB m1).
  { eapply (AI_frame AI _ _ _ _ m m1 _ AH MU1 WM1).
    constructor; [cbn [fst snd]; apply acr_stack; lia|].
    constructor; [cbn [fst snd]; apply acr_stack; lia | constructor]. }
  assert (IO1 : inf_objs AI RNG LB (ucx S D n dl Wd st) Fu Zs payload m1) by exact (inf_objs_wclr AI L Fu F1 payload _
    RNG _ LB _ m m1 AH IO MU1 WM1 FW1).
  assert (SHBND : KLS <= SHF /\ SHF + 32 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  assert (STRM1 := STRM). eapply rw_cells_transport in STRM1; [| exact MU1| exact WM1| rewrite strm_cells_size; cbn [disjoint_from]; repeat split; try exact I; lia].
  assert (ISTC1 := ISTC). eapply rw_cells_transport in ISTC1; [| exact MU1| exact WM1| rewrite istate_cells_size; cbn [disjoint_from]; repeat split; try exact I; lia].
  assert (ST1 : stk asegs m1 lo SPA) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; try exact I; lia]).
  assert (STG1 : stk asegs m1 (SPA + 56) (SP + -104)) by (eapply stk_transport_disjoint; [exact STG| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; try exact I; lia]).
  assert (FRA1 := FRA). eapply rw_cells_transport in FRA1; [| exact MU1| exact WM1| unfold UFRA; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FRB1 := FRB). eapply rw_cells_transport in FRB1; [| exact MU1| exact WM1| unfold UFRB; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FH1 := FH). eapply rw_cells_transport in FH1; [| exact MU1| exact WM1| unfold UFHD; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FFL1 := FFL). eapply rw_cells_transport in FFL1; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FSH1 : rw_cells asegs m1 SHF UFSH) by (eapply rw_cells_transport_band; [exact FSH| exact MU1| exact WM1| exact FW1| lia| unfold UFSH; cbn [cells_size csize Nat.add]; lia]).
  assert (OBB1 := OBB). eapply rw_cells_transport in OBB1; [| exact MU1| exact WM1| unfold A_OUTBUF; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (PFA1 : magree asegs UPF m0 m1).
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact (magree_of_munch asegs _ m m1 MU1 WM1)|].
    intros a [_ NW]. cbn [outside]. split; [intros X; apply NW; exists (DL, DL + 8); split; [right; left; reflexivity| cbn [fst snd]; lia]|].
    split; [intros X; apply NW; exists (SL, SL + 8); split; [right; right; left; reflexivity| cbn [fst snd]; lia]| exact I]. }
  clear STRM ISTC ST STG FRA FRB FH FFL FSH OBB PFA E3 E4 E5 E6 E7 E8 E10 DLC SLC SHD SHS UC.
  set (LB' := if withwin then lb_remove ps (lb_remove pw LB) else lb_remove ps LB).
  assert (ELB : LB' = FB2 Fu :: LB0).
  { pose proof (AI_hb_ids AI _ _ _ _ _ AH) as NDI. subst LB'. destruct withwin.
    - subst LB. unfold LBn in *. unfold hb_ids in NDI. cbn [flat_map ab_kind app] in NDI. fold (hb_ids LB0) in NDI.
      apply NoDup_cons_iff in NDI. destruct NDI as [NI1 NDI]. apply NoDup_cons_iff in NDI. destruct NDI as [NI2 _].
      rewrite lb_remove_hd; [rewrite lb_remove_hd; [reflexivity|]|]; unfold hb_ids; cbn [flat_map ab_kind app]; fold (hb_ids LB0); assumption.
    - destruct SHW as [-> _]. unfold LBn in *. unfold hb_ids in NDI. cbn [flat_map ab_kind app] in NDI. fold (hb_ids LB0) in NDI.
      apply NoDup_cons_iff in NDI. destruct NDI as [NI2 _].
      rewrite lb_remove_hd; [reflexivity|]. unfold hb_ids; cbn [flat_map ab_kind app]; fold (hb_ids LB0); assumption. }
  pose proof IO1 as (SHM1 & SSH1 & _).
  eapply implMA_post_evtF.
  { eapply (END withwin) with (Fu := Fu) (S := S) (Wd := Wd) (pw := pw) (ps := ps) (mode := t_mode st) (lo := lo) (LB := LB);
      [exact AH1| exact SHM1| exact SSH1| exact SIN
      | destruct withwin; [subst LB; left; reflexivity| destruct SHW as [_ X]; exact X]
      | exact STRM1| exact ISTC1| exact MR| rewrite USPA; exact ST1| exact LOC| rewrite USPA; unfold END_STACK; lia
      | rewrite USPA; Z.div_mod_to_equations; lia| exact MI1| exact TPE| reflexivity| rewrite USPA; lia
      | destruct withwin; [exact UF1| exact I]| exact UF2| exact RSTK| eapply rng_fp_le; [exact FP| exact RIMG0]| exact OK]. }
  fold LB'. rewrite ELB.
  intros u s' RNG' ms' PE. unfold end_post in PE. rewrite USPA in PE.
  destruct PE as (FPL & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MI2 & ST2 & RS' & CA & AH2 & STRM2).
  assert (FIN2 : In (FB2 Fu) (FB2 Fu :: LB0)) by (left; reflexivity).
  unfold client_agree in CA.
  assert (K2 : forall A N, (forall a, A <= a < A + N -> SPA <= a < 2^47 \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256 \/ SHF <= a < SHF + 32) ->
               forall a, A <= a < A + N -> aclient_addr CI (FB2 Fu :: LB0) SPA a /\ ~ in_ranges [(Zs, Zs + 112)] a).
  { intros A N HK a Ha. apply (uc_keep2_client a FIN2). apply HK. exact Ha. }
  assert (FRA2 : rw_cells asegs m2 SPA (UFRA sp Fu j8 j16)).
  { eapply rw_cells_magree; [exact CA| exact FRA1|]. apply K2. unfold UFRA; cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (FRB2 : rw_cells asegs m2 (SP + -104) (UFRB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_magree; [exact CA| exact FRB1|]. apply K2. unfold UFRB; cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (STG2 : stk asegs m2 (SPA + 56) (SP + -104)).
  { eapply stk_magree; [exact CA| exact STG1|]. intros a Ha. apply (uc_keep2_client a FIN2). left. lia. }
  assert (FH2 : rw_cells asegs m2 Fu UFHD).
  { eapply rw_cells_magree; [exact CA| exact FH1|]. apply K2. unfold UFHD; cbn [cells_size csize Nat.add]. intros a Ha. right. left. lia. }
  assert (FFL2 : rw_cells asegs m2 (Fu + 248) [C8 (Z_to_bv 64 FLG)]).
  { eapply rw_cells_magree; [exact CA| exact FFL1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. right. right. left. lia. }
  assert (FSH2 : rw_cells asegs m2 SHF UFSH).
  { eapply rw_cells_magree; [exact CA| exact FSH1|]. apply K2. unfold UFSH; cbn [cells_size csize Nat.add]. intros a Ha. right. right. right. lia. }
  assert (OBB2 : rw_cells asegs m2 OB [CB (Z.to_nat 262144) obr]).
  { eapply rw_cells_magree; [exact CA| exact OBB1|]. cbn [cells_size csize Nat.add]. intros a Ha. split.
    - right. left. destruct OBC as (iv & Hiv & I1 & I2). exists iv. split; [exact Hiv| lia].
    - intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[]]. cbn [fst snd] in Hr. unfold A_OUTBUF in *. lia. }
  assert (SLC2 : rw_cells asegs m2 SL [C8 slv]).
  { eapply rw_cells_magree; [exact CA| exact SLC1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (DLC2 : rw_cells asegs m2 DL [C8 dlv]).
  { eapply rw_cells_magree; [exact CA| exact DLC1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (PFA2 : magree asegs UPF m0 m2).
  { eapply magree_trans; [exact PFA1|]. eapply magree_mono; [exact CA|]. intros a [HC _]. split.
    - eapply aclient_addr_weaken; [| | exact HC]; [intros b Hb; right; exact Hb| lia].
    - intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[]]. cbn [fst snd] in Hr.
      apply (client_outside_blk AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 (FB2 Fu) SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) FUB ltac:(lia) HC).
      cbn [ab_addr ab_size]. lia. }
  destruct (AI_fake_flag _ _ _ _ _ 2 Fu 256 AH2 FIN2) as (FLC2 & RG & GB & GTOP & GBL & GCI). rewrite <- EFLG in FLC2, RG, GB, GTOP, GBL, GCI.
  pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
  assert (GF : FLG + 1 <= Fu \/ Fu + 256 <= FLG).
  { pose proof (GBL (FB2 Fu) FIN2) as X. cbn [ab_addr ab_size] in X. exact X. }
  assert (FP' : fp_le RNG0 RNG') by (eapply fp_le_trans; [exact FP| exact FPL]).
  assert (RFU' : rng RNG' Fu 256) by (eapply rng_fp_le; [exact FP'| exact RFU0]).
  assert (RSFU' : rng RNG' SHF 32) by (eapply rng_fp_le; [exact FP'| exact RSFU0]).
  assert (RSTK' : rng RNG' lo (SP - lo)) by (eapply rng_sub'; [eapply rng_fp_le; [exact FP'| exact RSTK0]| lia]).
  assert (RFRM' : rng RNG' SPA 56) by (eapply rng_sub'; [exact RSTK'| lia]).
  assert (SPT : SP + 16 < KEND) by (unfold KEND; lia).
  replace (ret_pc (Z_to_bv 64 578184)) with (Z_to_bv 64 578184) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  eapply evtF_cut.
  { eapply (uc_sel ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc F1 Fu FLG lo SPA RNG' SL ESL LOS LOC SP16 SPT ESPA RSTK' RFRM' FU256 FUB RFU' RSFU' GB GF RG). }
  cbv beta. intros ms3 (av & z11 & ->).
  eapply evtF_mono.
  { eapply (uc_epi ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc F1 Fu FLG lo SPA RNG' SL ESL LOS LOC SP16 SPT ESPA RSTK' RFRM' FU256 FUB RFU' RSFU' GB GF RG);
      [exact ST2| exact STG2| exact MI2| exact FRA2| exact FRB2| exact FH2| exact FFL2| exact FLC2| exact FSH2]. }
  cbv beta. intros ms4 (mp & m4 & q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31 & -> & MUp & WMp & MIp & MU4 & WM4 & MI4 & ST4 & FLC4).
  assert (F8 : Fu mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (AHp : AHEAP AI L RNG' (aps_m s') (FB2 Fu :: LB0) mp).
  { eapply (AI_frame AI _ _ _ _ m2 mp _ AH2 MUp WMp).
    constructor; [cbn [fst snd]; apply (acr_fake_sh AI _ 2 Fu 256 Fu 32); [exact FIN2| exact F8| lia| lia| lia]|].
    constructor; [cbn [fst snd]; eapply (acr_fake AI _ 2 Fu 256); [exact FIN2| lia| lia]| constructor]. }
  assert (EQ4 : m4 = write_to_mem mp (wa FLG) [Z_to_bv 8 0]).
  { apply uc_mem_eq_single; [lia| lia| exact MU4|]. apply uc_byte_of_c1; [exact FLC4| lia]. }
  assert (AH4 : AHEAP AI L RNG' (aps_m s') LB0 m4).
  { rewrite EQ4, EFLG. apply (AI_fake_release L RNG' (aps_m s') LB0 mp 2 Fu 256 AHp). }
  assert (PFA4 : magree asegs UPF m0 m4).
  { eapply magree_trans; [exact PFA2|]. eapply magree_trans.
    - eapply magree_mono; [exact (magree_of_munch asegs _ m2 mp MUp WMp)|]. intros a [HC _]. cbn [outside].
      split; [apply (client_outside_fsh AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 2 Fu 256 SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) LBH FUB F8
                       ltac:(reflexivity) ltac:(lia) ltac:(lia) HC)|].
      split; [| exact I].
      pose proof (client_outside_blk AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 (FB2 Fu) SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) FUB ltac:(lia) HC) as X.
      cbn [ab_addr ab_size] in X. lia.
    - eapply magree_mono; [exact (magree_of_munch asegs _ mp m4 MU4 WM4)|]. intros a [HC _]. cbn [outside]. split; [| exact I].
      pose proof (client_outside_flag AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 FLG SP a AH2 ltac:(intros b Hb; right; exact Hb) GB GBL GCI ltac:(lia) HC) as X. lia. }
  assert (OBB4 : rw_cells asegs m4 OB [CB (Z.to_nat 262144) obr]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact OBB2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold A_OUTBUF, KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  assert (SLC4 : rw_cells asegs m4 SL [C8 slv]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SLC2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  assert (DLC4 : rw_cells asegs m4 DL [C8 dlv]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact DLC2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  unfold uc_final. split; [exact FP'|].
  exists av, q5, q6, q7, q11, q12, q13, q14, q15, q16, q17, q28, q29, q30, q31, m4.
  split; [reflexivity|]. split; [exact MI4|]. split; [exact ST4|]. split; [rewrite RS'; exact RS|]. split; [exact AH4|]. split; [exact PFA4|].
  split; [exists obr; exact OBB4|]. split; [exists slv; exact SLC4| exists dlv; exact DLC4].
Qed.
End Tail.
End CANSEC1.
End U2cA_tail.
