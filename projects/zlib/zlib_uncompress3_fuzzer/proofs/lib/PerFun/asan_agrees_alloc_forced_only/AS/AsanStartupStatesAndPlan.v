(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of a tactic from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 7 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 2 section lemmas; 3 duplicate definitions deleted (one copy of each moved to
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v and asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v); the
   Requires of AsanMaxVA and AsanNodesIface removed, as other Requires of this file already load them (the Imports of
   AsanMaxVA and AsanNodesIface kept). *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); its Require sentence no longer loads the start-up states that no proof used; it now imports
   asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept copies. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 6
   comments are reworded in the modules AsanPlanImages (1), AsanNodesStartXAsan (1), SumsAsanClose (1), AsanStartup (2),
   AsanStartupCert (1); a new comment says what the modules hold; the proofs are the sources' own; the sources, in the
   order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanPlanImages.v,
   sha256 38cd665240ec5b541c98f5bb58e45c2a9a900097341ecff669fd60b83e951b51;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesStartXAsan.v,
   sha256 8dc56b2dd1e5b68adb499d7f6926a49cf16be1dfe85cbb16e51aa84792ea66f8;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/SumsAsanClose.v,
   sha256 cbe620ee81146b26a4c796fb9288daa6d32048c7e96c87ded33bf8e338b66f93;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartup.v,
   sha256 72dd449783a1f8f072fdeafde9cd83236f4e1d737452f5ebcb3eb4c9cfa310cb;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupCert.v,
   sha256 0fc6f794168fb25ff3832e3e028e3a1874b72f61e96293571dc08ea8c0d7e6d7. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupStatesAndPlan.v, SHA-256
   fee9449c1d3879fc6bb3d1bbf9bae2fd16b0b8f9c0f747af1d7cef23f7f346c4; addresses, sizes and names are this target's;
   without the part that only one build uses, which has a file of that build; a line over 120 characters; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanStartupStatesAndPlan.v, SHA-256
   0324eb87c6cfc07d0e2f4eadea18898bd8346a022b99da017a691037965d2cd7; with the module paths of this target. *)
(* 5 modules, each named after the file that it was; other files name them AsanStartupStatesAndPlan.<module>. What
   they hold:
   - that a run of the ASan build from the process's start does what a start-up plan says, when the check accepts the
     plan: AsanStartup;
   - facts about the image of the ASan build that the start-up plan needs: AsanPlanImages;
   - that three steps of the start-up plan (the scans of the environment and of the program's name, and the layout of
     the arguments) are sound in the ASan build: AsanNodesStartXAsan;
   - that the start-up plan's steps for the memory and string functions and for the loop that fills the list of free
     chunks are sound in the ASan build, from the summaries of these functions: SumsAsanClose;
   - that the check accepts a part of the start-up plan in the ASan build: AsanStartupCert. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Numbers.Cyclic.Int63.Uint63.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  AsanPlanTable.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.Monad
  LinuxProcessSem.Specs Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  EquivalenceDefinition.Equivalence.
From Ltac2 Require Ltac2 Constr Std Control.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Tgt_zlib_uncompress3_fuzzer_asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require StoreOk
  BackingAlgebraAnd2More AxSymExec3And3More AsanAcctImages AsanPlan AsanStartupPlanAndTraceLemmas
  AsanNodesLibEAnd5More HexScanFastAnd2More AsanNodesMmLib AsanInit AsanTraceLemmasAndSymbolicSteps_CatExec
  AsanTraceLemmas_Writes ShapeAlg AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame
  AsanSymbolicStepsAndStartupPlan AxSymExec3Sound AsanPlanCore AsanStartLoopsAndMemsetLib_data AsanStartupSteps
  code_memcpyAnd2More RefMemcpyLibAnd4More AsanPlanSoundSumsAndAsanPopFree AsanStartupMemoryAndPlan
  AsanStartupStepsAndPlan AsanNodesMmB StartupPlanAndStartupPlan2 StartupHSAsan727.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general
  BothStartupStatesAndPlan_general.

Module AsanPlanImages.
(* AsanPlanImages: the facts about the loaded image of the ASan build ([ASEGS]) that the proofs about the start-up
   plan need ([asan_img_facts] and others) *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_zlib_uncompress3_fuzzer_asan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk
  BackingAlgebraAnd2More.AgentLib AxSymExec3And3More.AsanAcct AsanAcctImages
  AxSymExec3And3More.AxSymExec3 AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanNodesLibEAnd5More.AsanHexScan.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ASEGS := Tgt_zlib_uncompress3_fuzzer_asan.M.loaded_segments.

Lemma asan_wx : wx_segs_nowrap ASEGS.
Proof. exact Asan_wx_nowrap. Qed.

Definition segs_in_hull_b (segs : list Segment) (lo hi : Z) : bool :=
  forallb (fun seg => (lo <=? Z.of_N (seg_base seg)) && (Z.of_N (seg_base seg) + Z.of_N (seg_size seg) <=? hi))%bool segs.

Lemma find_segment1_none_outside : forall segs lo hi x,
  segs_in_hull_b segs lo hi = true -> (x < lo \/ hi <= x) -> find_segment segs x 1 = None.
Proof.
  induction segs as [|s l IH]; intros lo hi x Hb Hx; [reflexivity|].
  cbn [segs_in_hull_b forallb] in Hb. apply andb_true_iff in Hb as [Hs Hl].
  apply andb_true_iff in Hs as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  cbn [find_segment].
  replace (Z.leb (Z.of_N (seg_base s)) x && Z.leb (x + 1) (Z.of_N (seg_base s) + Z.of_N (seg_size s)))%bool with false.
  - exact (IH lo hi x Hl Hx).
  - symmetry. apply andb_false_iff. destruct Hx as [Hx|Hx]; [left | right]; apply Z.leb_gt; lia.
Qed.

Lemma asan_segs_in_hull : segs_in_hull_b ASEGS (img_lo ASAN) (img_hi ASAN) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_in_hull : forall a : word,
  APS.in_hull ASAN (bv_unsigned a) = false -> find_segment ASEGS (bv_unsigned a) 1 = None.
Proof.
  intros a H. apply (find_segment1_none_outside ASEGS (img_lo ASAN) (img_hi ASAN)); [exact asan_segs_in_hull|].
  unfold APS.in_hull in H. apply andb_false_iff in H as [H|H]; [apply Z.leb_gt in H; left | apply Z.ltb_ge in H; right]; lia.
Qed.

Lemma asan_res_len : APS.res_len_ok ASEGS ASAN.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_res_hull : Forall (fun iv => img_lo ASAN <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi ASAN) (segments_reserved ASEGS).
Proof.
  assert (E : segments_reserved ASEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x2b000); (Z_to_bv 64 0x3b000, Z_to_bv 64 0x91000);
                                         (Z_to_bv 64 0xcc000, Z_to_bv 64 0x5000);
                                         (Z_to_bv 64 0xd1000, Z_to_bv 64 0x5ad000)])
    by (vm_compute; reflexivity).
  rewrite E. cbn [img_lo img_hi ASAN].
  repeat constructor; cbn [fst snd]; rewrite ?u64_lit by lia; lia.
Qed.

Lemma asan_hull_ok : APS.hull_ok ASAN.
Proof. unfold APS.hull_ok. cbn [img_lo img_hi ASAN]. unfold KHI. repeat split; reflexivity || lia. Qed.

Lemma asan_shadow_ok : APS.shadow_ok ASAN.
Proof. unfold APS.shadow_ok. cbn [shadow_off ASAN]. lia. Qed.

Lemma asan_res_sizes : APS.sum_sizes (segments_reserved ASEGS) = 0x66e000.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_hex2 : scanN Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_002 64 0 20480 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_hex3 : HexScanFastAnd2More.HexScanFast.scanI Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003 64 (Uint63.of_Z
  0) (Uint63.of_Z (Z.of_N 5951488)) = true.
Proof.
  vm_cast_no_check (@eq_refl bool true).
Qed.
Lemma asan_len2 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_002) / 2) = 20480%N.
Proof. vm_compute. reflexivity. Qed.
Lemma asan_len3 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_zlib_uncompress3_fuzzer_asan_seg_bytes_003) / 2) =
  5951488%N.
Proof. vm_compute. reflexivity. Qed.

Lemma asan_segs_eq : ASEGS = [Tgt_zlib_uncompress3_fuzzer_asan_segment_000;
  Tgt_zlib_uncompress3_fuzzer_asan_segment_001;
                              Tgt_zlib_uncompress3_fuzzer_asan_segment_002;
                                Tgt_zlib_uncompress3_fuzzer_asan_segment_003].
Proof. reflexivity. Qed.

Lemma asan_rw_window : forall m (x : word),
  0xcc000 <= bv_unsigned x < 0x67e000 -> wview ASEGS m x <> None.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [discriminate|].
  destruct (find_segment ASEGS (bv_unsigned x) 1) as [seg|] eqn:Hf.
  - apply find_segment_some_spec in Hf as (Hin & Hb & Ht).
    rewrite asan_segs_eq in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_base seg_size seg_writable seg_perms seg_bytes string_has Ascii.eqb
           Tgt_zlib_uncompress3_fuzzer_asan_segment_000 Tgt_zlib_uncompress3_fuzzer_asan_segment_001
           Tgt_zlib_uncompress3_fuzzer_asan_segment_002 Tgt_zlib_uncompress3_fuzzer_asan_segment_003] in Hb, Ht |- *.
    + exfalso. lia.
    + exfalso. lia.
    + cbn -[segment_byte_at]. apply (segment_byte_at_some1 _ 20480); [exact asan_hex2 | rewrite asan_len2; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
    + cbn -[segment_byte_at]. apply (HexScanFastAnd2More.HexScanFast.segment_byte_at_some1I _ 5951488); [exact asan_hex3
      | vm_compute; reflexivity | rewrite asan_len3; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
  - exfalso. destruct (Z.lt_ge_cases (bv_unsigned x) 0xd1000) as [Hl|Hl].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_zlib_uncompress3_fuzzer_asan_segment_002);
        [rewrite asan_segs_eq; cbn; tauto | cbn; lia].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_zlib_uncompress3_fuzzer_asan_segment_003);
        [rewrite asan_segs_eq; cbn; tauto | cbn; lia].
Qed.


Lemma asan_hull_cov : AsanNodesMmLib.hull_cov ASEGS ASAN.
Proof.
  split; [cbn; lia|].
  assert (E : segments_reserved ASEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x2b000); (Z_to_bv 64 0x3b000, Z_to_bv 64 0x91000);
                                         (Z_to_bv 64 0xcc000, Z_to_bv 64 0x5000);
                                         (Z_to_bv 64 0xd1000, Z_to_bv 64 0x5ad000)])
    by (vm_compute; reflexivity).
  intros z Hz. rewrite E. cbn [img_lo img_hi ASAN] in Hz.
  unfold APS.in_ivs. cbn [existsb fst snd]. rewrite !u64_lit by lia.
  destruct (Z.lt_ge_cases z 0x3b000); [|destruct (Z.lt_ge_cases z 0xcc000); [|destruct (Z.lt_ge_cases z 0xd1000)]];
    repeat (apply orb_true_iff; first [left; apply andb_true_iff; split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia] | right]).
Qed.

Import AsanInit.
Import LinuxProcessSemantics.LinuxProcessSem.Run.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.true).

Definition APH : PhdrInfo := Tgt_zlib_uncompress3_fuzzer_asan.M.phdrs.

Lemma asan_img_facts : img_facts ASEGS ASAN APH.
Proof.
  constructor.
  - repeat split; reflexivity.
  - cbn [img_lo img_hi ASAN]. lia.
  - vm_compute. reflexivity.
  - exact asan_res_hull.
  - rewrite asan_res_sizes. reflexivity.
  - cbn [rw_lo rw_len ASAN]. split; [lia|]. intros m x Hx. apply asan_rw_window. lia.
  - exact asan_shadow_ok.
  - (* if_resx, the table's room for the vDSO reservation *)
    split; apply Nat.leb_le; vm_compute; reflexivity.
Qed.
End AsanPlanImages.

Module AsanNodesStartXAsan.
(* AsanNodesStartXAsan: the start-up plan's nodes XEnvScan, XPnScan and XLayout are sound in the ASan build *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import Tgt_zlib_uncompress3_fuzzer_asan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  BackingAlgebraAnd2More.AgentLib AxSymExec3And3More.AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape AsanAcctImages.
Import AxSymExec3And3More.AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit AsanPlanImages.
Import AsanNodesLibEAnd5More.AsanNodesAux AsanStartLoopsAndMemsetLib_data.AsanStartLoops
  AsanStartupSteps.AsanNodesStartX AsanStartupSteps.AsanNodesStartXInit
  code_memcpyAnd2More.Asan_code_startx.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Local Existing Instance AxSymExec3And3More.AsanAcct.asanreflect_fx.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Section AsanInstance.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variable FS0 : Fs.Fs.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Variable uid : word.
  Variable hw : word.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  (* the launch, as AsanInit takes it *)
  Variable apc : N.
  Variable gid : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variable kb : KernelBuild.
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable efn : list byte.
  Variable sigdef : bool.
  Let INP := AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.
  (* the run reads ASEGS ++ VSEGS (declared last, so callers append it after Hlau) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  #[local] Notation SINVA := (SINV0 APH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation ARGH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Section AnySINV.
    Variable SINV : env -> (word -> option byte) -> Prop.
    Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINVA E M.
    Hypothesis SINV_frame : forall E M M', (forall a, ARGH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
    Variable nx0 : nat.
    Hypothesis Hnx0 : (NX0 <= nx0)%nat.
    Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

    Theorem node_x_sound_XEnvScan_asan_gen : x_stmt ASEGS VSEGS ASAN nx0 LIMIT RZK SINV ARGH FS0 XEnvScan.
    Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt
      urnd efn sigdef Hlaunch Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0. ltac2:(PinC.pin_clear [@sp;
      @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups;
      @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlaunch; @Hlau; @VSEGS; @VSEGS_nx; @SINV; @SINV_SINV0;
      @SINV_frame; @nx0; @Hnx0]).
      eapply (init_x_sound_envscan ASEGS VSEGS VSEGS_nx ASAN APH asan_wx asan_in_hull asan_hull_ok
                W_bba14 W_bba18 W_bba1c
                ltac:(cbn [x_envscan x_envscan_k ASAN]; lia)
                (fetch_lit _ _ _ _ eq_refl F_bba14) (fetch_lit _ _ _ _ eq_refl F_bba18) (fetch_lit _ _ _ _ eq_refl
                  F_bba1c)
                ltac:(repeat split; reflexivity)
                D_bba14 D_bba18 D_bba1c
                apc sp rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef
                Hsp Hva Hve Hfit Hlaunch Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    Qed.

    Theorem node_x_sound_XPnScan_asan_gen : x_stmt ASEGS VSEGS ASAN nx0 LIMIT RZK SINV ARGH FS0 XPnScan.
    Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt
      urnd efn sigdef Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree. ltac2:(PinC.pin_clear [@sp;
      @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups;
      @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlau; @VSEGS; @VSEGS_nx; @SINV; @SINV_SINV0; @SINV_frame;
      @nx0; @Hnx0; @SINV_agree]).
      eapply (init_x_sound_pnscan ASEGS VSEGS VSEGS_nx ASAN APH asan_wx asan_in_hull asan_hull_ok
                W_bbad0 W_bbad4 W_bbad8 W_bbadc W_bbae0
                ltac:(cbn [x_pnscan x_pnscan_k ASAN]; lia)
                (fetch_lit _ _ _ _ eq_refl F_bbad0) (fetch_lit _ _ _ _ eq_refl F_bbad4) (fetch_lit _ _ _ _ eq_refl
                  F_bbad8)
                (fetch_lit _ _ _ _ eq_refl F_bbadc) (fetch_lit _ _ _ _ eq_refl F_bbae0)
                ltac:(repeat split; reflexivity)
                D_bbad0 D_bbad4 D_bbad8 D_bbadc D_bbae0
                apc sp rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef
                Hsp Hva Hve Hfit Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    Qed.

  End AnySINV.

End AsanInstance.
End AsanNodesStartXAsan.

Module SumsAsanClose.
(* SumsAsanClose: the start-up plan's nodes XIMemset, XMemset, XIMemcpy, XMemcpy, XMemIsZero, XIStrncpy and XPopFree
   are sound in the ASan build *)

Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_zlib_uncompress3_fuzzer_asan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StoreOk
  RefMemcpyLibAnd4More.Hoare
  BackingAlgebraAnd2More.AgentLib.
Import AxSymExec3And3More.AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Import AsanPlanSoundSumsAndAsanPopFree.AsanPopFree AsanPlanSoundSumsAndAsanPopFree.AsanPlanSoundSums
  AsanStartupMemoryAndPlan.SumsAsanSpecs AsanStartupMemoryAndPlan.AsanIStrncpy
  AsanStartupMemoryAndPlan.AsanPopFreeAsan AsanPlanImages.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Existing Instance AxSymExec3And3More.AsanAcct.asanreflect_fx.
Import ListNotations.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma istrncpy_clob_sub : forall r, In r istrncpy_clob -> In (AX2.ridx r) AP.caller_saved.
Proof.
  intros r H. unfold istrncpy_clob in H. cbn [In] in H.
  repeat (destruct H as [<-|H]; [cbn; tauto|]). destruct H.
Qed.

Lemma asan_istrncpy_spec : APSX.istrncpy_spec ASEGS (AP.x_istrncpy ASAN) (AP.x_sealed ASAN).
Proof.
  intros mem0 dst regs ret Hnone Hst Hnw Hdisj Hret R1 R10 R11 R12.
  destruct (asan_istrncpy_sealed mem0 dst (seg_rom ASEGS) regs ret Hnone Hst Hnw Hdisj Hret R1 R10 R11 R12)
    as (regs' & Hms & Hag).
  exists regs'. split; [|split].
  - replace APSX.SEALED_BYTES with strncpy_sealed_bytes by reflexivity.
    replace (Z_to_bv 64 (AP.x_istrncpy ASAN)) with asan_istrncpy_entry by (apply bv_eq; reflexivity). exact Hms.
  - eapply kept_ok_of_regs_agree; [apply istrncpy_clob_sub | exact Hag].
  - rewrite <- R10. apply Hag. unfold istrncpy_clob. cbn. intros [H|[H|[H|[H|[H|[]]]]]]; discriminate.
Qed.

Lemma asan_popfree_spec' : popfree_spec ASEGS (AP.x_popfree ASAN).
Proof. exact asan_popfree_spec. Qed.


Section AsanNodes.
Variable nx0 : nat.
Variable LIMIT : Z.
Variable rz : Z.
Variable SINV : AX2.env -> (word -> option byte) -> Prop.
Variable argH : AX2.env -> word -> bool.
Hypothesis argH_high : forall E (a : word), argH E a = true -> AP.CEIL <= bv_unsigned a.
Hypothesis argH_agree : forall E E' (a : word), env_agree nx0 E E' -> argH E a = argH E' a.
Hypothesis SINV_frame : forall E M M', (forall a, argH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.
Variable FS0 : Fs.Fs.
(* the run reads ASEGS ++ VSEGS *)
Variable VSEGS : list Segment.
Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

#[local] Notation XSTMT := (APS.x_stmt ASEGS VSEGS ASAN nx0 LIMIT rz SINV argH FS0).

Theorem asan_node_x_sound_XIMemset : XSTMT AP.XIMemset.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIMemset; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_fill_spec_imemset. Qed.
Theorem asan_node_x_sound_XMemset : XSTMT AP.XMemset.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemset; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_fill_spec_memset. Qed.
Theorem asan_node_x_sound_XIMemcpy : XSTMT AP.XIMemcpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIMemcpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_copy_spec_imemcpy. Qed.
Theorem asan_node_x_sound_XMemcpy : XSTMT AP.XMemcpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemcpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_copy_spec_memcpy. Qed.
Theorem asan_node_x_sound_XMemIsZero : XSTMT AP.XMemIsZero.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemIsZero; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_miz_spec. Qed.
Theorem asan_node_x_sound_XIStrncpy : XSTMT AP.XIStrncpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIStrncpy; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_istrncpy_spec. Qed.
Theorem asan_node_x_sound_XPopFree : XSTMT AP.XPopFree.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XPopFree; try eassumption; try apply asan_segs_wr; try apply asan_wx; try apply asan_in_hull;
       try apply asan_res_len; try apply asan_hull_ok. apply asan_popfree_spec'. Qed.
End AsanNodes.
End SumsAsanClose.

Module AsanStartup.
(* AsanStartup: each [xnode] of a start-up plan is sound in the ASan build ([asan_node_x_sound_all]), and a start-up
   plan that [check] accepts gives what a run from the process's start realizes ([asan_startup]) *)
(* Sections XAll and Startup take VSEGS, segments that are not executable (VSEGS_nx) and, in Startup, reserve nothing
   (VSEGS_res); asan_startup is stated over the run's list ASEGS ++ VSEGS (init_cfg_eq_run) *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_zlib_uncompress3_fuzzer_asan.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  BackingAlgebraAnd2More.AgentLib
  AxSymExec3And3More.AsanAcct
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanAcctImages
  AxSymExec3And3More.AxSymExec3
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AxSymExec3Sound
  AsanSymbolicStepsAndStartupPlan.AxSymRun3
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanPlanCore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound
  AsanStartupStepsAndPlan.AsanPlanSound2
  AsanPlanImages
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanInit
  AsanStartupStepsAndPlan.AsanNodesIface
  AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanNodesMmB
  SumsAsanClose
  AsanStartupSteps.AsanNodesStartX
  AsanNodesStartXAsan
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanMaxVA
  AsanStartupStepsAndPlan.AsanNodesMaxVA
  AsanStartupStepsAndPlan.AsanNodesWJoin.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

Import BothStartupStatesAndPlan_general.BothStartup.

Lemma asan_maxva_code : forall i, (i < 45)%nat ->
  fetch_word ASEGS (Z_to_bv 64 (x_maxva ASAN + 4 * Z.of_nat i)) = Some (nth i MAXVA_WORDS W0).
Proof.
  intros i Hi. cbn [x_maxva ASAN].
  do 45 (destruct i as [|i];
    [cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Z.add Pos.mul Pos.add nth MAXVA_WORDS];
     lazymatch goal with |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true) end |]).
  exfalso. lia.
Qed.

Lemma asan_maxva_range : 0 < x_maxva ASAN /\ x_maxva ASAN + 180 < 2 ^ 64.
Proof. cbn [x_maxva ASAN]. lia. Qed.

Section XAll.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 : word.
  Variable argv envp : list (list byte).
  Variable FS0 : Fs.Fs.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Variable uid hw : word.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  (* the launch, as AsanInit takes it *)
  Variable mbase : word.
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variable apc : N.
  Variable gid : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variable kb : KernelBuild.
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable efn : list byte.
  Variable sigdef : bool.
  Hypothesis Hlaunch : valid_launch (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw)
                      (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M ->
    SINV0 APH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp rdraw argv envp kb efn E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Variable nx0 : nat.
  Hypothesis Hnx0 : (NX0 <= nx0)%nat.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.
  (* the run reads ASEGS ++ VSEGS (declared last, so callers append it) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  Theorem asan_node_x_sound_all : forall x,
    x_stmt ASEGS VSEGS ASAN nx0 AsanInit.LIMIT (rseq_z (kb_rseq kb)) SINV (argH0 sp rdraw argv envp kb efn) FS0 x.
  Proof using sp rdraw brk0 argv envp FS0 Hsp Hva Hve uid hw Hfit mbase fs stdin apc gid groups net kb nof sigm abt urnd
    efn sigdef Hlaunch Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree VSEGS VSEGS_nx. ltac2:(PinC.pin_clear [@sp;
    @rdraw; @brk0; @argv; @envp; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @mbase; @fs; @stdin; @apc; @gid; @groups;
    @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlaunch; @Hlau; @SINV; @SINV_SINV0; @SINV_frame; @nx0; @Hnx0;
    @SINV_agree; @VSEGS; @VSEGS_nx; @AH; @AA]).
    pose proof (argH0_high apc sp rdraw argv envp Hsp Hva kb efn) as AH.
    assert (AA : forall E E' (a : word), env_agree nx0 E E' ->
                   argH0 sp rdraw argv envp kb efn E a = argH0 sp rdraw argv envp kb efn E' a).
    { intros E E' a [Hag Hb]. apply (argH0_agree sp rdraw argv envp kb efn). split; [|exact Hb]. intros n Hn. apply Hag. lia. }
    intros [ | | | | | | | | | | ].
    - apply (asan_node_x_sound_XIMemset nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (asan_node_x_sound_XIMemcpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (asan_node_x_sound_XMemset nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (asan_node_x_sound_XMemcpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (asan_node_x_sound_XMemIsZero nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (node_x_sound_XEnvScan_asan_gen sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit
               apc gid groups net kb nof sigm abt urnd efn sigdef Hlaunch Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    - apply (node_x_sound_XPnScan_asan_gen sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit
               apc gid groups net kb nof sigm abt urnd efn sigdef Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    - apply x_sound_layout.
    - apply (asan_node_x_sound_XIStrncpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (asan_node_x_sound_XPopFree nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (x_sound_maxva ASEGS VSEGS VSEGS_nx ASAN nx0 AsanInit.LIMIT _ SINV _ FS0 asan_wx asan_in_hull asan_hull_ok SINV_frame asan_maxva_range asan_maxva_code).
  Qed.
End XAll.

Section Startup.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variables uid gid : word.
  Variable hw : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable lim : Z.
  Hypothesis Hlim : AsanInit.LIMIT <= lim.
  (* the kernel build, the AT_EXECFN string and the SIGPIPE default are launch inputs *)
  Variable kb : KernelBuild.
  Variable efn : list byte.
  Variable sigdef : bool.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  Hypothesis Huid : valid_id uid.
  Hypothesis Hhw : valid_hwcap hw.
  #[local] Notation APC := Tgt_zlib_uncompress3_fuzzer_asan.M.init_pc.
  #[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.

  #[local] Notation SINV := (SINV0 APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation E0a := (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn).
  #[local] Notation LIM := AsanInit.LIMIT.
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  Variable HS_asan : nat -> option acs.
  Variable startup_plan : plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert :
    check ASEGS IT0 ASAN NX0 LIM RZK (XNS ASEGS ASAN NX0 LIM) XE0 XB0 HS_asan KC0 BFUEL FUEL None (asan_init RZK) startup_plan
    = COk startup_shape.

  (* the run reads ASEGS ++ VSEGS (Run.run_segments; VSEGS = the vDSO pair, which is not
     executable and reserves nothing: TopLevel.vdso_nonexec / run_segments_reserved) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  Variable HOLES : nat -> env -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0 E E' -> HOLES h E fs' = HOLES h E' fs'.
  Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
  Hypothesis HOLES_sound : holes_stmt ASEGS VSEGS ASAN LIM HS_asan SINV argH HOLES fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AH2 := argH0_high2 APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
               nof sigm abt urnd kb efn sigdef Hlau.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

  Theorem asan_startup :
    srealizes (ASEGS ++ VSEGS) (init_config (ASEGS ++ VSEGS) APC APH sp brk0 mbase rdraw lim INP)
              (sd HOLES t_nil E0a fs startup_shape).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau IT0 IT0_ok HS_asan startup_plan startup_shape KC0 BFUEL FUEL
    startup_cert VSEGS VSEGS_nx VSEGS_res HOLES HOLES_agree HOLES_nil HOLES_sound. ltac2:(PinC.pin_clear [@sp; @rdraw;
    @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @lim; @Hlim;
    @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @IT0; @IT0_ok; @HS_asan;
    @startup_plan; @startup_shape; @KC0; @BFUEL; @FUEL; @startup_cert; @VSEGS; @VSEGS_nx; @VSEGS_res; @HOLES;
    @HOLES_agree; @HOLES_nil; @HOLES_sound; @SINV; @AH; @AA; @SF; @SA; @AH2]).
    pose proof asan_img_facts as IMG.
    rewrite (init_cfg_eq_run ASEGS ASAN APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net eq_refl
               nof sigm abt urnd lim kb efn sigdef VSEGS VSEGS_res).
    pose proof (init_cs_ok ASEGS ASAN APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                  IMG eq_refl Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw nof sigm abt urnd lim Hlim kb efn sigdef Hlaunch Hlau) as HC.
    pose proof (check_sound ASEGS VSEGS VSEGS_nx IT0 IT0_ok ASAN NX0 (le_n NX0) LIM RZK HS_asan (XNS ASEGS ASAN NX0 LIM) XE0 XB0
              asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AA SF SA
              HOLES HOLES_agree HOLES_nil fs KC0
              (AsanNodesMmB.node_sys_sound ASEGS VSEGS VSEGS_nx ASAN NX0 LIM SINV argH fs asan_res_len asan_hull_ok asan_shadow_ok AH2 AA SF SA)
              (AsanNodesMmB.node_brk2_sound ASEGS VSEGS VSEGS_nx ASAN NX0 LIM SINV argH fs asan_in_hull asan_res_len asan_hull_ok asan_shadow_ok AH AH2 SF)
              (node_mmap2_sound_OBL ASEGS VSEGS VSEGS_nx ASAN NX0 LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (node_mmapin_sound_OBL ASEGS VSEGS VSEGS_nx ASAN NX0 LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (node_mprotect2_sound_OBL ASEGS VSEGS VSEGS_nx ASAN NX0 LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (AsanNodesMmB.node_exit_sound ASEGS VSEGS VSEGS_nx ASAN LIM SINV argH fs)
              (asan_node_x_sound_all sp rdraw brk0 argv envp fs Hsp Hva Hve uid hw Hfit mbase fs stdin APC gid groups net kb
                 nof sigm abt urnd efn sigdef Hlaunch Hlau SINV (fun E M H => H) SF NX0 (le_n NX0) SA VSEGS VSEGS_nx)
              (node_join_sound ASEGS VSEGS ASAN NX0 LIM SINV argH fs)
              (XNS_sound ASEGS VSEGS ASAN NX0 LIM SINV argH fs AA SA asan_in_hull asan_hull_ok asan_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
              HOLES_sound FUEL BFUEL None startup_plan (asan_init RZK) startup_shape startup_cert
              _ _ _ _ t_nil HC I eq_refl) as R.
    exact R.
  Qed.
End Startup.
End AsanStartup.

Module AsanStartupCert.
(* AsanStartupCert: [check] accepts part 1 of the 5 parts of the start-up plan, which AS/AsanBoot.v joins *)
(* the start-up certificate (segment 0), for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanPlanImages
  AsanInit
  AsanStartupStepsAndPlan.AsanNodesWJoin AsanStartup StartupPlanAndStartupPlan2.StartupPlanAsan
    AsanNodesLibEAnd5More.AsanRenum StartupHSAsan727.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Import BothStartupStatesAndPlan_general.BothStartupCert.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges_0.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_cert0 :
  check ASEGS IT0 ASAN NX0 AsanInit.LIMIT 0 (XNS ASEGS ASAN NX0 AsanInit.LIMIT) XE0 XB0 (HS727A 0) KC0 BFUEL FUEL None (asan_init 0) (plan727 0 startup_plan) = COk (startup_shape).
Proof. Time (vm_cert_refl constr:(COk (startup_shape))). Time Qed.
Lemma startup_cert1 :
  check ASEGS IT0 ASAN NX0 AsanInit.LIMIT 1 (XNS ASEGS ASAN NX0 AsanInit.LIMIT) XE0 XB0 (HS727A 1) KC0 BFUEL FUEL None (asan_init 1) (plan727 1 startup_plan) = COk (startup_shape).
Proof. Time (vm_cert_refl constr:(COk (startup_shape))). Time Qed.
Lemma startup_cert : forall b : bool,
  check ASEGS IT0 ASAN NX0 AsanInit.LIMIT (rseq_z b) (XNS ASEGS ASAN NX0 AsanInit.LIMIT) XE0 XB0 (HS727A (rseq_z b)) KC0 BFUEL FUEL None (asan_init (rseq_z b)) (plan727 (rseq_z b) startup_plan) = COk (startup_shape).
Proof. ltac1:(intros [|]; [exact startup_cert1 | exact startup_cert0]). Qed.
End AsanStartupCert.
