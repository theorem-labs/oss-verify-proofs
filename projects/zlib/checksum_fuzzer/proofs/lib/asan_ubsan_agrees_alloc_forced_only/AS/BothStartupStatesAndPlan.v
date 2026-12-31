(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads AS/AsanNodesMmLib.v of
   asan_agrees_alloc_forced_only in place of the file of the same path in this library, which is deleted; each ASan
   library file has the code of the deleted file of the same path, apart from comments, line breaks and its Require
   sentences naming the ASan library's files of this group; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of a tactic from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 6 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads
   asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is split,
   its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 7 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentences load AS/AsanNodesMmA.v,
   AS/AsanNodesMmB.v and AS/AsanNodesWJoin.v of asan_agrees_alloc_forced_only in place of the files of the same paths in
   this library, which are deleted; each ASan library file has the code of the deleted file of the same path, apart from
   comments, line breaks and its Require sentences naming the ASan library's files of this group; its Require sentence
   loads asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 2 section lemmas; 3
   duplicate definitions deleted (one copy of each moved to asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v and
   asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v); the Require of AsanMaxVA removed, as another of its Requires
   already loads it (the Import of AsanMaxVA kept). *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentence loads AS/AsanNodesWJoin.v of
   asan_agrees_alloc_forced_only in place of the file of the same path in this library, which is deleted; each ASan
   library file has the code of the deleted file of the same path, apart from comments, line breaks and its Require
   sentences naming the ASan library's files of this group; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); its Require sentence no longer loads the start-up states that no
   proof used; it now imports asan_agrees_alloc_forced_only/AS/AsanNodesMmA.v (for XB0 and XE0), which holds the kept
   copies. *)
(* Modified by Theorem Labs, 2026-12: 5 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 1
   comment is reworded in the module BothStartupCert; a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothPlanImages.v,
   sha256 53992e1681d5b784566f2d1cfbb3978ff714aea8f11b7f914e3e571eda1a4931;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/AsanNodesStartXBoth.v,
   sha256 00f2227fee8643ff8e18315a49630c1d81a9d344e053706ee72fb9390f9e3bc3;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/SumsBothClose.v,
   sha256 de2f57617f78b9c08b4b4440f3d11b631655149cc1da4fd47eb47dd3d91e9506;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartup.v,
   sha256 d024aa992e68c53cb3208621e88f214063f46ca3466503f0dd76fd822fa5c241;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCert.v,
   sha256 8b966f9e68e0a9036d92e8218568bfe79e092ca70d0a4c31516fcf28d2e3ada5. *)
(* 5 modules, each named after the file that it was; other files name them BothStartupStatesAndPlan.<module>. What
   they hold:
   - that a run of the ASan+UBSan build from the process's start does what a start-up plan says, when the check
     accepts the plan: BothStartup;
   - facts about the image of the ASan+UBSan build that the start-up plan needs: BothPlanImages;
   - that three steps of the start-up plan (the scans of the environment and of the program's name, and the layout of
     the arguments) are sound in the ASan+UBSan build: AsanNodesStartXBoth;
   - that the start-up plan's steps for the memory and string functions and for the loop that fills the list of free
     chunks are sound in the ASan+UBSan build, from the summaries of these functions: SumsBothClose;
   - that the check accepts a part of the start-up plan in the ASan+UBSan build: BothStartupCert. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Numbers.Cyclic.Int63.Uint63.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.StackLayout LinuxProcessSem.Fs LinuxProcessSem.Monad
  LinuxProcessSem.Specs Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem
  EquivalenceDefinition.Equivalence.
From Ltac2 Require Ltac2 Constr Std Control.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Tgt_checksum_fuzzer_both.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require StoreOk AgentLib AsanAcct
  AsanAcctImages AxSymExec3 AsanPlan AsanStartupPlanAndTraceLemmas AsanHexScan HexScanFast AsanNodesMmLib AsanInit
  AsanTraceLemmasAndSymbolicSteps_CatExec AsanTraceLemmas_Writes ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame AsanSymbolicStepsAndStartupPlan AxSymExec3Sound AsanPlanCore
  AsanNodesAux AsanStartLoops AsanStartupSteps Hoare AsanPopFree AsanPlanSoundSums AsanStartupStepsAndPlan
  AsanNodesMmB AsanRenum.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Both_code_startx
  BothStartupMemoryAndFunctionSummaries StartupPlanBoth StartupHSBoth727.

Module BothPlanImages.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_checksum_fuzzer_both.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct AsanAcctImages
  AxSymExec3 AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanHexScan.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition BSEGS := Tgt_checksum_fuzzer_both.M.loaded_segments.
Definition BITAB : itab := mk_itab BSEGS BOTH_TEXT_LO BOTH_TEXT_N.

Lemma both_IT_ok : itab_sound BSEGS BITAB.
Proof. apply mk_itab_sound. Qed.

Lemma both_wx : wx_segs_nowrap BSEGS.
Proof. exact Both_wx_nowrap. Qed.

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

Lemma both_segs_in_hull : segs_in_hull_b BSEGS (img_lo BOTH) (img_hi BOTH) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma both_in_hull : forall a : word,
  APS.in_hull BOTH (bv_unsigned a) = false -> find_segment BSEGS (bv_unsigned a) 1 = None.
Proof.
  intros a H. apply (find_segment1_none_outside BSEGS (img_lo BOTH) (img_hi BOTH)); [exact both_segs_in_hull|].
  unfold APS.in_hull in H. apply andb_false_iff in H as [H|H]; [apply Z.leb_gt in H; left | apply Z.ltb_ge in H; right]; lia.
Qed.

Lemma both_res_len : APS.res_len_ok BSEGS BOTH.
Proof. vm_compute. reflexivity. Qed.

Lemma both_res_hull : Forall (fun iv => img_lo BOTH <= bv_unsigned (fst iv) /\ bv_unsigned (fst iv) + bv_unsigned (snd iv) <= img_hi BOTH) (segments_reserved BSEGS).
Proof.
  assert (E : segments_reserved BSEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x21000); (Z_to_bv 64 0x31000, Z_to_bv 64 0x68000);
                                         (Z_to_bv 64 0x99000, Z_to_bv 64 0x2000); (Z_to_bv 64 0x9b000, Z_to_bv 64 0x55c000)])
    by (vm_compute; reflexivity).
  rewrite E. cbn [img_lo img_hi BOTH].
  repeat constructor; cbn [fst snd]; rewrite ?u64_lit by lia; lia.
Qed.

Lemma both_hull_ok : APS.hull_ok BOTH.
Proof. unfold APS.hull_ok. cbn [img_lo img_hi BOTH]. unfold KHI. repeat split; reflexivity || lia. Qed.

Lemma both_shadow_ok : APS.shadow_ok BOTH.
Proof. unfold APS.shadow_ok. cbn [shadow_off BOTH]. lia. Qed.

Lemma both_res_sizes : APS.sum_sizes (segments_reserved BSEGS) = 0x5e7000.
Proof. vm_compute. reflexivity. Qed.

Lemma both_hex2 : scanN Tgt_checksum_fuzzer_both_seg_bytes_002 64 0 8192 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma both_hex3 : HexScanFast.scanI Tgt_checksum_fuzzer_both_seg_bytes_003 64 (Uint63.of_Z 0) (Uint63.of_Z (Z.of_N 5619712)) = true.
Proof.
  vm_cast_no_check (@eq_refl bool true).
Qed.
Lemma both_len2 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_checksum_fuzzer_both_seg_bytes_002) / 2) = 8192%N.
Proof. vm_compute. reflexivity. Qed.
Lemma both_len3 : Z.to_N (Uint63.to_Z (PrimString.length Tgt_checksum_fuzzer_both_seg_bytes_003) / 2) = 5619712%N.
Proof. vm_compute. reflexivity. Qed.

Lemma both_segs_eq : BSEGS = [Tgt_checksum_fuzzer_both_segment_000; Tgt_checksum_fuzzer_both_segment_001;
                              Tgt_checksum_fuzzer_both_segment_002; Tgt_checksum_fuzzer_both_segment_003].
Proof. reflexivity. Qed.

Lemma both_rw_window : forall m (x : word),
  0x99000 <= bv_unsigned x < 0x5f7000 -> wview BSEGS m x <> None.
Proof.
  intros m x Hx. unfold wview. destruct (m x); [discriminate|].
  destruct (find_segment BSEGS (bv_unsigned x) 1) as [seg|] eqn:Hf.
  - apply find_segment_some_spec in Hf as (Hin & Hb & Ht).
    rewrite both_segs_eq in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
      cbn [seg_base seg_size seg_writable seg_perms seg_bytes string_has Ascii.eqb
           Tgt_checksum_fuzzer_both_segment_000 Tgt_checksum_fuzzer_both_segment_001
           Tgt_checksum_fuzzer_both_segment_002 Tgt_checksum_fuzzer_both_segment_003] in Hb, Ht |- *.
    + exfalso. lia.
    + exfalso. lia.
    + cbn -[segment_byte_at]. apply (segment_byte_at_some1 _ 8192); [exact both_hex2 | rewrite both_len2; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
    + cbn -[segment_byte_at]. apply (HexScanFast.segment_byte_at_some1I _ 5619712); [exact both_hex3 | vm_compute; reflexivity | rewrite both_len3; lia | rewrite Z2N.id by lia; cbn in Hb, Ht; lia].
  - exfalso. destruct (Z.lt_ge_cases (bv_unsigned x) 0x9b000) as [Hl|Hl].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_checksum_fuzzer_both_segment_002);
        [rewrite both_segs_eq; cbn; tauto | cbn; lia].
    + apply (find_segment_none_spec _ _ _ Hf Tgt_checksum_fuzzer_both_segment_003);
        [rewrite both_segs_eq; cbn; tauto | cbn; lia].
Qed.


Lemma both_hull_cov : AsanNodesMmLib.hull_cov BSEGS BOTH.
Proof.
  split; [cbn; lia|].
  assert (E : segments_reserved BSEGS = [(Z_to_bv 64 0x10000, Z_to_bv 64 0x21000); (Z_to_bv 64 0x31000, Z_to_bv 64 0x68000);
                                         (Z_to_bv 64 0x99000, Z_to_bv 64 0x2000); (Z_to_bv 64 0x9b000, Z_to_bv 64 0x55c000)])
    by (vm_compute; reflexivity).
  intros z Hz. rewrite E. cbn [img_lo img_hi BOTH] in Hz.
  unfold APS.in_ivs. cbn [existsb fst snd]. rewrite !u64_lit by lia.
  destruct (Z.lt_ge_cases z 0x31000); [|destruct (Z.lt_ge_cases z 0x99000); [|destruct (Z.lt_ge_cases z 0x9b000)]];
    repeat (apply orb_true_iff; first [left; apply andb_true_iff; split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia] | right]).
Qed.

Import AsanInit.
Import LinuxProcessSemantics.LinuxProcessSem.Run.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.true).

Definition BPH : PhdrInfo := Tgt_checksum_fuzzer_both.M.phdrs.

Lemma both_img_facts : img_facts BSEGS BOTH BPH.
Proof.
  constructor.
  - repeat split; reflexivity.
  - cbn [img_lo img_hi BOTH]. lia.
  - vm_compute. reflexivity.
  - exact both_res_hull.
  - rewrite both_res_sizes. reflexivity.
  - cbn [rw_lo rw_len BOTH]. split; [lia|]. intros m x Hx. apply both_rw_window. lia.
  - exact both_shadow_ok.
  - (* if_resx, the table's room for the vDSO reservation *)
    split; apply Nat.leb_le; vm_compute; reflexivity.
Qed.
End BothPlanImages.

Module AsanNodesStartXBoth.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import Tgt_checksum_fuzzer_both.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import AsanTraceLemmasAndSymbolicSteps_CatExec.CatExec AsanTraceLemmas_Writes.CatSim
  AsanTraceLemmasAndSymbolicSteps_CatExec.SeqExec
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib AsanAcct
  AsanSymbolicStepsAndStartupPlan.AsanAcctShape AsanAcctImages.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit. Import BothPlanImages.
Import AsanNodesAux AsanStartLoops AsanStartupSteps.AsanNodesStartX AsanStartupSteps.AsanNodesStartXInit. Import
  Both_code_startx.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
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

  #[local] Notation SINVA := (SINV0 BPH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation ARGH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Section AnySINV.
    Variable SINV : env -> (word -> option byte) -> Prop.
    Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINVA E M.
    Hypothesis SINV_frame : forall E M M', (forall a, ARGH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
    Variable nx0 : nat.
    Hypothesis Hnx0 : (NX0 <= nx0)%nat.
    Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

    Theorem node_x_sound_XEnvScan_asan_gen : x_stmt BSEGS VSEGS BOTH nx0 LIMIT RZK SINV ARGH FS0 XEnvScan.
    Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt
      urnd efn sigdef Hlaunch Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0. ltac2:(PinC.pin_clear [@sp;
      @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups;
      @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlaunch; @Hlau; @VSEGS; @VSEGS_nx; @SINV; @SINV_SINV0;
      @SINV_frame; @nx0; @Hnx0]).
      eapply (init_x_sound_envscan BSEGS VSEGS VSEGS_nx BOTH BPH both_wx both_in_hull both_hull_ok
                W_88960 W_88964 W_88968
                ltac:(cbn [x_envscan x_envscan_k BOTH]; lia)
                (fetch_lit _ _ _ _ eq_refl F_88960) (fetch_lit _ _ _ _ eq_refl F_88964) (fetch_lit _ _ _ _ eq_refl F_88968)
                ltac:(repeat split; reflexivity)
                D_88960 D_88964 D_88968
                apc sp rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef
                Hsp Hva Hve Hfit Hlaunch Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    Qed.

    Theorem node_x_sound_XPnScan_asan_gen : x_stmt BSEGS VSEGS BOTH nx0 LIMIT RZK SINV ARGH FS0 XPnScan.
    Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt
      urnd efn sigdef Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree. ltac2:(PinC.pin_clear [@sp;
      @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups;
      @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlau; @VSEGS; @VSEGS_nx; @SINV; @SINV_SINV0; @SINV_frame;
      @nx0; @Hnx0; @SINV_agree]).
      eapply (init_x_sound_pnscan BSEGS VSEGS VSEGS_nx BOTH BPH both_wx both_in_hull both_hull_ok
                W_88a1c W_88a20 W_88a24 W_88a28 W_88a2c
                ltac:(cbn [x_pnscan x_pnscan_k BOTH]; lia)
                (fetch_lit _ _ _ _ eq_refl F_88a1c) (fetch_lit _ _ _ _ eq_refl F_88a20) (fetch_lit _ _ _ _ eq_refl F_88a24)
                (fetch_lit _ _ _ _ eq_refl F_88a28) (fetch_lit _ _ _ _ eq_refl F_88a2c)
                ltac:(repeat split; reflexivity)
                D_88a1c D_88a20 D_88a24 D_88a28 D_88a2c
                apc sp rdraw brk0 mbase argv envp fs stdin FS0 uid gid hw groups net kb nof sigm abt urnd efn sigdef
                Hsp Hva Hve Hfit Hlau SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    Qed.

    Theorem node_x_sound_XLayout_asan_gen : x_stmt BSEGS VSEGS BOTH nx0 LIMIT RZK SINV ARGH FS0 XLayout.
    Proof using sp rdraw argv envp FS0 kb efn VSEGS SINV nx0. ltac2:(PinC.pin_clear [@sp; @rdraw; @argv; @envp; @FS0;
      @kb; @efn; @VSEGS; @SINV; @nx0]). apply x_sound_layout. Qed.
  End AnySINV.

  Theorem node_x_sound_XEnvScan_asan :
    x_stmt BSEGS VSEGS BOTH NX0 LIMIT RZK SINVA ARGH FS0 XEnvScan.
  Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt urnd
    efn sigdef Hlaunch Hlau VSEGS VSEGS_nx. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs;
    @stdin; @FS0; @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn;
    @sigdef; @Hlaunch; @Hlau; @VSEGS; @VSEGS_nx]). apply node_x_sound_XEnvScan_asan_gen; [auto | apply SINV0_frame |
    apply le_n]. Qed.

  Theorem node_x_sound_XPnScan_asan :
    x_stmt BSEGS VSEGS BOTH NX0 LIMIT RZK SINVA ARGH FS0 XPnScan.
  Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit apc gid groups net kb nof sigm abt urnd
    efn sigdef Hlau VSEGS VSEGS_nx. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0;
    @Hsp; @Hva; @Hve; @uid; @hw; @Hfit; @apc; @gid; @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @Hlau;
    @VSEGS; @VSEGS_nx]).
    apply (node_x_sound_XPnScan_asan_gen _ (fun E M H => H)
             (SINV0_frame BPH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef)
             NX0 (le_n NX0)
             (SINV0_agree BPH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef)).
  Qed.

  Theorem node_x_sound_XLayout_asan :
    x_stmt BSEGS VSEGS BOTH NX0 LIMIT RZK SINVA ARGH FS0 XLayout.
  Proof using sp rdraw brk0 mbase argv envp fs stdin FS0 uid hw apc gid groups net kb nof sigm abt urnd efn sigdef
    VSEGS. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @FS0; @uid; @hw; @apc; @gid;
    @groups; @net; @kb; @nof; @sigm; @abt; @urnd; @efn; @sigdef; @VSEGS]). apply x_sound_layout. Qed.
End AsanInstance.
End AsanNodesStartXBoth.

Module SumsBothClose.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_checksum_fuzzer_both.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.StoreOk
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.Hoare
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib.
Import AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound.
Import AsanPopFree AsanPlanSoundSums. Import BothStartupMemoryAndFunctionSummaries.SumsBothSpecs
  BothStartupMemoryAndFunctionSummaries.BothIStrncpy
  BothStartupMemoryAndFunctionSummaries.AsanPopFreeBoth BothPlanImages.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope Z_scope.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma istrncpy_clob_sub : forall r, In r istrncpy_clob -> In (AX2.ridx r) AP.caller_saved.
Proof.
  intros r H. unfold istrncpy_clob in H. cbn [In] in H.
  repeat (destruct H as [<-|H]; [cbn; tauto|]). destruct H.
Qed.

Lemma both_istrncpy_spec : APSX.istrncpy_spec BSEGS (AP.x_istrncpy AP.BOTH) (AP.x_sealed AP.BOTH).
Proof.
  intros mem0 dst regs ret Hnone Hst Hnw Hdisj Hret R1 R10 R11 R12.
  destruct (both_istrncpy_sealed mem0 dst (seg_rom BSEGS) regs ret Hnone Hst Hnw Hdisj Hret R1 R10 R11 R12)
    as (regs' & Hms & Hag).
  exists regs'. split; [|split].
  - replace APSX.SEALED_BYTES with strncpy_sealed_bytes by reflexivity.
    replace (Z_to_bv 64 (AP.x_istrncpy AP.BOTH)) with both_istrncpy_entry by (apply bv_eq; reflexivity). exact Hms.
  - eapply kept_ok_of_regs_agree; [apply istrncpy_clob_sub | exact Hag].
  - rewrite <- R10. apply Hag. unfold istrncpy_clob. cbn. intros [H|[H|[H|[H|[H|[]]]]]]; discriminate.
Qed.

Lemma both_popfree_spec' : popfree_spec BSEGS (AP.x_popfree AP.BOTH).
Proof. exact both_popfree_spec. Qed.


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

#[local] Notation XSTMT := (APS.x_stmt BSEGS VSEGS AP.BOTH nx0 LIMIT rz SINV argH FS0).

#[local] Ltac close_with NODE SPEC :=
  eapply NODE; try eassumption;
  first [ exact both_wx | exact both_in_hull | exact both_res_len | exact both_hull_ok | exact both_segs_wr | exact SPEC | idtac ].

Theorem both_node_x_sound_XIMemset : XSTMT AP.XIMemset.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIMemset; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_fill_spec_imemset. Qed.
Theorem both_node_x_sound_XMemset : XSTMT AP.XMemset.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemset; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_fill_spec_memset. Qed.
Theorem both_node_x_sound_XIMemcpy : XSTMT AP.XIMemcpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIMemcpy; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_copy_spec_imemcpy. Qed.
Theorem both_node_x_sound_XMemcpy : XSTMT AP.XMemcpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemcpy; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_copy_spec_memcpy. Qed.
Theorem both_node_x_sound_XMemIsZero : XSTMT AP.XMemIsZero.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XMemIsZero; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_miz_spec. Qed.
Theorem both_node_x_sound_XIStrncpy : XSTMT AP.XIStrncpy.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XIStrncpy; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_istrncpy_spec. Qed.
Theorem both_node_x_sound_XPopFree : XSTMT AP.XPopFree.
Proof using nx0 LIMIT rz SINV argH argH_high argH_agree SINV_frame SINV_agree FS0 VSEGS VSEGS_nx. ltac2:(PinC.pin_clear
  [@nx0; @LIMIT; @rz; @SINV; @argH; @argH_high; @argH_agree; @SINV_frame; @SINV_agree; @FS0; @VSEGS; @VSEGS_nx]). eapply
  APSX.node_x_sound_XPopFree; try eassumption; try apply both_segs_wr; try apply both_wx; try apply both_in_hull;
       try apply both_res_len; try apply both_hull_ok. apply both_popfree_spec'. Qed.
End AsanNodes.
End SumsBothClose.

Module BothStartup.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_checksum_fuzzer_both.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AgentLib
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanAcct
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanAcctImages
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AxSymExec3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AxSymExec3Sound
  AsanSymbolicStepsAndStartupPlan.AxSymRun3
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanPlanCore
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound
  AsanStartupStepsAndPlan.AsanPlanSound2
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanInit
  AsanStartupStepsAndPlan.AsanNodesIface
  AsanStartupSteps.AsanNodesStartX
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS.AsanMaxVA
  AsanStartupStepsAndPlan.AsanNodesMaxVA.
Import BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesMmA AsanNodesMmB.
Import SumsBothClose AsanNodesStartXBoth.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

Lemma XN0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, ext_stmt SEGS VSEGS A nx0 LIMIT XN0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs cs' E R FULL model T _ _ H. discriminate H. Qed.
Lemma XE0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, emit_stmt SEGS VSEGS A nx0 LIMIT XE0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs fd ps cs' E R FULL model T _ H _. discriminate H. Qed.
Lemma XB0_sound : forall SEGS VSEGS A nx0 LIMIT SINV argH FS0, ext2_stmt SEGS VSEGS A nx0 LIMIT XB0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs csa csb E R FULL model TA TB _ H. discriminate H. Qed.

Lemma both_maxva_code : forall i, (i < 45)%nat ->
  fetch_word BSEGS (Z_to_bv 64 (x_maxva BOTH + 4 * Z.of_nat i)) = Some (nth i MAXVA_WORDS W0).
Proof.
  intros i Hi. cbn [x_maxva BOTH].
  do 45 (destruct i as [|i];
    [cbn [Z.of_nat Pos.of_succ_nat Pos.succ Z.mul Z.add Pos.mul Pos.add nth MAXVA_WORDS];
     lazymatch goal with |- ?G => apply (@bool_decide_eq_true_1 G _); vm_cast_no_check (@eq_refl bool true) end |]).
  exfalso. lia.
Qed.

Lemma both_maxva_range : 0 < x_maxva BOTH /\ x_maxva BOTH + 180 < 2 ^ 64.
Proof. cbn [x_maxva BOTH]. lia. Qed.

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
    SINV0 BPH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp rdraw argv envp kb efn E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Variable nx0 : nat.
  Hypothesis Hnx0 : (NX0 <= nx0)%nat.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.
  (* the run reads ASEGS ++ VSEGS (declared last, so callers append it) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  Theorem both_node_x_sound_all : forall x,
    x_stmt BSEGS VSEGS BOTH nx0 AsanInit.LIMIT (rseq_z (kb_rseq kb)) SINV (argH0 sp rdraw argv envp kb efn) FS0 x.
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
    - apply (both_node_x_sound_XIMemset nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (both_node_x_sound_XIMemcpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (both_node_x_sound_XMemset nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (both_node_x_sound_XMemcpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (both_node_x_sound_XMemIsZero nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (node_x_sound_XEnvScan_asan_gen sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit
               apc gid groups net kb nof sigm abt urnd efn sigdef Hlaunch Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    - apply (node_x_sound_XPnScan_asan_gen sp rdraw brk0 mbase argv envp fs stdin FS0 Hsp Hva Hve uid hw Hfit
               apc gid groups net kb nof sigm abt urnd efn sigdef Hlau VSEGS VSEGS_nx SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    - apply x_sound_layout.
    - apply (both_node_x_sound_XIStrncpy nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (both_node_x_sound_XPopFree nx0 AsanInit.LIMIT _ SINV _ AH AA SINV_frame SINV_agree FS0 VSEGS VSEGS_nx).
    - apply (x_sound_maxva BSEGS VSEGS VSEGS_nx BOTH nx0 AsanInit.LIMIT _ SINV _ FS0 both_wx both_in_hull both_hull_ok SINV_frame both_maxva_range both_maxva_code).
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
  Hypothesis Hbrk : valid_brk BSEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  Hypothesis Huid : valid_id uid.
  Hypothesis Hhw : valid_hwcap hw.
  #[local] Notation APC := Tgt_checksum_fuzzer_both.M.init_pc.
  #[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.

  #[local] Notation SINV := (SINV0 BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation E0a := (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn).
  #[local] Notation LIM := AsanInit.LIMIT.
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Variable IT0b : itab.
  Hypothesis IT0b_ok : itab_sound BSEGS IT0b.
  Variable HS_both : nat -> option acs.
  Variable startup_plan_both : plan.
  Variable startup_shape_both : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert_both :
    check BSEGS IT0b BOTH NX0 LIM RZK (XNS BSEGS BOTH NX0 LIM) XE0 XB0 HS_both KC0 BFUEL FUEL None (both_init RZK) startup_plan_both
    = COk startup_shape_both.

  (* the run reads ASEGS ++ VSEGS (Run.run_segments; VSEGS = the vDSO pair, which is not
     executable and reserves nothing: TopLevel.vdso_nonexec / run_segments_reserved) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  Variable HOLES : nat -> env -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0 E E' -> HOLES h E fs' = HOLES h E' fs'.
  Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
  Hypothesis HOLES_sound : holes_stmt BSEGS VSEGS BOTH LIM HS_both SINV argH HOLES fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AH2 := argH0_high2 BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
               nof sigm abt urnd kb efn sigdef Hlau.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

  Theorem both_startup :
    srealizes (BSEGS ++ VSEGS) (init_config (BSEGS ++ VSEGS) APC BPH sp brk0 mbase rdraw lim INP)
              (sd HOLES t_nil E0a fs startup_shape_both).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau IT0b IT0b_ok HS_both startup_plan_both startup_shape_both KC0 BFUEL FUEL
    startup_cert_both VSEGS VSEGS_nx VSEGS_res HOLES HOLES_agree HOLES_nil HOLES_sound. ltac2:(PinC.pin_clear [@sp;
    @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @lim;
    @Hlim; @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @IT0b; @IT0b_ok;
    @HS_both; @startup_plan_both; @startup_shape_both; @KC0; @BFUEL; @FUEL; @startup_cert_both; @VSEGS; @VSEGS_nx;
    @VSEGS_res; @HOLES; @HOLES_agree; @HOLES_nil; @HOLES_sound; @SINV; @AH; @AA; @SF; @SA; @AH2]).
    pose proof both_img_facts as IMG.
    rewrite (init_cfg_eq_run BSEGS BOTH BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net eq_refl
               nof sigm abt urnd lim kb efn sigdef VSEGS VSEGS_res).
    pose proof (init_cs_ok BSEGS BOTH BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net
                  IMG eq_refl Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw nof sigm abt urnd lim Hlim kb efn sigdef Hlaunch Hlau) as HC.
    pose proof (check_sound BSEGS VSEGS VSEGS_nx IT0b IT0b_ok BOTH NX0 (le_n NX0) LIM RZK HS_both (XNS BSEGS BOTH NX0 LIM) XE0 XB0
              both_wx both_in_hull both_hull_ok both_shadow_ok SINV argH AH AA SF SA
              HOLES HOLES_agree HOLES_nil fs KC0
              (AsanNodesMmB.node_sys_sound BSEGS VSEGS VSEGS_nx BOTH NX0 LIM SINV argH fs both_res_len both_hull_ok both_shadow_ok AH2 AA SF SA)
              (AsanNodesMmB.node_brk2_sound BSEGS VSEGS VSEGS_nx BOTH NX0 LIM SINV argH fs both_in_hull both_res_len both_hull_ok both_shadow_ok AH AH2 SF)
              (node_mmap2_sound_OBL BSEGS VSEGS VSEGS_nx BOTH NX0 LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AA SF SA)
              (node_mmapin_sound_OBL BSEGS VSEGS VSEGS_nx BOTH NX0 LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AA SF SA)
              (node_mprotect2_sound_OBL BSEGS VSEGS VSEGS_nx BOTH NX0 LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AA SF SA)
              (AsanNodesMmB.node_exit_sound BSEGS VSEGS VSEGS_nx BOTH LIM SINV argH fs)
              (both_node_x_sound_all sp rdraw brk0 argv envp fs Hsp Hva Hve uid hw Hfit mbase fs stdin APC gid groups net kb
                 nof sigm abt urnd efn sigdef Hlaunch Hlau SINV (fun E M H => H) SF NX0 (le_n NX0) SA VSEGS VSEGS_nx)
              (node_join_sound BSEGS VSEGS BOTH NX0 LIM SINV argH fs)
              (XNS_sound BSEGS VSEGS BOTH NX0 LIM SINV argH fs AA SA both_in_hull both_hull_ok both_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
              HOLES_sound FUEL BFUEL None startup_plan_both (both_init RZK) startup_shape_both startup_cert_both
              _ _ _ _ t_nil HC I eq_refl) as R.
    exact R.
  Qed.
End Startup.
End BothStartup.

Module BothStartupCert.
(* BothStartupCert: AS/AsanStartupStatesAndPlan.AsanStartupCert for the ASan+UBSan build, with StartupHSBoth727 in the
   place of StartupHSAsan727 *)
(* the start-up certificate (segment 0), for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit AsanRenum.
Import BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartup StartupPlanBoth StartupHSBoth727.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition BFUEL : nat := 400000.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges BSEGS startup_plan_both_ranges_0.
Lemma IT0_ok : itab_sound BSEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition startup_shape : shape := SHole 10.
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_cert0 :
  check BSEGS IT0 BOTH NX0 AsanInit.LIMIT 0 (XNS BSEGS BOTH NX0 AsanInit.LIMIT) XE0 XB0 (HS727A 0) KC0 BFUEL FUEL None (both_init 0) (plan727 0 startup_plan_both) = COk (startup_shape).
Proof. Time (vm_cert_refl constr:(COk (startup_shape))). Time Qed.
Lemma startup_cert1 :
  check BSEGS IT0 BOTH NX0 AsanInit.LIMIT 1 (XNS BSEGS BOTH NX0 AsanInit.LIMIT) XE0 XB0 (HS727A 1) KC0 BFUEL FUEL None (both_init 1) (plan727 1 startup_plan_both) = COk (startup_shape).
Proof. Time (vm_cert_refl constr:(COk (startup_shape))). Time Qed.
Lemma startup_cert : forall b : bool,
  check BSEGS IT0 BOTH NX0 AsanInit.LIMIT (rseq_z b) (XNS BSEGS BOTH NX0 AsanInit.LIMIT) XE0 XB0 (HS727A (rseq_z b)) KC0 BFUEL FUEL None (both_init (rseq_z b)) (plan727 (rseq_z b) startup_plan_both) = COk (startup_shape).
Proof. ltac1:(intros [|]; [exact startup_cert1 | exact startup_cert0]). Qed.
End BothStartupCert.
