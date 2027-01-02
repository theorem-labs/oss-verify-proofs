(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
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
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; its Require sentences load AS/AsanNodesMmA.v,
   AS/AsanNodesMmB.v and AS/AsanNodesWJoin.v of asan_agrees_alloc_forced_only in place of the files of the same paths in
   this library, which are deleted; each ASan library file has the code of the deleted file of the same path, apart from
   comments, line breaks and its Require sentences naming the ASan library's files of this group; its Require sentence
   loads asan_agrees_alloc_forced_only/Common/PropExec.v in place of a deleted copy of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 13 section lemmas; its
   Require sentence no longer loads the start-up states that no proof used; a duplicate definition deleted (one copy is
   moved to asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v). *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 2
   comments are reworded in the modules BothStartupCert2 (1), BothStartupCertB (1); a new comment says what the modules
   hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCert2.v,
   sha256 78c220c0e8a224b4cd17c3e7e75e9d9f2821361616487912351595fac5452b35;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupCertB.v,
   sha256 ebb573f0741da129809eedfb76cf9be60103c6592da00077e5f298b72cee39d6;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothBoot.v,
   sha256 99438980aadba019321a1e5c4ea508c4d8d27438b351e078153da6ab2672783f. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStepsAndStates.v, SHA-256
   9908c4140cc0686d9d50895f1301fc3a883932ff44d261e2246dd1cc24e93e38; without the part that only one build uses, which
   has a file of that build; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/AS/BothStartupStepsAndStates.v,
   SHA-256 9a343ab915c53a15b72b496481417b4a58ab1e46e5fb9f2de6a0b383f9a7c075; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them BothStartupStepsAndStates.<module>. What
   they hold:
   - the run from the program's entry to main in the ASan+UBSan build: BothBoot;
   - that the check accepts a part of the start-up plan in the ASan+UBSan build: BothStartupCert2, BothStartupCertB. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia NArith.NArith.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  BothAcctImages.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require Import
  BothPlanTable.
From Ltac2 Require Ltac2 Constr Std Control.
From LinuxProcessSemantics Require EquivalenceDefinition.Equivalence LinuxProcessSem.BvBase
  LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.StackLayout LinuxProcessSem.Fs
  LinuxProcessSem.State LinuxProcessSem.Monad LinuxProcessSem.Specs LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require
  AsanStartupStepsAndPlan AxSymExec3And3More AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas AsanInit
  AsanNodesLibEAnd5More ShapeAlg AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame BackingAlgebraAnd2More
  AxSymExec3Sound AsanSymbolicStepsAndStartupPlan AsanStartupSteps AsanNodesMmB.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  BothStartupStatesAndPlan StartupPlanAndStartupPlan2 StartupHSBoth727 BothStartupStates.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require
  Tgt_zlib_uncompress3_fuzzer_both.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general
  BothStartupStatesAndPlan_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  BothStartupStepsAndStates_data.

Module BothStartupCert2.
(* BothStartupCert2: AS/AsanStartupCert2 for the ASan+UBSan build, with StartupHSBoth727 in the place of
   StartupHSAsan727 *)
(* certificate 2 (the hand-off to the main body), for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit
  AsanNodesLibEAnd5More.AsanRenum.
Import BothStartupStatesAndPlan.BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartupStatesAndPlan.BothStartup StartupPlanAndStartupPlan2.StartupPlanBoth
  StartupPlanAndStartupPlan2.StartupPlan2Both
  BothStartupStatesAndPlan_general.BothStartupCert BothStartupStatesAndPlan.BothStartupCert StartupHSBoth727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition IT2 : itab := mk_itab_ranges BSEGS startup2_plan_both_ranges.
Lemma IT2_ok : itab_sound BSEGS IT2.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXS2 : nat := nx727 453.
Lemma NXS2_ge : (NX0 <= NXS2)%nat. Proof. vm_compute. lia. Qed.
Import BothStartupStepsAndStates_data.BothStartupCert2.
Definition startup2_shape (r : Z) : shape := shape727 r startup2_shape_r30.
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup2_cert0 :
  check BSEGS IT2 BOTH NXS2 AsanInit.LIMIT 0 (XNS BSEGS BOTH NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 0) KC0 BFUEL FUEL None (HS727D_0 0) (plan727 0 startup2_plan_both) = COk (startup2_shape 0).
Proof. Time (vm_cert_refl constr:(COk (startup2_shape 0))). Time Qed.
Lemma startup2_cert1 :
  check BSEGS IT2 BOTH NXS2 AsanInit.LIMIT 1 (XNS BSEGS BOTH NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 1) KC0 BFUEL FUEL None (HS727D_0 1) (plan727 1 startup2_plan_both) = COk (startup2_shape 1).
Proof. Time (vm_cert_refl constr:(COk (startup2_shape 1))). Time Qed.
Lemma startup2_cert : forall b : bool,
  check BSEGS IT2 BOTH NXS2 AsanInit.LIMIT (rseq_z b) (XNS BSEGS BOTH NXS2 AsanInit.LIMIT) XE0 XB0 (HS727_2 (rseq_z b)) KC0 BFUEL FUEL None (HS727D_0 (rseq_z b)) (plan727 (rseq_z b) startup2_plan_both) = COk (startup2_shape (rseq_z b)).
Proof. ltac1:(intros [|]; [exact startup2_cert1 | exact startup2_cert0]). Qed.
End BothStartupCert2.

Module BothStartupCertB.
(* BothStartupCertB: AS/AsanStartupCertB for the ASan+UBSan build, with StartupHSBoth727 in the place of
   StartupHSAsan727 *)
(* certificate B, for both rseq values (r = 0 / 1). *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA.
Import AxSymExec3And3More.AxSymExec3 AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanInit
  AsanNodesLibEAnd5More.AsanRenum.
Import BothStartupStatesAndPlan.BothPlanImages.
Import AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartupStatesAndPlan.BothStartup StartupPlanAndStartupPlan2.StartupPlanBoth
  BothStartupStatesAndPlan_general.BothStartupCert
  BothStartupStatesAndPlan.BothStartupCert StartupHSBoth727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition ITB : itab := mk_itab_ranges BSEGS startup_plan_both_ranges_A.
Lemma ITB_ok : itab_sound BSEGS ITB.
Proof. apply APS.mk_itab_ranges_sound. Qed.
Definition NXB : nat := nx727 207.
Lemma NXB_ge : (NX0 <= NXB)%nat. Proof. vm_compute. lia. Qed.
Definition startup_shapeB : shape := SHole 11.
Import Ltac2.Ltac2 Ltac2.Constr Ltac2.Std Ltac2.Control.
Ltac2 vm_cert_refl (rhs : constr) :=
  let g := Control.goal () in
  let r := constr:(@eq_refl cres $rhs) in
  Std.exact_no_check (Constr.Unsafe.make (Constr.Unsafe.Cast r Constr.Cast.vm g)).
Lemma startup_certB0 :
  check BSEGS ITB BOTH NXB AsanInit.LIMIT 0 (XNS BSEGS BOTH NXB AsanInit.LIMIT) XE0 XB0 (HS727B 0) KC0 BFUEL FUEL None (HS727A_10 0) (plan727 0 startup_plan_both_segA) = COk (startup_shapeB).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeB))). Time Qed.
Lemma startup_certB1 :
  check BSEGS ITB BOTH NXB AsanInit.LIMIT 1 (XNS BSEGS BOTH NXB AsanInit.LIMIT) XE0 XB0 (HS727B 1) KC0 BFUEL FUEL None (HS727A_10 1) (plan727 1 startup_plan_both_segA) = COk (startup_shapeB).
Proof. Time (vm_cert_refl constr:(COk (startup_shapeB))). Time Qed.
Lemma startup_certB : forall b : bool,
  check BSEGS ITB BOTH NXB AsanInit.LIMIT (rseq_z b) (XNS BSEGS BOTH NXB AsanInit.LIMIT) XE0 XB0 (HS727B (rseq_z b)) KC0 BFUEL FUEL None (HS727A_10 (rseq_z b)) (plan727 (rseq_z b) startup_plan_both_segA) = COk (startup_shapeB).
Proof. ltac1:(intros [|]; [exact startup_certB1 | exact startup_certB0]). Qed.
End BothStartupCertB.

Module BothBoot.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Monad LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import Tgt_zlib_uncompress3_fuzzer_both.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.PropExec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame.SpinAlg
  BackingAlgebraAnd2More.AgentLib AxSymExec3And3More.AsanAcct BothAcctImages
  AxSymExec3And3More.AxSymExec3 AxSymExec3Sound AsanSymbolicStepsAndStartupPlan.AxSymRun3 AsanPlanCore AsanPlan
  AsanStartupPlanAndTraceLemmas.AsanPlanSound AsanStartupStepsAndPlan.AsanPlanSound2 AsanInit
  AsanStartupStepsAndPlan.AsanNodesIface AsanStartupSteps.AsanNodesStartX AsanNodesLibEAnd5More.AsanRenum.
Import BothStartupStatesAndPlan.BothPlanImages.
Import AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA AsanNodesMmB.
Import BothStartupStatesAndPlan.SumsBothClose BothStartupStatesAndPlan.AsanNodesStartXBoth.
Import AsanStartupStepsAndPlan_general.AsanNodesWJoin AsanStartupStepsAndPlan.AsanNodesWJoin.
Import BothStartupStatesAndPlan_general.BothStartup
  BothStartupStatesAndPlan.BothStartup StartupPlanAndStartupPlan2.StartupPlanBoth
    BothStartupStatesAndPlan_general.BothStartupCert
  BothStartupStatesAndPlan.BothStartupCert BothStartupCertB
  BothStartupStates.BothStartupCertC BothStartupStates.BothStartupCertD StartupPlanAndStartupPlan2.StartupPlan2Both
  BothStartupCert2 StartupHSBoth727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).

Section Boot.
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
  #[local] Notation APC := Tgt_zlib_uncompress3_fuzzer_both.M.init_pc.
  #[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.

  #[local] Notation SINV := (SINV0 BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation E0a := (AsanInit.E0 sp rdraw brk0 mbase argv envp uid gid hw kb efn).
  #[local] Notation LIM := AsanInit.LIMIT.
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Variable H : env -> Fs.Fs -> TSet.
  Hypothesis H_agree : forall E E' fs', env_agree NX0 E E' -> H E fs' = H E' fs'.
  Hypothesis H_nil : forall E fs', H E fs' [].
  (* the run reads ASEGS ++ VSEGS (Run.run_segments; VSEGS = the vDSO pair) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  (* the main body takes the per-rseq hand-off states *)
  Hypothesis MAIN : holes_stmt BSEGS VSEGS BOTH LIM (HS727_2 RZK) SINV argH (fun _ => H) fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AH2 := argH0_high2 BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
               nof sigm abt urnd kb efn sigdef Hlau.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree BPH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

  Definition HH (h : nat) (E : env) (fs' : Fs.Fs) : TSet := H E fs'.
  Lemma HH_agree : forall h E E' fs', env_agree NX0 E E' -> HH h E fs' = HH h E' fs'.
  Proof using H H_agree. ltac2:(PinC.pin_clear [@H; @H_agree]). intros. unfold HH. apply H_agree. assumption. Qed.
  Lemma HH_nil : forall h E fs', HH h E fs' [].
  Proof using H H_nil. ltac2:(PinC.pin_clear [@H; @H_nil]). intros. unfold HH. apply H_nil. Qed.

  Lemma sd_allH : forall E fs' s, holes_only s = true -> t_eq (sd HH t_nil E fs' s) (H E fs').
  Proof using H H_nil. ltac2:(PinC.pin_clear [@H; @H_nil]).
    assert (ID : forall X Y Z : TSet, Z [] -> t_eq X Z -> t_eq Y Z -> t_eq (t_alt2 X Y) Z).
    { intros X Y Z HZ HX HY tr. unfold t_alt2. specialize (HX tr). specialize (HY tr). tauto. }
    intros E fs' s. induction s as [| |fd ps s IH|a IHa b IHb|e mid a IHa b IHb|h|]; cbn [holes_only sd]; intros Hs; try discriminate.
    - apply andb_prop in Hs as [Ha Hb]. apply ID; [apply H_nil | exact (IHa Ha) | exact (IHb Hb)].
    - apply andb_prop in Hs as [Ha Hb]. destruct (_ <=? _); [exact (IHa Ha) | exact (IHb Hb)].
    - unfold HH. apply t_eq_refl.
  Qed.

  Section Seg.
    Variable nx : nat.
    Hypothesis Hnx : (NX0 <= nx)%nat.
    Lemma env_agree_nx : forall E E', env_agree nx E E' -> env_agree NX0 E E'.
    Proof using nx Hnx. ltac2:(PinC.pin_clear [@nx; @Hnx]). intros E E' [Hag Hb]. split; [|exact Hb]. intros n Hn. apply
      Hag. lia. Qed.
    Let AAn : forall E E' (a : word), env_agree nx E E' -> argH E a = argH E' a :=
      fun E E' a Hag => AA E E' a (env_agree_nx E E' Hag).
    Let SAn : forall E E' M, env_agree nx E E' -> SINV E M -> SINV E' M :=
      fun E E' M Hag => SA E E' M (env_agree_nx E E' Hag).

    Lemma seg_sound : forall (IT : itab) (IT_ok : itab_sound BSEGS IT) (HSn : nat -> option acs) (FUEL BFUEL KC : nat)
                             (p : plan) (start : acs) (shp : shape),
      holes_stmt BSEGS VSEGS BOTH LIM HSn SINV argH HH fs ->
      check BSEGS IT BOTH nx LIM RZK (XNS BSEGS BOTH nx LIM) XE0 XB0 HSn KC BFUEL FUEL None start p = COk shp ->
      holes_only shp = true ->
      forall E R FULL model, cs_ok BSEGS BOTH LIM SINV argH fs E start R FULL model ->
        srealizes (BSEGS ++ VSEGS) (cfg_of (BSEGS ++ VSEGS) R (pc start) FULL model) (H E (m_fs model)).
    Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
      Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx nx Hnx. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
      @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva;
      @Hve; @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @nx; @Hnx; @AH; @AAn; @SF; @SAn; @AH2]).
      intros IT IT_ok HSn FUEL BFUEL KC p start shp HSOUND CERT Hshp E R FULL model HC.
      pose proof (check_sound BSEGS VSEGS VSEGS_nx IT IT_ok BOTH nx Hnx LIM RZK HSn (XNS BSEGS BOTH nx LIM) XE0 XB0
                both_wx both_in_hull both_hull_ok both_shadow_ok SINV argH AH AAn SF SAn
                HH (fun h E1 E2 fs' Hag => HH_agree h E1 E2 fs' (env_agree_nx E1 E2 Hag)) HH_nil fs KC
                (AsanNodesMmB.node_sys_sound BSEGS VSEGS VSEGS_nx BOTH nx LIM SINV argH fs both_res_len both_hull_ok both_shadow_ok AH2 AAn SF SAn)
                (AsanNodesMmB.node_brk2_sound BSEGS VSEGS VSEGS_nx BOTH nx LIM SINV argH fs both_in_hull both_res_len both_hull_ok both_shadow_ok AH AH2 SF)
                (node_mmap2_sound_OBL BSEGS VSEGS VSEGS_nx BOTH nx LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AAn SF SAn)
                (node_mmapin_sound_OBL BSEGS VSEGS VSEGS_nx BOTH nx LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AAn SF SAn)
                (node_mprotect2_sound_OBL BSEGS VSEGS VSEGS_nx BOTH nx LIM SINV argH fs both_in_hull both_res_len both_res_hull both_hull_ok both_shadow_ok both_hull_cov AH AH2 AAn SF SAn)
                (AsanNodesMmB.node_exit_sound BSEGS VSEGS VSEGS_nx BOTH LIM SINV argH fs)
                (both_node_x_sound_all sp rdraw brk0 argv envp fs Hsp Hva Hve uid hw Hfit mbase fs stdin APC gid groups net kb
                   nof sigm abt urnd efn sigdef Hlaunch Hlau SINV (fun E M HH0 => HH0) SF nx Hnx SAn VSEGS VSEGS_nx)
                (node_join_sound BSEGS VSEGS BOTH nx LIM SINV argH fs)
                (XNS_sound BSEGS VSEGS BOTH nx LIM SINV argH fs AAn SAn both_in_hull both_hull_ok both_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
                HSOUND FUEL BFUEL None p start shp CERT
                E R FULL model t_nil HC I eq_refl) as R0.
      eapply srz_conseq; [exact R0 | apply sd_allH; exact Hshp].
    Qed.

    Lemma seg_holes : forall (HSp : nat -> option acs) (h0 : nat) (start : acs),
      (forall h ch, HSp h = Some ch -> h = h0 /\ ch = start) ->
      (forall E R FULL model, cs_ok BSEGS BOTH LIM SINV argH fs E start R FULL model ->
         srealizes (BSEGS ++ VSEGS) (cfg_of (BSEGS ++ VSEGS) R (pc start) FULL model) (H E (m_fs model))) ->
      holes_stmt BSEGS VSEGS BOTH LIM HSp SINV argH HH fs.
    Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef H VSEGS.
      ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net;
      @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @H; @VSEGS]).
      intros HSp h0 start Hone Hseg h ch Hh E R FULL model HC. destruct (Hone h ch Hh) as [-> ->]. unfold HH. exact (Hseg E R FULL model HC).
    Qed.
  End Seg.

  (* a one-entry hand-off table *)
  Lemma one_entry : forall (h0 : nat) (st : acs) h ch,
    (if Nat.eqb h h0 then Some st else None) = Some ch -> h = h0 /\ ch = st.
  Proof using . ltac2:(PinC.pin_clear []). intros h0 st h ch Hh. destruct (Nat.eqb_spec h h0) as [->|]; [injection Hh as
    <-; split; reflexivity | discriminate Hh]. Qed.

  Lemma S2_sound : holes_stmt BSEGS VSEGS BOTH LIM (HS727D RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727D RZK) 0%nat (HS727D_0 RZK)); [intros h ch Hh; exact (one_entry 0 _ h ch Hh)|].
    apply (seg_sound NXS2 NXS2_ge IT2 IT2_ok (HS727_2 RZK) FUEL BFUEL KC0 (plan727 RZK startup2_plan_both) (HS727D_0 RZK) (startup2_shape RZK));
      [| exact (startup2_cert (kb_rseq kb)) | destruct (kb_rseq kb); vm_compute; reflexivity].
    intros h ch Hh E R FULL model HC. unfold HH. exact (MAIN h ch Hh E R FULL model HC).
  Qed.
  Lemma D_sound : holes_stmt BSEGS VSEGS BOTH LIM (HS727C RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727C RZK) 12%nat (HS727C_12 RZK)); [intros h ch Hh; exact (one_entry 12 _ h ch Hh)|].
    apply (seg_sound NXD NXD_ge ITD ITD_ok (HS727D RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_both_segC) (HS727C_12 RZK) startup_shapeD);
      [exact S2_sound | exact (startup_certD (kb_rseq kb)) | reflexivity].
  Qed.
  Lemma C_sound : holes_stmt BSEGS VSEGS BOTH LIM (HS727B RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727B RZK) 11%nat (HS727B_11 RZK)); [intros h ch Hh; exact (one_entry 11 _ h ch Hh)|].
    apply (seg_sound NXC NXC_ge ITC ITC_ok (HS727C RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_both_segB) (HS727B_11 RZK) (startup_shapeC RZK));
      [exact D_sound | exact (startup_certC (kb_rseq kb)) | destruct (kb_rseq kb); vm_compute; reflexivity].
  Qed.
  Lemma B_sound : holes_stmt BSEGS VSEGS BOTH LIM (HS727A RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727A RZK) 10%nat (HS727A_10 RZK)); [intros h ch Hh; exact (one_entry 10 _ h ch Hh)|].
    apply (seg_sound NXB NXB_ge ITB ITB_ok (HS727B RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_both_segA) (HS727A_10 RZK) startup_shapeB);
      [exact C_sound | exact (startup_certB (kb_rseq kb)) | reflexivity].
  Qed.

  Theorem both_boot_shape :
    srealizes (BSEGS ++ VSEGS) (init_config (BSEGS ++ VSEGS) APC BPH sp brk0 mbase rdraw lim INP) (sd HH t_nil E0a fs startup_shape).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx VSEGS_res MAIN. ltac2:(PinC.pin_clear
    [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd;
    @lim; @Hlim; @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @H; @H_agree;
    @H_nil; @VSEGS; @VSEGS_nx; @VSEGS_res; @MAIN]).
    exact (both_startup sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef
             Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau
             IT0 IT0_ok (HS727A RZK) (plan727 RZK startup_plan_both) startup_shape KC0 BFUEL FUEL (startup_cert (kb_rseq kb)) VSEGS VSEGS_nx VSEGS_res
             HH HH_agree HH_nil B_sound).
  Qed.

  Theorem both_boot :
    srealizes (BSEGS ++ VSEGS) (init_config (BSEGS ++ VSEGS) APC BPH sp brk0 mbase rdraw lim INP) (H E0a fs).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx VSEGS_res MAIN. ltac2:(PinC.pin_clear
    [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd;
    @lim; @Hlim; @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @H; @H_agree;
    @H_nil; @VSEGS; @VSEGS_nx; @VSEGS_res; @MAIN]). eapply srz_conseq; [exact both_boot_shape | apply sd_allH;
    reflexivity]. Qed.
End Boot.
End BothBoot.
