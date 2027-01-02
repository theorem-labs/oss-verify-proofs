(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads Common/PropExec.v in place of a deleted copy
   of the same code (the sentence is split, its names in the same order); lia's entry points first run ZArithSel's
   hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused section variables
   on 13 section lemmas; its Require sentence no longer loads the start-up states that no proof used; a duplicate
   definition deleted (one copy is moved to asan_agrees_alloc_forced_only/AS/AsanNodesWJoin.v); the Require of
   AsanNodesIface removed, as another of its Requires already loads it (the Import of AsanNodesIface kept). *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanBoot.v, SHA-256
   5e765170bd9bf0994ed9fca0ad45ac53cb9822fde4394725dbcae7f8bacba6ce; without the part that only one build uses, which
   has a file of that build; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanBoot.v, SHA-256
   052b9cd50941a3125ddcd22b693f5726086ba44292b1ac9229ecf775c6ad1320; with the module paths of this target. *)
(* AS/AsanBoot: the code before main in the ASan build. [asan_boot] joins the five start-up certificates
   (AsanStartupCert, AsanStartupCertB, AsanStartupCertC, AsanStartupCertD and AsanStartupCert2): a run
   from the process's start realizes what main's body realizes from the last hand-off states (hypothesis MAIN) *)
(* Section Boot takes VSEGS, segments that are not executable (VSEGS_nx) and reserve nothing (VSEGS_res): asan_boot and
   asan_boot_shape are over the run's list ASEGS ++ VSEGS, and the node lemmas take VSEGS as the tail of that list *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require Import
  AsanPlanTable.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.World Require Import Tgt_zlib_uncompress3_fuzzer_asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require ShapeAlg
  AsanTraceLemmasAndSymbolicSteps_SpinLoopsAndLazyFrame BackingAlgebraAnd2More AxSymExec3And3More AsanAcctImages
  AxSymExec3Sound AsanSymbolicStepsAndStartupPlan AsanPlanCore AsanPlan AsanStartupPlanAndTraceLemmas
  AsanStartupStepsAndPlan AsanStartupStatesAndPlan AsanInit AsanNodesMmB AsanStartupSteps StartupPlanAndStartupPlan2
  AsanStartupCertB AsanStartupCertC AsanStartupCertD AsanStartupCert2 AsanNodesLibEAnd5More StartupHSAsan727.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStartupStepsAndPlan_general
  BothStartupStatesAndPlan_general.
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
  AsanStartupStatesAndPlan.AsanPlanImages
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanInit
  AsanStartupStepsAndPlan.AsanNodesIface
  AsanStartupStepsAndPlan_general.AsanNodesMmA AsanStartupStepsAndPlan.AsanNodesMmA
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanNodesMmB
  AsanStartupStatesAndPlan.SumsAsanClose
  AsanStartupSteps.AsanNodesStartX
  AsanStartupStatesAndPlan.AsanNodesStartXAsan
  AsanStartupStepsAndPlan_general.AsanNodesWJoin AsanStartupStepsAndPlan.AsanNodesWJoin
  BothStartupStatesAndPlan_general.BothStartup AsanStartupStatesAndPlan.AsanStartup
  StartupPlanAndStartupPlan2.StartupPlanAsan
  BothStartupStatesAndPlan_general.BothStartupCert AsanStartupStatesAndPlan.AsanStartupCert
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupCertB
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupCertC
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupCertD
  StartupPlanAndStartupPlan2.StartupPlan2Asan
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanStartupCert2
  AsanNodesLibEAnd5More.AsanRenum
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.StartupHSAsan727.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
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

  Variable H : env -> Fs.Fs -> TSet.
  Hypothesis H_agree : forall E E' fs', env_agree NX0 E E' -> H E fs' = H E' fs'.
  Hypothesis H_nil : forall E fs', H E fs' [].
  (* the run reads ASEGS ++ VSEGS (Run.run_segments; VSEGS = the vDSO pair) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.
  Hypothesis VSEGS_res : segments_reserved VSEGS = [].
  (* the main body takes the per-rseq hand-off states *)
  Hypothesis MAIN : holes_stmt ASEGS VSEGS ASAN LIM (HS727_2 RZK) SINV argH (fun _ => H) fs.

  Let AH := argH0_high APC sp rdraw argv envp Hsp Hva kb efn.
  Let AH2 := argH0_high2 APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
               nof sigm abt urnd kb efn sigdef Hlau.
  Let AA := argH0_agree sp rdraw argv envp kb efn.
  Let SF := SINV0_frame APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Let SA := SINV0_agree APH APC sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.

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

    Lemma seg_sound : forall (IT : itab) (IT_ok : itab_sound ASEGS IT) (HSn : nat -> option acs) (FUEL BFUEL KC : nat)
                             (p : plan) (start : acs) (shp : shape),
      holes_stmt ASEGS VSEGS ASAN LIM HSn SINV argH HH fs ->
      check ASEGS IT ASAN nx LIM RZK (XNS ASEGS ASAN nx LIM) XE0 XB0 HSn KC BFUEL FUEL None start p = COk shp ->
      holes_only shp = true ->
      forall E R FULL model, cs_ok ASEGS ASAN LIM SINV argH fs E start R FULL model ->
        srealizes (ASEGS ++ VSEGS) (cfg_of (ASEGS ++ VSEGS) R (pc start) FULL model) (H E (m_fs model)).
    Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
      Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx nx Hnx. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
      @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva;
      @Hve; @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @nx; @Hnx; @AH; @AAn; @SF; @SAn; @AH2]).
      intros IT IT_ok HSn FUEL BFUEL KC p start shp HSOUND CERT Hshp E R FULL model HC.
      pose proof (check_sound ASEGS VSEGS VSEGS_nx IT IT_ok ASAN nx Hnx LIM RZK HSn (XNS ASEGS ASAN nx LIM) XE0 XB0
                asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AAn SF SAn
                HH (fun h E1 E2 fs' Hag => HH_agree h E1 E2 fs' (env_agree_nx E1 E2 Hag)) HH_nil fs KC
                (AsanNodesMmB.node_sys_sound ASEGS VSEGS VSEGS_nx ASAN nx LIM SINV argH fs asan_res_len asan_hull_ok asan_shadow_ok AH2 AAn SF SAn)
                (AsanNodesMmB.node_brk2_sound ASEGS VSEGS VSEGS_nx ASAN nx LIM SINV argH fs asan_in_hull asan_res_len asan_hull_ok asan_shadow_ok AH AH2 SF)
                (node_mmap2_sound_OBL ASEGS VSEGS VSEGS_nx ASAN nx LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (node_mmapin_sound_OBL ASEGS VSEGS VSEGS_nx ASAN nx LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (node_mprotect2_sound_OBL ASEGS VSEGS VSEGS_nx ASAN nx LIM SINV argH fs asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (AsanNodesMmB.node_exit_sound ASEGS VSEGS VSEGS_nx ASAN LIM SINV argH fs)
                (asan_node_x_sound_all sp rdraw brk0 argv envp fs Hsp Hva Hve uid hw Hfit mbase fs stdin APC gid groups net kb
                   nof sigm abt urnd efn sigdef Hlaunch Hlau SINV (fun E M HH0 => HH0) SF nx Hnx SAn VSEGS VSEGS_nx)
                (node_join_sound ASEGS VSEGS ASAN nx LIM SINV argH fs)
                (XNS_sound ASEGS VSEGS ASAN nx LIM SINV argH fs AAn SAn asan_in_hull asan_hull_ok asan_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
                HSOUND FUEL BFUEL None p start shp CERT
                E R FULL model t_nil HC I eq_refl) as R0.
      eapply srz_conseq; [exact R0 | apply sd_allH; exact Hshp].
    Qed.

    Lemma seg_holes : forall (HSp : nat -> option acs) (h0 : nat) (start : acs),
      (forall h ch, HSp h = Some ch -> h = h0 /\ ch = start) ->
      (forall E R FULL model, cs_ok ASEGS ASAN LIM SINV argH fs E start R FULL model ->
         srealizes (ASEGS ++ VSEGS) (cfg_of (ASEGS ++ VSEGS) R (pc start) FULL model) (H E (m_fs model))) ->
      holes_stmt ASEGS VSEGS ASAN LIM HSp SINV argH HH fs.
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

  Lemma S2_sound : holes_stmt ASEGS VSEGS ASAN LIM (HS727D RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727D RZK) 0%nat (HS727D_0 RZK)); [intros h ch Hh; exact (one_entry 0 _ h ch Hh)|].
    apply (seg_sound NXS2 NXS2_ge IT2 IT2_ok (HS727_2 RZK) FUEL BFUEL KC0 (plan727 RZK startup2_plan) (HS727D_0 RZK) (startup2_shape RZK));
      [| exact (startup2_cert (kb_rseq kb)) | destruct (kb_rseq kb); vm_compute; reflexivity].
    intros h ch Hh E R FULL model HC. unfold HH. exact (MAIN h ch Hh E R FULL model HC).
  Qed.
  Lemma D_sound : holes_stmt ASEGS VSEGS ASAN LIM (HS727C RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727C RZK) 12%nat (HS727C_12 RZK)); [intros h ch Hh; exact (one_entry 12 _ h ch Hh)|].
    apply (seg_sound NXD NXD_ge ITD ITD_ok (HS727D RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_segC) (HS727C_12 RZK) startup_shapeD);
      [exact S2_sound | exact (startup_certD (kb_rseq kb)) | reflexivity].
  Qed.
  Lemma C_sound : holes_stmt ASEGS VSEGS ASAN LIM (HS727B RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727B RZK) 11%nat (HS727B_11 RZK)); [intros h ch Hh; exact (one_entry 11 _ h ch Hh)|].
    apply (seg_sound NXC NXC_ge ITC ITC_ok (HS727C RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_segB) (HS727B_11 RZK) (startup_shapeC RZK));
      [exact D_sound | exact (startup_certC (kb_rseq kb)) | destruct (kb_rseq kb); vm_compute; reflexivity].
  Qed.
  Lemma B_sound : holes_stmt ASEGS VSEGS ASAN LIM (HS727A RZK) SINV argH HH fs.
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef Hsp Hva Hve
    Hfit Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx MAIN. ltac2:(PinC.pin_clear [@sp; @rdraw; @brk0; @mbase; @argv;
    @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd; @kb; @efn; @sigdef; @Hsp; @Hva; @Hve;
    @Hfit; @Hlaunch; @Hlau; @H; @H_agree; @H_nil; @VSEGS; @VSEGS_nx; @MAIN]).
    apply (seg_holes (HS727A RZK) 10%nat (HS727A_10 RZK)); [intros h ch Hh; exact (one_entry 10 _ h ch Hh)|].
    apply (seg_sound NXB NXB_ge ITB ITB_ok (HS727B RZK) FUEL BFUEL KC0 (plan727 RZK startup_plan_segA) (HS727A_10 RZK) startup_shapeB);
      [exact C_sound | exact (startup_certB (kb_rseq kb)) | reflexivity].
  Qed.

  Theorem asan_boot_shape :
    srealizes (ASEGS ++ VSEGS) (init_config (ASEGS ++ VSEGS) APC APH sp brk0 mbase rdraw lim INP) (sd HH t_nil E0a fs startup_shape).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx VSEGS_res MAIN. ltac2:(PinC.pin_clear
    [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd;
    @lim; @Hlim; @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @H; @H_agree;
    @H_nil; @VSEGS; @VSEGS_nx; @VSEGS_res; @MAIN]).
    exact (asan_startup sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef
             Hsp Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau
             IT0 IT0_ok (HS727A RZK) (plan727 RZK startup_plan) startup_shape KC0 BFUEL FUEL (startup_cert (kb_rseq kb)) VSEGS VSEGS_nx VSEGS_res
             HH HH_agree HH_nil B_sound).
  Qed.

  Theorem asan_boot :
    srealizes (ASEGS ++ VSEGS) (init_config (ASEGS ++ VSEGS) APC APH sp brk0 mbase rdraw lim INP) (H E0a fs).
  Proof using sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd lim Hlim kb efn sigdef Hsp
    Hbrk Hmb Hva Hve Hfit Huid Hhw Hlaunch Hlau H H_agree H_nil VSEGS VSEGS_nx VSEGS_res MAIN. ltac2:(PinC.pin_clear
    [@sp; @rdraw; @brk0; @mbase; @argv; @envp; @fs; @stdin; @uid; @gid; @hw; @groups; @net; @nof; @sigm; @abt; @urnd;
    @lim; @Hlim; @kb; @efn; @sigdef; @Hsp; @Hbrk; @Hmb; @Hva; @Hve; @Hfit; @Huid; @Hhw; @Hlaunch; @Hlau; @H; @H_agree;
    @H_nil; @VSEGS; @VSEGS_nx; @VSEGS_res; @MAIN]). eapply srz_conseq; [exact asan_boot_shape | apply sd_allH;
    reflexivity]. Qed.
End Boot.
