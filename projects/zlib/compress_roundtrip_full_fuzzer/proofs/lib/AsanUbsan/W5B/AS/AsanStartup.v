(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): AS/AsanStartup.v, from W5A md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
Local Instance asanreflect_fx : Core.PropExec.FPState := Core.PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.SpinAlg
  Asan.AS.AgentLib Asan.AS.AsanAcct Asan.AS.AxSymExec3 Asan.AS.AxSymExec3Sound Asan.AS.AxSymRun3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore
  AsanUbsan.W5B.AS.AsanPlan AsanUbsan.W5B.AS.AsanPlanSound AsanUbsan.W5B.AS.AsanPlanSound2 AsanUbsan.W5B.AS.AsanInit
  AsanUbsan.W5B.AS.AsanNodesIface AsanUbsan.W5B.AS.AsanNodesMmA AsanUbsan.W5B.AS.AsanNodesMmB
  AsanUbsan.W5B.AS.AsanNodesStartX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanAcctImages
  AsanUbsan.W5B.AS.AsanPlanImages AsanUbsan.W5B.AS.AsanTablesA AsanUbsan.W5B.AS.SumsAsanClose
  AsanUbsan.W5B.AS.AsanNodesStartXAsan AsanUbsan.W5B.AS.AsanSmearA AsanUbsan.W5B.AS.AsanHeapSortA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanTailLift.   (*
  VT port *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Definition XN0 (id : nat) (args : list expr) (cs : acs) : option acs := None.
Definition XE0 (id : nat) (args : list expr) (cs : acs) : option (Z * list spiece * acs) := None.
Definition XB0 (id : nat) (args : list expr) (cs : acs) : option (acs * acs) := None.

Lemma XN0_sound : forall SEGS VT A nx0 LIMIT SINV argH FS0, ext_stmt SEGS VT A nx0 LIMIT XN0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs cs' E R FULL model T _ _ H. discriminate H. Qed.
Lemma XE0_sound : forall SEGS VT A nx0 LIMIT SINV argH FS0, emit_stmt SEGS VT A nx0 LIMIT XE0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs fd ps cs' E R FULL model T _ H _. discriminate H. Qed.
Lemma XB0_sound : forall SEGS VT A nx0 LIMIT SINV argH FS0, ext2_stmt SEGS VT A nx0 LIMIT XB0 SINV argH FS0.
Proof. intros ? ? ? ? ? ? ? ?. intros id args cs csa csb E R FULL model TA TB _ H. discriminate H. Qed.

Section XAll.
  (*          (               )             the launch of the 7706 AsanInit (lps         ) *)
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable FS0 : Fs.Fs.
  Variable VT : list Segment.   (*                      the run's tail (the vDSO pair) *)
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINV0 ASAN_A APH sp brk0 mbase inp draw E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp inp draw E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Hypothesis SINV_agree : forall E E' M, env_agree NX0 E E' -> SINV E M -> SINV E' M.

  Theorem asan_node_x_sound_all : forall x, x_stmt ASEGS VT ASAN_A NX0 AsanInit.LIMIT SINV (argH0 sp inp draw) FS0 x.
  Proof using sp brk0 mbase inp draw FS0 VT VT_nx Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame SINV_agree.
    assert (AH : forall E (a : word), argH0 sp inp draw E a = true -> CEIL <= bv_unsigned a)
      by (intros E a; eapply argH0_high; eassumption).
    assert (AA : forall E E' (a : word), env_agree NX0 E E' -> argH0 sp inp draw E a = argH0 sp inp draw E' a)
      by (intros; reflexivity).
    intros [ | | | | | | | | | | | ].
    - exact (asan_node_x_sound_XIMemset VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XIMemcpy VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XMemset VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XMemcpy VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XMemIsZero VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (node_x_sound_XEnvScan_asan_gen sp brk0 mbase inp draw FS0 VT VT_nx Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame NX0 (le_n NX0)).
    - exact (node_x_sound_XPnScan_asan_gen sp brk0 mbase inp draw FS0 VT VT_nx Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame NX0 (le_n NX0) SINV_agree).
    - apply x_sound_layout.
    - exact (asan_node_x_sound_XIStrncpy VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XPopFree VT VT_nx NX0 AsanInit.LIMIT SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (asan_node_x_sound_XSniff VT VT_nx NX0 AsanInit.LIMIT SINV _ FS0 asan_wx asan_in_hull asan_hull_ok AH SINV_frame).
    - eapply asan_node_x_sound_XHeapSort; eassumption.
  Qed.
End XAll.

Section Startup.
  (*                      the 7706 launch; the certificate is checked from asan_a_init at the run's CONFIG_RSEQ *)
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable lim : Z.
  Hypothesis Hlim : AsanInit.LIMIT <= lim.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id (in_uid inp).

  #[local] Notation SINV := (SINV0 ASAN_A APH sp brk0 mbase inp draw).
  #[local] Notation argH := (argH0 sp inp draw).
  #[local] Notation E0a := (E0 ASAN_A APH sp brk0 mbase inp draw).
  #[local] Notation LIM := AsanInit.LIMIT.
  #[local] Notation V := (vdso_segments (in_kernel inp) sp mbase).   (*           the run's vDSO pair *)

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.

  Variable HS_asan : nat -> option acs.
  Variable startup_plan : plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert :
    check ASEGS IT0 ASAN_A NX0 LIM XN0 XE0 XB0 HS_asan KC0 BFUEL FUEL None (asan_a_init (kb_rseq (in_kernel inp))) startup_plan = COk startup_shape.
  Hypothesis startup_tidok : tidok false false startup_plan = true.

  Variable HOLES : nat -> env -> option word -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' ot fs', env_agree NX0 E E' -> HOLES h E ot fs' = HOLES h E' ot fs'.
  Hypothesis HOLES_nil : forall h E ot fs', HOLES h E ot fs' [].
  Hypothesis HOLES_union : forall h E fs', t_eq (HOLES h E None fs') (fun tr => exists t, tid_ok t /\ HOLES h E (Some t) fs' tr).
  Hypothesis HOLES_sound : holes_stmt ASEGS V ASAN_A NX0 LIM HS_asan SINV argH HOLES (in_fs inp).
  (*                     (Route W step 3c, R8): the start-up over the RUN's list (image ++ the vDSO pair, the run's
     ROM): the checker and the facts stay over ASEGS, the derivation is over ASEGS ++ V (AsanTailLift). *)
  Theorem asan_startup :
    srealizes (run_segments ASEGS inp sp mbase)
      (init_config (run_segments ASEGS inp sp mbase) Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp)
      (sd HOLES t_nil E0a None (in_fs inp) startup_shape).
  Proof using sp brk0 mbase inp draw lim Hlim Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid IT0 IT0_ok HS_asan startup_plan startup_shape KC0 BFUEL FUEL startup_cert startup_tidok HOLES HOLES_agree HOLES_nil HOLES_union HOLES_sound.
    pose proof asan_img_facts as IMG.
    rewrite (init_config_run_tl ASEGS Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp).
    rewrite (init_cfg_eq ASEGS ASAN_A APH sp brk0 mbase inp draw lim Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc eq_refl).
    pose proof (init_cs_ok ASEGS ASAN_A APH sp brk0 mbase inp draw IMG Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid lim Hlim) as HC.
    assert (AH : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a)
      by (intros E a; eapply argH0_high; eassumption).
    assert (AA : forall E E' (a : word), env_agree NX0 E E' -> argH E a = argH E' a) by (intros; reflexivity).
    pose proof (SINV0_frame ASAN_A APH sp brk0 mbase inp draw) as SF.
    pose proof (SINV0_agree ASAN_A APH sp brk0 mbase inp draw) as SA.
    exact (check_sound (SMF := MkStartModel _ tt) ASEGS V (vdso_nx_tl _ _ _) IT0 IT0_ok ASAN_A NX0 LIM HS_asan XN0 XE0 XB0
              asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AA SF SA
              HOLES HOLES_agree HOLES_nil HOLES_union (in_fs inp) KC0
              (AsanNodesMmB.node_sys_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_res_len asan_hull_ok asan_shadow_ok AA SF SA)
              (AsanNodesMmB.node_settid_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) AA SA)
              (AsanNodesMmB.node_brk2_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_hull asan_hull_ok asan_shadow_ok AH SF)
              (AsanNodesMmB.node_brk2s_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_hull asan_hull_ok asan_shadow_ok AH SF)
              (node_mmap2_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover)
              (node_mmapin_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover)
              (node_mprotect2_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover
                 (fun E cs R FULL model HC' => co_vdso _ _ _ _ _ _ _ _ _ _ _ _ HC'))
              (AsanNodesMmB.node_exit_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp))
              (asan_node_x_sound_all sp brk0 mbase inp draw (in_fs inp) V (vdso_nx_tl _ _ _) Hsp Hva Hve LOK SINV (fun E M H => H) SF SA)
              (node_join_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp))
              (XN0_sound _ _ _ _ _ _ _ _) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
              (holes_stmtF_of _ _ _ _ _ _ _ _ _ _ HOLES_sound) FUEL BFUEL None startup_plan (asan_a_init (kb_rseq (in_kernel inp)))
              startup_shape startup_cert
              false startup_tidok _ _ _ _ t_nil HC I eq_refl eq_refl (fun Hf => match Bool.diff_false_true Hf with end)).
  Qed.

  (*                     (CALL B, the tid frame): the same start-up with the holes in the FRAME form, at the start
     model = the initial config's model: a hole also learns that its model's non-memory parts are the initial
     model's (cwd, channel reader, fds, fs; the tid aside) and that the tid is set. *)
  Theorem asan_startupF :
    holes_stmtF (SMF := MkStartModel (cfg_model (init_config ASEGS Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp)) tt)
      ASEGS V ASAN_A NX0 LIM HS_asan SINV argH HOLES (in_fs inp) ->
    srealizes (run_segments ASEGS inp sp mbase)
      (init_config (run_segments ASEGS inp sp mbase) Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp)
      (sd HOLES t_nil E0a None (in_fs inp) startup_shape).
  Proof.
    intros HOLES_soundF.
    pose proof asan_img_facts as IMG.
    pose proof (f_equal cfg_model (init_cfg_eq ASEGS ASAN_A APH sp brk0 mbase inp draw lim Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc eq_refl)) as HM0.
    rewrite (init_config_run_tl ASEGS Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp).
    rewrite (init_cfg_eq ASEGS ASAN_A APH sp brk0 mbase inp draw lim Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc eq_refl).
    pose proof (init_cs_ok ASEGS ASAN_A APH sp brk0 mbase inp draw IMG Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid lim Hlim) as HC.
    assert (AH : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a)
      by (intros E a; eapply argH0_high; eassumption).
    assert (AA : forall E E' (a : word), env_agree NX0 E E' -> argH E a = argH E' a) by (intros; reflexivity).
    pose proof (SINV0_frame ASAN_A APH sp brk0 mbase inp draw) as SF.
    pose proof (SINV0_agree ASAN_A APH sp brk0 mbase inp draw) as SA.
    exact (check_sound (SMF := MkStartModel (cfg_model (init_config ASEGS Tgt_compress_roundtrip_full_fuzzer_both.M.init_pc APH sp brk0 mbase draw lim inp)) tt)
              ASEGS V (vdso_nx_tl _ _ _) IT0 IT0_ok ASAN_A NX0 LIM HS_asan XN0 XE0 XB0
              asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AA SF SA
              HOLES HOLES_agree HOLES_nil HOLES_union (in_fs inp) KC0
              (AsanNodesMmB.node_sys_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_res_len asan_hull_ok asan_shadow_ok AA SF SA)
              (AsanNodesMmB.node_settid_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) AA SA)
              (AsanNodesMmB.node_brk2_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_hull asan_hull_ok asan_shadow_ok AH SF)
              (AsanNodesMmB.node_brk2s_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_hull asan_hull_ok asan_shadow_ok AH SF)
              (node_mmap2_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover)
              (node_mmapin_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover)
              (node_mprotect2_sound_OBL ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp) asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok AH AA SF SA asan_hull_cover
                 (fun E cs R FULL model HC' => co_vdso _ _ _ _ _ _ _ _ _ _ _ _ HC'))
              (AsanNodesMmB.node_exit_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp))
              (asan_node_x_sound_all sp brk0 mbase inp draw (in_fs inp) V (vdso_nx_tl _ _ _) Hsp Hva Hve LOK SINV (fun E M H => H) SF SA)
              (node_join_sound ASEGS V ASAN_A NX0 LIM SINV argH (in_fs inp))
              (XN0_sound _ _ _ _ _ _ _ _) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
              HOLES_soundF FUEL BFUEL None startup_plan (asan_a_init (kb_rseq (in_kernel inp)))
              startup_shape startup_cert
              false startup_tidok _ _ _ _ t_nil HC I eq_refl (f_equal APS.mstrip (eq_sym HM0))
              (fun Hf => match Bool.diff_false_true Hf with end)).
  Qed.
End Startup.
