(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RF_main_A to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/Plain/RF_main_A.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Startup Exit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface RDriver_kit RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LocaleStartSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SysZeroSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AstrZeroSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

 
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma stderr_file0_wfile : forall m, stderr_file0 m -> stderr_wfile m.
Proof.
  intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80). split; [exact H|]. vm_compute. reflexivity.
Qed.

 
Section A.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (TID : Z).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis HT : 0 < TID < 4194304.
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrUS.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).

   
  Definition BASE (mm : mem) : Prop :=
    stk psegsUS mm LO' (usp0 + -128) /\ mem_inv psegsUS mm /\ RSTAT TID mm /\ rauxv_ok mm usp0 /\ bytes_at psegsUS mm usp0 IMGB
    /\ stderr_file0 mm /\ stdout_file mm stdout_init /\ trun_cells0 mm /\ LOCC mm /\ SYSZ mm /\ ASTRZ mm.    

  Lemma IMGB_len : usp0 + Z.of_nat (length IMGB) <= 2^64.
  Proof.
    pose proof VARGV as VA0. pose proof VENVP as VE0. clear VA0 VE0.
    destruct VSP as (_ & _ & _ & ROK). destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW]. lia.
  Qed.

   
  Lemma IMGB_top : usp0 + Z.of_nat (length IMGB) <= 2^47.
  Proof.
    destruct VSP as (_ & _ & _ & ROK). destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW]. lia.
  Qed.

   
  Lemma BASE_heap_pres : forall LB m m', BASE m -> rheap_pres LB (usp0 + -128) m m' ->
    mem_inv psegsUS m' -> stk psegsUS m' LO' (usp0 + -128) -> rauxv_ok m' usp0 -> BASE m'.
  Proof.
    intros LB m m' (ST & MI & RS & AUX & IMG & SE & SO & TR & LC & SZ & AZ) HP MI' ST' AUX'.
    split; [exact ST'|]. split; [exact MI'|]. split; [eapply RSTAT_heap_pres; [exact HP| exact RS]|]. split; [exact AUX'|].
    split; [eapply rheap_pres_bytes_at; [exact HP| exact IMG| left; lia]|].
    split; [eapply stderr_file0_heap_pres; [exact HP| exact SE]|].
    split; [eapply stdout_file_heap_pres; [exact HP| exact SO]|].
    split; [eapply trun_cells0_heap_pres; [exact HP| exact TR]|].
    split; [eapply LOCC_heap_pres; [exact HP| exact LC]|].
    split; [eapply SYSZ_heap_pres; [exact HP| exact SZ]| eapply ASTRZ_heap_pres; [exact HP| exact AZ]].    
  Qed.

  

  Definition WOK (iv : Z * Z) : Prop :=
    (LO' <= fst iv /\ snd iv <= usp0 + -128) \/ (fst iv = RERRNO /\ snd iv = RERRNO + 4)
    \/ (snd iv <= ATOP /\ (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv))
    \/ (PREAD_STAGE <= fst iv /\ snd iv <= PREAD_STAGE + 65536).

  Lemma WOK_outside : forall W a, Forall WOK W ->
    (usp0 + -128 <= a \/ (AddrUS.img_lo <= a < AddrUS.img_hi /\ ~ (RERRNO <= a < RERRNO + 4) /\ ~ (PREAD_STAGE <= a < PREAD_STAGE + 65536))) -> outside W a.
  Proof.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in *.
    induction W as [|[lo1 hi1] W IH]; intros a HW Ha; cbn; [exact I|].
    inversion HW as [|x l H1 H2]; subst. split; [| apply IH; assumption].
    unfold WOK, LO, RERRNO, PREAD_STAGE in H1. cbn [fst snd] in H1. unfold RERRNO, PREAD_STAGE in Ha. lia.
  Qed.

  Lemma BASE_munch : forall W m m', BASE m -> Forall WOK W -> munch W m m' -> wmono psegsUS m m' ->
    mem_inv psegsUS m' -> stk psegsUS m' LO' (usp0 + -128) -> BASE m'.
  Proof.
    intros W m m' (ST & MI & RS & AUX & IMG & SE & SO & TR & LC & SZ & AZ) HW MU WM MI' ST'. pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof IMGB_len as IL. unfold LO in *.
    split; [exact ST'|]. split; [exact MI'|].
    split; [eapply RSTAT_munch; [exact MU| exact WM| intros a Ha; apply WOK_outside; [exact HW| unfold rstat_addr, RERRNO, PREAD_STAGE in *; lia]| exact RS]|].
    split.
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact HW]. intros [lo1 hi1] H. unfold WOK, RERRNO, RAUXV_CELL, RLIBC, LO, PREAD_STAGE in *. cbn [fst snd] in *. lia. }
    split.
    { eapply bytes_at_magree; [eapply magree_of_munch; [exact MU| exact WM]| exact IMG|]. intros a Ha. cbn. apply WOK_outside; [exact HW| left; lia]. }
    split.
    { eapply stderr_file0_munch; [exact MU| exact WM| | exact SE]. intros a Ha. apply WOK_outside; [exact HW| unfold stderr_addr, RERRNO, PREAD_STAGE in *; lia]. }
    split.
    { eapply stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. apply WOK_outside; [exact HW| unfold stdout_addr, RERRNO, PREAD_STAGE in *; lia]. }
    split; [| split; [eapply LOCC_munch; [exact MU| exact WM| intros a Ha; apply WOK_outside; [exact HW| unfold locc_addr, LOCC_A, RERRNO, PREAD_STAGE in *; lia]| exact LC]
                     | split; [eapply SYSZ_munch; [exact MU| exact WM| intros a Ha; apply WOK_outside; [exact HW| unfold sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PREAD_STAGE in *; lia]| exact SZ]
                              | eapply ASTRZ_munch; [exact MU| exact WM| intros a Ha; apply WOK_outside; [exact HW| unfold astrz_addr, RERRNO, PREAD_STAGE in *; lia]| exact AZ]]]].    
    eapply trun_cells0_munch; [exact MU| exact WM| | exact TR]. intros a Ha. apply WOK_outside; [exact HW|].
    unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST, PRELRO_LO, PRELRO_HI, RERRNO, PREAD_STAGE, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.    
  Qed.

  Lemma RHEAP_munchW : forall s LB W m m', Forall WOK W -> munch W m m' -> wmono psegsUS m m' ->
    (forall iv, In iv W -> snd iv <= ATOP -> (snd iv <= AddrUS.img_lo \/ AddrUS.img_hi <= fst iv) ->
                exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
    RHEAP s LB m -> RHEAP s LB m'.
  Proof.
    intros s LB W m m' HW MU WM HB HP. pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in *.
    eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
    apply Forall_forall. intros [lo1 hi1] Hin. pose proof (proj1 (Forall_forall _ _) HW _ Hin) as H.
    unfold WOK, rclient_write_ok, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP, LO, PREAD_STAGE in *. cbn [fst snd] in *.
    destruct H as [H|[H|[H|H]]]; [left; lia| right; left; lia| right; right| right; left; lia]. apply (HB (lo1, hi1)); [exact Hin| cbn; atop_facts; lia| cbn; lia].
  Qed.

   
  Lemma main_prologue : forall (Q : machine_state -> Prop) (ra s0 s1 a0 a1 a2 s2 s3 t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    stk psegsUS m LO' (usp0 + -48) -> mem_inv psegsUS m ->
    (forall (j8 : list byte) m', rw_cells psegsUS m' (usp0 + -128) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
        stk psegsUS m' LO' (usp0 + -128) ->
        munch [(usp0 - 128, usp0 - 48)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
        evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 (addr! (AddrUS.f_main + 0x2c))) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (usp0 + -48)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 AddrUS.f_main) fc None m (seg_rom psegsUS)).
  Proof.
    intros until m. intros ST MI K. pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in *.
    pose proof (munch_refl [(usp0 - 128, usp0 - 48)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 80%nat ST.
    do 10 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => eapply (K _ mx) end; [exact FR| exact ST| exact MU| exact WM| assumption].
  Qed.

   
  Definition STG (mm : mem) : Prop := exists sj, rw_cells psegsUS mm PREAD_STAGE [CB PSTAGE_LEN sj].

   
  Definition P1 (ms : machine_state) : Prop :=
    exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem) (j8 : list byte),
      ms = MS (mkR (Z_to_bv 64 PSTAGE2_RET) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                   (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                   (Z_to_bv 64 PMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              bvmap_empty (Z_to_bv 64 (addr! (AddrUS.f_main + 0x30))) fc None mm (seg_rom psegsUS)
      /\ MFRAME sp0 argv mm j8 s7 s6 s5 s4 /\ BASE mm /\ RHEAP (ps_init (reservedZ psegsUS) ATOP) [] mm
      /\ rw_cells psegsUS mm RERRNO [C4 (Z_to_bv 64 0)] /\ frm0 fc /\ STG mm.
End A.

 
 
Section A2.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis FPR : @fprintf_diag_stmt_r2 PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrUS.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).

   
  Lemma main_to_test : forall (ms : machine_state) (Q : machine_state -> Prop),
    pat_main sp0 argv envp uid hw draw CAN ms ->
    (forall (TID : Z) (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (mm : mem) (j8 : list byte),
        0 < TID < 4194304 ->
        MFRAME sp0 argv mm j8 s7 s6 s5 s4 -> BASE sp0 argv envp uid hw draw TID mm -> RHEAP (ps_init (reservedZ psegsUS) ATOP) [] mm ->
        rw_cells psegsUS mm RERRNO [C4 (Z_to_bv 64 0)] -> STG mm ->
        evt psegsUS Q (MS (mkR (Z_to_bv 64 PSTAGE2_RET) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
                          (Z_to_bv 64 2) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                          (Z_to_bv 64 PMAIN) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        bvmap_empty (Z_to_bv 64 (addr! (AddrUS.f_main + 0x2c))) (Z_to_bv 32 0) None mm (seg_rom psegsUS))) ->
    evt psegsUS Q ms.
  Proof.
    intros ms Q AM K.
    destruct AM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & t & P0 & pg & m
                    & -> & MI & ST & TD & ERR & TLS & LIBC1 & LIBC2 & MTLS & SYSI & PROG & HWCAP & ENV & DSS & GUARD & GOT0 & GOTM & GCX & G28 & G38 & G50 & GOTG & GF & IA & FA & GD0 & INI & FIN & EXL & SOU & SEU & SIN & OFL & SOF & SEF & IMG & IMGW & HP0 & NONE & HT).
    pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL. unfold LO in *.
    pose proof (bytes_at_bound _ _ _ _ IMG) as IMGBD.
    pose proof (heap_init sp0 argv envp m NONE LIBC1 LIBC2 GOTG GUARD MI) as [HP0i AUXC].
    pose proof (rauxv_ok_init sp0 argv envp uid hw draw m NONE LIBC1 LIBC2 GOTG GUARD MI IMG HSEC (proj1 (proj2 VSP)) (proj2 (proj2 (proj2 VSP)))) as AI.
    pose proof (trun_cells0_init m NONE) as TR0.
    pose proof (stderr_file0_init m NONE) as SE.
    pose proof (stage_init m NONE) as STG0.
    pose proof (LOCC_of_pthread m _ TLS) as LC0.    
    pose proof (SYSZ_init m NONE) as SZ0.    
    pose proof (ASTRZ_init m NONE) as AZ0.    
    clear TLS MTLS SYSI PROG HWCAP ENV DSS GOT0 GOTM G38 G50 IA INI IMGW HP0 NONE.
    replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) in ST by lia.
    unfold PMAIN, PSTAGE2_RET in *.
    eapply (main_prologue sp0 argv envp VSP); [unfold LO; replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST| exact MI|].
    intros j8 m1 FR ST1 MU WM MI1. unfold LO in ST1.
    pose proof (magree_of_munch psegsUS _ _ _ MU WM) as AG.
    assert (OUT : forall a, (a < usp0 - 128 \/ usp0 - 48 <= a) -> (fun a0 : Z => outside [(usp0 - 128, usp0 - 48)] a0) a) by (intros a Ha; cbn; lia).
    apply (K t t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 m1 j8 HT).
    - exact FR.
    - split; [unfold LO; replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST1|]. split; [exact MI1|].
      split. { eapply (RSTAT_agree t _ _ _ AG); [intros a Ha; apply OUT; unfold rstat_addr in Ha; lia|].
               unfold RSTAT. split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|]. split; [exact FIN|]. split; [exact GCX|].
               split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|]. split; [exact G28| exact GD0]. }
      split. { eapply rauxv_ok_frame; [exact AI| exact MU| exact WM|]. constructor; [| constructor]. unfold RAUXV_CELL, RLIBC. cbn [fst snd]. lia. }
      split. { eapply bytes_at_magree; [exact AG| exact IMG| intros a Ha; apply OUT; lia]. }
      split. { eapply (stderr_file0_agree _ _ _ AG); [intros a Ha; apply OUT; unfold stderr_addr in Ha; lia| exact SE]. }
      split. { eapply (stdout_file_agree _ _ _ _ AG); [intros a Ha; apply OUT; unfold stdout_addr in Ha; lia| exact SOF]. }
      split; [| split; [eapply (LOCC_agree _ _ _ AG); [intros a Ha; apply OUT; unfold locc_addr, LOCC_A in Ha; lia| exact LC0]
                       | split; [eapply (SYSZ_agree _ _ _ AG); [intros a Ha; apply OUT; unfold sysz_addr, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia| exact SZ0]
                                | eapply (ASTRZ_agree _ _ _ AG); [intros a Ha; apply OUT; unfold astrz_addr in Ha; lia| exact AZ0]]]].    
      eapply (trun_cells0_agree _ _ _ AG); [intros a Ha; apply OUT| exact TR0].
      unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST, PRELRO_LO, PRELRO_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. lia.    
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP0i| exact MU| exact WM|]. constructor; [| constructor]. left. cbn [fst snd]. atop_facts. lia.
    - eapply rw_cells_magree; [exact AG| unfold RERRNO; exact ERR| intros a Ha; apply OUT; cbn in Ha; unfold RERRNO in Ha; lia].
    - destruct STG0 as [sj SJ]. exists sj. eapply rw_cells_magree; [exact AG| exact SJ| intros a Ha; apply OUT; cbn in Ha; unfold PREAD_STAGE in Ha; lia].
  Qed.

   
  Lemma main_to_P1 : forall (arg0 arg1 : list byte) (ms : machine_state) (Q : machine_state -> Prop),
    argv = [arg0; arg1] -> pat_main sp0 argv envp uid hw draw CAN ms ->
    (forall TID ms', 0 < TID < 4194304 -> P1 sp0 argv envp uid hw draw TID ms' -> evt psegsUS Q ms') ->
    evt psegsUS Q ms.
  Proof.
    intros arg0 arg1 ms Q EARGV AM K.
    eapply main_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR BA HP ERR SJ.
    unfold argc. rewrite EARGV. cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. rewrite <- EARGV.
    pose proof BA as (ST & MI & _).
    zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
    apply (K TID); [exact HT|].
    unfold P1, PMAIN, PSTAGE2_RET. do 20 eexists. exists (Z_to_bv 32 0), mm, j8. split; [reflexivity|].
    split; [exact FR|]. split; [exact BA|]. split; [exact HP|]. split; [exact ERR|]. split; [vm_compute; reflexivity| exact SJ].
  Qed.

   
  Lemma main_usage : forall ms, pat_main sp0 argv envp uid hw draw CAN ms -> Z.of_nat (length argv) <> 2 ->
    implM psegsUS (io_diag Prog.io (DUsage (nth 0 (argv_Z argv) [])) ;;; mret 2)       
          (ps_init (reservedZ psegsUS) ATOP) (fun code s' ms' => pat_exit code s' ms') ms.
  Proof.
    intros ms AM HARGC.
    unfold implM. apply impl_evt with (P := fun ms' => impl psegsUS (at_node psegsUS)
        ((io_diag Prog.io (DUsage (nth 0 (argv_Z argv) []));;; mret 2) (ps_init (reservedZ psegsUS) ATOP))
        (epost (fun p : Z * PState => pat_exit (fst p) (snd p))) ms'); [| intros ms' H; exact H].
    eapply main_to_test; [exact AM|]. intros TID t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 mm j8 HT FR BA HP ERR _.
    pose proof (sp_facts sp0 argv envp VSP) as SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL. unfold LO in *.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SO & TR). unfold LO in ST.
    pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
    destruct VARGV as (ARGC & _ & ARGLEN & NONUL & _).
    destruct argv as [|arg0 argv'] eqn:EARGV; [cbn in ARGC; lia|]. rewrite <- EARGV in *.
     
    destruct (argv_cstring sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP))) 0 arg0 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; Z.div_mod_to_equations; lia))
      as (p0 & slack0 & HP0 & P0LO & P0HI & STR0 & SLK0). pose proof (str_base_lo sp0 argv envp (proj2 (proj2 (proj2 VSP)))) as SBL. unfold argc, envc in SBL.
    destruct (stack_pieces sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP)))) as (_ & ARGVP & _).
    assert (A0NN : ~ In (Z_to_bv 8 0) arg0) by (rewrite EARGV in NONUL; inversion NONUL; assumption).
    assert (A0LEN : Z.of_nat (length arg0) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN; assumption).
    unfold argc, PMAIN, PSTAGE2_RET. zstep. if_cases K0; zify_cond K0; try (exfalso; lia). clear K0.
     
    zstep. zstep. zstep.
    pose proof (u64ro_read psegsUS mm (usp0 + 8) (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0]) 0 (Z_to_bv 64 p0) (Z_to_bv 64 (usp0 + 8))
                  ARGVP ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP0) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
     
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm (ps_init (reservedZ psegsUS) ATOP) (fun code s' ms' => pat_exit code s' ms') msx) end.
    eapply implM_bind.
    { eapply (FPR (DUsage (nth 0 (argv_Z argv) []))) with (lo := usp0 - STK_SPAN) (canary := CAN);
        [exact FWX| exact SWF| apply stderr_file0_wfile; exact SE| reflexivity| | rewrite unsigned_lit by lia; exact ST
        | rewrite unsigned_lit by lia; unfold FPRINTF_DEPTH; lia| unfold GLOBALS_TOP; lia| rewrite unsigned_lit by lia; lia
        | apply (RHEAP_ssp _ _ _ HP)| exact MI| vm_compute; reflexivity].
      cbn [diag_args_r2]. split; [reflexivity|]. exists slack0.
      rewrite EARGV. cbn [argv_Z map nth]. rewrite unsigned_lit by lia.
      unfold F_fmt_fp_lib.zb. rewrite zbytes_map_unsigned'. unfold zlength. rewrite !length_map.
      split; [exact STR0|]. split; [apply map_unsigned_pos; exact A0NN|]. split; [lia|].
      split; [unfold FmtFp.INT_MAX; lia|]. split; [right; rewrite unsigned_lit by lia; lia|]. split; [unfold GLOBALS_TOP; lia|].
      pose proof (IMGB_top sp0 argv envp uid hw draw VSP). lia. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m2 & -> & MUc & WMc & MI2 & FRM2 & FEQ & ST2 & SEW & SSP2 & ->).
    rewrite !unsigned_lit in MUc by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_main + 0x1b4)))) with (Z_to_bv 64 (addr! (AddrUS.f_main + 0x1b4))) by (symmetry; rpc).
    pose proof (magree_of_munch psegsUS _ _ _ MUc WMc) as AG.
    assert (OUT : forall a, (usp0 - 128 <= a /\ ~ (AddrUS.d___stderr_FILE <= a < AddrUS.d___stderr_FILE + 232)) -> (fun a0 : Z => outside [(usp0 - STK_SPAN, usp0 + -128); (AddrUS.d___stderr_FILE, AddrUS.d___stderr_FILE + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    assert (OUT2 : forall a, (AddrUS.img_lo <= a < AddrUS.img_hi /\ ~ (AddrUS.d___stderr_FILE <= a < AddrUS.d___stderr_FILE + 232)) -> (fun a0 : Z => outside [(usp0 - STK_SPAN, usp0 + -128); (AddrUS.d___stderr_FILE, AddrUS.d___stderr_FILE + 232)] a0) a).
    { intros a Ha. cbn. lia. }
    apply implM_ret. unfold MFRAME, PMAIN, PSTAGE2_RET in FR.
    apply (rw_cells_magree psegsUS _ _ _ _ _ AG) in FR; [| intros a Ha; apply OUT; cbn in Ha; lia].
    zstep.
    eapply (main_return sp0 argv envp TID VSP HT 2 (ps_init (reservedZ psegsUS) ATOP) []).
    - unfold MFRAME, PMAIN, PSTAGE2_RET. exact FR.
    - unfold LO. replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) in ST2 by lia. exact ST2 || exact ST2.
    - eapply (RSTAT_agree TID _ _ _ AG); [intros a Ha; apply OUT2; unfold rstat_addr in Ha; lia| exact RS].
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUc| exact WMc|].
      constructor; [left; cbn [fst snd]; atop_facts; lia|]. constructor; [| constructor].
      right; left. cbn [fst snd]. unfold RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. lia.
    - cbn [ps_so ps_init]. eapply (stdout_file_agree _ _ _ _ AG); [intros a Ha; apply OUT2; unfold stdout_addr in Ha; lia| exact SO].
    - apply stderr_wfile_file. exact SEW.
    - exact MI2.
  Qed.
End A2.
End CANSEC1.
