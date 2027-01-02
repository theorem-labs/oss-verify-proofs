(*                        re-pointed at the r2 diag statement D17b/DP/Pf/F_diag_r2 (                     ). *)
(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P, fl] edited in place by                             (derived from                            ) (choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   n4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* [comment removed for export] *)
(* [comment removed for export]


 *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg F_syscalls F_memcpy StdioFiles Startup Exit Stdio_iface Stdio_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface RDriver_ifaceX RDriver_facts RDriver_kit RDriver_ctx RF_main_A RF_main_B1 RF_main_B2 RF_main_B3 RF_main_B4 RF_main_C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac ua := idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section D.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (arg0 arg1 : list byte) (TID : Z)
            (J8 : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt_r2 PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TOW : towrite_stmt.
  Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState (Z * Z).     (* [DSL] *)
  Hypothesis TRUN : ptarget_run_stmtx runD.   (*                        the exit-kit form (RDriver_ifaceX) *)

  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrP.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid hw draw TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm J8 S7 S6 S5 S4).
  Notation RUN0' := (RUN0 sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).

  Notation GST pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegs)).

  (** what main still needs of [BASE] once stdout follows the model *)
  Definition BASE2 (mm : mem) : Prop :=
    stk psegs mm LO' (usp0 + -128) /\ mem_inv psegs mm /\ RSTAT TID mm /\ rauxv_ok mm usp0 /\ stderr_wfile0 mm.   (* [sm] was stderr_file0 *)

  (** *** [free(buf); return code]: from         with s0 = code, s1 = the buffer *)
  Lemma free_return : forall (code : Z) (s : PState) (LK : list block) (bufp : bptr) (A cap : Z)
      x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : mem) (errv : word),
    RHEAP s (LK ++ [(bufp, A, cap)]) mm ->      (* [sm] the harness' leaked blocks stay *) FRAME' mm -> BASE2 mm -> stdout_file mm (ps_so s) -> rw_cells psegs mm RERRNO [C4 errv] ->
    implM psegs (raw_free bufp ;;; mret code) s RQEXIT
      (GST (addr! (AddrP.f_main + 0x1f4)) x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until errv. intros P0 FR (ST & MI & RS & AUX & SE) SOF ERR.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF. unfold LO in ST. unfold RERRNO in ERR. unfold MFRAME in FR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (bufp, A, cap) P0 ltac:(apply in_or_app; right; left; reflexivity)) as BR. cbn [blk_addr blk_size fst snd] in BR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
    unfold implM. iprefix. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
    eapply implM_bind.
    { unfold rfree_stmt in FREE.
      eapply FREE with (lo := usp0 - STK_SPAN) (B := usp0) (p := bufp) (A := A) (n := cap); try reflexivity; unfold RATP;
        rewrite ?(unsigned_lit (addr! (AddrP.d_builtin_tls + 0xc8))) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
        first [ exact P0 | apply in_or_app; right; left; reflexivity | exact AUX | exact ST | exact MI | exact ERR | unfold RFREE_STACK; lia | lia ]. }
    cbv beta. intros [] s2 ms2 PO.
    destruct PO as (w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & FAE3 & SOE3 & HEAP3).
    rewrite ?(unsigned_lit (usp0 + -128)) in ST3 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in HPR3 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_main + 0x1fc)))) with (Z_to_bv 64 (addr! (AddrP.f_main + 0x1fc))) by (symmetry; rpc).
    cbn [lb_remove filter bptr_eqb fst snd] in HEAP3, HPR3.
    apply implM_ret. change (RQEXIT code s2) with (pat_exit code s2).
    eapply (main_return sp0 argv envp TID VSP HT code s2).
    - unfold MFRAME. eapply rheap_pres_rw_cells; [exact HPR3| exact FR| left; cbn; lia].
    - unfold LO. first [exact ST3| replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST3].
    - eapply RSTAT_heap_pres; [exact HPR3| exact RS].
    - rewrite bptr_eqb_refl in HEAP3 || idtac. exact HEAP3.
    - rewrite SOE3. eapply stdout_file_heap_pres; [exact HPR3| exact SOF].
    - apply stderr_wfile0_file. eapply stderr_wfile0_heap_pres; [exact HPR3| exact SE].
    - exact MI3.
  Qed.

  (** [DSL] the VM's preservation of main's memory, in RDriver_iface's vocabulary, re-establishes everything [free_return] needs *)
  Lemma stderr_file0_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
  Proof.
    intros LB SP m m' HP. apply (stderr_file0_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
    - right; left. unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - unfold stderr_addr, pstdout_ivs, PLIB_W_LO, PLIB_W_HI in *. cbn. lia.
  Qed.

  (** *** from [RUN0]: target_run, (count), free, return *)
  Lemma phaseDE : forall bufp A cap DATA cw L cfg sc BM s ms,
    RUN0' bufp A cap DATA cw L cfg sc BM s ms ->
    implM psegs (main_tail runD bufp cw BM L (map bv_unsigned DATA)) s RQEXIT ms.
  Proof.
    intros bufp A cap DATA cw L cfg sc BM s ms R0.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & junk & errv
                    & -> & HD & EBM & PST0 & SO0 & BLK & FR & BA & ERR & FRM).
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST. pose proof ERR as ERR0. unfold RERRNO in ERR. pose proof FR as FR0. unfold MFRAME in FR.
    destruct HD as (LEN6 & LENC & CAPM & BR & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    unfold main_tail.
    unfold implM. iprefix. zstep. zstep. zstep. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s RQEXIT msx) end.
    eapply implM_bind.
    { eapply TRUN with (lo := usp0 - STK_SPAN) (AB := usp0) (p := bufp) (cap := cap);
        rewrite ?(unsigned_lit (usp0 + -128)) by lia.
      - exact PST0.
      - left; reflexivity.
      - rewrite zbytes_map_unsigned. exact BLKB.
      - apply map_unsigned_range.
      - unfold zlength. rewrite length_map. lia.
      - lia.
      - lia.
      - unfold zlength. rewrite length_map. lia.
      - exact EBM.
      - exact TR.
      - exact AUX.
      - lia.
      - lia.
      - exact ST.
      - lia.
      - unfold PTARGET_RUN_STACK. lia.
      - exact ERR0.
      - exact MI.
      - exact FRM.
      - rewrite SO0. exact SOF.
      - reflexivity.
      - clear -SF. destruct SF as (_ & S16 & _). Z.div_mod_to_equations. lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - unfold wz, zlength. rewrite length_map. reflexivity.
      - (*                        the libc exit cells at the call, from BASE's RSTAT and stderr FILE (as pat_exit_intro) *)
        split; [exists TID; split; [exact HT| exact RS]| exact (stderr_file0_file _ SE)]. }
    cbv beta. intros [status n] s1 ms1 PO.
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & errv1
                    & -> & RR & RN & MI1 & FRM1 & ST1 & ERR1 & AUX1 & DP & P1 & SOF1 & AEN).
    rewrite ?(unsigned_lit (usp0 + -128)) in ST1 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in DP by lia.
    unfold RATP in ERR1. rewrite ?(unsigned_lit (addr! (AddrP.d_builtin_tls + 0xc8))) in ERR1 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_main + 0x174)))) with (Z_to_bv 64 (addr! (AddrP.f_main + 0x174))) by (symmetry; rpc).
    pose proof (pdrv_pres_agree _ _ _ _ DP) as AG.
    apply (rw_cells_magree psegs _ _ _ _ _ AG) in FR.
    2:{ intros a Ha. cbn in Ha. split; [left; lia|]. unfold pstdout_ivs, PLIB_W_LO, PLIB_W_HI. cbn. lia. }
    assert (RS1 : RSTAT TID m1) by (eapply RSTAT_drv_pres; [exact DP| exact RS]).
    assert (SE1 : stderr_file0 m1) by (eapply stderr_file0_drv_pres; [exact DP| exact SE]).
    assert (BA2 : BASE2 m1) by (split; [exact ST1| split; [exact MI1| split; [exact RS1| split; [exact AUX1| apply stderr_file0_wfile0; exact SE1]]]]).
    clear AG DP.
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    - (* count mode: target_alloc_count() = n, status = n < 251 ? n : 251 *)
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      apply implM_retb.
      unfold implM. iprefix. zstep. if_cases K; zify_cond K; [| exfalso; lia].
      zstep.
      destruct AEN as [bits AEN].
      eapply evt_cut; [eapply (ptarget_alloc_count_spec n bits); [exact AEN| lia]|]. cbv beta. intros ms2 ->.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrP.f_main + 0x184)))) with (Z_to_bv 64 (addr! (AddrP.f_main + 0x184))) by (symmetry; rpc).
      unfold count_status, COUNT_MAX.
      zstep. zstep. zstep. if_cases K2; zify_cond K2.
      + replace (n <? 251) with true by (symmetry; apply Z.ltb_lt; rewrite ?unsigned_lit in K2 by lia; lia).
        apply evt_done. lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s1 RQEXIT msx) end.
        eapply free_return with (LK := []); [exact P1| exact FR| exact BA2| exact SOF1| unfold RERRNO; exact ERR1].
      + replace (n <? 251) with false by (symmetry; apply Z.ltb_ge; rewrite ?unsigned_lit in K2 by lia; lia).
        zstep. zstep.
        apply evt_done. lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s1 RQEXIT msx) end.
        eapply free_return with (LK := []); [exact P1| exact FR| exact BA2| exact SOF1| unfold RERRNO; exact ERR1].
    - (* plain mode: status = target_run's *)
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implM_retb.
      unfold implM. iprefix. zstep. if_cases K; zify_cond K; [exfalso; lia|].
      zstep. zstep.
      apply evt_done. lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegs tm s1 RQEXIT msx) end.
      eapply free_return with (LK := []); [exact P1| exact FR| exact BA2| exact SOF1| unfold RERRNO; exact ERR1].
  Qed.
End D.
End CANSEC1.
