(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate RF_main_B4 to the zlib scripted driver library from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_halts_any_exit/Plain/RF_main_B4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree Startup_kit STRW_tac F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_fmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls F_memcpy StdioFiles Startup Exit Stdio_iface Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_diag_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface RDriver_facts RDriver_kit RDriver_ctx RF_main_A RF_main_B1 RF_main_B2 RF_main_B3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Ltac ua := idtac.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section B4.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (arg0 arg1 : list byte) (TID : Z)
            (J8 : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt_e.    
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt_r2 PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TOW : towrite_stmt.

  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrUS.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Notation IMGB := (pimg sp0 argv envp uid hw draw).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid hw draw TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm J8 S7 S6 S5 S4).
  Notation RDINV' := (RDINV sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Notation RDBRK' := (RDBRK sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Notation POSTLOOP' := (POSTLOOP sp0 argv envp uid hw draw TID J8 S4 S5 S6 S7 S8 S9 S10 S11).
  Ltac hyps := first [exact VSP | exact VARGV | exact VENVP | exact EARGV | exact HT | exact MALLOC | exact FREE | exact FPR | exact FWX | exact SWF | exact FWR | exact TOW].

  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegsUS)).
  Notation RST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 P1v len fd cap x23 t3 t4 t5 t6 F fc mm :=
    (GST pc x1 t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 P1v) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 PREAD_STAGE) x23 t3 t4 t5 t6 F fc mm).

   
  Definition RDONE (bufp : bptr) (content : list Z) (s : PState) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : mem)
           (A cap P1v fd : Z) (DATA junk : list byte) (errv : word),
      ms = RST (addr! (AddrUS.f_main + 0xfc)) x1 t0 t1 t2 (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 P1v (zlength content) fd cap x23 t3 t4 t5 t6 F fc mm
      /\ content = map bv_unsigned DATA
      /\ BUF mm s bufp A cap DATA junk
      /\ FRAME' mm /\ BASE' mm /\ rw_cells psegsUS mm RERRNO [C4 errv] /\ frm0 fc
      /\ errno0_ok errv.    

  Definition POSTB (r : rd_result) (s : PState) (ms : machine_state) : Prop :=
    match r with
    | RdExit => pat_exit 2 s ms
    | RdDone b c => RDONE b c s ms
    end.

  

  Lemma implM_fold_B4 : forall {A} (c : Monad.M PState A) (s : PState) (Q : A -> PState -> machine_state -> Prop) (ms : machine_state),
    implM psegsUS c s Q ms -> impl psegsUS (at_node psegsUS) (c s) (epost (fun p => Q (fst p) (snd p))) ms.
  Proof using . intros A c s Q ms H. exact H. Qed.

  

  Lemma implM_of_enode_w : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
    impl psegsUS (at_node psegsUS) (enode n pl) (epost P) ms ->
    implM psegsUS (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s /\ exists rsp, pl rsp = Some a) ms.
  Proof using .
    intros A n pl P s ms H. unfold implM, msys, enode in *. cbn in *.
    eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
    intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|] eqn:E; cbn in *; [|exact Hk].
    eapply evt_mono; [exact Hk|]. intros ms2 HQ. cbn. split; [exact HQ|]. split; [reflexivity|]. exists rsp. exact E.
  Qed.

  Lemma main_read_all : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc : bv 32) (mm : mem),
    FRAME' mm -> BASE' mm -> RHEAP (ps_init (reservedZ psegsUS) ATOP) [] mm -> rw_cells psegsUS mm RERRNO [C4 (Z_to_bv 64 0)] -> frm0 fc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_main_A.STG mm ->
    implM psegsUS (read_all Prog.io raw_malloc raw_free PREAD_STAGE (map bv_unsigned arg1)) (ps_init (reservedZ psegsUS) ATOP) POSTB
      (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_libc_start_main_stage2 + 0x44))) (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2
               (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 2) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
               (Z_to_bv 64 AddrUS.f_main) (Z_to_bv 64 (envp_addr sp0 argv)) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          bvmap_empty (Z_to_bv 64 (addr! (AddrUS.f_main + 0x30))) fc None mm (seg_rom psegsUS)).
  Proof.
    intros until mm. intros FR BA HP0 ERR FRM [sj SJ]. unfold PREAD_STAGE in SJ. pose proof PSTAGE_LEN_Z as PSTAGER.
    pose proof (sp_facts sp0 argv envp VSP) as SF. unfold LO in SF. pose proof (IMGB_len sp0 argv envp uid hw draw VSP VARGV VENVP) as IL.
    pose proof BA as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST. unfold RERRNO in ERR. unfold MFRAME in FR.
    pose proof VARGV as (_ & _ & ARGLEN & NONUL & NOSL).
     
    destruct (argv_cstring sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP))) 1 arg1 ltac:(rewrite EARGV; reflexivity) ltac:(clear -SF; Z.div_mod_to_equations; lia))
      as (P1v & slack1 & HP1 & P1LO & P1HI & STR1 & SLK1). pose proof (str_base_lo sp0 argv envp (proj2 (proj2 (proj2 VSP)))) as SBL. unfold argc, envc in SBL.
    destruct (stack_pieces sp0 argv envp uid hw draw mm IMG (proj2 (proj2 (proj2 VSP)))) as (_ & ARGVP & _).
    assert (A1NN : ~ In (Z_to_bv 8 0) arg1) by (rewrite EARGV in NONUL; inversion NONUL as [|? ? ? X]; inversion X; assumption).
    assert (A1LEN : Z.of_nat (length arg1) <= 131071) by (rewrite EARGV in ARGLEN; inversion ARGLEN as [|? ? ? X]; inversion X; assumption).
    assert (A1NOSL : path_has_slash arg1 = false) by (rewrite EARGV in NOSL; cbn [tl] in NOSL; inversion NOSL as [|? ? [X _]]; exact X).
    assert (STR1' : bytes_at psegsUS mm P1v (arg1 ++ [Z_to_bv 8 0])).
    { change (arg1 ++ Z_to_bv 8 0 :: slack1) with (arg1 ++ ([Z_to_bv 8 0] ++ slack1)) in STR1. rewrite app_assoc in STR1. apply bytes_at_app in STR1. destruct STR1 as [S1 _]. exact S1. }
    pose proof (RHEAP_ssp _ _ _ HP0) as [G1 G2]. unfold got_ssp, ssp_guard in G1, G2.
    unfold read_all. unfold implM. iprefix.
    pose proof (u64ro_read psegsUS mm (usp0 + 8) (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0]) 1 (Z_to_bv 64 P1v) (Z_to_bv 64 (usp0 + 16))
                  ARGVP ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length, EARGV; cbn; lia); exact HP1) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
    zstep. clear RD. zstep. zstep. zstep.
    remember READ_FUEL as rf eqn:Erf. clear Erf.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm (ps_init (reservedZ psegsUS) ATOP) POSTB msx) end.
    replace (map (Z_to_bv 8) (map bv_unsigned arg1)) with arg1 by (symmetry; apply zbytes_map_unsigned').
    

    pose proof VSP as VSP0. destruct VSP0 as (_ & _ & _ & ROK0).
    destruct (pimg_end sp0 argv envp uid hw draw ROK0) as [PE0 TW0].
    eapply implM_bind.
    { eapply implM_of_enode.
      eapply open_spec with (lo := usp0 - STK_SPAN) (errv := Z_to_bv 64 0) (canary := CAN);
        [ rewrite (unsigned_lit (usp0 + -128)) by lia; exact ST
        | rewrite (unsigned_lit P1v) by lia; exact STR1'
        | unfold RATP; rewrite (unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) by lia; exact ERR
        | exact G1 | exact G2 | exact MI | reflexivity | exact A1NN | exact A1NOSL | ..].
      all: unfold RATP, F_syscalls.got_ssp, F_syscalls.ssp_guard; rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia; rewrite ?(unsigned_lit P1v) by lia; lia. }
    cbv beta. intros r s' ms' [PO ->].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MUc & WMc & MI1 & ST1 & ERR1 & _ & _ & _ & FDR).
    unfold RATP in MUc, ERR1. rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) in MUc by lia. rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
    rewrite ?(unsigned_lit (usp0 + -128)) in ST1 by lia. rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) in ERR1 by lia. change ((addr! (AddrUS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrUS.d_builtin_tls + 0x24)) in MUc, ERR1.
    transport_after_call psegsUS mm m1 MUc WMc.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_main + 0x40)))) with (Z_to_bv 64 (addr! (AddrUS.f_main + 0x40))) by (symmetry; rpc).
    assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 112, usp0 + -128); ((addr! (AddrUS.d_builtin_tls + 0x24)), (addr! (AddrUS.d_builtin_tls + 0x24)) + 4)]).
    { unfold WOK, LO, RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (HP1' : RHEAP (ps_init (reservedZ psegsUS) ATOP) [] m1).
    { eapply (RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact HP0]. intros iv [<-|[<-|[]]]; cbn [fst snd]; atop_facts; intros; lia. }
    assert (BA1 : BASE' m1) by (eapply (BASE_munch sp0 argv envp uid hw draw TID VSP VARGV VENVP); [exact BA| exact WOKW| exact MUc| exact WMc| exact MI1| unfold LO; first [exact ST1| replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST1]]).
    clear MUc WMc BA WOKW HP0 G1 G2. try clear ST. try clear MI. try clear RS. try clear AUX. try clear IMG. try clear SE. try clear SOF. try clear TR.
    pose proof BA1 as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST.
    unfold implM. iprefix.
    destruct r as [e|fd]; cbn [open_ret open_errno] in *.
    -  
      pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
      replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 18446744073709551615) by (apply Z_to_bv_eqm; reflexivity).
      zstep. if_cases K0; zify_cond K0; try (exfalso; revert K0; clear; intros K0; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm (ps_init (reservedZ psegsUS) ATOP) POSTB msx) end.
      cbn [io_diag io_S].
      eapply (fprintf_exit sp0 argv envp uid hw draw TID S8 S9 S10 S11 VSP HT FPR FWX SWF (DCannotOpen (map bv_unsigned arg1)));
        [| exact BA1| exact HP1'| reflexivity| exact FRM| intros ms'' AE; apply implM_ret; apply evt_done; exact AE].
      cbn [diag_args_r2]. split; [reflexivity|]. exists slack1. rewrite unsigned_lit by lia.
      unfold F_fmt_fp_lib.zb. rewrite zbytes_map_unsigned'. unfold zlength. rewrite !length_map.
      split; [exact STR1|]. split; [apply map_unsigned_pos; exact A1NN|]. split; [lia|].
      split; [unfold FmtFp.INT_MAX; lia|]. split; [right; lia|]. split; [unfold GLOBALS_TOP; lia|].
      pose proof (IMGB_top sp0 argv envp uid hw draw VSP). lia.
    -  
      zstep. if_cases K0; zify_cond K0; try (exfalso; rewrite ?unsigned_lit in K0 by lia; lia). clear K0.
      zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm (ps_init (reservedZ psegsUS) ATOP) POSTB msx) end.
      eapply implM_bind.
      { unfold rmalloc_stmt_e in MALLOC.
        eapply MALLOC with (lo := usp0 - STK_SPAN) (B := usp0); try reflexivity; unfold RATP; rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          first [ exact HP1' | exact AUX | exact ST | exact ERR1 | exact MI | unfold RMALLOC_STACK; lia | lia ]. }
      cbv beta. intros r s1 ms1 PO.
      destruct PO as (v0 & v1 & v2 & ra0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & RR & ERRE & _).
      unfold RATP in ERR2. rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) in ERR2 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in ST2 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in HPR by lia.
      change ((addr! (AddrUS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrUS.d_builtin_tls + 0x24)) in ERR2.
      

      assert (EOK2 : r <> None -> errno0_ok errv2).
      { intros NN. destruct r as [p2|]; [| congruence]. cbn [rmalloc_errno_e] in ERRE.
        destruct ERRE as [-> | [_ R2]]; [left; reflexivity| right; exact R2]. }
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_main + 0x54)))) with (Z_to_bv 64 (addr! (AddrUS.f_main + 0x54))) by (symmetry; rpc).
      assert (BA2 : BASE' m2) by (eapply (BASE_heap_pres sp0 argv envp uid hw draw TID); [exact BA1| exact HPR| exact MI2| unfold LO; first [exact ST2| replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST2]| exact AUX2]).
      assert (FR2 : FRAME' m2) by (unfold MFRAME; eapply rheap_pres_rw_cells; [exact HPR| exact FR| left; cbn; lia]).
      assert (SJ2 : rw_cells psegsUS m2 AddrUS.d_read_stage [CB PSTAGE_LEN sj]).
      { eapply rheap_pres_rw_cells; [exact HPR| exact SJ|]. right; left. cbn [cells_size csize Nat.add]. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      clear FR ST MI RS AUX IMG SE SOF ERR1 TR SJ.
      pose proof BA2 as (ST & MI & RS & AUX & IMG & SE & SOF & TR). unfold LO in ST.
      unfold implM. iprefix.
      destruct r as [buf|].
      2:{  
          destruct RR as [-> HEAP2].
          pose proof RS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G28 & GD0).
          zstep. if_cases K1; zify_cond K1; try (exfalso; lia). clear K1.
          zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
          lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm s1 POSTB msx) end.
          cbn [io_diag io_S].
          eapply (fwrite_exit sp0 argv envp uid hw draw TID S8 S9 S10 S11 VSP HT FWR TOW);
            [exact BA2| exact HEAP2| rewrite SOE; reflexivity| intros ms'' AE; apply implM_ret; apply evt_done; exact AE]. }
      destruct RR as (A & junk & -> & BR & HEAP2 & BLK & HEXP).
      pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). atop_facts.
      zstep. if_cases K1; zify_cond K1; try (exfalso; rewrite ?unsigned_lit in K1 by lia; lia). clear K1.
       
      zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => apply (implM_fold_B4 tm s1 POSTB msx) end.
      eapply implM_bind.
      { apply (rd_loop sp0 argv envp uid hw draw arg0 arg1 TID J8 S4 S5 S6 S7 S8 S9 S10 S11 VSP VARGV VENVP EARGV HT MALLOC FREE FPR FWX SWF FWR TOW rf fd P1v); [lia| exact HP1|].
        unfold RDINV. cbn [rd_content rd_cap rd_buf zlength length Z.of_nat].
        do 17 eexists. exists bvmap_empty, fc, m2, A, [], junk, errv2, sj, (addr! (AddrUS.f_main + 0x68)).
        split; [unfold PREAD_STAGE; reflexivity|]. split; [right; split; reflexivity|]. split; [reflexivity|].
        split; [| split; [exact SJ2| split; [exact FR2| split; [exact BA2| split; [exact ERR2| exact (conj FRM (EOK2 ltac:(discriminate)))]]]]].
        split; [exact HEAP2|]. split; [rewrite FAE; reflexivity|]. split; [rewrite SOE; reflexivity|]. split; [exact I|]. cbn [length Z.of_nat Z.sub].
        split; [replace (Z.to_nat (65536 - 0)) with (Z.to_nat 65536) by reflexivity; apply (proj2 (rw_cells_app _ _ _ [CB 0%nat []] _)); split; [| cbn [cells_size csize Nat.add]; rewrite Z.add_0_r; exact BLK] |].
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_main_B2.rw_cells_CB0. lia.
        - unfold MAX_INPUT. split; [split; [lia| exists 16; split; [lia| reflexivity]]|]. split; [lia| exact BR]. }
      cbv beta. intros res s2 ms2 PO.
      destruct res as [|b c]; cbn [POSTLOOP] in PO.
      { apply implM_ret. apply evt_done. exact PO. }
       
      clear dependent m2.
      destruct PO as (x1 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & x23 & F2 & fc2 & m3 & A3 & cap3 & DATA3 & junk3 & errv3
                      & -> & HC3 & BU3 & FR3 & BA3 & ERR3 & FRM3 & EOK3).
      pose proof BA3 as (ST & MI & RS & AUX & IMG & SE & SOF & TR3). unfold LO in ST. unfold RERRNO in ERR3. unfold MFRAME in FR3.
      pose proof BU3 as (P3 & FA3 & SO3 & HA3 & BLK3 & CAP3 & LEN3 & BRR3).
      pose proof BRR3 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5). atop_facts.
      unfold implM. iprefix. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM psegsUS tm s2 POSTB msx) end.
      eapply implM_bind.
      { eapply implM_of_enode_w.
        eapply close_spec with (lo := usp0 - STK_SPAN) (errv := errv3); try reflexivity; unfold RATP; rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) by lia; rewrite ?(unsigned_lit (usp0 + -128)) by lia;
          first [ exact ST | exact ERR3 | exact MI | lia ]. }
      cbv beta. intros r3 s3 ms3 [PO [-> [rsp3 DEC3]]].
       
      assert (EOK4 : errno0_ok (close_errno r3 errv3)).
      { destruct r3 as [e3|cv3]; cbn [close_errno]; [| exact EOK3].
        destruct (e3 =? EINTR)%Z; [exact EOK3|].
        destruct (dec_plain_Some _ _ _ DEC3) as (ci3 & _ & HE3). right. rewrite unsigned_lit by lia. lia. }
      destruct PO as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & m4 & -> & MUc & WMc & MI4 & ST4 & ERR4).
      unfold RATP in MUc, ERR4. rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) in MUc by lia. rewrite ?(unsigned_lit (usp0 + -128)) in MUc by lia.
      rewrite ?(unsigned_lit (usp0 + -128)) in ST4 by lia. rewrite ?(unsigned_lit (addr! (AddrUS.d_builtin_tls + 0xc8))) in ERR4 by lia. change ((addr! (AddrUS.d_builtin_tls + 0xc8)) + -164) with (addr! (AddrUS.d_builtin_tls + 0x24)) in MUc, ERR4.
      transport_after_call psegsUS m3 m4 MUc WMc.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_main + 0xfc)))) with (Z_to_bv 64 (addr! (AddrUS.f_main + 0xfc))) by (symmetry; rpc).
      assert (WOKW : Forall (WOK sp0) [(usp0 + -128 - 32, usp0 + -128); ((addr! (AddrUS.d_builtin_tls + 0x24)), (addr! (AddrUS.d_builtin_tls + 0x24)) + 4)]).
      { unfold WOK, LO, RERRNO. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
      assert (P4 : RHEAP s2 [(b, A3, cap3)] m4).
      { eapply (RHEAP_munchW sp0 argv envp VSP); [exact WOKW| exact MUc| exact WMc| | exact P3]. intros iv [<-|[<-|[]]]; cbn [fst snd]; atop_facts; intros; lia. }
      assert (BA4 : BASE' m4) by (eapply (BASE_munch sp0 argv envp uid hw draw TID VSP VARGV VENVP); [exact BA3| exact WOKW| exact MUc| exact WMc| exact MI4| unfold LO; first [exact ST4| replace (usp0 - STK_SPAN) with (usp0 + STK_SPAN_NEG) by lia; exact ST4]]).
      apply implM_ret. apply evt_done. cbn [POSTB]. unfold RDONE.
      do 16 eexists. exists x23, F2, fc2, m4, A3, cap3, P1v, fd. exists DATA3, junk3, (close_errno r3 errv3).
      split; [reflexivity|]. split; [exact HC3|]. split; [| split; [exact FR3| split; [exact BA4| split; [exact ERR4| exact (conj FRM3 EOK4)]]]].
      split; [exact P4|]. split; [exact FA3|]. split; [exact SO3|]. split; [exact HA3|]. split; [exact BLK3|]. split; [exact CAP3|]. split; [exact LEN3| exact BRR3].
  Qed.
End B4.
End CANSEC1.
