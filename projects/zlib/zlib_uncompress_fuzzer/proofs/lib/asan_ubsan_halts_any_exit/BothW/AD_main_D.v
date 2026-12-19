(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Nodes Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Arr FP.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import MonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Common Require Import F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Adapter Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import CMonad CMonadX ProgAC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require AdapterC DriverC HarnessC.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.LibA Require Import ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.BothW Require Import BImg ABase RtCells AProto AMalloc_iface AUri_kit AHarness_iface
     F_syscalls StdioFiles Stdio_kit Stdio_kit2 Stdio_iface F_printf_iface MonadF Strnlen_iface I_printf_formats I_read I_memcpy ADriver_iface AD_kit AD_ctx AD_diag AD_main_A AD_main_B1 AD_main_B2 AD_main_B3 AD_main_B4 AD_main_C.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_halts_any_exit.BothW Require Import CProto CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Notation wz := (Z_to_bv 64).
Notation gpv := (Z_to_bv 64 0x10800).
Notation tpv := (Z_to_bv 64 ATP).

Section CANSEC1. Context {rc : runConstT}.
Local Lemma implMAC_liftA : forall {X} RNG (m : @Monad.M APS X) s Q ms, implMA RNG m s Q ms -> implMAC RNG (clift m) s Q ms.
Proof. intros X RNG m s Q ms H. apply implMAC_lift. exact H. Qed.
Local Lemma implMAC_lift_bindA : forall {X Y} RNG (m : @Monad.M APS X) (f : X -> MC APS Y) s (Q1 : X -> APS -> footprint -> machine_state -> Prop) Q ms,
  implMA RNG m s Q1 ms -> (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMAC RNG' (f a) s' Q ms') -> implMAC RNG (cmbind (clift m) f) s Q ms.
Proof. intros X Y RNG m f s Q1 Q ms H K. eapply implMAC_lift_bind; [exact H| exact K]. Qed.
Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @Monad.M APS Y) (s : APS) Q ms,
  implMA RNG (f a) s Q ms -> implMA RNG (Monad.mbind (Monad.mret a) f) s Q ms.
Proof. intros X Y RNG a f s Q ms H. exact H. Qed.

Section D.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation AMFRAME' := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 J8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; 0x8c4fc] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; 0x8c550] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; 0x8c574] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; 0x8c6a4] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; 0x8c7dc] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; 0x8c870] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).
  Notation GST pc x1 t0 t1 t2 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 2) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Notation ioS := (ioA AAllocAsan).
  Notation BUF' := (BUF AI L).
  Notation RUN0' := (RUN0 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis HUL : HU L.
  Hypothesis TRUN : atarget_run_stmtA AI rng_fs.

  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Definition ABASE2 (mm : amem) : Prop :=
    stk bsegs mm LO (usp + -128) /\ mem_inv bsegs mm /\ AMFRAME' mm /\ ASTAT TID mm /\ stderr_wfile0 mm
    /\ rw_cells bsegs mm ssp_guard [C8 canary].

  Lemma dpost_adrv : forall LB SP m m', aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> adrv_pres AI LB SP m m'.
  Proof.
    intros LB SP m m' HP HS a Ha Hc _. exact (magree_of_dpost _ _ _ _ _ HP HS a Ha Hc).
  Qed.

  Lemma adrv_magree : forall LB SP m m', adrv_pres AI LB SP m m' ->
    magree bsegs (fun a => dcli CI LB SP a /\ ~ rin_ivs atrun_ivs a) m m'.
  Proof. intros LB SP m m' H a Ha [Hc Hn]. exact (H a Ha Hc Hn). Qed.

  Local Ltac not_ivs := unfold atrun_ivs, rin_ivs, AINIT_FLAG, AATX, AATX_N; cbn [fst snd]; lia.

  Lemma ABASE2_after_adrv : forall LB m m',
    adrv_pres AI LB (usp + -128) m m' -> stk bsegs m' LO (usp + -128) -> mem_inv bsegs m' ->
    AMFRAME' m -> ASTAT TID m -> stderr_wfile0 m -> rw_cells bsegs m ssp_guard [C8 canary] ->
    ABASE2 m'.
  Proof.
    intros LB m m' HPR ST' MI' FR AS SE GU.
    pose proof (adrv_magree _ _ _ _ HPR) as AG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
    split; [exact ST'|]. split; [exact MI'|].
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. cbn in Ha.
             split; [apply (stack_dcli AI usp); lia| not_ivs]. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
             - unfold astat_app in Ha. split; [| not_ivs]. left. right; left.
               Ltac tryr2 lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;
                 exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; tauto | cbn; lia].
               repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                 first [ tryr2 0x65cc50 0x65cc58 | tryr2 0x67cf68 0x67cf70 | tryr2 0x67cf88 0x67cf98 
                       | tryr2 0x16b9e0 0x16b9e1 | tryr2 0xd64d0 0xd64d1 | tryr2 0xd3070 0xd3078
                       | tryr2 0x67d3e8 0x67d840 | tryr2 0xd5c20 0xd5c28 | tryr2 0xd5b38 0xd5bc8 | tryr2 0xd5b30 0xd5b38 | tryr2 0xd5a40 0xd5a48
                       | tryr2 0xd7350 0xd7354 | tryr2 0xd5c50 0xd6488 | tryr2 0xd73f0 0xd73f8 ].
             - unfold astat_sh in Ha. split; [| rewrite ?shad_div in Ha; unfold ASHOFF in Ha; not_ivs]. destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22760 0x22780); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22840 0x25300); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22da0 0x246a0); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x246e0 0x24860); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x25340 0x25400); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x60c1c0 0x65c1c0); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0xd5c50 0xd6488); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity]. }
    split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. cbn in Ha.
             split; [apply (ci_drv AI usp DRV_CI LB RSTDERR (RSTDERR + 232)); [unfold drv_img_ranges; cbn; tauto| lia] | not_ivs]. }
    eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. unfold ssp_guard in Ha. cbn in Ha.
    split; [apply (ci_drv AI usp DRV_CI LB 0x67cd38 0x67cd40); [unfold drv_img_ranges; cbn; tauto| unfold ssp_guard; lia] | not_ivs].
  Qed.

  Lemma ABASE2_of_ABASE : forall so mm, ABASE' so mm -> ABASE2 mm.
  Proof. intros so mm (ST & MI & FR & AS & SE & GU & _). repeat (split; [assumption|]). exact GU. Qed.

  Lemma free_return : forall (code : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z)
      x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    0 <= code <= COUNT_MAX ->
    AHEAP AI L RNG (aps_m s) [HB bufp A cap] mm ->
    atx_cellsR mm ->
    ABASE2 mm -> stdout_file mm (aps_so s) -> RNGS' RNG -> aps_ok L s ->
    implMA RNG (afree_M bufp ;;; mret code) s RQEXIT
      (GST8 0x8c69c x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros CR HP1 ATXR B2 SOF RG RK.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH, COUNT_MAX in *.
    pose proof B2 as (ST1 & MI1 & FR1 & AS1 & SE1 & GU1).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG) with (lo := LO) (p := bufp) (A := A) (n := cap); try reflexivity; rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact HP1 | left; reflexivity | exact MI1 | exact ST1 | exact BOT | unfold AFREE_STACK; lia | exact UF_ff0 | exact UF0 | exact RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | exact RK | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    pose proof (AI_hb_ids AI _ _ _ _ _ HP1) as ND.
    rewrite (lb_remove_headA bufp A cap [] ND) in HPR3, HEAP3.
    assert (ATX3 : atx_cellsR m3).
    { eapply atx_cellsR_agree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| | exact ATXR]. intros a Ha. unfold atx_addr, AATX, AATX_N, AAEF_INCB in Ha.
      destruct Ha as [Ha|Ha]; [apply (ci_drv AI usp DRV_CI _ 0x67cd48 0x67cf68); [unfold drv_img_ranges; cbn; tauto| exact Ha] | apply (ci_drv AI usp DRV_CI _ 0x60c190 0x60c1b0); [unfold drv_img_ranges; cbn; tauto| lia]]. }
    assert (BA3 : ABASE2 m3).
    { eapply (ABASE2_after_adrv []); [apply dpost_adrv; [exact HPR3| exact HSP3]| exact ST3| exact MI3| exact FR1| exact AS1| exact SE1| exact GU1]. }
    pose proof BA3 as (_ & _ & FR3 & AS3 & SE3 & GU3).
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG]).
    pose proof RG2' as (RGstk2 & _ & RGimg2 & RGimsh2 & _ & _ & _ & _ & RG02 & _).
    apply implMA_ret. unfold RQEXIT.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary);
      first [exact FR3 | exact ST3 | exact AS3 | exact (atx_exit_of_cellsR _ ATX3) | exact HEAP3 | exact MI3 | exact HT | exact RGimg2 | exact RGimsh2 | exact RG02 | exact GU3 | idtac].
    - rewrite (aps_so_of_rest _ _ SOE3). eapply stdout_file_magree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| | exact SOF].
      intros a [Ha|Ha].
      + apply (ci_drv AI usp DRV_CI _ RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; tauto| exact Ha].
      + apply (ci_drv AI usp DRV_CI _ 0x67d3e8 0x67d840); [unfold drv_img_ranges; cbn; tauto| cbn in Ha |- *; lia].
    - apply stderr_wfile0_file. exact SE3.
    - eapply rng_sub'; [exact RGstk2| lia].
  Qed.

  Lemma phaseDE : forall bufp A cap DATA cw Lc cfg sc s RNG ms,
    RUN0' bufp A cap DATA cw Lc cfg sc s RNG ms ->
    implMAC RNG (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) (map bv_unsigned DATA))) s RQEXIT ms.
  Proof.
    intros bufp A cap DATA cw Lc cfg sc s RNG ms R0.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & junk
                    & -> & HD & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct HD as (LEN6 & LENC & CAPM & _ & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    unfold main_tail. rewrite ECFG.
    apply implMAC_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMAC_bind.
    { eapply (TRUN L RNG RSTK) with (lo := LO) (p := bufp) (cap := cap) (LB := [HB bufp A cap]) (canary := canary);
        rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P0h | left; reflexivity | exact TR | exact HI | exact ST | exact BOT | exact MI | exact FRM | exact RCS | exact ROD | exact RCB
              | exact HUL | exact UM_14c | exact UF_1a0 | exact UM0 | exact UF0 | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
              | exact RRS | exact RRF | exact RRB | reflexivity | idtac ].
      all: try (unfold zlength; rewrite ?length_map; unfold ATARGET_RUN_STACK, AHARNESS_STACK; lia).
      all: first [ intros b [<-|[]]; do 3 eexists; reflexivity
                 | rewrite zbytes_map_unsigned'; exact BLKB
                 | apply map_unsigned_range
                 | rewrite SO0; exact SOF
                 | split; [exact GSSP| exact GU]
                 | clear -G5; Z.div_mod_to_equations; lia
                 | unfold zlength; rewrite length_map; f_equal; lia
                 | eapply rng_sub'; [exact RGstk| lia]
                 | exact RK
                 | atop_facts; lia ]. }
    cbv beta. intros r s1 RNG1 ms1 [LE1 PO].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & DP & HP1 & SOF1 & SSP1 & RK1 & ATXR1).
    rewrite ?(unsigned_lit (usp + -128)) in ST1, DP by lia.
    fix_ret.
    assert (BA2 : ABASE2 m1).
    { eapply (ABASE2_after_adrv [HB bufp A cap]); [exact DP| exact ST1| exact MI1| unfold AMFRAME; exact FR| exact AS| exact SE| exact GU]. }
    assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
    clear DP.
    rewrite main_tail2_fold. apply implMAC_liftA. unfold main_tail2.
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    -
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [| exfalso; rewrite ?unsigned_lit in K by lia; lia].
      zstep. apply evtF_done.
      apply implMA_bind_assoc. eapply implMA_bind; [apply atarget_alloc_count_spec|].
      cbv beta. intros n s2 RNG2 ms2 (-> & -> & -> & ->). apply implMA_retb.
      fix_ret.
      unfold COUNT_MAX. change (if 0 <? 251 then 0 else 251) with 0.
      apply implMA_from_evtF. zstep. zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; rewrite ?unsigned_lit in K2 by lia; lia].
      apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
    -
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implMA_retb.
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
      zstep. zstep. apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
  Qed.
End D.
End CANSEC1.
