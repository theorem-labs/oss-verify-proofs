(** * MgH.MgDrvMain — minigzip's twin (       , 2026-11-03) of GzD/DrvMainGz, the driver's main and exit on GSt
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    (              , 2026-10-20; moved to minigzip's image by        's           ), the run being MgDrvDefs'
    [mg_run] (            's MgP/MgProg [run_mg]) and its contract [rtarget_run_mg_stmt].  The text below is
    DrvMainGz's.

    [main_gz_proof : rmain_gz_stmt]: submission 5's main (P/Drv_main) for port-small's
    [GzInst.GzProg.prog_with_g]: [main_model io_g drv_malloc_g drv_free_g ustage_mg (fun _ => mret tt) run_g
    (mret 0)] from any [GSt] over [ps_init] whose ghost has its fd facts ([GzSt.gfd_ok], kept up to run: read_all
    keeps the ghost), ending in [at_exit] on [gs_p].
    - read_all, the usage line, the two header diagnostics and the frees are state-blind: submission 5's PState
      proofs (main_read_all, main_usage_proof, diagC_exit, free_return) carry over by [GzD.GRef];
    - the header's parse (phaseC) takes the tail as a continuation, and the tail (phaseDE) calls run: both are
      submission 5's proofs again, re-stated on GSt, with the run on GSt the adapter's [rtarget_run_gz_stmt];
    - exit: P/Exit's [exit_from_at_exit] at GSt's stdout getter / setter ([exit_impl_g]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Startup_glue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Startup.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_lib.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_facts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_defs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_A.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_B.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_B2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_B3.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_C.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_main_D.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_stdio_exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import GRef.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgMainModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgMainRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := Tgt_minigzip_fuzzer_ubsan.M.phdrs.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].

(** GSt's stdout getter and setter, and exit on GSt. *)
Lemma g_get_set : forall (g : GSt) so, ps_so (gs_p (set_p (set_so_ps so (gs_p g)) g)) = so.
Proof. intros [[? ? ? ?] ? ?] so; reflexivity. Qed.
Lemma g_set_set : forall (g : GSt) so so',
  set_p (set_so_ps so' (gs_p (set_p (set_so_ps so (gs_p g)) g))) (set_p (set_so_ps so (gs_p g)) g)
  = set_p (set_so_ps so' (gs_p g)) g.
Proof. intros [[? ? ? ?] ? ?] so so'; reflexivity. Qed.
Lemma g_set_get : forall (g : GSt), set_p (set_so_ps (ps_so (gs_p g)) (gs_p g)) g = g.
Proof. intros [[? ? ? ?] ? ?]; reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma exit_impl_g : forall (g : GSt) (Q : Empty_set -> GSt -> machine_state -> Prop) code ms,
  at_exit ps_so code (gs_p g) ms -> implM usegs (exit_model io_g code) g Q ms.
Proof.
  intros g Q code ms H.
  exact (exit_from_at_exit (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
           (MgU.P.F_stdio_exit.stdio_exit_proof (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
              g_get_set g_set_set g_set_get) g Q code ms H).
Qed.

Definition RQEXIT_g (code : Z) (g : GSt) : machine_state -> Prop := at_exit ps_so code (gs_p g).

(** The state-blind pieces. *)
Lemma GRef_diag_free : forall d bufp,
  GRef usegs (io_diag io_g d ;;; drv_free_g bufp ;;; mret 2) (s_diag d ;;; raw_free bufp ;;; mret 2).
Proof.
  intros d bufp. apply GRef_bind; [apply GRef_io_diag|]. intros _.
  apply GRef_bind; [apply GRef_lift|]. intros _. apply GRef_ret.
Qed.

Lemma GRef_free_ret : forall bufp (code : Z),
  GRef usegs (drv_free_g bufp ;;; mret code) (raw_free bufp ;;; mret code).
Proof. intros bufp code. apply GRef_bind; [apply GRef_lift|]. intros _. apply GRef_ret. Qed.

Lemma GRef_usage : forall d, GRef usegs (io_diag io_g d ;;; mret 2) (io_diag io d ;;; mret 2).
Proof. intros d. apply GRef_bind; [apply GRef_io_diag|]. intros _. apply GRef_ret. Qed.

Section Gz.
Context {DS IS : Type}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable MGS : Z.

Local Notation grun := (mg_run (gr_opsMg vsnprintf) gfuel gm_strerrorW).

(** Drv_main_C's main_tail / main_rest on GSt (run is the adapter's). *)
Definition main_tail_g (buf : bptr) (cw cfg : Z) (payload : list Z) : M GSt Z :=
  status <- grun cfg payload ;;
  status' <- (if Z.testbit cw 15 then
                n <- mret 0 ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
              else mret status) ;;
  drv_free_g buf ;;;
  mret status'.

Definition main_rest_g (buf : bptr) (content : list Z) : M GSt Z :=
  let len := zlength content in
  if len <? HDR_MIN then io_diag io_g DShortHdr ;;; drv_free_g buf ;;; mret 2
  else
    let cfg_word := le16 content in
    let config_len := Z.land cfg_word 0x7fff in
    if len <? HDR_MIN + config_len then io_diag io_g DCfgOverrun ;;; drv_free_g buf ;;; mret 2
    else
      let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
      let payload := skipn (Z.to_nat (6 + config_len)) content in
      let cfg := if 0 <? config_len then znth content 2 else 0 in
      (fun _ : Z => mret (St := GSt) tt) bitmap ;;; main_tail_g buf cfg_word cfg payload.

(** minigzip's main model: the input opened sealed (MgMainModel, TL 19:05Z item 2). *)
Definition main_model_g (argv : list (list Z)) : M GSt Z :=
  main_model_mg io_g drv_malloc_g drv_free_g ustage_mg (fun _ => mret tt) grun (mret 0) argv.

Lemma main_model_eq_g : forall (argv : list (list byte)) arg0 arg1, argv = [arg0; arg1] ->
  main_model_g (argv_Z argv)
  = (ra <- read_all_mg io_g drv_malloc_g drv_free_g ustage_mg (map bv_unsigned arg1) ;;
     match ra with RdExit => mret 2 | RdDone buf content => main_rest_g buf content end).
Proof. intros argv arg0 arg1 EARGV. unfold main_model_g, main_model_mg, argv_Z. rewrite EARGV. reflexivity. Qed.

(** GRef's [gref_step] (local to its Section there) and [GRef_read_all], at the sealed read. *)
Local Ltac gref_step_mg :=
  lazymatch goal with
  | |- GRef _ (mbind mget (fun _ => _)) (mbind mget (fun _ => _)) => apply GRef_get_const
  | |- GRef _ (mbind _ _) (mbind _ _) => apply GRef_bind; [| intros ?; cbv beta]
  | |- GRef _ (mret _) (mret _) => apply GRef_ret
  | |- GRef _ munr munr => apply GRef_unr
  | |- GRef _ (msys _ _) (msys _ _) => apply GRef_sys
  | |- GRef _ (lift _) _ => apply GRef_lift
  | |- GRef _ (mloop _ _ _) (mloop _ _ _) => apply GRef_loop; intros ?; cbv beta zeta
  | |- GRef _ (match ?x with _ => _ end) _ => destruct x
  end.

Lemma GRef_read_all_mg : forall rstage path,
  GRef usegs (read_all_mg io_g drv_malloc_g drv_free_g rstage path) (read_all_mg io raw_malloc raw_free rstage path).
Proof.
  intros rstage path. unfold read_all_mg, read_loop_body, drv_malloc_g, drv_free_g. cbv zeta.
  repeat first [ apply GRef_io_diag | gref_step_mg ].
Qed.

Section Phases.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (arg0 arg1 : list byte) (TID : Z) (PAD : list byte) (S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis CEIL : ceil_ok sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis EARGV : argv = [arg0; arg1].
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TRUN : rtarget_run_mg_stmt (gr_opsMg vsnprintf) gfuel gm_strerrorW MGS.
  Hypothesis GZSB : MGS <= 4194304.

  Notation usp0 := (bv_unsigned sp0).
  Notation LO' := (LO sp0).
  Notation BASE' := (BASE sp0 argv envp uid TID).
  Notation FRAME' mm := (MFRAME sp0 argv mm PAD S7 S6 S5 S4).
  Notation RDONE' := (RDONE sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).
  Notation RUN0' := (RUN0 sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).
  Notation POSTB' := (POSTB sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11).

  Notation GST pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) (Z_to_bv 64 (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x568)%Z)) (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom usegs)).

  (** Drv_main_C's phaseC on GSt: the header's parse; the state does not change before the tail. *)
  Lemma phaseC_g : forall bufp content (g : GSt) ms,
    RDONE' bufp content (gs_p g) ms ->
    (forall DATA A cap cw L cfg sc ms1, content = map bv_unsigned DATA -> RUN0' bufp A cap DATA cw L cfg sc (gs_p g) ms1 ->
       implM usegs (main_tail_g bufp cw cfg (skipn (Z.to_nat (6 + L)) content)) g RQEXIT_g ms1) ->
    implM usegs (main_rest_g bufp content) g RQEXIT_g ms.
  Proof.
    intros bufp content g ms RD K.
    destruct RD as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x23 & t3 & t4 & t5 & t6 & F & fc & mm & A & cap & P1v & fd & DATA & junk & errv
                    & -> & HC & BU & FR & BA & EX & ERR & FRM).
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST. pose proof ERR as ERR0. unfold MgU.MallocP.RMallocRep.RERRNO in ERR. pose proof FR as FR0. unfold MFRAME in FR.
    pose proof BU as (P0 & HA & BLK & [CAPR CAPK] & LENR & BR). unfold MAX_INPUT in CAPR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). try (pose proof alloc_ceiling_range as CEIL_RANGE).
    assert (LENZ : zlength content = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    unfold main_rest_g. rewrite LENZ. unfold HDR_MIN.
    remember (length DATA) as nD eqn:HnD.
    pose proof LXS as (G1 & G2). unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in G1, G2. cbv delta [MallocRep.wz] in G1, G2.
    unfold implM. iprefix. zstep. zstep. if_cases K0; zify_cond K0.
    {
      replace (Z.of_nat nD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g RQEXIT_g msx) end.
      apply (GRef_diag_free DShortHdr bufp g RQEXIT_g).
      eapply (diagC_exit sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL HT FREE FWR DShortHdr s_short S_SHORT);
        [reflexivity| apply s_short_ro| reflexivity| apply lit_range
        | unfold S_SHORT; lia| unfold S_SHORT; lia| exact P0| exact EX| exact FR0| exact BA| exact ERR0]. }

    replace (Z.of_nat nD <? 6) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    destruct (list6 DATA ltac:(lia)) as (d0 & d1 & d2 & d3 & d4 & d5 & rest & ED). subst DATA. subst content.
    pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1. pose proof (byte_range d2) as Rd2.
    rewrite le16_cons.
    remember (bv_unsigned d0 + bv_unsigned d1 * 256) as cw eqn:Ecw.
    assert (RL : 0 <= Z.land cw 32767 <= cw) by (rewrite land15_mod; Z.div_mod_to_equations; lia).
    pose proof (u8ro_read usegs mm _ _ 1 d1 (wa (A + 1)) BLKB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read usegs mm _ _ 0 d0 (wa (A + 0)) BLKB eq_refl ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.

    zstep. zstep. zstep.
    replace (bv_unsigned (sxb d1)) with ((sx8 (bv_unsigned d1)) mod 2^64) by (unfold sxb; rewrite Z_to_bv_unsigned, signed_byte; reflexivity).
    rewrite (cfg15_Z _ _ Rd0 Rd1). rewrite <- Ecw.
    remember (Z.land cw 32767) as L eqn:EL.
    zstep. zstep. if_cases K1; zify_cond K1.
    {
      replace (Z.of_nat nD <? 6 + L) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g RQEXIT_g msx) end.
      apply (GRef_diag_free DCfgOverrun bufp g RQEXIT_g).
      eapply (diagC_exit sp0 argv envp uid TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL HT FREE FWR DCfgOverrun s_over S_OVER);
        [reflexivity| apply s_over_ro| reflexivity| apply lit_range
        | unfold S_OVER; lia| unfold S_OVER; lia| exact P0| exact EX| exact FR0| exact BA| exact ERR0]. }
    replace (Z.of_nat nD <? 6 + L) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    zstep. zstep.

    destruct (skipn4 (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) (Z.to_nat (2 + L)) ltac:(cbn [length] in *; lia)) as (q0 & q1 & q2 & q3 & rest' & EQ4).
    pose proof (byte_range q0) as Rq0. pose proof (byte_range q1) as Rq1. pose proof (byte_range q2) as Rq2. pose proof (byte_range q3) as Rq3.
    assert (QB : bytes_at usegs mm (A + 2 + L) (q0 :: q1 :: q2 :: q3 :: rest')).
    { rewrite <- EQ4. rewrite <- (firstn_skipn (Z.to_nat (2 + L)) (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) in BLKB.
      apply bytes_at_app in BLKB. destruct BLKB as [_ X]. rewrite length_firstn in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (2 + L)) (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)))) with (A + 2 + L) in X by (cbn [length] in *; lia). exact X. }
    assert (SH1 : 0 <= Z.shiftl (bv_unsigned q1) 8 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH2 : 0 <= Z.shiftl (bv_unsigned q2) 16 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH3 : 0 <= Z.shiftl (bv_unsigned q3) 24 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    pose proof (u8ro_read usegs mm _ _ 1 q1 (wa (A + 2 + L + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read usegs mm _ _ 0 q0 (wa (A + 2 + L)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read usegs mm _ _ 2 q2 (wa (A + 2 + L + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    pose proof (u8ro_read usegs mm _ _ 3 q3 (wa (A + 2 + L + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
    zstep. clear R3. cbv beta.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.

    zstep. zstep.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x160)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x160)%Z)) by (symmetry; rpc).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g RQEXIT_g msx) end.
    apply implM_retb.
    replace (Z_to_bv 64 (A + 2 + L + 4)) with (Z_to_bv 64 (A + 6 + L)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD + - L + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - L)) by (f_equal; lia).
    replace (sxb d1) with (Z_to_bv 64 (sx8 (bv_unsigned d1))) by (unfold sxb; rewrite signed_byte; reflexivity).
    eapply (K (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) A cap cw L _ (sx8 (bv_unsigned d1))); [reflexivity|].
    unfold RUN0. do 20 eexists. exists junk, errv. split; [reflexivity|].
    split.
    { unfold HDR. cbn [length] in *. rewrite le16_cons, znth2_cons. unfold MAX_INPUT.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BR|]. split; [lia|]. split; [exact EL|].
      split; [rewrite EL, land15_mod; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact Ecw|]. split; [reflexivity|].
      split; [destruct (0 <? L); lia|].
      split; [unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia|].
      rewrite Ecw, (testbit15 _ _ Rd0 Rd1). unfold sx8.
      destruct (Z.ltb_spec (bv_unsigned d1) 128); [rewrite (proj2 (Z.leb_gt _ _)) by lia; symmetry; apply Z.ltb_ge; lia | rewrite (proj2 (Z.leb_le _ _)) by lia; symmetry; apply Z.ltb_lt; lia]. }
    split; [exact P0|]. split; [rewrite HnD in BLK; exact BLK|]. split; [exact FR0|]. split; [exact BA|]. split; [exact EX|]. split; [exact ERR0| exact FRM].
  Qed.

  (** Drv_main_D's phaseDE on GSt: the run is the adapter's ([rtarget_run_gz_stmt]), then the buffer's free. *)
  Lemma phaseDE_g : forall bufp A cap DATA cw L cfg sc (g : GSt) ms,
    RUN0' bufp A cap DATA cw L cfg sc (gs_p g) ms -> gfd_ok g ->
    implM usegs (main_tail_g bufp cw cfg (skipn (Z.to_nat (6 + L)) (map bv_unsigned DATA))) g RQEXIT_g ms.
  Proof.
    intros bufp A cap DATA cw L cfg sc g ms R0 GFD.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & x23 & t3 & t4 & t5 & t6 & F & fc & mm & junk & errv
                    & -> & HD & P0 & BLK & FR & BA & EX & ERR & FRM).
    pose proof (sp_facts sp0 VSP CEIL) as SF. unfold LO in SF. try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BA as (ST & MI & ES & AUX & SSP & LXS & IMG). unfold LO in ST. pose proof ERR as ERR0. unfold MgU.MallocP.RMallocRep.RERRNO in ERR. pose proof FR as FR0. unfold MFRAME in FR.
    pose proof EX as (SOF & SE & FL & IB).
    pose proof ES as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & GOT & _ & _).
    destruct HD as (LEN6 & LENC & CAPM & BR & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BR as (BR1 & BR2 & BR3 & BR4 & BR5). try (pose proof alloc_ceiling_range as CEIL_RANGE).
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    unfold main_tail_g. rewrite ECFG.
    unfold implM. iprefix. zstep. zstep. zstep. zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g RQEXIT_g msx) end.
    eapply implM_bind.
    { unfold rtarget_run_mg_stmt, mg_run, RTARGET_RUN in TRUN.
      eapply TRUN with (lo := usp0 - 6144513) (B := usp0) (p := bufp) (cap := cap) (errv := errv);
        rewrite ?(unsigned_lit (usp0 + -128)) by lia.
      - exact P0.
      - left; reflexivity.
      - unfold to_bytes. rewrite zbytes_map_unsigned'. exact BLKB.
      - apply map_unsigned_range.
      - unfold zlength. rewrite length_map. lia.
      - lia.
      - lia.
      - unfold zlength. rewrite length_map. lia.
      - exact LXS.
      - exact FL.
      - exact SE.
      - exact SSP.
      - destruct ES as (_ & _ & _ & _ & _ & _ & _ & OH & _ & _ & _ & _ & OL & _). split; [exact OL| exact OH].
      - destruct ES as (XTD & _). exists TID. split; [| lia].
        lazymatch type of XTD with rw_cells _ _ _ (?c1 :: ?c2 :: ?c3 :: ?c4 :: ?rest) =>
          change (c1 :: c2 :: c3 :: c4 :: rest) with ([c1; c2; c3; c4] ++ rest) in XTD end.
        apply (proj1 (rw_cells_app _ _ _ _ _)) in XTD. destruct XTD as [_ XT]. cbn [cells_size csize Nat.add] in XT. exact XT.
      - destruct ES as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LC). exact LC.
      - exact SOF.
      - destruct ES as (XTD & XLK & _). exists (wz (symaddr Symbols.Ubsan.s_builtin_tls)), (wz (symaddr Symbols.Ubsan.s_builtin_tls)), (wz (symaddr Symbols.Ubsan.s_builtin_tls)), (wz 0), TID. split; [exact XTD| split; [exact HT| exact XLK]].
      - exact IB.
      - exact GOT.
      - exact AUX.
      - lia.
      - lia.
      - exact ST.
      - lia.
      - unfold GLOBALS_TOP. lia.
      - unfold RTARGET_RUN_STACK_MG. lia.
      - unfold RATP. cbv delta [MallocRep.wz]. rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia). unfold MgU.MallocP.RMallocRep.RATP. cbn [Z.add]. exact ERR.
      - reflexivity.
      - exact MI.
      - exact FRM.
      - lia.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - cbv delta [MallocRep.wz]. f_equal. unfold zlength. rewrite length_map. lia.
      - exact GFD.
      - pose proof VSP as (VL & VH & _). unfold sp_window_lo, sp_window_hi in VL, VH.
        rewrite ?unsigned_lit by lia. lia. }
    cbv beta. intros r g1 ms1 PO.
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1 & errv1
                    & -> & RR & MI1 & FRM1 & ST1 & ERR1 & AUX1 & [LK1 P1] & LXS1 & FL1 & SE1 & SSP1 & SOF1 & IB1 & DP & OFL1).
    rewrite ?(unsigned_lit (usp0 + -128)) in ST1 by lia. rewrite ?(unsigned_lit (usp0 + -128)) in DP by lia.
    unfold RATP in ERR1. cbv delta [MallocRep.wz] in ERR1. rewrite ?(unsigned_lit MgU.MallocP.RMallocRep.RATP) in ERR1 by (unfold MgU.MallocP.RMallocRep.RATP; lia). unfold MgU.MallocP.RMallocRep.RATP in ERR1. cbn [Z.add] in ERR1.
    cbv delta [MallocRep.wz].
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x174)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x174)%Z)) by (symmetry; rpc).
    pose proof (agree_of_lx_pres _ _ _ _ _ DP) as AG.
    assert (FR1 : FRAME' m1).
    { unfold MFRAME. eapply rw_cells_agree; [exact AG| exact FR|]. intros a Ha. cbn in Ha. apply stack_client; [lia|].
      unfold DRVW, MgU.MgH.MgCallees2.OFL_IV, MgU.MgS.Fdopen.OFL_HEAD, LXW_ZH, LXW_STDERR, ZH_STATICS, LX_STDERR_FILE, RINIT_FLAG, RATX_FIN. cbn. lia. }
    (* ESTAT after the run: every cell from the driver's preserved bytes but the open-file list head, which the
       harness rewrites and leaves at 0 (the post's [ofl_cells]). *)
    assert (ES1 : ESTAT TID m1).
    { destruct ES as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14).
      unfold ESTAT, RGOT_LLVMINIT in *.
      Ltac tre1 AG A := eapply rw_cells_agree; [exact AG| exact A|]; intros a Ha; cbn in Ha; split;
        [ unfold DRVW, MgU.MgH.MgCallees2.OFL_IV, MgU.MgS.Fdopen.OFL_HEAD, LXW_ZH, LXW_STDERR, ZH_STATICS, LX_STDERR_FILE, RINIT_FLAG, RATX_FIN; cbn; lia
        | right; right; unfold ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; lia ].
      split; [tre1 AG A1|]. split; [tre1 AG A2|]. split; [tre1 AG A3|]. split; [tre1 AG A4|].
      split; [tre1 AG A5|]. split; [tre1 AG A6|]. split; [tre1 AG A7|]. split; [exact (proj2 OFL1)|].
      split; [tre1 AG A9|]. split; [tre1 AG A10|]. split; [tre1 AG A11|]. split; [tre1 AG A12|].
      split; [tre1 AG A13| tre1 AG A14]. }
    assert (BA2 : BASE2 sp0 TID m1) by (split; [unfold LO; exact ST1| split; [exact MI1| split; [exact ES1| split; [exact AUX1| split; [exact SE1| exact (rdrv_statics_of _ _ IB1)]]]]]).
    clear AG DP.
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    -
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      unfold implM. iprefix. zstep. if_cases K; zify_cond K; [| exfalso; lia].

      zstep. zstep. zstep.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x184)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_main + 0x184)%Z)) by (symmetry; rpc).
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g1 RQEXIT_g msx) end.
      apply implM_bind_assoc. apply implM_retb. apply implM_retb. unfold COUNT_MAX. cbn [Z.ltb].
      unfold implM. iprefix. zstep. zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; rewrite ?unsigned_lit in K2 by lia; lia].
      apply evt_done. lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g1 RQEXIT_g msx) end.
      apply (GRef_free_ret bufp _ g1 RQEXIT_g).
      eapply (free_return sp0 argv TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL HT FREE);
        [lia| exact P1| exact FR1| exact BA2| exact SOF1| unfold MgU.MallocP.RMallocRep.RERRNO; exact ERR1].
    -
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implM_retb.
      unfold implM. iprefix. zstep. if_cases K; zify_cond K; [exfalso; lia|].
      zstep. zstep.
      apply evt_done. lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm g1 RQEXIT_g msx) end.
      apply (GRef_free_ret bufp _ g1 RQEXIT_g).
      eapply (free_return sp0 argv TID PAD S4 S5 S6 S7 S8 S9 S10 S11 VSP CEIL HT FREE);
        [lia| exact P1| exact FR1| exact BA2| exact SOF1| unfold MgU.MallocP.RMallocRep.RERRNO; exact ERR1].
  Qed.
End Phases.

Section Main.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWX : fwritex_stderr_stmt.
  Hypothesis SWF : stdio_write_flush_stmt.
  Hypothesis FWR : @fwrite_diag_stmt PState.
  Hypothesis TRUN : rtarget_run_mg_stmt (gr_opsMg vsnprintf) gfuel gm_strerrorW MGS.
  Hypothesis GZSB : MGS <= 4194304.

  Lemma main_from_P1_g : forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (arg0 arg1 : list byte) (TID : Z) ms (g0 : GSt),
    gs_p g0 = ps_init (reservedZ usegs) -> gfd_ok g0 ->
    valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp -> launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn -> argv = [arg0; arg1] -> 0 < TID < 4194304 ->
    P1 sp0 argv envp uid TID ms ->
    implM usegs (ra <- read_all_mg io_g drv_malloc_g drv_free_g ustage_mg (map bv_unsigned arg1) ;;
                 match ra with RdExit => mret 2 | RdDone buf content => main_rest_g buf content end)
          g0 RQEXIT_g ms.
  Proof.
    intros sp0 argv envp uid arg0 arg1 TID ms g0 G0 GFD0 VSP CEIL VARGV VENVP GEOM EARGV HT HP1.
    destruct HP1 as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & mm & pad
                     & -> & FR & BA & HP & ERR & SOF & SE & FL & IFL & SG).
    eapply implM_bind.
    { apply (GRef_implM usegs _ _ g0 (POSTB sp0 argv envp uid TID pad s4 s5 s6 s7 s8 s9 s10 s11) _ (GRef_read_all_mg ustage_mg _)).
      rewrite G0.
      eapply (main_read_all_mg sp0 argv envp uid arg0 arg1 TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL VARGV VENVP GEOM EARGV HT MALLOC FREE FPR FWX SWF FWR);
        [exact FR| exact BA| exact HP| | | exact SG| ].
      - split; [exact SOF|]. split; [exact SE|]. split; [exact FL| exact IFL].
      - unfold RATP in ERR. cbv delta [MallocRep.wz] in ERR. unfold errno_addr in ERR. rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) in ERR by (unfold MgU.MallocP.RMallocRep.RATP; lia).
        unfold MgU.MallocP.RMallocRep.RERRNO. unfold MgU.MallocP.RMallocRep.RATP in ERR. cbn [Z.add] in ERR. exact ERR.
      - reflexivity. }
    cbv beta. intros ra g' ms' [PB [EFD EFS]]. pose proof (gfd_ok_same g0 g' EFD EFS GFD0) as GFD'.
    destruct ra as [|buf content]; cbn [POSTB] in PB.
    - apply implM_ret. apply evt_done. exact PB.
    - eapply (phaseC_g sp0 argv envp uid TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL HT FREE FWR); [exact PB|].
      intros DATA A cap cw L cfg sc ms1 HC R0. rewrite HC.
      exact (phaseDE_g sp0 argv envp uid TID pad s4 s5 s6 s7 s8 s9 s10 s11 VSP CEIL HT FREE TRUN GZSB buf A cap DATA cw L cfg sc g' ms1 R0 GFD').
  Qed.

  (** Driver_iface's rmain_stmt on GSt, from any state over submission 5's initial PState. *)
  Definition rmain_gz_stmt : Prop :=
    forall (sp0 : word) (argv envp : list (list byte)) (uid : word) (ms : machine_state) (g0 : GSt),
      gs_p g0 = ps_init (reservedZ usegs) -> gfd_ok g0 ->
      valid_sp sp0 -> ceil_ok sp0 -> valid_argv argv -> valid_envp envp ->
      entry_stack_fits sp0 argv envp ->
      launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn ->
      at_main sp0 argv envp uid ms ->
      implM usegs (main_model_g (argv_Z argv)) g0 RQEXIT_g ms.

  Theorem main_gz_proof : rmain_gz_stmt.
  Proof.
    unfold rmain_gz_stmt. intros sp0 argv envp uid ms g0 G0 GFD0 VSP CEIL VARGV VENVP FITS GEOM AM.
    destruct (Z.eq_dec (Z.of_nat (length argv)) 2) as [E2|NE2].
    2:{ unfold main_model_g, main_model_mg.
        replace (Z.of_nat (length (argv_Z argv)) =? 2) with false by (symmetry; apply Z.eqb_neq; unfold argv_Z; rewrite length_map; exact NE2). cbn [negb].
        pose proof (main_usage_proof FPR FWX SWF sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM NE2 AM) as U.
        rewrite <- G0 in U.
        eapply implM_mono; [exact (GRef_implM usegs _ _ g0 _ ms (GRef_usage _) U)|]. intros a g ms' [H _]. exact H. }
    destruct argv as [|arg0 [|arg1 [|x l]]] eqn:EARGV; cbn in E2; try lia. rewrite <- EARGV in *.
    rewrite (main_model_eq_g argv arg0 arg1 EARGV).
    destruct (main_to_P1_proof sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ltac:(rewrite EARGV; reflexivity) AM) as (TID & HT & EV).
    eapply implM_evt; [exact EV|]. cbv beta. intros ms' HP1.
    exact (main_from_P1_g sp0 argv envp uid arg0 arg1 TID ms' g0 G0 GFD0 VSP CEIL VARGV VENVP GEOM EARGV HT HP1).
  Qed.
End Main.
End Gz.
End WithCeiling0.
