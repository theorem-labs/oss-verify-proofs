(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5D.DrvMainA3 — DRAFT r3 (      ,           ; the ASan driver walk (b), form (ii)).  NEW, in             
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)

    r3: THE MAIN WALK [rmain_walkA]: from main's entry (DrvMainA1.STARTM) the code refines the round trip's driver model
    (Driver_rt.main_model at rmalloc / rfree / g_read_stage / alloc_init / run / alloc_count) up to exit's entry
    (DrvMainA1.EXITM), for any [run] meeting rtarget_run_stmtA (A5: rtarget_run_A).  Pieces:
    - r1 the read loop: [rd_entryA] / [rd_bodyA] (room left, grow by malloc / memcpy / free, too big), [rd_loopA] by
      fuel, [rd_runA] from read's entry; READ_FUEL_S unrolls READ_FUEL without computing it;
    - r2 read_all: [main_to_openA] (main's prologue to open's entry), [rd_allA] (open: cannot open / opened, malloc,
      the loop, close), with DrvErrnoA.errno_any for CLX's errno cell after close;
    - r3 the header checks ([diag_tailA]: fwrite, free, return 2), the good header (alloc_init, run by TRUN, the count
      path, [ret_tailA]: free(buf), main's return into exit).

    Part 3 (r0): the read loop's READ step.  From read's entry (the carried D_loopdefs' RL, at a
    symbolic fd) through READ (unit-d's read_implA) to the three outcomes of the model's read node:
    - an error: the error tail (DrvMainA2.diag_exitA, "read error") and exit(2);
    - end of file: close's entry ([at_closing], the carried RDONE);
    - n >= 1 bytes: memcpy(buf + len, stage, n) by MEMCPY, to memcpy's return ([at_copied], the carried RMEM's end).
    The model step is read_loop_body's tail after the grow check ([rd_read_part]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Nodes Asan.Lib.RzCPS Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Lib.ITreeLeaf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Driver.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_usage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_dir.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_loopdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainWalkA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvErrnoA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_tpre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DiagIoIfaceA.
(* r4: the J kit and the J-form callees *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvTRunJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.DrvMainJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.DiagIoIfaceJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA. Local Notation symaddr x :=
  ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, g_read_stage in *; lia.

Lemma implM_getb : forall {B} (f : PState -> ubsan_halts.Spec.Monad.M PState B) (s : PState) Q ms,
  ubsan_halts.Spec.Monad.implM asegs (f s) s Q ms -> ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind
    ubsan_halts.Spec.Monad.mget f) s Q ms.
Proof. intros B f s Q ms H. exact H. Qed.

Lemma msys_leaf : forall {A} (n : node) (dec : resp -> option A) (s : PState) a s',
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Lib.ITreeLeaf.tleaf ((ubsan_halts.Spec.Monad.msys n dec)
    s) (Ok (a, s')) -> exists rsp, dec rsp = Some a /\ s' = s.
Proof.
  intros A n dec s a s' H. unfold ubsan_halts.Spec.Monad.msys, enode in H. cbn in H. destruct H as [rsp H]. exists rsp.
  destruct (dec rsp); cbn in H; inversion H; subst; auto.
Qed.

(** READ_FUEL is a successor (stated without computing its 2^29-sized nat) *)
Lemma READ_FUEL_S : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.READ_FUEL = S
  (Z.to_nat (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT + 15)).
Proof.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.READ_FUEL. rewrite <-
    Z2Nat.inj_succ by (unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; lia).
  apply (f_equal Z.to_nat). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT. lia.
Qed.

(** r3: header facts (copies of W5P/P/Drv_main_C's le16_cons / testbit15 and W5D/A/D_file3's string facts, at the
    model's own message text) *)
Lemma length_argv_Z' : forall argv, length (argv_Z argv) = length argv.
Proof. intros argv. unfold argv_Z. apply length_map. Qed.

Lemma le16_cons' : forall d0 d1 (r : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.le16 (map bv_unsigned (d0 :: d1 ::
  r)) = bv_unsigned d0 + bv_unsigned d1 * 256.
Proof. intros. reflexivity. Qed.

Lemma testbit15' : forall c0 c1, 0 <= c0 < 256 -> 0 <= c1 < 256 -> Z.testbit (c0 + c1 * 256) 15 = (128 <=? c1).
Proof.
  intros c0 c1 H0 H1. rewrite Z.testbit_eqb by lia. change (2 ^ 15) with 32768.
  replace ((c0 + c1 * 256) / 32768) with (c1 / 128) by (Z.div_mod_to_equations; nia).
  destruct (Z.leb_spec 128 c1).
  - replace (c1 / 128) with 1 by (Z.div_mod_to_equations; nia). reflexivity.
  - replace (c1 / 128) with 0 by (Z.div_mod_to_equations; nia). reflexivity.
Qed.

Lemma short_len' : Z.of_nat (length (concat pieces_short_hdr)) = 31. Proof. reflexivity. Qed.
Lemma over_len' : Z.of_nat (length (concat pieces_cfg_overrun)) = 31. Proof. reflexivity. Qed.
Lemma short_range' : Forall (fun c => 0 <= c < 256) (concat pieces_short_hdr).
Proof. vm_compute. repeat constructor; discriminate. Qed.
Lemma over_range' : Forall (fun c => 0 <= c < 256) (concat pieces_cfg_overrun).
Proof. vm_compute. repeat constructor; discriminate. Qed.
Lemma short_ro' : ro_bytes_b asegs S_SHORT (map (Z_to_bv 8) (concat pieces_short_hdr)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma over_ro' : ro_bytes_b asegs S_OVER (map (Z_to_bv 8) (concat pieces_cfg_overrun)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma short_at' : forall m, mem_inv asegs m -> bytes_at asegs m S_SHORT (map (Z_to_bv 8) (concat pieces_short_hdr)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold S_SHORT; lia| rewrite length_map, short_len'; unfold S_SHORT; lia|].
  apply ro_bytes_b_sound. exact short_ro'.
Qed.
Lemma over_at' : forall m, mem_inv asegs m -> bytes_at asegs m S_OVER (map (Z_to_bv 8) (concat pieces_cfg_overrun)).
Proof.
  intros m MI. apply ro_bytes_at; [exact MI| unfold S_OVER; lia| rewrite length_map, over_len'; unfold S_OVER; lia|].
  apply ro_bytes_b_sound. exact over_ro'.
Qed.

(* r3: W5D/A/D_hdr's main_ret_walk with the floor premise at target_run's lo-form room (lo + LOFIT + 160 <= usp)
   in place of the CPS world's lo + 2^20 <= usp *)
Lemma main_ret_walk' : forall (usp : Z) (gp s0 s1 p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (m : word -> option byte) (lo : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) junk,
  stk asegs m lo (usp - 80) -> SEGTOP_A <= lo -> lo + (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x37820)%Z) <= usp -> usp mod 16 = 0 -> usp <= 2^47 ->
  rw_cells asegs m (usp - 80) [CB 8 junk; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 (Z_to_bv 64 MAIN_RA)] ->
  mem_inv asegs m ->
  evt asegs (fun ms' => ms' = entry_st (Z_to_bv 64 (symaddr Symbols.Asan.s___copy_tls)) (Z_to_bv 64 usp) gp (Z_to_bv 64 TP_A) t0 t1 t2
                                    c0 c1 s0 a1 a2 a3 a4 a5 a6 a7
                                    c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_exit m
       /\ stk asegs m lo usp)
    (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7
             p1 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) fc None m (seg_rom asegs)).
Proof.
  intros until junk. intros ST SL LO U16 UT FR MI.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; lia).
  do 12 step.
  rewrite (ret_pc_even MAIN_RA) by (unfold MAIN_RA; lia).
  unfold MAIN_RA. step.
  release_frame FR ST usp.
  apply evt_done. split; [| exact ST].
  unfold entry_st. replace (usp - 80 + 80) with usp by lia. reflexivity.
Qed.

(* r1: a copy of              's (that file is not in this cone) *)
Lemma live_remove_second : forall nb n1 buf n2, nb <> buf -> live_remove buf [(nb, n1); (buf, n2)] = [(nb, n1)].
Proof.
  intros nb n1 buf n2 H. unfold live_remove. cbn. apply Z.eqb_neq in H. rewrite H. cbn. rewrite Z.eqb_refl. reflexivity.
Qed.

Section MainA3.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable argvb : list (list byte).
Hypothesis AF : art_facts RT.
Hypothesis AF_DRV : forall Σ m, ART RT Σ m -> drv_consts m.
Hypothesis FPR : @fprintf_diag_implA RT OUT_rep ERR_rep IO_FP PState.
Hypothesis READ : @read_implA RT PState.
Hypothesis MCPY : memcpy_evtA RT.
Hypothesis VARGV : valid_argv argvb.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis XENV_loc : fp_local XENV_FP XENV.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Variable ptrD : Type.
Variable paddr : ptrD -> Z.
(* r1: the grow step's allocator (road (A)'s raw_mallocA / raw_freeA at A5) and the driver's credit fact *)
Variable rmalloc : Z -> ubsan_halts.Spec.Monad.M PState (option ptrD).
Variable rfree : ptrD -> ubsan_halts.Spec.Monad.M PState unit.
Hypothesis MALL : malloc_implA RT ps_so rmalloc paddr.
Hypothesis FREE : free_implA RT ps_so rfree paddr.
Hypothesis CF_DRV : LOOPMAX + COPYMAX + 4 * FUZZ_COST <= CREDIT_DRV.
(* r2: read_all's open and close (unit-d's DiagIoIfaceA) *)
Hypothesis OPN : @open_implA RT PState.
Hypothesis CLS : @close_implA RT PState.
(* r3: the header diagnostics (fwrite) and the round trip's target_run (A5: rtarget_run_A at run_gA) *)
Hypothesis FWR : @fwrite_diag_implA RT OUT_rep ERR_rep IO_FP PState.
Variable run : Z -> list Z -> ubsan_halts.Spec.Monad.M PState Z.
Hypothesis TRUN : rtarget_run_stmtA RT OUT_rep ERR_rep XENV LIB run.

Notation EXITMA := (EXITM RT OUT_rep ERR_rep XENV).
Notation BODY fd pathZ :=
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_loop_body
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io rmalloc rfree g_read_stage fd
  pathZ).

(** ** The states *)
Definition at_rdentry (usp path fd buf cap len : Z) (gp s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a3 a4 a5 a6 a7 s7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
    ms = entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
           (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (Z.min (cap - len) 65536)) a3 a4 a5 a6 a7
           (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc e_read m.

Definition at_copied (usp path fd buf cap len n : Z) (gp s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
    ms = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x80)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
                 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
                 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x80)%Z)) fc None m
            (seg_rom asegs).

Definition at_closing (usp path fd buf cap len : Z) (gp s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
    ms = entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf)
           (Z_to_bv 64 fd) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
           (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_close m.

(** the loop invariant: main's context with the path, the runtime's one live block (the buffer), its bytes *)
Definition LOOPINV (Σ : rts RT) (usp ap path fd buf cap : Z) (cb : list byte) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem)
    : Prop :=
  DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m /\ path_slack argvb m path
  /\ LOOPS RT Σ usp buf cap /\ bytes_at asegs m buf cb /\ Z.of_nat (length cb) <= cap /\ cap_ok cap
  /\ 3 <= fd <= 4096 /\ Z.of_nat (length argvb) = 2.

(** the read loop's body result, as the machine reaches it *)
Definition POSTB (usp ap path fd : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st ptrD +
      @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (ms' : machine_state) : Prop :=
  ps_so s' = stdout_init /\
  match r with
  | inl st' => exists (Σ' : rts RT) (q : ptrD) (cap len n : Z) (cb : list byte) (m' : mem),
      st' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned
        cb) /\ LOOPINV Σ' usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m'
      /\ Z.of_nat (length cb) = len + n /\ 0 <= len /\ 0 < n /\ at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m' ms'
  | inr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdExit => EXITMA 2 s' ms'
  | inr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdDone q content) => exists
    (Σ' : rts RT) (cap : Z) (cb : list byte) (m' : mem),
      content = map bv_unsigned cb /\ LOOPINV Σ' usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m'
      /\ Z.of_nat (length cb) < cap /\ at_closing usp path fd (paddr q) cap (Z.of_nat (length cb)) gp s8 s9 s10 s11 m' ms'
  end.

(** read_loop_body's tail after the grow check *)
Definition rd_read_part (fd : Z) (pathZ : list Z) (len : Z) (st1 :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st ptrD)
    : ubsan_halts.Spec.Monad.M PState
      (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st ptrD +
      @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) :=
  ubsan_halts.Spec.Monad.mbind ubsan_halts.Spec.Monad.mget (fun _ =>
    ubsan_halts.Spec.Monad.mbind (ubsan_halts.Spec.Monad.msys (NRead fd g_read_stage (Z.min
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap st1 - len) 65536))
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read
                        g_read_stage (Z.min
                        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap st1 -
                        len) 65536)))
      (fun a => match a with
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdErr _ =>
                  ubsan_halts.Spec.Monad.mbind
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.io_diag
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError pathZ))
                  (fun _ => ubsan_halts.Spec.Monad.mret (inr
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdExit))
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdData bs =>
                    if (length bs =? 0)%nat then ubsan_halts.Spec.Monad.mret (inr
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdDone
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf st1)
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content
                      st1)))
                    else ubsan_halts.Spec.Monad.mret (inl
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf st1)
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap st1)
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content st1
                      ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.u8s_of_bytes
                      bs)))
                end)).

(** the path's diagnostic arguments (cannot open / read error) *)
Lemma path_diag_args : forall (Σ : rts RT) (m : mem) (usp ap path lo fmt : Z) (d :
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.diag_msg),
  (d = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DCannotOpen (map bv_unsigned
    (path_b argvb)) /\ fmt = FMT_cannot_open)
  \/ (d = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError (map bv_unsigned
    (path_b argvb)) /\ fmt = FMT_read_error) ->
  Z.of_nat (length argvb) = 2 -> ART RT Σ m -> rt_vsh RT Σ = [] -> lo = rt_sp0 RT Σ - ASTK ->
  usp <= rt_sp0 RT Σ -> rt_sp0 RT Σ - ASTK + 0x100000 <= usp -> usp < ap -> ap < path ->
  path + Z.of_nat (length (path_b argvb)) + 1 <= USTACK_TOP - 10 -> bytes_at asegs m path (path_b argvb ++ [Z_to_bv 8 0]) ->
  path_slack argvb m path ->
  diag_argsA RT Σ d m (Z_to_bv 64 (usp - 80)) lo (Z_to_bv 64 fmt) (Z_to_bv 64 path).
Proof using AF VARGV.
  intros Σ m usp ap path lo fmt d HD HL ART0 HV LOE USP0 SPW UA Hap Hhi HB (slack & SL1 & SL2 & SL3).
  destruct (path_b_facts argvb VARGV HL) as (NZ & _ & _ & LEN).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (EP : bv_unsigned (Z_to_bv 64 path) = path) by (apply unsigned_lit; ul).
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (ARGS : exists (bs slack : list byte),
            map bv_unsigned bs = map bv_unsigned (path_b argvb) /\ bytes_at asegs m (bv_unsigned (Z_to_bv 64 path)) (bs ++ [Z_to_bv 8 0])
            /\ ~ In (Z_to_bv 8 0) bs /\ Z.of_nat (length bs) < 131072
            /\ checked_src RT Σ m (Z_to_bv 64 (usp - 80)) lo (bv_unsigned (Z_to_bv 64 path)) (Z.of_nat (length bs) + 1)
            /\ bv_unsigned (Z_to_bv 64 (usp - 80)) <= bv_unsigned (Z_to_bv 64 path)
            /\ bytes_at asegs m (bv_unsigned (Z_to_bv 64 path) + Z.of_nat (length bs) + 1) slack
            /\ (- (bv_unsigned (Z_to_bv 64 path) + Z.of_nat (length bs) + 1)) mod 8 <= Z.of_nat (length slack)
            /\ bv_unsigned (Z_to_bv 64 path) + Z.of_nat (length bs) + 1 + Z.of_nat (length slack) <= USTACK_TOP - 8).
  { exists (path_b argvb), slack. rewrite EP, EU. split; [reflexivity|]. split; [exact HB|]. split; [exact NZ|].
    split; [lia|]. split; [split|].
    - intros _. split.
      + apply (af_acc_stack RT AF Σ m _ _ ART0); rewrite ?(rt_ceil_nil RT Σ HV); ul.
      + right. right. left. ul.
    - right. lia.
    - split; [lia|]. split; [exact SL1|]. split; [exact SL2| exact SL3]. }
  destruct HD as [(-> & ->)|(-> & ->)]; cbn [diag_argsA]; (split; [reflexivity| exact ARGS]).
Qed.

(** ** READ: the read node and its three outcomes *)
Lemma rd_readA : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  ubsan_halts.Spec.Monad.implM asegs (rd_read_part fd pathZ len
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTB usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) ms.
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  destruct HE as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s7 & t3 & t4 & t5 & t6 & F & fc & ->).
  destruct HI as (HD & HSLK & HLS & HBUF & HCB & HCAP & HFD & HL2).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof HLS as (LV & FRS & CR & USP0' & VS0).
  pose proof (cap_ok_range cap HCAP) as CAPR.
  pose proof (af_live_range RT AF Σ m (paddr q) cap ART0 ltac:(rewrite LV; left; reflexivity)) as (PR1 & PR2 & PR3).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  set (count := Z.min (cap - len) 65536) in *.
  assert (CNT : 0 < count <= 65536) by lia.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & (ev & ERRN0) & RS0 & LT0).
  assert (ERRT : exists v, rw_cells asegs m (errno_cell (Z_to_bv 64 TP_A)) [C4 v]) by (exists ev; rewrite errno_A; exact ERRN0).
  unfold rd_read_part. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content].
  apply implM_getb. cbv beta.
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Lib.ITreeLeaf.implM_reach.
    exact (READ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q))
             (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 len)
             (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s fd count lo
             eq_refl eq_refl eq_refl ltac:(lia) CNT (checked_dst_stage RT AF Σ m _ count ART0 RS0 ltac:(lia))
             ERRT eq_refl ART0 MI0
             ltac:(unfold call_ok; rewrite EU; split; [exact ST0| ul])). }
  intros a s' ms1 ((SEQ & m1 & (ART1 & MI1 & WM1 & ST1) & HA) & LEAF). subst s'.
  destruct (msys_leaf _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  rewrite EU in ST1.
  destruct a as [e|bs]; cbv beta iota.
  - (* the read failed: the error tail, exit(2) *)
    destruct HA as (RS1 & PRES1).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU, errno_A in PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) by lia.
    assert (AGN : agree_on (fun x => CLXN_FP IO_FP x /\ outside [(ERRNO_A, ERRNO_A + 4)] x) m m1).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1). intros x (Hx & Ho). split; [| exact Ho]. right; left.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|Hx]]]].
      + exact (proj1 (IO_img _ Hx)).
      + exact (proj1 (LIB_img _ Hx)).
      + apply drv_cell_static. right; left. exact Hx.
      + apply drv_cell_static. right; right; left. exact Hx.
      + apply drv_cell_static. right; right; right. exact Hx. }
    assert (AGF : agree_on (CLXN_FP IO_FP) m m1).
    { intros w Hw. apply AGN. split; [exact Hw|]. cbn [outside]. split; [| exact I]. intros Hin.
      destruct Hw as [Hx|[Hx|[Hx|[Hx|Hx]]]].
      + apply (proj1 (proj2 (IO_img _ Hx))). left. exact Hin.
      + apply (proj2 (LIB_img _ Hx)). left. exact Hin.
      + unfold ERRNO_A, TP_A, SSP_GUARD in *. lia.
      + unfold ERRNO_A, TP_A, g_read_stage in *. lia.
      + unfold ERRNO_A, TP_A, TR_INIT in *. lia. }
    assert (XE1 : XENV m1).
    { apply (XENV_loc m m1 XE0). intros w Hw. apply PRES1; [right; left; exact (proj1 (XENV_img _ Hw))|].
      cbn [outside]. split; [| exact I]. intros Hin. apply (proj1 (proj2 (XENV_img _ Hw))). left. exact Hin. }
    assert (CLXN1 : CLXN OUT_rep ERR_rep LIB XENV stdout_init m1).
    { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc XENV XENV stdout_init m m1
               (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m CLX0) AGF); [| exact XE1].
      intros w Hw Hv. exact (WM1 w Hv). }
    pose proof (read_err_walk usp gp t0' t1' t2' (Z_to_bv 64 (paddr q)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                  (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1
                  (proj1 (AF_DRV Σ m1 ART1)) MI1) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 <-.
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; cbn; split; [unfold ERRNO_A, TP_A; ul| exact I])) as AG1.
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta.
      rewrite length_app in Hx. cbn [length] in Hx. ul. }
    assert (HSLK1 : path_slack argvb m1 path).
    { destruct HSLK as (sl & SL1 & SL2 & SL3). exists sl. split; [| split; assumption].
      apply (bytes_at_agree asegs m m1 _ _ SL1). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta. ul. }
    apply (diag_exitA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV FPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError pathZ) usp
               lo gp t0' t1' t2' (Z_to_bv 64 (paddr q)) (Z_to_bv 64 FMT_read_error)
             (Z_to_bv 64 path) a3' a4' a5' a6' a7' (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
             (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 s).
    + rewrite HP. exact (path_diag_args Σ m1 usp ap path lo FMT_read_error
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError (map bv_unsigned
      (path_b argvb))) (or_intror (conj eq_refl eq_refl)) HL2 ART1 VS0 LOE USP0 ULO UA Hap Hhi HB1 HSLK1).
    + exact ART1.
    + exact MI1.
    + exact CLXN1.
    + exact ST1.
    + ul.
    + ul.
    + ul.
    + exact B16.
    + ul.
    + exact VS0.
    + exact HS.
    + intros s' ms' HS' HX. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. split; [exact HS'| exact HX].
  - destruct HA as (RS1 & PRES1 & BS1).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read_Some g_read_stage
      count rsp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdData bs) ltac:(lia)
      HDEC) as (_ & LBS).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU in PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
      by exact (CLX_read OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m m1 _ _ _ bs CLX0 PRES1 WM1 BS1 ltac:(lia)).
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; cbn; split; [ul| exact I])) as AG1.
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m1 HD ART1 MI1 WM1 ST1
                  eq_refl CLX1 AG1).
    assert (HSLK1 : path_slack argvb m1 path).
    { destruct HSLK as (sl & SL1 & SL2 & SL3). exists sl. split; [| split; assumption].
      apply (bytes_at_agree asegs m m1 _ _ SL1). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta. ul. }
    assert (HBUF1 : bytes_at asegs m1 (paddr q) cb).
    { apply (bytes_at_agree asegs m m1 _ _ HBUF). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1).
      intros x Hx. split.
      - right; right; left. exists (paddr q), cap. rewrite LV. split; [left; reflexivity| lia].
      - cbn. split; [| exact I]. unfold g_read_stage, SEGTOP_A in *. lia. }
    destruct (Nat.eqb_spec (length bs) 0) as [Z0|NZ].
    + (* end of file: close's entry *)
      apply length_zero_iff_nil in Z0. subst bs.
      pose proof (eof_walk_fd usp fd gp t0' t1' t2' (Z_to_bv 64 (paddr q)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                    (Z_to_bv 64 len) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 HFD MI1) as W.
      cbn [length Z.of_nat] in W.
      eapply ubsan_halts.Spec.Monad.implM_ret. eapply evt_mono; [exact W|]. intros ms2 <-.
      split; [exact HS|].
      exists Σ, cap, cb, m1. split; [reflexivity|].
      split; [split; [exact HD1|]; split; [exact HSLK1|]; split; [exact HLS|]; split; [exact HBUF1|]; tauto|].
      split; [lia|].
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc.
      rewrite <- HLEN. reflexivity.
    + (* n >= 1 bytes: copy them from the stage to the buffer *)
      set (n := Z.of_nat (length bs)) in *.
      assert (NP : 0 < n) by (unfold n; lia).
      pose proof (read_ok_walk usp (paddr q) len n gp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                    (Z_to_bv 64 fd) (Z_to_bv 64 cap) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(ul) MI1) as W.
      eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 <-.

      pose proof (MCPY Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x80)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2)
                    (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q + len)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) a3' a4' a5' a6' a7'
                    (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n)
                    s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 (paddr q + len) g_read_stage bs lo eq_refl eq_refl eq_refl
                    ltac:(ul) ltac:(ul) ltac:(unfold n in *; lia) BS1
                    (checked_src_stage RT AF Σ m1 (Z_to_bv 64 (usp - 80)) lo n ART1 ltac:(unfold n in *; lia) ltac:(ul))
                    (checked_dst_live RT AF Σ m1 (Z_to_bv 64 (usp - 80)) (paddr q) cap (paddr q + len) n ART1 ltac:(rewrite LV; left; reflexivity)
                       ltac:(lia) ltac:(unfold n in *; lia) ltac:(lia))
                    ltac:(right; unfold n, g_read_stage, SEGTOP_A in *; lia) ART1 MI1
                    ltac:(unfold call_ok; rewrite EU; split; [exact ST1| ul])) as W3.
      eapply ubsan_halts.Spec.Monad.implM_evt; [exact W3|]. clear W3.
      intros ms3 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2).
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU in ST2, PRES2.
      rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x80)%Z)) by lia.
      apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done.
      assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
        by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    _ m1 m2 _ _ _ _ _ CLX1 PRES2 WM2 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
      pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES2 ltac:(unfold n in *; ul)) as AG2.
      assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2)
        by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2
                    ST2 eq_refl CLX2 AG2).
      split; [exact HS|].
      exists Σ, q, cap, len, n, (cb ++ bs), m2.
      split; [rewrite map_app; reflexivity|].
      split.
      { split; [exact HD2|].
        split; [destruct HSLK1 as (sl & SL1 & SL2 & SL3); exists sl; split; [| split; assumption];
                apply (bytes_at_agree asegs m1 m2 _ _ SL1); eapply agree_sub; [exact AG2|]; intros x Hx; cbv beta; ul|].
        split; [exact HLS|].
        split; [apply bytes_at_app; split;
                [apply (bytes_at_agree asegs m1 m2 _ _ HBUF1); apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES2);
                 intros x Hx; split; [right; right; left; exists (paddr q), cap; rewrite LV; split; [left; reflexivity| lia]| lia]
                | rewrite <- HLEN; exact BS2]|].
        split; [rewrite length_app; unfold n in *; lia|].
        split; [exact HCAP|]. split; [exact HFD| exact HL2]. }
      split; [rewrite length_app; unfold n in *; lia|].
      split; [lia|]. split; [exact NP|].
      exists u0, u1, u2, (Z_to_bv 64 (paddr q + len)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc.
      reflexivity.
Qed.

(** ** r4 (R1 option 2,             ): the main walk at J.  Each J lemma sits after its implM twin, with the same
    proof through ImplJAProofs' kit; the runtime state is the ghost; the callees their J forms (DrvContractsJ,
    unit-d's DiagIoIfaceJ, target_run's DrvTRunJ); exit is EXITMJ (DrvMainJ1), EXITM at the ghost. *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis FPRJ : @fprintf_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis READJ : @read_implJ step nexit silent MR RT PState.
Hypothesis OPNJ : @open_implJ step nexit silent MR RT PState.
Hypothesis CLSJ : @close_implJ step nexit silent MR RT PState.
Hypothesis FWRJ : @fwrite_diag_implJ step nexit silent MR RT OUT_rep ERR_rep IO_FP PState.
Hypothesis MALLJ : malloc_implJ step nexit silent MR RT ps_so rmalloc paddr.
Hypothesis FREEJ : free_implJ step nexit silent MR RT ps_so rfree paddr.
Hypothesis TRUNJ : rtarget_run_stmtJ step nexit silent MR RT OUT_rep ERR_rep XENV LIB run.
Local Notation JMs := (JM step nexit silent MR RT (St := PState)).
Notation EXITMJA := (EXITMJ RT OUT_rep ERR_rep XENV).

(** POSTB at the ghost: the runtime state of each arm is the end ghost *)
Definition POSTBJ (usp ap path fd : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st ptrD +
      @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (Σ' : rts RT) (ms' : machine_state) : Prop :=
  ps_so s' = stdout_init /\
  match r with
  | inl st' => exists (q : ptrD) (cap len n : Z) (cb : list byte) (m' : mem),
      st' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned
        cb) /\ LOOPINV Σ' usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m'
      /\ Z.of_nat (length cb) = len + n /\ 0 <= len /\ 0 < n /\ at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m' ms'
  | inr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdExit => EXITMJA 2 s' Σ' ms'
  | inr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdDone q content) => exists
    (cap : Z) (cb : list byte) (m' : mem),
      content = map bv_unsigned cb /\ LOOPINV Σ' usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m'
      /\ Z.of_nat (length cb) < cap /\ at_closing usp path fd (paddr q) cap (Z.of_nat (length cb)) gp s8 s9 s10 s11 m' ms'
  end.

Lemma rd_readJ : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  JMs (rd_read_part fd pathZ len (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd
    q cap (map bv_unsigned cb))) s
    (POSTBJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  destruct HE as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s7 & t3 & t4 & t5 & t6 & F & fc & ->).
  destruct HI as (HD & HSLK & HLS & HBUF & HCB & HCAP & HFD & HL2).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof HLS as (LV & FRS & CR & USP0' & VS0).
  pose proof (cap_ok_range cap HCAP) as CAPR.
  pose proof (af_live_range RT AF Σ m (paddr q) cap ART0 ltac:(rewrite LV; left; reflexivity)) as (PR1 & PR2 & PR3).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  set (count := Z.min (cap - len) 65536) in *.
  assert (CNT : 0 < count <= 65536) by lia.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & (ev & ERRN0) & RS0 & LT0).
  assert (ERRT : exists v, rw_cells asegs m (errno_cell (Z_to_bv 64 TP_A)) [C4 v]) by (exists ev; rewrite errno_A; exact ERRN0).
  unfold rd_read_part. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content].
  apply JM_getb. cbv beta.
  eapply JM_bind.
  { apply JM_reach.
    exact (READJ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q))
             (Z_to_bv 64 fd) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 count) a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 len)
             (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s fd count lo
             eq_refl eq_refl eq_refl ltac:(lia) CNT (checked_dst_stage RT AF Σ m _ count ART0 RS0 ltac:(lia))
             ERRT eq_refl ART0 MI0
             ltac:(unfold call_ok; rewrite EU; split; [exact ST0| ul])). }
  intros a s' Σ1 ms1 ((-> & SEQ & m1 & (ART1 & MI1 & WM1 & ST1) & HA) & LEAF). subst s'.
  destruct (msys_leaf _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  rewrite EU in ST1.
  destruct a as [e|bs]; cbv beta iota.
  - destruct HA as (RS1 & PRES1).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU, errno_A in PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) by lia.
    assert (AGN : agree_on (fun x => CLXN_FP IO_FP x /\ outside [(ERRNO_A, ERRNO_A + 4)] x) m m1).
    { apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1). intros x (Hx & Ho). split; [| exact Ho]. right; left.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|Hx]]]].
      + exact (proj1 (IO_img _ Hx)).
      + exact (proj1 (LIB_img _ Hx)).
      + apply drv_cell_static. right; left. exact Hx.
      + apply drv_cell_static. right; right; left. exact Hx.
      + apply drv_cell_static. right; right; right. exact Hx. }
    assert (AGF : agree_on (CLXN_FP IO_FP) m m1).
    { intros w Hw. apply AGN. split; [exact Hw|]. cbn [outside]. split; [| exact I]. intros Hin.
      destruct Hw as [Hx|[Hx|[Hx|[Hx|Hx]]]].
      + apply (proj1 (proj2 (IO_img _ Hx))). left. exact Hin.
      + apply (proj2 (LIB_img _ Hx)). left. exact Hin.
      + unfold ERRNO_A, TP_A, SSP_GUARD in *. lia.
      + unfold ERRNO_A, TP_A, g_read_stage in *. lia.
      + unfold ERRNO_A, TP_A, TR_INIT in *. lia. }
    assert (XE1 : XENV m1).
    { apply (XENV_loc m m1 XE0). intros w Hw. apply PRES1; [right; left; exact (proj1 (XENV_img _ Hw))|].
      cbn [outside]. split; [| exact I]. intros Hin. apply (proj1 (proj2 (XENV_img _ Hw))). left. exact Hin. }
    assert (CLXN1 : CLXN OUT_rep ERR_rep LIB XENV stdout_init m1).
    { apply (CLXN_keep OUT_rep ERR_rep IO_FP LIB OUT_loc ERR_loc LIB_loc XENV XENV stdout_init m m1
               (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m CLX0) AGF); [| exact XE1].
      intros w Hw Hv. exact (WM1 w Hv). }
    pose proof (read_err_walk usp gp t0' t1' t2' (Z_to_bv 64 (paddr q)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                  (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1
                  (proj1 (AF_DRV Σ m1 ART1)) MI1) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 <-.
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; cbn; split; [unfold ERRNO_A, TP_A; ul| exact I])) as AG1.
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta.
      rewrite length_app in Hx. cbn [length] in Hx. ul. }
    assert (HSLK1 : path_slack argvb m1 path).
    { destruct HSLK as (sl & SL1 & SL2 & SL3). exists sl. split; [| split; assumption].
      apply (bytes_at_agree asegs m m1 _ _ SL1). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta. ul. }
    apply (diag_exitJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             step nexit silent MR MR_mat FPRJ
             Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError pathZ) usp
               lo gp t0' t1' t2' (Z_to_bv 64 (paddr q)) (Z_to_bv 64 FMT_read_error)
             (Z_to_bv 64 path) a3' a4' a5' a6' a7' (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
             (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 s).
    + rewrite HP. exact (path_diag_args Σ m1 usp ap path lo FMT_read_error
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DReadError (map bv_unsigned
      (path_b argvb))) (or_intror (conj eq_refl eq_refl)) HL2 ART1 VS0 LOE USP0 ULO UA Hap Hhi HB1 HSLK1).
    + exact ART1.
    + exact MI1.
    + exact CLXN1.
    + exact ST1.
    + ul.
    + ul.
    + ul.
    + exact B16.
    + ul.
    + exact VS0.
    + exact HS.
    + intros s' ms' HS' HX. apply JM_ret. split; [exact HS'| exact HX].
  - destruct HA as (RS1 & PRES1 & BS1).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_read_Some g_read_stage
      count rsp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.RdData bs) ltac:(lia)
      HDEC) as (_ & LBS).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU in PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xe8)%Z)) by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
      by exact (CLX_read OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m m1 _ _ _ bs CLX0 PRES1 WM1 BS1 ltac:(lia)).
    pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; cbn; split; [ul| exact I])) as AG1.
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m1 HD ART1 MI1 WM1 ST1
                  eq_refl CLX1 AG1).
    assert (HSLK1 : path_slack argvb m1 path).
    { destruct HSLK as (sl & SL1 & SL2 & SL3). exists sl. split; [| split; assumption].
      apply (bytes_at_agree asegs m m1 _ _ SL1). eapply agree_sub; [exact AG1|]. intros x Hx. cbv beta. ul. }
    assert (HBUF1 : bytes_at asegs m1 (paddr q) cb).
    { apply (bytes_at_agree asegs m m1 _ _ HBUF). apply (agree_of_pres_fp _ _ _ _ _ _ _ PRES1).
      intros x Hx. split.
      - right; right; left. exists (paddr q), cap. rewrite LV. split; [left; reflexivity| lia].
      - cbn. split; [| exact I]. unfold g_read_stage, SEGTOP_A in *. lia. }
    destruct (Nat.eqb_spec (length bs) 0) as [Z0|NZ].
    + apply length_zero_iff_nil in Z0. subst bs.
      pose proof (eof_walk_fd usp fd gp t0' t1' t2' (Z_to_bv 64 (paddr q)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                    (Z_to_bv 64 len) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 HFD MI1) as W.
      cbn [length Z.of_nat] in W.
      eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. intros ms2 <-.
      apply JM_ret.
      split; [exact HS|].
      exists cap, cb, m1. split; [reflexivity|].
      split; [split; [exact HD1|]; split; [exact HSLK1|]; split; [exact HLS|]; split; [exact HBUF1|]; tauto|].
      split; [lia|].
      exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc.
      rewrite <- HLEN. reflexivity.
    + set (n := Z.of_nat (length bs)) in *.
      assert (NP : 0 < n) by (unfold n; lia).
      pose proof (read_ok_walk usp (paddr q) len n gp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                    (Z_to_bv 64 fd) (Z_to_bv 64 cap) s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 ltac:(lia) ltac:(lia) ltac:(lia)
                    ltac:(ul) MI1) as W.
      eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 <-.
      pose proof (MCPY Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x80)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2)
                    (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q + len)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n) a3' a4' a5' a6' a7'
                    (Z_to_bv 64 path) (Z_to_bv 64 len) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 n)
                    s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 (paddr q + len) g_read_stage bs lo eq_refl eq_refl eq_refl
                    ltac:(ul) ltac:(ul) ltac:(unfold n in *; lia) BS1
                    (checked_src_stage RT AF Σ m1 (Z_to_bv 64 (usp - 80)) lo n ART1 ltac:(unfold n in *; lia) ltac:(ul))
                    (checked_dst_live RT AF Σ m1 (Z_to_bv 64 (usp - 80)) (paddr q) cap (paddr q + len) n ART1 ltac:(rewrite LV; left; reflexivity)
                       ltac:(lia) ltac:(unfold n in *; lia) ltac:(lia))
                    ltac:(right; unfold n, g_read_stage, SEGTOP_A in *; lia) ART1 MI1
                    ltac:(unfold call_ok; rewrite EU; split; [exact ST1| ul])) as W3.
      eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W3|]. clear W3.
      intros ms3 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2).
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU in ST2, PRES2.
      rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x80)%Z)) by lia.
      apply JM_ret.
      assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
        by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                    _ m1 m2 _ _ _ _ _ CLX1 PRES2 WM2 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
      pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES2 ltac:(unfold n in *; ul)) as AG2.
      assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2)
        by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2
                    ST2 eq_refl CLX2 AG2).
      split; [exact HS|].
      exists q, cap, len, n, (cb ++ bs), m2.
      split; [rewrite map_app; reflexivity|].
      split.
      { split; [exact HD2|].
        split; [destruct HSLK1 as (sl & SL1 & SL2 & SL3); exists sl; split; [| split; assumption];
                apply (bytes_at_agree asegs m1 m2 _ _ SL1); eapply agree_sub; [exact AG2|]; intros x Hx; cbv beta; ul|].
        split; [exact HLS|].
        split; [apply bytes_at_app; split;
                [apply (bytes_at_agree asegs m1 m2 _ _ HBUF1); apply (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES2);
                 intros x Hx; split; [right; right; left; exists (paddr q), cap; rewrite LV; split; [left; reflexivity| lia]| lia]
                | rewrite <- HLEN; exact BS2]|].
        split; [rewrite length_app; unfold n in *; lia|].
        split; [exact HCAP|]. split; [exact HFD| exact HL2]. }
      split; [rewrite length_app; unfold n in *; lia|].
      split; [lia|]. split; [exact NP|].
      exists u0, u1, u2, (Z_to_bv 64 (paddr q + len)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc.
      reflexivity.
Qed.

(** ** r1: the loop body, the loop, and the first iteration *)

Lemma path_slack_agree : forall (m m' : mem) (usp path : Z),
  path_slack argvb m path -> usp - 80 <= path -> agree_on (fun x => usp - 80 <= x < USTACK_TOP) m m' ->
  path_slack argvb m' path.
Proof.
  intros m m' usp path (sl & SL1 & SL2 & SL3) HP AG. exists sl. split; [| split; assumption].
  apply (bytes_at_agree asegs m m' _ _ SL1). eapply agree_sub; [exact AG|]. intros x Hx. cbv beta. ul.
Qed.

(** the body from read's entry (len < cap: the grow check passes, then READ) *)
Lemma rd_entryA : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  ubsan_halts.Spec.Monad.implM asegs (BODY fd pathZ
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTB usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) ms.
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  assert (ZL : zlength (map bv_unsigned cb) = len) by (unfold zlength; rewrite length_map; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_loop_body. cbv zeta.
    cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf]. rewrite ZL.
  destruct (Z.eqb_spec len cap) as [EQ|_]; [lia|].
  apply MonadX.implM_retb. cbv beta iota.
  exact (rd_readA Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP).
Qed.

(** the body from memcpy's return (the loop head): room left -> READ; full below the cap -> grow (malloc, memcpy, free)
    then READ; full at the cap -> "too big" and exit(2) *)
Lemma rd_bodyA : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len n : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length cb) = len + n -> 0 <= len -> 0 < n ->
  at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  ubsan_halts.Spec.Monad.implM asegs (BODY fd pathZ
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTB usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) ms.
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALL FREE CF_DRV.
  intros Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hl Hn HE HS HP.
  pose proof HI as (HD & HSLK & HLS & HBUF & HCB & HCAP & HFD & HL2).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof HLS as (LV & FRS & CR & USP0' & VS0).
  pose proof (cap_ok_range cap HCAP) as CAPR.
  assert (INB : In (paddr q, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m (paddr q) cap ART0 INB) as (PR1 & PR2 & PR3).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (AF_DRV Σ m ART0) as (SC0 & _).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  destruct HE as (t0 & t1 & t2 & v & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->).
  assert (ZL : zlength (map bv_unsigned cb) = len + n) by (unfold zlength; rewrite length_map; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_loop_body. cbv zeta.
    cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf]. rewrite ZL.
  destruct (Z.eqb_spec (len + n) cap) as [EQ|NE].
  2: { (* room left: read's entry *)
    apply MonadX.implM_retb. cbv beta iota.
    pose proof (cont_walk usp (paddr q) len n cap gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl ltac:(lia) ltac:(lia) MI0) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms1 <-.
    apply (rd_readA Σ usp ap path fd q cap (len + n) cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m _ s pathZ HI
             ltac:(lia) ltac:(lia)); [| exact HS| exact HP].
    exists t0, t1, t2, a3, a4, a5, a6, a7, (Z_to_bv 64 (paddr q)), t3, t4, t5, t6, F, fc. reflexivity. }
  assert (LCB : Z.of_nat (length cb) = cap) by lia.
  replace (len + n) with cap by lia.
  destruct (Z.eq_dec cap 67108864) as [ETOP|NTOP].
  - (* full at the cap: "too big", then exit(2) *)
    assert (MXB : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT <=?
      cap) = true) by (unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; apply Z.leb_le;
      lia).
    rewrite MXB. cbv iota.
    rewrite ETOP.
    eapply ubsan_halts.Spec.Monad.implM_bind with
      (Q1 := fun (g : option (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st
        ptrD)) (s' : PState) (ms' : machine_state) =>
               g = None /\ ps_so s' = stdout_init /\ EXITMA 2 s' ms').
    + pose proof (toobig_walk usp (paddr q) len n gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                    (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl ltac:(lia) SC0 MI0) as W.
      eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms1 <-.
      apply (diag_exitA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV FPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
               Σ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DTooBig usp lo gp t0
                 t1 t2 (Z_to_bv 64 (paddr q)) (Z_to_bv 64 FMT_too_big) (Z_to_bv 64 67108864)
               a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 67108864) (Z_to_bv 64 fd) (Z_to_bv 64 67108864)
               (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m s).
      * exact (conj eq_refl eq_refl).
      * exact ART0.
      * exact MI0.
      * exact (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m CLX0).
      * exact ST0.
      * ul.
      * ul.
      * ul.
      * exact B16.
      * ul.
      * exact VS0.
      * exact HS.
      * intros s' ms' HS' HX. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. split; [reflexivity|]. split;
        [exact HS'| exact HX].
    + intros g s' ms' (-> & HS' & HX). cbv beta iota. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. split;
      [exact HS'| exact HX].
  - (* full below the cap: grow by malloc(2 cap), memcpy, free(old), then READ *)
    assert (MXB : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT <=?
      cap) = false) by (unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; apply Z.leb_gt;
      lia).
    rewrite MXB. cbv iota.
    replace (cap * 2) with (2 * cap) by lia.
    pose proof (cap_ok_double cap HCAP ltac:(lia)) as HCAP2. pose proof (cap_ok_range _ HCAP2) as CAPR2.
    apply MonadX.implM_bind_assoc.
    pose proof (grow_walk usp (paddr q) len n cap gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl EQ ltac:(lia) MI0) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms1 <-.
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (MALL Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xa8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
               (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (2 * cap)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 cap)
               (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11
               t3 t4 t5 t6 F fc m s (2 * cap) lo); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_grow CF_DRV cap (rt_credit RT Σ)) as (G & _); [lia|lia|lia|exact G].
      - exact ART0.
      - exact MI0.
      - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros r s1 ms1 (Σ1 & q1 & m1 & -> & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & WR1 & ACC1 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pow & Pal & Ptop & SO1).
    cbv beta iota.
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xa8)%Z)) by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m m1 _ _ _ CLX0 PRES1 WM1).
    pose proof (agree_stack_pres _ _ _ _ _ PRES1) as AG1.
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m1 HD ART1 MI1 WM1 ST1
                  SP1 CLX1 AG1).
    assert (HSLK1 : path_slack argvb m1 path) by exact (path_slack_agree m m1 usp path HSLK ltac:(lia) AG1).
    assert (HBUF1 : bytes_at asegs m1 (paddr q) cb).
    { apply (bytes_at_agree asegs m m1 _ _ HBUF). apply (agree_of_pres _ _ _ _ _ _ PRES1).
      intros x Hx. right; right; left. exists (paddr q), cap. split; [exact INB| lia]. }
    assert (INN1 : In (paddr q1, 2 * cap) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INB1 : In (paddr q, cap) (rt_live RT Σ1)) by (rewrite LV1, LV; right; left; reflexivity).
    assert (DISJ : paddr q1 + 2 * cap <= paddr q \/ paddr q + cap <= paddr q1).
    { apply (af_live_disj RT AF Σ1 m1 (paddr q1) (2 * cap) (paddr q) cap [] [(paddr q, cap)] ART1);
        [rewrite LV1, LV; reflexivity| left; reflexivity]. }
    pose proof (af_live_range RT AF Σ1 m1 (paddr q1) (2 * cap) ART1 INN1) as (NR1 & NR2 & NR3).
    assert (HS1 : ps_so s1 = stdout_init) by (rewrite SO1; exact HS).
    (* memcpy(nb, buf, cap) *)
    pose proof (grow_ret_walk1 usp (paddr q) cap (paddr q1) gp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                  (Z_to_bv 64 (paddr q)) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) s8 s9 s10 s11
                  t3' t4' t5' t6' F' fc m1 ltac:(ul) ltac:(lia) MI1) as W1.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1. intros ms2 <-.
    assert (CSRC : checked_src RT Σ1 m1 (Z_to_bv 64 (usp - 80)) lo (paddr q) (Z.of_nat (length cb))).
    { rewrite LCB. exact (checked_src_live RT AF Σ1 m1 _ lo (paddr q) cap (paddr q) cap ART1 INB1 ltac:(lia) ltac:(lia)
                            ltac:(rewrite SP1; ul)). }
    assert (CDST : checked_dst RT Σ1 m1 (Z_to_bv 64 (usp - 80)) (paddr q1) (Z.of_nat (length cb))).
    { rewrite LCB. exact (checked_dst_live RT AF Σ1 m1 _ (paddr q1) (2 * cap) (paddr q1) cap ART1 INN1 ltac:(lia) ltac:(lia)
                            ltac:(lia)). }
    pose proof (MCPY Σ1 (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xc4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2)
                  (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 cap) a3' a4' a5' a6' a7'
                  (Z_to_bv 64 path) (Z_to_bv 64 cap) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage)
                  (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 (paddr q1) (paddr q) cb lo
                  eq_refl eq_refl ltac:(rewrite LCB; reflexivity) ltac:(ul) ltac:(ul) ltac:(lia) HBUF1 CSRC CDST
                  ltac:(lia) ART1 MI1 ltac:(unfold call_ok; rewrite EU, SP1; split; [exact ST1| ul])) as W2.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W2|]. clear W2.
    intros ms3 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2).
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in ST2, PRES2. rewrite LCB in PRES2.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xc4)%Z)) by lia.
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m1 m2 _ _ _ _ _ CLX1 PRES2 WM2 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
    pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES2 ltac:(ul)) as AG2.
    assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2).
    { apply (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ1 Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2);
        [rewrite SP1; exact ST2| reflexivity| exact CLX2| exact AG2]. }
    assert (HSLK2 : path_slack argvb m2 path) by exact (path_slack_agree m1 m2 usp path HSLK1 ltac:(lia) AG2).
    (* free(buf) *)
    pose proof (grow_ret_walk2 usp (paddr q) gp u0 u1 u2 (Z_to_bv 64 (paddr q1)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path)
                  (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 cap) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage)
                  s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 MI2) as W3.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W3|]. clear W3. intros ms4 <-.
    apply MonadX.implM_bind_assoc.
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (FREE Σ1 (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xcc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 2)
               (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path) (Z_to_bv 64 cap)
               (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11
               u3 u4 u5 u6 F2 fc m2 s1 q cap lo); try reflexivity.
      - exact INB1.
      - exact ART2.
      - exact MI2.
      - unfold call_ok. rewrite EU, SP1. split; [exact ST2|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros u s2 ms5 (Σ2 & v2 & m3 & RS3 & (ART3 & MI3 & ST3) & PRES3 & LV2 & FRS2 & SP2 & VS2 & CR2 & SO2).
    cbv beta.
    destruct RS3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU in ST3, PRES3.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xcc)%Z)) by lia.
    rewrite LV1, LV, live_remove_second in LV2 by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB stdout_init m3)
      by exact (CLX_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m2 m3 _ _ _ CLX2 PRES3).
    pose proof (agree_stack_pres _ _ _ _ _ PRES3) as AG3.
    assert (HD3 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ2 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m3).
    { apply (DCTX_agree_nw RT OUT_rep ERR_rep XENV LIB argvb AF Σ1 Σ2 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2 m3 HD2 ART3 MI3);
        [rewrite SP1; exact ST3| rewrite SP2, SP1; reflexivity| exact CLX3| exact AG3]. }
    assert (HSLK3 : path_slack argvb m3 path) by exact (path_slack_agree m2 m3 usp path HSLK2 ltac:(lia) AG3).
    assert (HBUF3 : bytes_at asegs m3 (paddr q1) cb).
    { apply (bytes_at_agree asegs m2 m3 _ _ BS2). apply (agree_of_pres _ _ _ _ _ _ PRES3).
      intros x Hx. right; right; left. exists (paddr q1), (2 * cap). rewrite LV2. split; [left; reflexivity| lia]. }
    assert (HI3 : LOOPINV Σ2 usp ap path fd (paddr q1) (2 * cap) cb c0 c1 c2 c3 c4 c5 c6 c7 m3).
    { split; [exact HD3|]. split; [exact HSLK3|].
      split; [split; [exact LV2|]; split; [rewrite FRS2, FRS1; exact FRS|]; split; [rewrite CR2, CR1;
               destruct (drv_credit_grow CF_DRV cap (rt_credit RT Σ)) as (_ & G); [lia|lia|lia|exact G]|
               split; [rewrite SP2, SP1; exact USP0'| rewrite VS2, VS1; exact VS0]]|].
      split; [exact HBUF3|]. split; [lia|]. split; [exact HCAP2|]. split; [exact HFD| exact HL2]. }
    apply MonadX.implM_retb. cbv beta iota.
    pose proof (grow_ret_walk3 usp (paddr q1) cap gp w0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 w3 w4 w5 w6 F3 fc m3 ltac:(lia) MI3) as W4.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W4|]. clear W4. intros ms6 <-.
    apply (rd_readA Σ2 usp ap path fd q1 (2 * cap) cap cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m3 _ s2 pathZ HI3
             ltac:(lia) ltac:(lia)); [| rewrite SO2, SO1; exact HS| exact HP].
    exists w0, w1, w2, d3, d4, d5, d6, d7, (Z_to_bv 64 (paddr q)), w3, w4, w5, w6, F3, fc. reflexivity.
Qed.

(** the loop's result, as the machine reaches it *)
Definition POSTL (usp ap path fd : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (ms' : machine_state) : Prop :=
  POSTB usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 (inr r) s' ms'.

(** the loop from memcpy's return, by fuel *)
Lemma rd_loopA : forall (fuel : nat) (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len n : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length cb) = len + n -> 0 <= len -> 0 < n ->
  at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mloop fuel (BODY fd pathZ)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTL usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) ms.
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALL FREE CF_DRV.
  induction fuel as [|fuel IH]; intros Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ
    HI HLEN Hl Hn HE HS HP.
  - apply ubsan_halts.Spec.Monad.implM_unr.
  - apply ubsan_halts.Spec.Monad.implM_loop_S.
    eapply ubsan_halts.Spec.Monad.implM_mono;
      [exact (rd_bodyA Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hl Hn HE HS HP)|].
    intros [st'|r] s' ms' (HS' & HR); cbv beta iota.
    + destruct HR as (Σ' & q' & cap' & len' & n' & cb' & m' & -> & HI' & HL' & Hl' & Hn' & HE').
      exact (IH Σ' usp ap path fd q' cap' len' n' cb' gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms' s' pathZ HI' HL' Hl' Hn' HE'
               HS' HP).
    + apply evt_done. split; [exact HS'| exact HR].
Qed.

(** the loop from read's entry (the first iteration's buffer, or any buffer with room) *)
Lemma rd_runA : forall (fuel : nat) (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mloop (S fuel) (BODY fd pathZ)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTL usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) ms.
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALL FREE CF_DRV.
  intros fuel Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  apply ubsan_halts.Spec.Monad.implM_loop_S.
  eapply ubsan_halts.Spec.Monad.implM_mono;
    [exact (rd_entryA Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP)|].
  intros [st'|r] s' ms' (HS' & HR); cbv beta iota.
  - destruct HR as (Σ' & q' & cap' & len' & n' & cb' & m' & -> & HI' & HL' & Hl' & Hn' & HE').
    exact (rd_loopA fuel Σ' usp ap path fd q' cap' len' n' cb' gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms' s' pathZ HI' HL' Hl'
             Hn' HE' HS' HP).
  - apply evt_done. split; [exact HS'| exact HR].
Qed.

(** r4: the loop body, the loop and the first iteration at J (rd_entryA .. rd_runA at the ghost) *)
Lemma rd_entryJ : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  JMs (BODY fd pathZ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map
    bv_unsigned cb))) s
    (POSTBJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  assert (ZL : zlength (map bv_unsigned cb) = len) by (unfold zlength; rewrite length_map; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_loop_body. cbv zeta.
    cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf]. rewrite ZL.
  destruct (Z.eqb_spec len cap) as [EQ|_]; [lia|].
  apply JM_retb. cbv beta iota.
  exact (rd_readJ Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP).
Qed.

Lemma rd_bodyJ : forall (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len n : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length cb) = len + n -> 0 <= len -> 0 < n ->
  at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  JMs (BODY fd pathZ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map
    bv_unsigned cb))) s
    (POSTBJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALLJ FREEJ CF_DRV.
  intros Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hl Hn HE HS HP.
  pose proof HI as (HD & HSLK & HLS & HBUF & HCB & HCAP & HFD & HL2).
  pose proof HD as ((ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0) & HB & Hap & Hhi & SPW).
  pose proof HLS as (LV & FRS & CR & USP0' & VS0).
  pose proof (cap_ok_range cap HCAP) as CAPR.
  assert (INB : In (paddr q, cap) (rt_live RT Σ)) by (rewrite LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m (paddr q) cap ART0 INB) as (PR1 & PR2 & PR3).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (AF_DRV Σ m ART0) as (SC0 & _).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  destruct HE as (t0 & t1 & t2 & v & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & ->).
  assert (ZL : zlength (map bv_unsigned cb) = len + n) by (unfold zlength; rewrite length_map; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_loop_body. cbv zeta.
    cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_content
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_cap
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_buf]. rewrite ZL.
  destruct (Z.eqb_spec (len + n) cap) as [EQ|NE].
  2: { (* room left: read's entry *)
    apply JM_retb. cbv beta iota.
    pose proof (cont_walk usp (paddr q) len n cap gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl ltac:(lia) ltac:(lia) MI0) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms1 <-.
    apply (rd_readJ Σ usp ap path fd q cap (len + n) cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m _ s pathZ HI
             ltac:(lia) ltac:(lia)); [| exact HS| exact HP].
    exists t0, t1, t2, a3, a4, a5, a6, a7, (Z_to_bv 64 (paddr q)), t3, t4, t5, t6, F, fc. reflexivity. }
  assert (LCB : Z.of_nat (length cb) = cap) by lia.
  replace (len + n) with cap by lia.
  destruct (Z.eq_dec cap 67108864) as [ETOP|NTOP].
  - (* full at the cap: "too big", then exit(2) *)
    assert (MXB : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT <=?
      cap) = true) by (unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; apply Z.leb_le;
      lia).
    rewrite MXB. cbv iota.
    rewrite ETOP.
    eapply (@JM_bind step nexit silent MR RT PState _ _ _ _ _
              (fun (g : option (@OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_st
                ptrD)) (s' : PState) (Σ' : rts RT) (ms' : machine_state) =>
                 g = None /\ ps_so s' = stdout_init /\ EXITMJA 2 s' Σ' ms')).
    + pose proof (toobig_walk usp (paddr q) len n gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                    (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl ltac:(lia) SC0 MI0) as W.
      eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms1 <-.
      apply (diag_exitJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
               step nexit silent MR MR_mat FPRJ
               Σ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DTooBig usp lo gp t0
                 t1 t2 (Z_to_bv 64 (paddr q)) (Z_to_bv 64 FMT_too_big) (Z_to_bv 64 67108864)
               a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 67108864) (Z_to_bv 64 fd) (Z_to_bv 64 67108864)
               (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m s).
      * exact (conj eq_refl eq_refl).
      * exact ART0.
      * exact MI0.
      * exact (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m CLX0).
      * exact ST0.
      * ul.
      * ul.
      * ul.
      * exact B16.
      * ul.
      * exact VS0.
      * exact HS.
      * intros s' ms' HS' HX. apply JM_ret. split; [reflexivity|]. split; [exact HS'| exact HX].
    + intros g s' Σ' ms' (-> & HS' & HX). cbv beta iota. apply JM_ret. split; [exact HS'| exact HX].
  - (* full below the cap: grow by malloc(2 cap), memcpy, free(old), then READ *)
    assert (MXB : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT <=?
      cap) = false) by (unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT; apply Z.leb_gt;
      lia).
    rewrite MXB. cbv iota.
    replace (cap * 2) with (2 * cap) by lia.
    pose proof (cap_ok_double cap HCAP ltac:(lia)) as HCAP2. pose proof (cap_ok_range _ HCAP2) as CAPR2.
    apply JM_bind_assoc.
    pose proof (grow_walk usp (paddr q) len n cap gp t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hn Hl EQ ltac:(lia) MI0) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms1 <-.
    eapply JM_bind.
    { apply (MALLJ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xa8)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
               (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (2 * cap)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 cap)
               (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11
               t3 t4 t5 t6 F fc m s (2 * cap) lo); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_grow CF_DRV cap (rt_credit RT Σ)) as (G & _); [lia|lia|lia|exact G].
      - exact ART0.
      - exact MI0.
      - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros r s1 Σ1 ms1 (q1 & m1 & -> & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & WR1 & ACC1 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pow & Pal & Ptop & SO1).
    cbv beta iota.
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite EU in ST1, PRES1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xa8)%Z)) by lia.
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m m1 _ _ _ CLX0 PRES1 WM1).
    pose proof (agree_stack_pres _ _ _ _ _ PRES1) as AG1.
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m m1 HD ART1 MI1 WM1 ST1
                  SP1 CLX1 AG1).
    assert (HSLK1 : path_slack argvb m1 path) by exact (path_slack_agree m m1 usp path HSLK ltac:(lia) AG1).
    assert (HBUF1 : bytes_at asegs m1 (paddr q) cb).
    { apply (bytes_at_agree asegs m m1 _ _ HBUF). apply (agree_of_pres _ _ _ _ _ _ PRES1).
      intros x Hx. right; right; left. exists (paddr q), cap. split; [exact INB| lia]. }
    assert (INN1 : In (paddr q1, 2 * cap) (rt_live RT Σ1)) by (rewrite LV1; left; reflexivity).
    assert (INB1 : In (paddr q, cap) (rt_live RT Σ1)) by (rewrite LV1, LV; right; left; reflexivity).
    assert (DISJ : paddr q1 + 2 * cap <= paddr q \/ paddr q + cap <= paddr q1).
    { apply (af_live_disj RT AF Σ1 m1 (paddr q1) (2 * cap) (paddr q) cap [] [(paddr q, cap)] ART1);
        [rewrite LV1, LV; reflexivity| left; reflexivity]. }
    pose proof (af_live_range RT AF Σ1 m1 (paddr q1) (2 * cap) ART1 INN1) as (NR1 & NR2 & NR3).
    assert (HS1 : ps_so s1 = stdout_init) by (rewrite SO1; exact HS).
    (* memcpy(nb, buf, cap) *)
    pose proof (grow_ret_walk1 usp (paddr q) cap (paddr q1) gp t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path)
                  (Z_to_bv 64 (paddr q)) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) s8 s9 s10 s11
                  t3' t4' t5' t6' F' fc m1 ltac:(ul) ltac:(lia) MI1) as W1.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1. intros ms2 <-.
    assert (CSRC : checked_src RT Σ1 m1 (Z_to_bv 64 (usp - 80)) lo (paddr q) (Z.of_nat (length cb))).
    { rewrite LCB. exact (checked_src_live RT AF Σ1 m1 _ lo (paddr q) cap (paddr q) cap ART1 INB1 ltac:(lia) ltac:(lia)
                            ltac:(rewrite SP1; ul)). }
    assert (CDST : checked_dst RT Σ1 m1 (Z_to_bv 64 (usp - 80)) (paddr q1) (Z.of_nat (length cb))).
    { rewrite LCB. exact (checked_dst_live RT AF Σ1 m1 _ (paddr q1) (2 * cap) (paddr q1) cap ART1 INN1 ltac:(lia) ltac:(lia)
                            ltac:(lia)). }
    pose proof (MCPY Σ1 (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xc4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2)
                  (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 cap) a3' a4' a5' a6' a7'
                  (Z_to_bv 64 path) (Z_to_bv 64 cap) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage)
                  (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 t3' t4' t5' t6' F' fc m1 (paddr q1) (paddr q) cb lo
                  eq_refl eq_refl ltac:(rewrite LCB; reflexivity) ltac:(ul) ltac:(ul) ltac:(lia) HBUF1 CSRC CDST
                  ltac:(lia) ART1 MI1 ltac:(unfold call_ok; rewrite EU, SP1; split; [exact ST1| ul])) as W2.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W2|]. clear W2.
    intros ms3 (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & BS2).
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in ST2, PRES2. rewrite LCB in PRES2.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xc4)%Z)) by lia.
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres_ex OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m1 m2 _ _ _ _ _ CLX1 PRES2 WM2 ltac:(intros x Hx; unfold SEGTOP_A in *; lia)).
    pose proof (agree_stack_pres_ex _ _ _ _ _ _ _ PRES2 ltac:(ul)) as AG2.
    assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2).
    { apply (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ1 Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2);
        [rewrite SP1; exact ST2| reflexivity| exact CLX2| exact AG2]. }
    assert (HSLK2 : path_slack argvb m2 path) by exact (path_slack_agree m1 m2 usp path HSLK1 ltac:(lia) AG2).
    (* free(buf) *)
    pose proof (grow_ret_walk2 usp (paddr q) gp u0 u1 u2 (Z_to_bv 64 (paddr q1)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path)
                  (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 cap) (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage)
                  s8 s9 s10 s11 u3 u4 u5 u6 F2 fc m2 MI2) as W3.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W3|]. clear W3. intros ms4 <-.
    apply JM_bind_assoc.
    eapply JM_bind.
    { apply (FREEJ Σ1 (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xcc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) u0 u1 u2 (Z_to_bv 64 2)
               (Z_to_bv 64 (paddr q1)) (Z_to_bv 64 (paddr q)) b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path) (Z_to_bv 64 cap)
               (Z_to_bv 64 fd) (Z_to_bv 64 (2 * cap)) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11
               u3 u4 u5 u6 F2 fc m2 s1 q cap lo); try reflexivity.
      - exact INB1.
      - exact ART2.
      - exact MI2.
      - unfold call_ok. rewrite EU, SP1. split; [exact ST2|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros u s2 Σ2 ms5 (v2 & m3 & RS3 & (ART3 & MI3 & ST3) & PRES3 & LV2 & FRS2 & SP2 & VS2 & CR2 & SO2).
    cbv beta.
    destruct RS3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & ->).
    rewrite EU in ST3, PRES3.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xcc)%Z)) by lia.
    rewrite LV1, LV, live_remove_second in LV2 by lia.
    assert (CLX3 : CLX OUT_rep ERR_rep XENV LIB stdout_init m3)
      by exact (CLX_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m2 m3 _ _ _ CLX2 PRES3).
    pose proof (agree_stack_pres _ _ _ _ _ PRES3) as AG3.
    assert (HD3 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ2 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m3).
    { apply (DCTX_agree_nw RT OUT_rep ERR_rep XENV LIB argvb AF Σ1 Σ2 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2 m3 HD2 ART3 MI3);
        [rewrite SP1; exact ST3| rewrite SP2, SP1; reflexivity| exact CLX3| exact AG3]. }
    assert (HSLK3 : path_slack argvb m3 path) by exact (path_slack_agree m2 m3 usp path HSLK2 ltac:(lia) AG3).
    assert (HBUF3 : bytes_at asegs m3 (paddr q1) cb).
    { apply (bytes_at_agree asegs m2 m3 _ _ BS2). apply (agree_of_pres _ _ _ _ _ _ PRES3).
      intros x Hx. right; right; left. exists (paddr q1), (2 * cap). rewrite LV2. split; [left; reflexivity| lia]. }
    assert (HI3 : LOOPINV Σ2 usp ap path fd (paddr q1) (2 * cap) cb c0 c1 c2 c3 c4 c5 c6 c7 m3).
    { split; [exact HD3|]. split; [exact HSLK3|].
      split; [split; [exact LV2|]; split; [rewrite FRS2, FRS1; exact FRS|]; split; [rewrite CR2, CR1;
               destruct (drv_credit_grow CF_DRV cap (rt_credit RT Σ)) as (_ & G); [lia|lia|lia|exact G]|
               split; [rewrite SP2, SP1; exact USP0'| rewrite VS2, VS1; exact VS0]]|].
      split; [exact HBUF3|]. split; [lia|]. split; [exact HCAP2|]. split; [exact HFD| exact HL2]. }
    apply JM_retb. cbv beta iota.
    pose proof (grow_ret_walk3 usp (paddr q1) cap gp w0 w1 w2 v2 d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 path) (Z_to_bv 64 fd)
                  (Z_to_bv 64 g_read_stage) (Z_to_bv 64 (paddr q)) s8 s9 s10 s11 w3 w4 w5 w6 F3 fc m3 ltac:(lia) MI3) as W4.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W4|]. clear W4. intros ms6 <-.
    apply (rd_readJ Σ2 usp ap path fd q1 (2 * cap) cap cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m3 _ s2 pathZ HI3
             ltac:(lia) ltac:(lia)); [| rewrite SO2, SO1; exact HS| exact HP].
    exists w0, w1, w2, d3, d4, d5, d6, d7, (Z_to_bv 64 (paddr q)), w3, w4, w5, w6, F3, fc. reflexivity.
Qed.

Definition POSTLJ (usp ap path fd : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (Σ' : rts RT) (ms' : machine_state) : Prop :=
  POSTBJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 (inr r) s' Σ' ms'.

Lemma rd_loopJ : forall (fuel : nat) (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len n : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length cb) = len + n -> 0 <= len -> 0 < n ->
  at_copied usp path fd (paddr q) cap len n gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  JMs (ubsan_halts.Spec.Monad.mloop fuel (BODY fd pathZ)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTLJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALLJ FREEJ CF_DRV.
  induction fuel as [|fuel IH]; intros Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ
    HI HLEN Hl Hn HE HS HP.
  - apply JM_unr.
  - apply (JM_loop_S step nexit silent MR RT (af_mat_stable RT AF) MR_mat).
    eapply JM_mono;
      [exact (rd_bodyJ Σ usp ap path fd q cap len n cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hl Hn HE HS HP)|].
    intros [st'|r] s' Σ' ms' (HS' & HR); cbv beta iota.
    + destruct HR as (q' & cap' & len' & n' & cb' & m' & -> & HI' & HL' & Hl' & Hn' & HE').
      exact (IH Σ' usp ap path fd q' cap' len' n' cb' gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms' s' pathZ HI' HL' Hl' Hn' HE'
               HS' HP).
    + apply evt_done. split; [exact HS'| exact HR].
Qed.

Lemma rd_runJ : forall (fuel : nat) (Σ : rts RT) (usp ap path fd : Z) (q : ptrD) (cap len : Z) (cb : list byte)
    (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word) (m : mem) (ms : machine_state) (s : PState) (pathZ : list Z),
  LOOPINV Σ usp ap path fd (paddr q) cap cb c0 c1 c2 c3 c4 c5 c6 c7 m -> len = Z.of_nat (length cb) -> len < cap ->
  at_rdentry usp path fd (paddr q) cap len gp s8 s9 s10 s11 m ms -> ps_so s = stdout_init ->
  pathZ = map bv_unsigned (path_b argvb) ->
  JMs (ubsan_halts.Spec.Monad.mloop (S fuel) (BODY fd pathZ)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.mkRd q cap (map bv_unsigned cb)))
    s
    (POSTLJ usp ap path fd gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALLJ FREEJ CF_DRV.
  intros fuel Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP.
  apply (JM_loop_S step nexit silent MR RT (af_mat_stable RT AF) MR_mat).
  eapply JM_mono;
    [exact (rd_entryJ Σ usp ap path fd q cap len cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m ms s pathZ HI HLEN Hlt HE HS HP)|].
  intros [st'|r] s' Σ' ms' (HS' & HR); cbv beta iota.
  - destruct HR as (q' & cap' & len' & n' & cb' & m' & -> & HI' & HL' & Hl' & Hn' & HE').
    exact (rd_loopJ fuel Σ' usp ap path fd q' cap' len' n' cb' gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms' s' pathZ HI' HL' Hl'
             Hn' HE' HS' HP).
  - apply evt_done. split; [exact HS'| exact HR].
Qed.

(** ** r2: read_all — open, malloc(65536), the loop, close *)

(** the state at open's entry (the carried OPEN, without the kernel model) *)
Definition OPENA (Σ : rts RT) (usp ap path : Z) (c0 c1 c2 c3 c4 c5 c6 c7 : word) (m : mem) : Prop :=
  MAINCTX RT OUT_rep ERR_rep XENV LIB argvb Σ stdout_init usp ap c0 c1 c2 c3 c4 c5 c6 c7 m /\ sigma0_ok RT Σ usp
  /\ bytes_at asegs m path (path_b argvb ++ [Z_to_bv 8 0]) /\ ap < path
  /\ path + Z.of_nat (length (path_b argvb)) + 1 <= USTACK_TOP - 10 /\ path_slack argvb m path.

(** the state after close returns: main's frame, the runtime's one live block (the buffer) and its bytes *)
Definition CLOSED (Σ : rts RT) (usp path fd buf cap : Z) (cb : list byte) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (m : mem) (ms : machine_state) : Prop :=
  (exists (t0 t1 t2 v a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
     ms = MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 buf) v
              a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) (Z_to_bv 64 (Z.of_nat (length cb))) (Z_to_bv 64 fd) (Z_to_bv 64 cap)
              (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) fc None m
             (seg_rom asegs))
  /\ ART RT Σ m /\ mem_inv asegs m /\ CLX OUT_rep ERR_rep XENV LIB stdout_init m /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7
  /\ stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ LOOPS RT Σ usp buf cap /\ bytes_at asegs m buf cb /\ Z.of_nat (length cb) < cap /\ cap_ok cap
  /\ usp + 16 <= USTACK_TOP.

(** read_all's result, as the machine reaches it *)
Definition POSTR (usp path : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (ms' : machine_state) : Prop :=
  ps_so s' = stdout_init /\
  match r with
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdExit => EXITMA 2 s' ms'
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdDone q content => exists (Σ' :
    rts RT) (fd cap : Z) (cb : list byte) (m' : mem),
      content = map bv_unsigned cb /\ CLOSED Σ' usp path fd (paddr q) cap cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms'
  end.

(** main's entry -> open's entry (the carried to_open_cps) *)
Lemma main_to_openA : forall {X : Type} (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState) (K :
  ubsan_halts.Spec.Monad.M PState X)
    (Q : X -> PState -> machine_state -> Prop),
  STARTM RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap ms -> Z.of_nat (length argvb) = 2 ->
  (forall (path : Z) (gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
     OPENA Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
     ubsan_halts.Spec.Monad.implM asegs K s Q (entry_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64
       TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_open m)) ->
  ubsan_halts.Spec.Monad.implM asegs K s Q ms.
Proof using AF OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros X Σ usp ap ms s K Q HS HL KONT.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & -> & HART & HMI & HCLX & HARGV & HST & HSIG
                  & U16 & UA & ULO).
  pose proof HARGV as (ptrs & ARR & Lptrs & STR & SLKS).
  destruct (nth_error argvb 1) as [arg1|] eqn:Ha1; [| apply nth_error_None in Ha1; lia].
  destruct (nth_error ptrs 1) as [p1|] eqn:Hp1; [| apply nth_error_None in Hp1; lia].
  destruct (STR 1%nat arg1 p1 Ha1 Hp1) as (B1 & P1lo & P1hi).
  destruct (SLKS 1%nat arg1 p1 Ha1 Hp1) as (sl1 & SL1 & SLM1 & SLB1).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof HSIG as (LV & FRS & CR & USP0 & SPW & HV).
  pose proof (u64arr_bound asegs m ap ptrs ARR) as ARB.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  rewrite HL in P1lo. rewrite Lptrs in ARB. replace (Nat.min 2 (length argvb)) with 2%nat in ARB by lia.
  pose proof (to_open_walk usp ap gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo ptrs p1
                HST ltac:(ul) ltac:(ul) U16 ltac:(ul) ARR Hp1 UA ltac:(ul) HMI) as W1.
  rewrite HL. eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80) HART); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. ul. }
  rewrite <- (Z_to_bv_bv_unsigned p1).
  apply (KONT (bv_unsigned p1) gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           s0 s1 s2 s3 s4 s5 s6 s7 F fc m1).
  split.
  { split; [exact ART1|]. split; [exact MI1|].
    split; [apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
                     HCLX MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
    split; [apply (argv_munch argvb m m1 ap _ HARGV MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
    split; [exact FR1|]. split; [exact ST1|]. ul. }
  split; [exact HSIG|].
  unfold path_slack, path_b. rewrite (nth_error_nth argvb 1 [] Ha1) in *. split; [| split; [ul| split; [ul|]]].
  - apply (bytes_at_agree asegs m m1 _ _ B1). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I].
    rewrite length_app in Hx. cbn in Hx. ul.
  - exists sl1. split; [| split; assumption].
    apply (bytes_at_agree asegs m m1 _ _ SL1). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul.
Qed.

Lemma cap_ok_65536' : cap_ok 65536.
Proof. exists 0%nat. split; [lia| reflexivity]. Qed.

(** read_all from open's entry *)
Lemma rd_allA : forall (Σ : rts RT) (usp ap path : Z)
    (gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  OPENA Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length argvb) = 2 -> ps_so s = stdout_init ->
  ubsan_halts.Spec.Monad.implM asegs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_all
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io rmalloc rfree g_read_stage
    (map bv_unsigned (path_b argvb))) s
    (POSTR usp path gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11)
    (entry_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
       (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).
Proof using AF AF_DRV FPR READ MCPY VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALL FREE CF_DRV OPN CLS.
  intros Σ usp ap path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s
    HO HL HS.
  pose proof HO as (HCTX & HSIG & HB & Hap & Hhi & HSLK).
  pose proof HCTX as (ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0).
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & (ev & ERRN0) & RS0 & LT0).
  pose proof (AF_DRV Σ m ART0) as DC0. pose proof (drv_ssp m g0 DC0 SG0) as SSP0.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof HSIG as (LV & FRS & CR & USP0' & SPW & HV).
  destruct (path_b_facts argvb VARGV HL) as (NZ & _ & _ & LEN).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (ERRT : exists v, rw_cells asegs m (errno_cell (Z_to_bv 64 TP_A)) [C4 v]) by (exists ev; rewrite errno_A; exact ERRN0).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_all. rewrite
    map_z8_unsigned.
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Lib.ITreeLeaf.implM_reach.
    exact (OPN Σ (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s path (path_b argvb) lo eq_refl eq_refl HB NZ ltac:(rewrite EU; exact ST0) ltac:(rewrite EU; ul)
             ltac:(ul) ERRT SSP0 ART0 MI0 eq_refl ltac:(right; rewrite EU; lia)). }
  intros r s' ms1 ((SEQ & m1 & HR) & LEAF). subst s'.
  destruct (msys_leaf _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  destruct r as [e|fd]; cbv beta iota.
  - (* open failed: "cannot open", then exit(2) *)
    destruct HR as (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1) & ER1).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1. rewrite errno_A in MU1, ER1.
    rewrite (ret_pc_even RET_OPEN) by (unfold RET_OPEN; lia).
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch_errno OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
               CLX0 MU1 WM1); [intros x Hx Hne; cbn; split; [ul| split; [exact Hne| exact I]]| exists (Z_to_bv 64 e); exact ER1]. }
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
      rewrite length_app in Hx. cbn [length] in Hx. split; [ul| split; [unfold ERRNO_A, TP_A; ul| exact I]]. }
    assert (HSLK1 : path_slack argvb m1 path).
    { apply (path_slack_munch argvb m m1 path _ HSLK MU1). intros x Hx. cbn.
      split; [ul| split; [unfold ERRNO_A, TP_A; ul| exact I]]. }
    pose proof (AF_DRV Σ m1 ART1) as (SC1 & _).
    pose proof (failed_walk1 usp gp s1 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' F' fc' m1 SC1 MI1) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 <-.
    apply (diag_exitA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV FPR OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DCannotOpen (map
               bv_unsigned (path_b argvb))) usp lo gp t0' t1' t2' s1 (Z_to_bv 64 FMT_cannot_open)
             (Z_to_bv 64 path) a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1 s).
    + exact (path_diag_args Σ m1 usp ap path lo FMT_cannot_open _ (or_introl (conj eq_refl eq_refl)) HL ART1 HV LOE USP0 ULO
               UA Hap Hhi HB1 HSLK1).
    + exact ART1.
    + exact MI1.
    + exact (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m1 CLX1).
    + exact ST1.
    + ul.
    + ul.
    + ul.
    + exact B16.
    + ul.
    + exact HV.
    + exact HS.
    + intros s' ms' HS' HX. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. split; [exact HS'| exact HX].
  - (* opened: malloc(65536), then the loop *)
    destruct HR as (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1)).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_plain_Some _ _ _
      HDEC) as DP. cbn beta iota in DP. destruct DP as (_ & OK & _).
    apply andb_prop in OK as [OK1 OK2]. apply Z.leb_le in OK1. apply Z.leb_le in OK2.
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1.
    rewrite (ret_pc_even RET_OPEN) by (unfold RET_OPEN; lia).
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
               CLX0 MU1 WM1); intros x Hx; cbn; split; [ul| exact I]. }
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
      rewrite length_app in Hx. cbn [length] in Hx. split; [ul| exact I]. }
    assert (HSLK1 : path_slack argvb m1 path).
    { apply (path_slack_munch argvb m m1 path _ HSLK MU1). intros x Hx. cbn. split; [ul| exact I]. }
    assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
    { apply (main_frame_munch m m1 usp _ _ _ _ _ _ _ _ _ FR0 MU1 WM1); intros x Hx; cbn; split; [lia| exact I]. }
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1).
    { split; [| tauto]. split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
      split; [apply (argv_munch argvb m m1 ap _ ARGV0 MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
      split; [exact FR1|]. split; [exact ST1|]. ul. }
    pose proof (opened_walk_fd usp fd gp t0' t1' t2' s1 a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6' F' fc' m1 ltac:(lia) MI1) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 <-.
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (MALL Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x54)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2) s1
               (Z_to_bv 64 65536) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 (Z_to_bv 64 fd) (Z_to_bv 64 65536) s6 s7
               s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1 s 65536 lo); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_init CF_DRV (rt_credit RT Σ) ltac:(lia)) as [G _]. exact G.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU. split; [exact ST1|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros r s2 ms3 (Σ1 & q & m2 & -> & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pp & Pal & Ptop & SO2).
    cbv beta iota.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in ST2, PRES2.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x54)%Z)) by lia.
    pose proof (af_live_range RT AF Σ1 m2 (paddr q) 65536 ART2 ltac:(rewrite LV1; left; reflexivity)) as (PR1 & PR2 & PR3).
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m1 m2 _ _ _ CLX1 PRES2 WM2).
    pose proof (agree_stack_pres _ _ _ _ _ PRES2) as AG2.
    assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2 ST2
                  SP1 CLX2 AG2).
    assert (HSLK2 : path_slack argvb m2 path) by exact (path_slack_agree m1 m2 usp path HSLK1 ltac:(lia) AG2).
    assert (HI2 : LOOPINV Σ1 usp ap path fd (paddr q) 65536 [] c0 c1 c2 c3 c4 c5 c6 c7 m2).
    { split; [exact HD2|]. split; [exact HSLK2|].
      split; [split; [rewrite LV1, LV; reflexivity|]; split; [rewrite FRS1; exact FRS|];
              split; [rewrite CR1; destruct (drv_credit_init CF_DRV (rt_credit RT Σ) ltac:(lia)) as [_ DC]; exact DC|
              split; [rewrite SP1; exact USP0'| rewrite VS1; exact HV]]|].
      split; [apply bytes_at_nil; ul|]. split; [cbn; lia|]. split; [exact cap_ok_65536'|]. split; [lia| exact HL]. }
    pose proof (first_read_walk_fd usp (paddr q) fd gp u0 u1 u2 s1 b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path) s3 s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F2 fc' m2 ltac:(ul) ltac:(lia) MI2) as W.
    eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms4 <-.
    rewrite READ_FUEL_S.
    eapply ubsan_halts.Spec.Monad.implM_bind.
    { apply (rd_runA (Z.to_nat
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT + 15)) Σ1 usp ap
      path fd q 65536 0 [] gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m2 _ s2
               (map bv_unsigned (path_b argvb)) HI2 eq_refl ltac:(lia)); [| rewrite SO2; exact HS| reflexivity].
      exists u0, u1, u2, b3, b4, b5, b6, b7, (Z_to_bv 64 (paddr q)), u3, u4, u5, u6, F2, fc'. reflexivity. }
    intros r s3' ms5 (HS3 & HR3).
    destruct r as [|q' content]; cbv beta iota.
    + apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. split; [exact HS3| exact HR3].
    + (* end of file: close(fd) *)
      destruct HR3 as (Σ' & cap & cb & m3 & -> & HI3 & Hlt3 & HE3).
      pose proof HI3 as (HD3 & HSLK3 & HLS3 & HBUF3 & HCB3 & HCAP3 & HFD3 & _).
      pose proof HD3 as ((ART3 & MI3 & CLX3 & ARGV3 & FR3 & ST3 & B163 & UA3 & ULO3 & USP3) & HB3 & Hap3 & Hhi3 & SPW3).
      pose proof HLS3 as (LV3 & FRS3 & CR3 & USP3' & VS3).
      pose proof CLX3 as (_ & _ & _ & _ & _ & (ev3 & ERRN3) & _).
      pose proof (af_sp0_range RT AF Σ' m3 ART3) as SP0R3.
      assert (INB3 : In (paddr q', cap) (rt_live RT Σ')) by (rewrite LV3; left; reflexivity).
      pose proof (af_live_range RT AF Σ' m3 (paddr q') cap ART3 INB3) as (QR1 & QR2 & QR3).
      pose proof (cap_ok_range cap HCAP3) as CAPR3.
      assert (ERRT3 : exists v, rw_cells asegs m3 (errno_cell (Z_to_bv 64 TP_A)) [C4 v])
        by (exists ev3; rewrite errno_A; exact ERRN3).
      destruct HE3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & fc3 & ->).
      eapply ubsan_halts.Spec.Monad.implM_bind.
      { exact (CLS Σ' (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) w0 w1 w2 (Z_to_bv 64 2)
                 (Z_to_bv 64 (paddr q')) (Z_to_bv 64 fd) d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 path) (Z_to_bv 64 (Z.of_nat (length cb)))
                 (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 w3 w4 w5 w6 F3 fc3 m3 s3'
                 fd (rt_sp0 RT Σ' - ASTK) eq_refl ltac:(lia) ltac:(rewrite EU; exact ST3) ltac:(rewrite EU; ul) ltac:(ul)
                 ERRT3 eq_refl ART3 MI3). }
      intros u st4 ms6 (SEQ4 & v & m4 & RS4 & (ART4 & MI4 & WM4 & ST4 & MU4)). subst st4.
      destruct RS4 as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & ->).
      rewrite EU in ST4, MU4. rewrite errno_A in MU4.
      rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) by lia.
      cbv beta. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done.
      split; [exact HS3|].
      exists Σ', fd, cap, cb, m4. split; [reflexivity|].
      split; [exists y0, y1, y2, v, e1, e2, e3, e4, e5, e6, e7, y3, y4, y5, y6, F4, fc4; reflexivity|].
      split; [exact ART4|]. split; [exact MI4|].
      split; [apply (CLX_munch_errno OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                       _ m3 m4 _ CLX3 MU4 WM4); [intros x Hx Hne; cbn; split; [ul| split; [exact Hne| exact I]]| exact (errno_any m4)]|].
      split; [apply (main_frame_munch m3 m4 usp _ _ _ _ _ _ _ _ _ FR3 MU4 WM4); intros x Hx; cbn;
              split; [lia| split; [unfold ERRNO_A, TP_A; ul| exact I]]|].
      split; [exact ST4|].
      split; [exact B163|]. split; [exact ULO3|]. split; [exact USP3|]. split; [exact SPW3|].
      split; [exact HLS3|].
      split; [apply (bytes_at_agree asegs m3 m4 _ _ HBUF3); apply (agree_of_munch _ _ _ _ MU4); intros x Hx; cbn;
              split; [ul| split; [unfold ERRNO_A, TP_A, SEGTOP_A in *; lia| exact I]]|].
      split; [exact Hlt3|]. split; [exact HCAP3|]. ul.
Qed.

(** r4: read_all at J (main_to_openA, rd_allA at the ghost); the open's new premise `path_has_slash = false` is
    path_b_facts' second conjunct (from valid_argv) *)
Definition POSTRJ (usp path : Z) (gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 : word)
    (r : @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.rd_result ptrD) (s' : PState)
      (Σ' : rts RT) (ms' : machine_state) : Prop :=
  ps_so s' = stdout_init /\
  match r with
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdExit => EXITMJA 2 s' Σ' ms'
  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.RdDone q content => exists (fd cap
    : Z) (cb : list byte) (m' : mem),
      content = map bv_unsigned cb /\ CLOSED Σ' usp path fd (paddr q) cap cb gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m' ms'
  end.

Lemma main_to_openJ : forall {X : Type} (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState) (K :
  ubsan_halts.Spec.Monad.M PState X)
    (Q : X -> PState -> rts RT -> machine_state -> Prop),
  STARTM RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap ms -> Z.of_nat (length argvb) = 2 ->
  (forall (path : Z) (gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
          (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
     OPENA Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m ->
     JMs K s Q Σ (entry_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc e_open m)) ->
  JMs K s Q Σ ms.
Proof using AF MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img.
  intros X Σ usp ap ms s K Q HS HL KONT.
  destruct HS as (gp & t0 & t1 & t2 & s0 & s1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s4 & s5 & s6 & s7
                  & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & -> & HART & HMI & HCLX & HARGV & HST & HSIG
                  & U16 & UA & ULO).
  pose proof HARGV as (ptrs & ARR & Lptrs & STR & SLKS).
  destruct (nth_error argvb 1) as [arg1|] eqn:Ha1; [| apply nth_error_None in Ha1; lia].
  destruct (nth_error ptrs 1) as [p1|] eqn:Hp1; [| apply nth_error_None in Hp1; lia].
  destruct (STR 1%nat arg1 p1 Ha1 Hp1) as (B1 & P1lo & P1hi).
  destruct (SLKS 1%nat arg1 p1 Ha1 Hp1) as (sl1 & SL1 & SLM1 & SLB1).
  pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  pose proof HSIG as (LV & FRS & CR & USP0 & SPW & HV).
  pose proof (u64arr_bound asegs m ap ptrs ARR) as ARB.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  rewrite HL in P1lo. rewrite Lptrs in ARB. replace (Nat.min 2 (length argvb)) with 2%nat in ARB by lia.
  pose proof (to_open_walk usp ap gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo ptrs p1
                HST ltac:(ul) ltac:(ul) U16 ltac:(ul) ARR Hp1 UA ltac:(ul) HMI) as W1.
  rewrite HL. eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1.
  intros ms1 (m1 & -> & MU1 & WM1 & MI1 & FR1 & ST1).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 80) HART); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [|exact I]. intros Hin. apply Ha. left. ul. }
  rewrite <- (Z_to_bv_bv_unsigned p1).
  apply (KONT (bv_unsigned p1) gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           s0 s1 s2 s3 s4 s5 s6 s7 F fc m1).
  split.
  { split; [exact ART1|]. split; [exact MI1|].
    split; [apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
                     HCLX MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
    split; [apply (argv_munch argvb m m1 ap _ HARGV MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
    split; [exact FR1|]. split; [exact ST1|]. ul. }
  split; [exact HSIG|].
  unfold path_slack, path_b. rewrite (nth_error_nth argvb 1 [] Ha1) in *. split; [| split; [ul| split; [ul|]]].
  - apply (bytes_at_agree asegs m m1 _ _ B1). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I].
    rewrite length_app in Hx. cbn in Hx. ul.
  - exists sl1. split; [| split; assumption].
    apply (bytes_at_agree asegs m m1 _ _ SL1). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul.
Qed.

Lemma rd_allJ : forall (Σ : rts RT) (usp ap path : Z)
    (gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  OPENA Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m -> Z.of_nat (length argvb) = 2 -> ps_so s = stdout_init ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_all
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io rmalloc rfree g_read_stage
    (map bv_unsigned (path_b argvb))) s
    (POSTRJ usp path gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11) Σ
    (entry_st (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
       (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_open m).
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALLJ FREEJ CF_DRV OPNJ CLSJ.
  intros Σ usp ap path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s
    HO HL HS.
  pose proof HO as (HCTX & HSIG & HB & Hap & Hhi & HSLK).
  pose proof HCTX as (ART0 & MI0 & CLX0 & ARGV0 & FR0 & ST0 & B16 & UA & ULO & USP0).
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & (ev & ERRN0) & RS0 & LT0).
  pose proof (AF_DRV Σ m ART0) as DC0. pose proof (drv_ssp m g0 DC0 SG0) as SSP0.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof HSIG as (LV & FRS & CR & USP0' & SPW & HV).
  destruct (path_b_facts argvb VARGV HL) as (NZ & NSL & _ & LEN).
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (ERRT : exists v, rw_cells asegs m (errno_cell (Z_to_bv 64 TP_A)) [C4 v]) by (exists ev; rewrite errno_A; exact ERRN0).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.read_all. rewrite
    map_z8_unsigned.
  eapply JM_bind.
  { apply JM_reach.
    exact (OPNJ Σ (Z_to_bv 64 RET_OPEN) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) s1
             (Z_to_bv 64 path) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s path (path_b argvb) lo eq_refl eq_refl HB NZ NSL ltac:(rewrite EU; exact ST0) ltac:(rewrite EU; ul)
             ltac:(ul) ERRT SSP0 ART0 MI0 eq_refl ltac:(right; rewrite EU; lia)). }
  intros r s' Σ1 ms1 ((-> & SEQ & m1 & HR) & LEAF). subst s'.
  destruct (msys_leaf _ _ _ _ _ LEAF) as (rsp & HDEC & _).
  destruct r as [e|fd]; cbv beta iota.
  - (* open failed: "cannot open", then exit(2) *)
    destruct HR as (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1) & ER1).
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1. rewrite errno_A in MU1, ER1.
    rewrite (ret_pc_even RET_OPEN) by (unfold RET_OPEN; lia).
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch_errno OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
               CLX0 MU1 WM1); [intros x Hx Hne; cbn; split; [ul| split; [exact Hne| exact I]]| exists (Z_to_bv 64 e); exact ER1]. }
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
      rewrite length_app in Hx. cbn [length] in Hx. split; [ul| split; [unfold ERRNO_A, TP_A; ul| exact I]]. }
    assert (HSLK1 : path_slack argvb m1 path).
    { apply (path_slack_munch argvb m m1 path _ HSLK MU1). intros x Hx. cbn.
      split; [ul| split; [unfold ERRNO_A, TP_A; ul| exact I]]. }
    pose proof (AF_DRV Σ m1 ART1) as (SC1 & _).
    pose proof (failed_walk1 usp gp s1 (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7'
                  t3' t4' t5' t6' F' fc' m1 SC1 MI1) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 <-.
    apply (diag_exitJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
             step nexit silent MR MR_mat FPRJ
             Σ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.DCannotOpen (map
               bv_unsigned (path_b argvb))) usp lo gp t0' t1' t2' s1 (Z_to_bv 64 FMT_cannot_open)
             (Z_to_bv 64 path) a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1 s).
    + exact (path_diag_args Σ m1 usp ap path lo FMT_cannot_open _ (or_introl (conj eq_refl eq_refl)) HL ART1 HV LOE USP0 ULO
               UA Hap Hhi HB1 HSLK1).
    + exact ART1.
    + exact MI1.
    + exact (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m1 CLX1).
    + exact ST1.
    + ul.
    + ul.
    + ul.
    + exact B16.
    + ul.
    + exact HV.
    + exact HS.
    + intros s' ms' HS' HX. apply JM_ret. split; [exact HS'| exact HX].
  - (* opened: malloc(65536), then the loop *)
    destruct HR as (RS1 & (ART1 & MI1 & WM1 & ST1 & MU1)).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Decode.dec_plain_Some _ _ _
      HDEC) as DP. cbn beta iota in DP. destruct DP as (_ & OK & _).
    apply andb_prop in OK as [OK1 OK2]. apply Z.leb_le in OK1. apply Z.leb_le in OK2.
    destruct RS1 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->).
    rewrite EU in ST1, MU1.
    rewrite (ret_pc_even RET_OPEN) by (unfold RET_OPEN; lia).
    assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1).
    { apply (CLX_munch OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img _ m m1 _
               CLX0 MU1 WM1); intros x Hx; cbn; split; [ul| exact I]. }
    assert (HB1 : bytes_at asegs m1 path (path_b argvb ++ [Z_to_bv 8 0])).
    { apply (bytes_at_agree asegs m m1 _ _ HB). apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn.
      rewrite length_app in Hx. cbn [length] in Hx. split; [ul| exact I]. }
    assert (HSLK1 : path_slack argvb m1 path).
    { apply (path_slack_munch argvb m m1 path _ HSLK MU1). intros x Hx. cbn. split; [ul| exact I]. }
    assert (FR1 : main_frame m1 usp c0 c1 c2 c3 c4 c5 c6 c7).
    { apply (main_frame_munch m m1 usp _ _ _ _ _ _ _ _ _ FR0 MU1 WM1); intros x Hx; cbn; split; [lia| exact I]. }
    assert (HD1 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1).
    { split; [| tauto]. split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
      split; [apply (argv_munch argvb m m1 ap _ ARGV0 MU1 WM1); intros x Hx; cbn; split; [ul| exact I]|].
      split; [exact FR1|]. split; [exact ST1|]. ul. }
    pose proof (opened_walk_fd usp fd gp t0' t1' t2' s1 a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6' F' fc' m1 ltac:(lia) MI1) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 <-.
    eapply JM_bind.
    { apply (MALLJ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x54)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0' t1' t2' (Z_to_bv 64 2) s1
               (Z_to_bv 64 65536) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 path) s3 (Z_to_bv 64 fd) (Z_to_bv 64 65536) s6 s7
               s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m1 s 65536 lo); try reflexivity.
      - lia.
      - rewrite LV. cbn. unfold LIVE_MAX. lia.
      - destruct (drv_credit_init CF_DRV (rt_credit RT Σ) ltac:(lia)) as [G _]. exact G.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EU. split; [exact ST1|]. ul.
      - unfold unwind_ok. rewrite EU, !unsigned_lit by lia. split; [cbn; tauto|]. left. ul. }
    intros r s2 Σ1 ms3 (q & m2 & -> & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VS1 & CR1
                     & Pp & Pal & Ptop & SO2).
    cbv beta iota.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU in ST2, PRES2.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x54)%Z)) by lia.
    pose proof (af_live_range RT AF Σ1 m2 (paddr q) 65536 ART2 ltac:(rewrite LV1; left; reflexivity)) as (PR1 & PR2 & PR3).
    assert (CLX2 : CLX OUT_rep ERR_rep XENV LIB stdout_init m2)
      by exact (CLX_pres OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                  _ m1 m2 _ _ _ CLX1 PRES2 WM2).
    pose proof (agree_stack_pres _ _ _ _ _ PRES2) as AG2.
    assert (HD2 : DCTX RT OUT_rep ERR_rep XENV LIB argvb Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m2)
      by exact (DCTX_agree RT OUT_rep ERR_rep XENV LIB argvb AF Σ Σ1 usp ap path c0 c1 c2 c3 c4 c5 c6 c7 m1 m2 HD1 ART2 MI2 WM2 ST2
                  SP1 CLX2 AG2).
    assert (HSLK2 : path_slack argvb m2 path) by exact (path_slack_agree m1 m2 usp path HSLK1 ltac:(lia) AG2).
    assert (HI2 : LOOPINV Σ1 usp ap path fd (paddr q) 65536 [] c0 c1 c2 c3 c4 c5 c6 c7 m2).
    { split; [exact HD2|]. split; [exact HSLK2|].
      split; [split; [rewrite LV1, LV; reflexivity|]; split; [rewrite FRS1; exact FRS|];
              split; [rewrite CR1; destruct (drv_credit_init CF_DRV (rt_credit RT Σ) ltac:(lia)) as [_ DC]; exact DC|
              split; [rewrite SP1; exact USP0'| rewrite VS1; exact HV]]|].
      split; [apply bytes_at_nil; ul|]. split; [cbn; lia|]. split; [exact cap_ok_65536'|]. split; [lia| exact HL]. }
    pose proof (first_read_walk_fd usp (paddr q) fd gp u0 u1 u2 s1 b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 path) s3 s6 s7 s8 s9 s10 s11
                  u3 u4 u5 u6 F2 fc' m2 ltac:(ul) ltac:(lia) MI2) as W.
    eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms4 <-.
    rewrite READ_FUEL_S.
    eapply JM_bind.
    { apply (rd_runJ (Z.to_nat
      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.MAX_INPUT + 15)) Σ1 usp ap
      path fd q 65536 0 [] gp c0 c1 c2 c3 c4 c5 c6 c7 s8 s9 s10 s11 m2 _ s2
               (map bv_unsigned (path_b argvb)) HI2 eq_refl ltac:(lia)); [| rewrite SO2; exact HS| reflexivity].
      exists u0, u1, u2, b3, b4, b5, b6, b7, (Z_to_bv 64 (paddr q)), u3, u4, u5, u6, F2, fc'. reflexivity. }
    intros r s3' Σ' ms5 (HS3 & HR3).
    destruct r as [|q' content]; cbv beta iota.
    + apply JM_ret. split; [exact HS3| exact HR3].
    + (* end of file: close(fd) *)
      destruct HR3 as (cap & cb & m3 & -> & HI3 & Hlt3 & HE3).
      pose proof HI3 as (HD3 & HSLK3 & HLS3 & HBUF3 & HCB3 & HCAP3 & HFD3 & _).
      pose proof HD3 as ((ART3 & MI3 & CLX3 & ARGV3 & FR3 & ST3 & B163 & UA3 & ULO3 & USP3) & HB3 & Hap3 & Hhi3 & SPW3).
      pose proof HLS3 as (LV3 & FRS3 & CR3 & USP3' & VS3).
      pose proof CLX3 as (_ & _ & _ & _ & _ & (ev3 & ERRN3) & _).
      pose proof (af_sp0_range RT AF Σ' m3 ART3) as SP0R3.
      assert (INB3 : In (paddr q', cap) (rt_live RT Σ')) by (rewrite LV3; left; reflexivity).
      pose proof (af_live_range RT AF Σ' m3 (paddr q') cap ART3 INB3) as (QR1 & QR2 & QR3).
      pose proof (cap_ok_range cap HCAP3) as CAPR3.
      assert (ERRT3 : exists v, rw_cells asegs m3 (errno_cell (Z_to_bv 64 TP_A)) [C4 v])
        by (exists ev3; rewrite errno_A; exact ERRN3).
      destruct HE3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F3 & fc3 & ->).
      eapply JM_bind.
      { exact (CLSJ Σ' (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) w0 w1 w2 (Z_to_bv 64 2)
                 (Z_to_bv 64 (paddr q')) (Z_to_bv 64 fd) d1 d2 d3 d4 d5 d6 d7 (Z_to_bv 64 path) (Z_to_bv 64 (Z.of_nat (length cb)))
                 (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 w3 w4 w5 w6 F3 fc3 m3 s3'
                 fd (rt_sp0 RT Σ' - ASTK) eq_refl ltac:(lia) ltac:(rewrite EU; exact ST3) ltac:(rewrite EU; ul) ltac:(ul)
                 ERRT3 eq_refl ART3 MI3). }
      intros u st4 Σ4 ms6 (-> & SEQ4 & v & m4 & RS4 & (ART4 & MI4 & WM4 & ST4 & MU4)). subst st4.
      destruct RS4 as (y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & ->).
      rewrite EU in ST4, MU4. rewrite errno_A in MU4.
      rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0xfc)%Z)) by lia.
      cbv beta. apply JM_ret.
      split; [exact HS3|].
      exists fd, cap, cb, m4. split; [reflexivity|].
      split; [exists y0, y1, y2, v, e1, e2, e3, e4, e5, e6, e7, y3, y4, y5, y6, F4, fc4; reflexivity|].
      split; [exact ART4|]. split; [exact MI4|].
      split; [apply (CLX_munch_errno OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                       _ m3 m4 _ CLX3 MU4 WM4); [intros x Hx Hne; cbn; split; [ul| split; [exact Hne| exact I]]| exact (errno_any m4)]|].
      split; [apply (main_frame_munch m3 m4 usp _ _ _ _ _ _ _ _ _ FR3 MU4 WM4); intros x Hx; cbn;
              split; [lia| split; [unfold ERRNO_A, TP_A; ul| exact I]]|].
      split; [exact ST4|].
      split; [exact B163|]. split; [exact ULO3|]. split; [exact USP3|]. split; [exact SPW3|].
      split; [exact HLS3|].
      split; [apply (bytes_at_agree asegs m3 m4 _ _ HBUF3); apply (agree_of_munch _ _ _ _ MU4); intros x Hx; cbn;
              split; [ul| split; [unfold ERRNO_A, TP_A, SEGTOP_A in *; lia| exact I]]|].
      split; [exact Hlt3|]. split; [exact HCAP3|]. ul.
Qed.

(** ** r3: the header checks, target_run, the count path, free(buf), main's return *)

(** free(buf) at         with s0 = the status, then main's return into exit: EXITM (the carried ret_tail_cpsE) *)
Lemma ret_tailA : forall (Σ : rts RT) (so : stdout_st) (code usp lo cap : Z) (q : ptrD)
    (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  ART RT Σ m -> mem_inv asegs m -> CLXN OUT_rep ERR_rep LIB XENV so m -> main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  stk asegs m lo (usp - 80) -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> lo + (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x37820)%Z) <= usp ->
  usp mod 16 = 0 -> usp + 16 <= USTACK_TOP -> In (paddr q, cap) (rt_live RT Σ) ->
  0 <= code < 256 -> (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) -> ps_so s = so ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind (rfree q) (fun _ => ubsan_halts.Spec.Monad.mret
    code)) s (fun code' s' ms' => EXITMA code' s' ms')
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
       (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
       e_free m).
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREE.
  intros Σ so code usp lo cap q gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7
    F fc m s ART0 MI0 CLX0 FR0 ST0 LO1 LOS LOU B16 UT INB HC HSO HS.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply (FREE Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
             (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s q cap lo INB eq_refl eq_refl ART0 MI0).
    - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
    - unfold unwind_ok. rewrite EU, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul. }
  intros u s1 ms1 (Σ1 & v & m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LV1 & FRS1 & SP1 & VS1 & CR1 & SO1).
  destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) by lia.
  assert (CLX1 : CLXN OUT_rep ERR_rep LIB XENV so m1)
    by exact (CLXN_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                so m m1 _ _ _ CLX0 PRES1).
  pose proof CLX1 as (OUT1 & ERR1 & XE1 & _ & (g1 & SG1) & _).
  destruct FR0 as (junk & FR0).
  assert (FR1 : rw_cells asegs m1 (usp - 80)
                  [CB 8 junk; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 (Z_to_bv 64 MAIN_RA)]).
  { apply (rw_cells_agree_nw asegs m m1 _ _ FR0). apply (agree_of_pres _ _ _ _ _ _ PRES1).
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. ul. }
  pose proof (main_ret_walk' usp gp (Z_to_bv 64 code) (Z_to_bv 64 (paddr q)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v u0 u1 u2 b1 b2 b3
                b4 b5 b6 b7 u3 u4 u5 u6 F1 fc m1 lo c0 c1 c2 c3 c4 c5 c6 c7 junk ST1 LOS LOU B16 ltac:(ul) FR1 MI1) as W1.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1. intros ms2 (-> & ST2).
  cbv beta. apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done.
  assert (HS1 : ps_so s1 = so) by (rewrite SO1; exact HS).
  exists Σ1, (Z_to_bv 64 (symaddr Symbols.Asan.s___copy_tls)), (Z_to_bv 64 usp), gp, u0, u1, u2, c0, c1, b1, b2, b3, b4, b5, b6, b7.
  exists c2, c3, c4, c5, c6, c7, s8, s9, s10, s11, u3, u4, u5, u6, F1, fc, m1, lo.
  split; [reflexivity|]. split; [exact HC|]. rewrite HS1. split; [exact HSO|].
  split; [exact OUT1|]. split; [exact ERR1|]. split; [exact XE1|]. split; [exact ART1|]. split; [exact MI1|].
  split; [unfold call_ok; rewrite unsigned_lit by ul; rewrite SP1; split; [exact ST2| ul]|].
  exact (drv_ssp m1 g1 (AF_DRV _ _ ART1) SG1).
Qed.

(** a header diagnostic: fwrite(s, |s|, 1, stderr) at         by FWR, then free(buf) and return 2 (diag_tail_cpsE) *)
Lemma diag_tailA : forall (Σ : rts RT) (usp cap sa : Z) (q : ptrD) (sz : list Z)
    (gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  ART RT Σ m -> mem_inv asegs m -> CLX OUT_rep ERR_rep XENV LIB stdout_init m -> main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 80) -> usp mod 16 = 0 -> rt_sp0 RT Σ - ASTK + 0x100000 <= usp ->
  usp + 16 <= USTACK_TOP -> In (paddr q, cap) (rt_live RT Σ) ->
  bytes_at asegs m sa (map (Z_to_bv 8) sz) -> Forall (fun c => 0 <= c < 256) sz -> acc asegs m sa (Z.of_nat (length sz)) ->
  0x10000 <= sa -> sa + Z.of_nat (length sz) <= SEGTOP_A -> 0 < Z.of_nat (length sz) <= 64 -> (sa = (symaddr (RtSymsA.sec_rodata + 0xf6b2)) \/ sa = 0x15875) ->
  ps_so s = stdout_init ->
  ubsan_halts.Spec.Monad.implM asegs (ubsan_halts.Spec.Monad.mbind (stderr_fwrite sz) (fun _ =>
    ubsan_halts.Spec.Monad.mbind (rfree q) (fun _ => ubsan_halts.Spec.Monad.mret 2))) s
    (fun code s' ms' => EXITMA code s' ms')
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
       (Z_to_bv 64 (paddr q)) (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length sz))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m).
Proof using AF AF_DRV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREE FWR.
  intros Σ usp cap sa q sz gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s
    ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB HB HF HAC H1 H2 H3 HSA HS.
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & _).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (drv_ssp m g0 (AF_DRV Σ m ART0) SG0) as SSP0.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (ES : bv_unsigned (Z_to_bv 64 sa) = sa) by (apply unsigned_lit; unfold SEGTOP_A in *; lia).
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { apply (FWR Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q))
             (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length sz))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s sz lo).
    - destruct HSA as [->| ->]; [left| right]; reflexivity.
    - rewrite ES. exact HB.
    - exact HF.
    - exact H3.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite ES. split; [intros _; split; [exact HAC| right; right; right; ul]| left; ul].
    - exact ERR0.
    - exact SSP0.
    - exact ART0.
    - exact MI0.
    - unfold call_ok. rewrite EU. split; [exact ST0|]. ul. }
  intros u s1 ms1 (v & m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & ERR1 & OUTP1 & SO1). subst s1.
  destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) by lia.
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
    by exact (CLX_io OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                _ _ m m1 _ _ _ CLX0 PRES1 WM1 (OUTP1 _ OUT0) ERR1).
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; apply outside_of_not_in_ranges'; intros Hin;
                pose proof (client_static_range _ (proj1 (IO_img _ Hin))); ul)) as AG1.
  pose proof (diag_free_walk usp gp u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q)) s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 u3 u4 u5 u6 F1 fc m1 MI1) as W1.
  eapply ubsan_halts.Spec.Monad.implM_evt; [exact W1|]. clear W1. intros ms2 <-.
  cbv beta.
  apply (ret_tailA Σ stdout_init 2 usp lo cap q gp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
           c0 c1 c2 c3 c4 c5 c6 c7 F1 fc m1 s ART1 MI1 (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m1 CLX1)).
  - apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul| exact WM1].
  - exact ST1.
  - ul.
  - ul.
  - ul.
  - exact B16.
  - exact UT.
  - exact INB.
  - lia.
  - left; reflexivity.
  - exact HS.
Qed.

(** ** THE MAIN WALK: from main's entry, the round trip's driver model, to exit's entry *)
Theorem rmain_walkA : forall (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState),
  STARTM RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap ms -> ps_so s = stdout_init ->
  ubsan_halts.Spec.Monad.implM asegs
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io rmalloc rfree g_read_stage
    alloc_init run alloc_count (argv_Z argvb)) s
    (fun code s' ms' => EXITMA code s' ms') ms.
Proof using All.
  intros Σ usp ap ms s HST HS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model. rewrite
    length_argv_Z'.
  destruct (Z.eqb_spec (Z.of_nat (length argvb)) 2) as [HL|HL]; cbn [negb].
  2: { exact (main_usageA RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb AF AF_DRV FPR VARGV OUT_loc ERR_loc XENV_loc LIB_loc
                IO_img XENV_img Σ usp ap ms s HST HL HS). }
  cbv iota.
  apply (main_to_openA Σ usp ap ms s _ _ HST HL).
  intros path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m HO.
  rewrite nth1_argv_Z.
  eapply ubsan_halts.Spec.Monad.implM_bind.
  { exact (rd_allA Σ usp ap path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             c0 c1 c2 c3 c4 c5 c6 c7 F fc m s HO HL HS). }
  intros ra s' ms' (HS' & HR).
  destruct ra as [|q content]; cbv beta iota.
  - apply ubsan_halts.Spec.Monad.implM_ret. apply evt_done. exact HR.
  - destruct HR as (Σ' & fd & cap & cb & m' & -> & HC).
    destruct HC as ((t0' & t1' & t2' & v & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->)
                    & ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & HLS & HBUF & Hlt & HCAP & UT).
    pose proof HLS as (LV & FRS & CR & USP0' & VS0).
    pose proof (cap_ok_range cap HCAP) as CAPR.
    assert (INB : In (paddr q, cap) (rt_live RT Σ')) by (rewrite LV; left; reflexivity).
    pose proof (af_live_range RT AF Σ' m' (paddr q) cap ART0 INB) as (PR1 & PR2 & PR3).
    pose proof (af_sp0_range RT AF Σ' m' ART0) as SP0R.
    pose proof (AF_DRV Σ' m' ART0) as (SC0 & _ & _ & ACS & ACO & _).
    cbv zeta.
    assert (ZL : zlength (map bv_unsigned cb) = Z.of_nat (length cb)) by (unfold zlength; rewrite length_map; reflexivity).
    rewrite ZL.
    destruct (Z.ltb_spec (Z.of_nat (length cb))
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN) as [SHORT|LONG].
    + (* shorter than the header: "input shorter than header", free(buf), return 2 *)
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in SHORT.
      pose proof (hdr_short_walk usp (Z.of_nat (length cb)) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (paddr q))
                    (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                    t3' t4' t5' t6' F' fc' m' ltac:(lia) SC0 MI0) as W.
      eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 <-.
      rewrite <- short_len'.
      apply (diag_tailA Σ' usp cap S_SHORT q (concat pieces_short_hdr) gp t0' t1' t2' a4' a5' a6' a7' (Z_to_bv 64 path)
               (Z_to_bv 64 (Z.of_nat (length cb))) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
               s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB
               (short_at' m' MI0) short_range' ltac:(rewrite short_len'; exact ACS) ltac:(unfold S_SHORT; lia)
               ltac:(rewrite short_len'; unfold S_SHORT, SEGTOP_A; lia) ltac:(rewrite short_len'; lia) (or_introl eq_refl) HS').
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in LONG.
      destruct cb as [|d0 [|d1 [|d2 rest]]]; [cbn in LONG; lia| cbn in LONG; lia| cbn in LONG; lia|].
      rewrite le16_cons'.
      pose proof (byte_range' d0) as R0. pose proof (byte_range' d1) as R1. pose proof (byte_range' d2) as R2.
      rewrite (testbit15' (bv_unsigned d0) (bv_unsigned d1) R0 R1).
      set (L := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) in *.
      assert (LR : 0 <= L < 32768) by (unfold L; rewrite land15_mod'; apply Z.mod_pos_bound; lia).
      set (n := Z.of_nat (length (d0 :: d1 :: d2 :: rest))) in *.
      assert (NE : n = Z.of_nat (length (d0 :: d1 :: d2 :: rest))) by reflexivity.
      destruct (Z.ltb_spec n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN +
        L)) as [OVER|GOOD].
      * (* config_len overruns the input: the diagnostic, free(buf), return 2 *)
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in OVER.
        pose proof (hdr_over_walk usp (paddr q) n d0 d1 (d2 :: rest) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m' ltac:(lia) ltac:(lia) ltac:(ul) HBUF OVER SC0 MI0) as W.
        eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 (b0 & b1 & ->).
        rewrite <- over_len'.
        apply (diag_tailA Σ' usp cap S_OVER q (concat pieces_cfg_overrun) gp t0' t1' t2' a4' a5' a6' a7' b0
                 (Z_to_bv 64 n) (Z_to_bv 64 fd) b1 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                 s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB
                 (over_at' m' MI0) over_range' ltac:(rewrite over_len'; exact ACO) ltac:(unfold S_OVER; lia)
                 ltac:(rewrite over_len'; unfold S_OVER, SEGTOP_A; lia) ltac:(rewrite over_len'; lia) (or_intror eq_refl) HS').
      * (* a good header: alloc_init, target_run, the count path, free(buf), return *)
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in GOOD.
        pose proof (hdr_good_walk usp (paddr q) n d0 d1 (d2 :: rest) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m' ltac:(lia) ltac:(lia) ltac:(ul) HBUF eq_refl GOOD MI0) as W.
        eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms2 (b0 & ->).
        unfold alloc_init. apply MonadX.implM_retb. cbv beta.
        rewrite skipn_map.
        set (payload := skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in *.
        assert (LPL : Z.of_nat (length payload) = n - 6 - L) by (unfold payload; rewrite length_skipn; lia).
        assert (BPL : bytes_at asegs m' (paddr q + 6 + L) payload).
        { pose proof HBUF as X. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in X.
          apply bytes_at_app in X. destruct X as [_ X]. rewrite length_firstn in X.
          replace (paddr q + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length (d0 :: d1 :: d2 :: rest)))) with (paddr q + 6 + L)
            in X by lia. exact X. }
        assert (BC : bytes_at asegs m' (paddr q + 2) [d2]).
        { pose proof HBUF as X. change (d0 :: d1 :: d2 :: rest) with ([d0; d1] ++ [d2] ++ rest) in X.
          apply bytes_at_app in X. destruct X as [_ X]. apply bytes_at_app in X. destruct X as [X _]. exact X. }
        assert (HPRE : TPRE RT OUT_rep ERR_rep XENV LIB Σ' usp (paddr q) cap (paddr q + 2) L (paddr q + 6 + L) (n - 6 - L) d2
                         payload c0 c1 c2 c3 c4 c5 c6 c7 m').
        { split; [exact ART0|]. split; [exact MI0|]. split; [exact CLX0|]. split; [exact FR0|]. split; [exact ST0|].
          split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|].
          split; [exact FRS|]. split; [exact CR|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; exact BC|].
          split; [exact LR|]. split; [lia|]. split; [lia|]. split; [exact BPL|]. split; [lia|]. split; [lia| split; [exact UT| exact VS0]]. }
        eapply ubsan_halts.Spec.Monad.implM_bind.
        { exact (TRUN Σ' usp (paddr q) cap (paddr q + 2) L (paddr q + 6 + L) (n - 6 - L) d2 payload gp t0' t1' t2' b0 a5' a6' a7'
                   (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L))
                   (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6'
                   c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' HPRE HS'). }
        intros r st3 ms3 HPOST.
        destruct HPOST as (Σ3 & lo3 & u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & ->
                           & ART3 & MI3 & CLX3 & (k3 & Hk3 & SO3) & FR3 & ST3 & LO1 & LO8 & LOS & LOF & B163 & UT3 & INB3 & FRS3
                           & VS3 & RR).
        cbv beta.
        destruct (Z.leb_spec 128 (bv_unsigned d1)) as [CNT|NC]; cbv beta iota.
        -- (* the count path: alloc_count (0 at the ASan model), capped at COUNT_MAX *)
           unfold alloc_count. apply MonadX.implM_bind_assoc. apply MonadX.implM_retb. cbv beta. apply MonadX.implM_retb.
           cbv beta.
           pose proof (tr_ret_walk_count usp d1 gp u0 u1 u2 (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 r)
                         w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L))
                         (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 CNT MI3) as W.
           eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms4 <-.
           exact (ret_tailA Σ3 (ps_so st3) 0 usp lo3 cap q gp u0 u1 u2 (Z_to_bv 64 251) w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                    s8 s9 s10 s11 u3 u4 u5 u6 c0 c1 c2 c3 c4 c5 c6 c7 F3 fc3 m3 st3 ART3 MI3 CLX3 FR3 ST3 LO1 LOS
                    ltac:(unfold LOFIT in LOF; lia) B163 UT3 INB3 ltac:(lia) (or_intror (ex_intro _ k3 (conj Hk3 SO3))) eq_refl).
        -- (* no count: the run's status *)
           apply MonadX.implM_retb. cbv beta.
           pose proof (tr_ret_walk usp d1 gp u0 u1 u2 (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 r)
                         w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L))
                         (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 NC MI3) as W.
           eapply ubsan_halts.Spec.Monad.implM_evt; [exact W|]. clear W. intros ms4 <-.
           exact (ret_tailA Σ3 (ps_so st3) r usp lo3 cap q gp u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                    s8 s9 s10 s11 u3 u4 u5 u6 c0 c1 c2 c3 c4 c5 c6 c7 F3 fc3 m3 st3 ART3 MI3 CLX3 FR3 ST3 LO1 LOS
                    ltac:(unfold LOFIT in LOF; lia) B163 UT3 INB3 RR (or_intror (ex_intro _ k3 (conj Hk3 SO3))) eq_refl).
Qed.

(** ** r4: the tails and THE MAIN WALK at J (ret_tailA, diag_tailA, rmain_walkA at the ghost; exit's state EXITMJ) *)
Lemma ret_tailJ : forall (Σ : rts RT) (so : stdout_st) (code usp lo cap : Z) (q : ptrD)
    (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  ART RT Σ m -> mem_inv asegs m -> CLXN OUT_rep ERR_rep LIB XENV so m -> main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  stk asegs m lo (usp - 80) -> rt_sp0 RT Σ - STACK_WIN <= lo -> SEGTOP_A <= lo -> lo + (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x37820)%Z) <= usp ->
  usp mod 16 = 0 -> usp + 16 <= USTACK_TOP -> In (paddr q, cap) (rt_live RT Σ) ->
  0 <= code < 256 -> (so = stdout_init \/ exists k, (k < 500)%nat /\ so = so_lines k) -> ps_so s = so ->
  JMs (ubsan_halts.Spec.Monad.mbind (rfree q) (fun _ => ubsan_halts.Spec.Monad.mret code)) s (fun code' s' Σ' ms' =>
    EXITMJA code' s' Σ' ms') Σ
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
       (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
       e_free m).
Proof using AF AF_DRV MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREEJ.
  intros Σ so code usp lo cap q gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7
    F fc m s ART0 MI0 CLX0 FR0 ST0 LO1 LOS LOU B16 UT INB HC HSO HS.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  eapply JM_bind.
  { apply (FREEJ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 code)
             (Z_to_bv 64 (paddr q)) (Z_to_bv 64 (paddr q)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s q cap lo INB eq_refl eq_refl ART0 MI0).
    - unfold call_ok. rewrite EU. split; [exact ST0|]. ul.
    - unfold unwind_ok. rewrite EU, !unsigned_lit by ul. split; [cbn; tauto|]. left. ul. }
  intros u s1 Σ1 ms1 (v & m1 & RS1 & (ART1 & MI1 & ST1) & PRES1 & LV1 & FRS1 & SP1 & VS1 & CR1 & SO1).
  destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x1fc)%Z)) by lia.
  assert (CLX1 : CLXN OUT_rep ERR_rep LIB XENV so m1)
    by exact (CLXN_pres_nw OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                so m m1 _ _ _ CLX0 PRES1).
  pose proof CLX1 as (OUT1 & ERR1 & XE1 & _ & (g1 & SG1) & _).
  destruct FR0 as (junk & FR0).
  assert (FR1 : rw_cells asegs m1 (usp - 80)
                  [CB 8 junk; C8 c7; C8 c6; C8 c5; C8 c4; C8 c3; C8 c2; C8 c1; C8 c0; C8 (Z_to_bv 64 MAIN_RA)]).
  { apply (rw_cells_agree_nw asegs m m1 _ _ FR0). apply (agree_of_pres _ _ _ _ _ _ PRES1).
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. left. ul. }
  pose proof (main_ret_walk' usp gp (Z_to_bv 64 code) (Z_to_bv 64 (paddr q)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v u0 u1 u2 b1 b2 b3
                b4 b5 b6 b7 u3 u4 u5 u6 F1 fc m1 lo c0 c1 c2 c3 c4 c5 c6 c7 junk ST1 LOS LOU B16 ltac:(ul) FR1 MI1) as W1.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1. intros ms2 (-> & ST2).
  cbv beta. apply JM_ret.
  assert (HS1 : ps_so s1 = so) by (rewrite SO1; exact HS).
  exists (Z_to_bv 64 (symaddr Symbols.Asan.s___copy_tls)), (Z_to_bv 64 usp), gp, u0, u1, u2, c0, c1, b1, b2, b3, b4, b5, b6, b7.
  exists c2, c3, c4, c5, c6, c7, s8, s9, s10, s11, u3, u4, u5, u6, F1, fc, m1, lo.
  split; [reflexivity|]. split; [exact HC|]. rewrite HS1. split; [exact HSO|].
  split; [exact OUT1|]. split; [exact ERR1|]. split; [exact XE1|]. split; [exact ART1|]. split; [exact MI1|].
  split; [unfold call_ok; rewrite unsigned_lit by ul; rewrite SP1; split; [exact ST2| ul]|].
  exact (drv_ssp m1 g1 (AF_DRV _ _ ART1) SG1).
Qed.

Lemma diag_tailJ : forall (Σ : rts RT) (usp cap sa : Z) (q : ptrD) (sz : list Z)
    (gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (s : PState),
  ART RT Σ m -> mem_inv asegs m -> CLX OUT_rep ERR_rep XENV LIB stdout_init m -> main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 ->
  stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 80) -> usp mod 16 = 0 -> rt_sp0 RT Σ - ASTK + 0x100000 <= usp ->
  usp + 16 <= USTACK_TOP -> In (paddr q, cap) (rt_live RT Σ) ->
  bytes_at asegs m sa (map (Z_to_bv 8) sz) -> Forall (fun c => 0 <= c < 256) sz -> acc asegs m sa (Z.of_nat (length sz)) ->
  0x10000 <= sa -> sa + Z.of_nat (length sz) <= SEGTOP_A -> 0 < Z.of_nat (length sz) <= 64 -> (sa = (symaddr (RtSymsA.sec_rodata + 0xf6b2)) \/ sa = 0x15875) ->
  ps_so s = stdout_init ->
  JMs (ubsan_halts.Spec.Monad.mbind (stderr_fwrite sz) (fun _ => ubsan_halts.Spec.Monad.mbind (rfree q) (fun _ =>
    ubsan_halts.Spec.Monad.mret 2))) s
    (fun code s' Σ' ms' => EXITMJA code s' Σ' ms') Σ
    (entry_st (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2)
       (Z_to_bv 64 (paddr q)) (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length sz))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fwrite m).
Proof using AF AF_DRV MR_mat OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img FREEJ FWRJ.
  intros Σ usp cap sa q sz gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m s
    ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB HB HF HAC H1 H2 H3 HSA HS.
  pose proof CLX0 as (OUT0 & ERR0 & XE0 & LIB0 & (g0 & SG0) & _).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (drv_ssp m g0 (AF_DRV Σ m ART0) SG0) as SSP0.
  set (lo := rt_sp0 RT Σ - ASTK) in *.
  assert (LOE : lo = rt_sp0 RT Σ - ASTK) by reflexivity.
  assert (EU : bv_unsigned (Z_to_bv 64 (usp - 80)) = usp - 80) by (apply unsigned_lit; ul).
  assert (ES : bv_unsigned (Z_to_bv 64 sa) = sa) by (apply unsigned_lit; unfold SEGTOP_A in *; lia).
  eapply JM_bind.
  { apply (FWRJ Σ (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q))
             (Z_to_bv 64 sa) (Z_to_bv 64 (Z.of_nat (length sz))) (Z_to_bv 64 1) (Z_to_bv 64 STDERR_FILE) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s sz lo).
    - destruct HSA as [->| ->]; [left| right]; reflexivity.
    - rewrite ES. exact HB.
    - exact HF.
    - exact H3.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite ES. split; [intros _; split; [exact HAC| right; right; right; ul]| left; ul].
    - exact ERR0.
    - exact SSP0.
    - exact ART0.
    - exact MI0.
    - unfold call_ok. rewrite EU. split; [exact ST0|]. ul. }
  intros u s1 Σ1 ms1 (-> & v & m1 & RS1 & (ART1 & MI1 & WM1 & ST1) & PRES1 & ERR1 & OUTP1 & SO1). subst s1.
  destruct RS1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & ->).
  rewrite EU in ST1, PRES1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_main + 0x1f4)%Z)) by lia.
  assert (CLX1 : CLX OUT_rep ERR_rep XENV LIB stdout_init m1)
    by exact (CLX_io OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img
                _ _ m m1 _ _ _ CLX0 PRES1 WM1 (OUTP1 _ OUT0) ERR1).
  pose proof (agree_stack_pres_fp _ _ _ _ _ _ PRES1 ltac:(intros x Hx; apply outside_of_not_in_ranges'; intros Hin;
                pose proof (client_static_range _ (proj1 (IO_img _ Hin))); ul)) as AG1.
  pose proof (diag_free_walk usp gp u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 (Z_to_bv 64 2) (Z_to_bv 64 (paddr q)) s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 u3 u4 u5 u6 F1 fc m1 MI1) as W1.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W1|]. clear W1. intros ms2 <-.
  cbv beta.
  apply (ret_tailJ Σ stdout_init 2 usp lo cap q gp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
           c0 c1 c2 c3 c4 c5 c6 c7 F1 fc m1 s ART1 MI1 (CLXN_of_CLX OUT_rep ERR_rep LIB XENV stdout_init m1 CLX1)).
  - apply (main_frame_agree m m1 usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AG1|]; intros x Hx; cbv beta in *; ul| exact WM1].
  - exact ST1.
  - ul.
  - ul.
  - ul.
  - exact B16.
  - exact UT.
  - exact INB.
  - lia.
  - left; reflexivity.
  - exact HS.
Qed.

(** THE MAIN WALK at J: from main's entry, the round trip's driver model, to exit's entry, the ghost carried *)
Theorem rmain_walkJ : forall (Σ : rts RT) (usp ap : Z) (ms : machine_state) (s : PState),
  STARTM RT OUT_rep ERR_rep XENV LIB argvb Σ usp ap ms -> ps_so s = stdout_init ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.io rmalloc rfree g_read_stage
    alloc_init run alloc_count (argv_Z argvb)) s
    (fun code s' Σ' ms' => EXITMJA code s' Σ' ms') Σ ms.
Proof using AF AF_DRV FPRJ READJ MCPY MR_mat VARGV OUT_loc ERR_loc XENV_loc LIB_loc IO_img XENV_img MALLJ FREEJ CF_DRV OPNJ CLSJ
  FWRJ TRUNJ.
  intros Σ usp ap ms s HST HS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Driver_rt.main_model. rewrite
    length_argv_Z'.
  destruct (Z.eqb_spec (Z.of_nat (length argvb)) 2) as [HL|HL]; cbn [negb].
  2: { exact (main_usageJ RT OUT_rep ERR_rep IO_FP XENV XENV_FP LIB argvb AF AF_DRV VARGV OUT_loc ERR_loc XENV_loc LIB_loc
                IO_img XENV_img step nexit silent MR MR_mat FPRJ Σ usp ap ms s HST HL HS). }
  cbv iota.
  apply (main_to_openJ Σ usp ap ms s _ _ HST HL).
  intros path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 c0 c1 c2 c3 c4 c5 c6 c7 F fc m HO.
  rewrite nth1_argv_Z.
  eapply JM_bind.
  { exact (rd_allJ Σ usp ap path gp t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             c0 c1 c2 c3 c4 c5 c6 c7 F fc m s HO HL HS). }
  intros ra s' Σ' ms' (HS' & HR).
  destruct ra as [|q content]; cbv beta iota.
  - apply JM_ret. exact HR.
  - destruct HR as (fd & cap & cb & m' & -> & HC).
    destruct HC as ((t0' & t1' & t2' & v & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & ->)
                    & ART0 & MI0 & CLX0 & FR0 & ST0 & B16 & ULO & USP0 & SPW & HLS & HBUF & Hlt & HCAP & UT).
    pose proof HLS as (LV & FRS & CR & USP0' & VS0).
    pose proof (cap_ok_range cap HCAP) as CAPR.
    assert (INB : In (paddr q, cap) (rt_live RT Σ')) by (rewrite LV; left; reflexivity).
    pose proof (af_live_range RT AF Σ' m' (paddr q) cap ART0 INB) as (PR1 & PR2 & PR3).
    pose proof (af_sp0_range RT AF Σ' m' ART0) as SP0R.
    pose proof (AF_DRV Σ' m' ART0) as (SC0 & _ & _ & ACS & ACO & _).
    cbv zeta.
    assert (ZL : zlength (map bv_unsigned cb) = Z.of_nat (length cb)) by (unfold zlength; rewrite length_map; reflexivity).
    rewrite ZL.
    destruct (Z.ltb_spec (Z.of_nat (length cb))
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN) as [SHORT|LONG].
    + (* shorter than the header: "input shorter than header", free(buf), return 2 *)
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in SHORT.
      pose proof (hdr_short_walk usp (Z.of_nat (length cb)) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (paddr q))
                    (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                    t3' t4' t5' t6' F' fc' m' ltac:(lia) SC0 MI0) as W.
      eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 <-.
      rewrite <- short_len'.
      apply (diag_tailJ Σ' usp cap S_SHORT q (concat pieces_short_hdr) gp t0' t1' t2' a4' a5' a6' a7' (Z_to_bv 64 path)
               (Z_to_bv 64 (Z.of_nat (length cb))) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
               s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB
               (short_at' m' MI0) short_range' ltac:(rewrite short_len'; exact ACS) ltac:(unfold S_SHORT; lia)
               ltac:(rewrite short_len'; unfold S_SHORT, SEGTOP_A; lia) ltac:(rewrite short_len'; lia) (or_introl eq_refl) HS').
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in LONG.
      destruct cb as [|d0 [|d1 [|d2 rest]]]; [cbn in LONG; lia| cbn in LONG; lia| cbn in LONG; lia|].
      rewrite le16_cons'.
      pose proof (byte_range' d0) as R0. pose proof (byte_range' d1) as R1. pose proof (byte_range' d2) as R2.
      rewrite (testbit15' (bv_unsigned d0) (bv_unsigned d1) R0 R1).
      set (L := Z.land (bv_unsigned d0 + bv_unsigned d1 * 256) 32767) in *.
      assert (LR : 0 <= L < 32768) by (unfold L; rewrite land15_mod'; apply Z.mod_pos_bound; lia).
      set (n := Z.of_nat (length (d0 :: d1 :: d2 :: rest))) in *.
      assert (NE : n = Z.of_nat (length (d0 :: d1 :: d2 :: rest))) by reflexivity.
      destruct (Z.ltb_spec n (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN +
        L)) as [OVER|GOOD].
      * (* config_len overruns the input: the diagnostic, free(buf), return 2 *)
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in OVER.
        pose proof (hdr_over_walk usp (paddr q) n d0 d1 (d2 :: rest) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m' ltac:(lia) ltac:(lia) ltac:(ul) HBUF OVER SC0 MI0) as W.
        eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 (b0 & b1 & ->).
        rewrite <- over_len'.
        apply (diag_tailJ Σ' usp cap S_OVER q (concat pieces_cfg_overrun) gp t0' t1' t2' a4' a5' a6' a7' b0
                 (Z_to_bv 64 n) (Z_to_bv 64 fd) b1 (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                 s8 s9 s10 s11 t3' t4' t5' t6' c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' ART0 MI0 CLX0 FR0 ST0 B16 ULO UT INB
                 (over_at' m' MI0) over_range' ltac:(rewrite over_len'; exact ACO) ltac:(unfold S_OVER; lia)
                 ltac:(rewrite over_len'; unfold S_OVER, SEGTOP_A; lia) ltac:(rewrite over_len'; lia) (or_intror eq_refl) HS').
      * (* a good header: alloc_init, target_run, the count path, free(buf), return *)
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Driver.HDR_MIN in GOOD.
        pose proof (hdr_good_walk usp (paddr q) n d0 d1 (d2 :: rest) gp t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7'
                      (Z_to_bv 64 path) (Z_to_bv 64 fd) (Z_to_bv 64 cap) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11
                      t3' t4' t5' t6' F' fc' m' ltac:(lia) ltac:(lia) ltac:(ul) HBUF eq_refl GOOD MI0) as W.
        eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms2 (b0 & ->).
        unfold alloc_init. apply JM_retb. cbv beta.
        rewrite skipn_map.
        set (payload := skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in *.
        assert (LPL : Z.of_nat (length payload) = n - 6 - L) by (unfold payload; rewrite length_skipn; lia).
        assert (BPL : bytes_at asegs m' (paddr q + 6 + L) payload).
        { pose proof HBUF as X. rewrite <- (firstn_skipn (Z.to_nat (6 + L)) (d0 :: d1 :: d2 :: rest)) in X.
          apply bytes_at_app in X. destruct X as [_ X]. rewrite length_firstn in X.
          replace (paddr q + Z.of_nat (Nat.min (Z.to_nat (6 + L)) (length (d0 :: d1 :: d2 :: rest)))) with (paddr q + 6 + L)
            in X by lia. exact X. }
        assert (BC : bytes_at asegs m' (paddr q + 2) [d2]).
        { pose proof HBUF as X. change (d0 :: d1 :: d2 :: rest) with ([d0; d1] ++ [d2] ++ rest) in X.
          apply bytes_at_app in X. destruct X as [_ X]. apply bytes_at_app in X. destruct X as [X _]. exact X. }
        assert (HPRE : TPRE RT OUT_rep ERR_rep XENV LIB Σ' usp (paddr q) cap (paddr q + 2) L (paddr q + 6 + L) (n - 6 - L) d2
                         payload c0 c1 c2 c3 c4 c5 c6 c7 m').
        { split; [exact ART0|]. split; [exact MI0|]. split; [exact CLX0|]. split; [exact FR0|]. split; [exact ST0|].
          split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|].
          split; [exact FRS|]. split; [exact CR|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; exact BC|].
          split; [exact LR|]. split; [lia|]. split; [lia|]. split; [exact BPL|]. split; [lia|]. split; [lia| split; [exact UT| exact VS0]]. }
        eapply JM_bind.
        { exact (TRUNJ Σ' usp (paddr q) cap (paddr q + 2) L (paddr q + 6 + L) (n - 6 - L) d2 payload gp t0' t1' t2' b0 a5' a6' a7'
                   (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L))
                   (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 t3' t4' t5' t6'
                   c0 c1 c2 c3 c4 c5 c6 c7 F' fc' m' s' HPRE HS'). }
        intros r st3 Σ3 ms3 HPOST.
        destruct HPOST as (lo3 & u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & ->
                           & ART3 & MI3 & CLX3 & (k3 & Hk3 & SO3) & FR3 & ST3 & LO1 & LO8 & LOS & LOF & B163 & UT3 & INB3 & FRS3
                           & VS3 & RR).
        cbv beta.
        destruct (Z.leb_spec 128 (bv_unsigned d1)) as [CNT|NC]; cbv beta iota.
        -- (* the count path: alloc_count (0 at the ASan model), capped at COUNT_MAX *)
           unfold alloc_count. apply JM_bind_assoc. apply JM_retb. cbv beta. apply JM_retb.
           cbv beta.
           pose proof (tr_ret_walk_count usp d1 gp u0 u1 u2 (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 r)
                         w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L))
                         (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 CNT MI3) as W.
           eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms4 <-.
           exact (ret_tailJ Σ3 (ps_so st3) 0 usp lo3 cap q gp u0 u1 u2 (Z_to_bv 64 251) w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                    s8 s9 s10 s11 u3 u4 u5 u6 c0 c1 c2 c3 c4 c5 c6 c7 F3 fc3 m3 st3 ART3 MI3 CLX3 FR3 ST3 LO1 LOS
                    ltac:(unfold LOFIT in LOF; lia) B163 UT3 INB3 ltac:(lia) (or_intror (ex_intro _ k3 (conj Hk3 SO3))) eq_refl).
        -- (* no count: the run's status *)
           apply JM_retb. cbv beta.
           pose proof (tr_ret_walk usp d1 gp u0 u1 u2 (Z_to_bv 64 (paddr q + 2)) (Z_to_bv 64 (paddr q)) (Z_to_bv 64 r)
                         w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L) (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L))
                         (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0) s8 s9 s10 s11 u3 u4 u5 u6 F3 fc3 m3 NC MI3) as W.
           eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [exact W|]. clear W. intros ms4 <-.
           exact (ret_tailJ Σ3 (ps_so st3) r usp lo3 cap q gp u0 u1 u2 w1 w2 w3 w4 w5 w6 w7 (Z_to_bv 64 L)
                    (Z_to_bv 64 (paddr q + 6 + L)) (Z_to_bv 64 (n - 6 - L)) (sxb d1) (Z_to_bv 64 g_read_stage) (Z_to_bv 64 0)
                    s8 s9 s10 s11 u3 u4 u5 u6 c0 c1 c2 c3 c4 c5 c6 c7 F3 fc3 m3 st3 ART3 MI3 CLX3 FR3 ST3 LO1 LOS
                    ltac:(unfold LOFIT in LOF; lia) B163 UT3 INB3 RR (or_intror (ex_intro _ k3 (conj Hk3 SO3))) eq_refl).
Qed.

End MainA3.
