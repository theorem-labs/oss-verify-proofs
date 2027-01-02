(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the closing parts over HeapS.t (the plain and UBSan builds) of stdout_writefn_spec
   (Plain/F_stdout_write.v) and stdio_write_spec (Plain/F_stdio_write.v), proved by the walks of P12w.v, one Section per
   function; from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdout_write.v (lines 22-25, 27,
   104-105, 107-117, 119-224: wfn_of, lbf_of, stdout_cells, STDOUT_WRITE_DEPTH, so_after and stdout_writefn_post,
   renamed with p12_ over field addresses; the statement of stdout_writefn_spec, as the Theorem p12_stdout_writefn_spec
   over field addresses, proved from the walk);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_write.v (lines 29, 50-60,
   419-446: STDIO_WRITE_DEPTH and stdio_write_post, renamed with p12_ over field addresses; the statement of
   stdio_write_spec, as the Theorem p12_stdio_write_spec over field addresses, proved from the walk), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/P12t.v, SHA-256
   2bea6c5562d4c75506c14ed7c84e5df5bb9f904c6acd1a59846a696a54665fae; the end of the image is a variable or a field, not
   a number; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/P12t.v, SHA-256
   1556688b0612871f4a2758ba03211d0e9fad7d1a7a0bf59e7da627682b2c8b74; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.

From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo SymRet SymPlainAnd3More P12w.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require emit_printf_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  Decode SysStepAndMonadX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  Stdio_pureAndMM_syscalls.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
(** __stdout_write's closing part over HeapS.t: stdout_writefn_spec (module F_stdout_write of
    Plain/F_printf_ifaceAnd5More.v) over the contract's names, its step parts replaced by the segments of
    __stdout_write's walk at the footprint allF. *)
Section StdoutWriteT.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.State
  LinuxProcessSem.Run.
Import Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
Import Lib.Tac Lib.ITree Lib.Nodes Lib.Decode SysStepAndMonadX.SysStep SysStepAndMonadX.MonadX Lib.InitMem.
Import Stdio_pureAndMM_syscalls.Stdio_pure.
Import StepFAndExecF.ExecF.
Import Spec.Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import OffsetPairAnd3More.CodeAt SymPlainAnd3More.SymPlain.
Import Prog.HeapS.
Import P12w.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Import PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Local Notation mem := (word -> option byte).

Section SOWT.
Variable segs : list Segment.
Variable SY : HeapS.t.
Variable k5 : Z.
Local Notation ZA := (HeapS.s___stdout_write SY).
Local Notation RSTDOUT := (HeapS.s___stdout_FILE SY).
Local Notation RSTDOUT_BUF := (HeapS.s_ofl_lock SY + 32).
Local Notation F_STDIO_WRITE := (HeapS.s___stdio_write SY).
Local Notation ssp_cells := (emit_printf_c.emit_printf.ssp_cells segs SY).
Local Notation file_cells := (emit_printf_c.emit_printf.file_cells SY).
Local Notation got_ssp := (emit_printf_c.emit_printf.got_ssp SY).
Local Notation ssp_guard := (emit_printf_c.emit_printf.ssp_guard SY).

(** The definitions of Plain/F_printf_ifaceAnd5More.v (module F_stdout_write) and Plain/F_printf_ifaceAnd5More.v (module
    F_stdio_write), over the contract's names. *)
Definition p12_wfn_of (so : stdout_st) : Z := if so_first so then ZA else F_STDIO_WRITE.
Definition p12_lbf_of (so : stdout_st) : Z := if so_lbf_nl so then 10 else 0xffffffff.
Definition p12_stdout_cells (so : stdout_st) (flags mode : word) (tail : list byte) : list cell :=
  file_cells flags (RSTDOUT_BUF + 1024) (RSTDOUT_BUF + zlength (so_buf so)) RSTDOUT_BUF
    (p12_wfn_of so) RSTDOUT_BUF 1024 1
    mode (p12_lbf_of so) tail.
Definition p12_STDOUT_WRITE_DEPTH : Z := 144.
Definition p12_STDIO_WRITE_DEPTH : Z := 112.
Definition p12_so_after (so : stdout_st) : stdout_st :=
  mkStdout true [] (if so_first so then false else so_lbf_nl so) false.

Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Hypothesis get_set : forall s so, get_so (set_so so s) = so.
Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.

Definition p12_stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
  (fc : bv 32)
    (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - p12_STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono segs m m'
    /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
    /\ ssp_cells m' canary
    /\ st' = st.

Definition p12_stdout_writefn_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (flags mode : word) (tail : list byte) (l : Z) (lo : Z) (canary : word) (m : mem) (st : St)
    : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - p12_STDOUT_WRITE_DEPTH, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' RSTDOUT (p12_stdout_cells (p12_so_after (get_so st)) flags mode tail)
    /\ ssp_cells m' canary
    /\ st' = set_so (p12_so_after (get_so st)) st.

(** __stdio_write, at the statement of stdio_write_spec (module F_stdio_write of Plain/F_printf_ifaceAnd5More.v) over
    the contract's names. *)
Hypothesis SWR : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
    (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (buf s : list Z) (S lo : Z) (canary : word),
  rw_cells segs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
  bytes_at segs m B (to_bytes buf) ->
  bytes_at segs m S (to_bytes s) ->
  a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
  (fd = 1 \/ fd = 2) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - p12_STDIO_WRITE_DEPTH) ->
  (emit_printf_c.emit_printf.GLOBALS_TOP k5 <= lo) ->
  ssp_cells m canary -> mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo) ->
  (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
  (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
  (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
  (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
  (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
  (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
  implM segs (stdio_write (St:=St) fd buf s) st
        (p12_stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf
                              tail (zlength s) lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 F_STDIO_WRITE) fc None m (seg_rom segs)).
Hypothesis CODE : code_ok segs ZA (__stdout_write_items (HeapS.g___stack_chk_guard SY) F_STDIO_WRITE
  (HeapS.s___stack_chk_fail_local SY)).
(* ORD: the stack guard's GOT slot, stdout's FILE (232 bytes), the stack guard and stdout's buffer (ofl_lock + 32,
   1024 bytes) in this order, below k5, k5 below 2^47. Each link proves it by computation. *)
Hypothesis ORD : ((HeapS.g___stack_chk_guard SY + 8 <=? RSTDOUT) && ((RSTDOUT + 232 <=? HeapS.s___stack_chk_guard SY) &&
  ((HeapS.s___stack_chk_guard SY + 8 <=? RSTDOUT_BUF) && ((RSTDOUT_BUF + 1024 <=? k5) && (k5 <=? 0x7fff7f800000)))))%Z
  = true.

Lemma sowt_ord : HeapS.g___stack_chk_guard SY + 8 <= RSTDOUT /\ RSTDOUT + 232 <= HeapS.s___stack_chk_guard SY
  /\ HeapS.s___stack_chk_guard SY + 8 <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= k5 /\ k5 <= 0x7fff7f800000.
Proof.
  pose proof ORD as H.
  repeat lazymatch type of H with (_ && _) = true => apply andb_prop in H; destruct H as [?H H] end.
  repeat match goal with X : (_ <=? _) = true |- _ => apply Z.leb_le in X end.
  repeat split; assumption.
Qed.

Lemma sowt_zir : rng allF 0x10000 ((@img_top (HeapS.top SY)) - 0x10000).
Proof. apply rng_allF; apply img_top_64. Qed.

Theorem p12_stdout_writefn_spec :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
         (flags mode : word) (tail : list byte) (s : list Z) (S lo : Z) (canary : word),
    let so := get_so st in
    so_active so = true ->
    rw_cells segs m RSTDOUT (p12_stdout_cells so flags mode tail) ->
    Z.land (bv_unsigned flags) 64 = 0 ->
    bytes_at segs m RSTDOUT_BUF (to_bytes (so_buf so)) -> (zlength (so_buf so) <= 1024) ->
    bytes_at segs m S (to_bytes s) ->
    a0 = Z_to_bv 64 RSTDOUT -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
    stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - p12_STDOUT_WRITE_DEPTH) -> (k5 <= lo) ->
    ssp_cells m canary -> mem_inv segs m ->
    (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
    (bv_unsigned sp < 2^47) -> (S + zlength s <= 2^47) ->
    (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= RSTDOUT \/ RSTDOUT + 232 <= S))) ->
    implM segs (stdout_writefn get_so set_so s) st
          (p12_stdout_writefn_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags mode tail (zlength s) lo
                                   canary m st)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (p12_wfn_of so)) fc None m (seg_rom segs)).
Proof.
  intros until canary. cbv zeta. intros ACT FC FL64 BUFB BUFL SRC -> -> -> ST LO GLO SSP MI S0 Shi SP47 S47 SEPS.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  pose proof sowt_ord as (O0 & O1 & O2 & O3 & O4).
  pose proof (HeapS.g___stack_chk_guard_rng SY) as R0. pose proof (HeapS.s___stdout_FILE_rng SY) as R1.
  pose proof (HeapS.s___stack_chk_guard_rng SY) as R2.
  destruct SSP as [GOT GUARD]. unfold emit_printf_c.emit_printf.got_ssp, emit_printf_c.emit_printf.ssp_guard in GOT,
    GUARD.
  unfold p12_STDOUT_WRITE_DEPTH in LO.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. unfold to_bytes in BS. rewrite length_map in BS.
  assert (LSB : length (to_bytes s) = length s) by (unfold to_bytes; apply length_map).
  assert (LBB : length (to_bytes (so_buf (get_so st))) = length (so_buf (get_so st))) by (unfold to_bytes;
    apply length_map).
  unfold stdout_writefn. apply implM_rdso.
  unfold p12_stdout_cells, p12_wfn_of, p12_lbf_of in *.
  destruct (so_first (get_so st)) eqn:FIRST.
  - apply implM_bind_assoc. apply implM_updso. apply implM_bind_assoc.
    apply implM_sysk.
    unfold emit_printf_c.emit_printf.file_cells in FC. apply rw_cells_C4_CB4 in FC.
    apply (evtF_evt segs allF).
    eapply (sow_entry segs 0x10000 (@img_top (HeapS.top SY)) ZA (HeapS.g___stack_chk_guard SY) F_STDIO_WRITE
      (HeapS.s___stack_chk_fail_local SY) allF (proj1 CODE) (proj2 CODE) R0 ltac:(lia) sowt_zir) with (lo := lo);
      [ exact ST | exact MI | exact FC | exact GOT | exact GUARD | apply flags_byte_and64; exact FL64
      | lia | lia | lia | lia | lia | lia | lia | lia | apply rng_allF; lia | apply rng_allF; lia | apply rng_allF; lia
      | ].
    intros m1 jb FR ST1 FC1 GOT1 GRD1 MU WM MI1.
    replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (symmetry; apply sx32_small; lia).
    split. { at_node_red; split_spine; try reflexivity; try lia. }
    intros rsp ans Hdec. unfold dec_ioctl in Hdec. apply dec_plain_Some in Hdec as [ci Hdec].
    destruct ans as [e|v]. 2:{ exfalso. destruct Hdec as (_ & Hok & _). discriminate Hok. }
    destruct Hdec as [-> He]. unfold efferr, eff0. cbv iota.
    apply implM_updso.
    unfold implM. apply impl_from_evt.
    cbv beta delta [efferr_ci eff0_ci efferr eff0]. rewrite nret_MSsvc, mkR_set_a0, apply_mem_none, lit_add_lit.
    replace (ZA + 92 + 4) with (ZA + 96) by lia.
    apply (evtF_evt segs allF).
    eapply (sow_lbf segs 0x10000 (@img_top (HeapS.top SY)) ZA (HeapS.g___stack_chk_guard SY) F_STDIO_WRITE
      (HeapS.s___stack_chk_fail_local SY) allF (proj1 CODE) (proj2 CODE) R0 ltac:(lia) sowt_zir);
      [ rewrite unsigned_errno_ret by lia; lia | exact FR | exact ST1 | exact MI1 | exact FC1 | exact GOT1 | exact GRD1
      | lia | lia | lia | lia | lia | lia | lia | lia | apply rng_allF; lia | ].
    intros m2 FR2 ST2 MI2 FC2 GOT2 GRD2 MU2 WM2.
    apply evtF_done.
    rewrite !get_set, !set_set. cbn [so_active so_buf so_first].
    unfold stdout_stdio_write. apply (implM_rdso segs get_so). rewrite get_set. cbn [so_buf].
    assert (FC3 : rw_cells segs m2 RSTDOUT (file_cells flags (RSTDOUT_BUF + 1024)
                    (RSTDOUT_BUF + zlength (so_buf (get_so st))) RSTDOUT_BUF F_STDIO_WRITE RSTDOUT_BUF 1024 1 mode
                    0xffffffff tail)).
    { eapply (rw_cells_recast segs); [exact FC2 | exact (conj I (proj2 (proj1 (proj1 FC2)))) | | reflexivity].
      unfold sow_file, emit_printf_c.emit_printf.file_cells. cbn [cells_bytes].
      rewrite (C4_low32 (Z_to_bv 64 (-1)) (Z_to_bv 64 4294967295)) by reflexivity. reflexivity. }
    assert (MUa : munch [(bv_unsigned sp - 144, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m m2).
    { apply (munch_trans _ m m1 m2).
      - eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside]; intros; lia.
      - eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
    eapply implM_bind.
    { eapply SWR with (B := RSTDOUT_BUF) (fd := 1) (Fp := RSTDOUT) (buf := so_buf (get_so st)) (s := s) (S := S)
        (lo := lo) (canary := canary) (wend := RSTDOUT_BUF + 1024) (bufsize := 1024) (mode := mode) (lbf := 0xffffffff)
        (tail := tail) (flags := flags) (wfn := F_STDIO_WRITE);
        [ exact FC3
        | apply (bytes_at_transport _ _ _ _ _ _ BUFB MUa); cbn [disjoint_from]; rewrite LBB; unfold zlength in BUFL; lia
        | src_now SRC SEPS MUa LSB | reflexivity | reflexivity | reflexivity | left; reflexivity
        | rewrite unsigned_lit by lia; exact ST2 | rewrite unsigned_lit by lia; unfold p12_STDIO_WRITE_DEPTH; lia
        | unfold emit_printf_c.emit_printf.GLOBALS_TOP; lia | split; [exact GOT2 | exact GRD2] | exact MI2 | lia | lia
        | unfold emit_printf_c.emit_printf.got_ssp; lia | unfold emit_printf_c.emit_printf.ssp_guard; lia | lia | lia
        | exact BUFL | lia | exact S0 | exact Shi | rewrite unsigned_lit by lia; lia | lia | exact S47
        | rewrite unsigned_lit by lia; destruct SEPS as [-> | [S1 S2]]; [left; reflexivity | right; split; lia]
        | rewrite unsigned_lit by lia; right; unfold zlength in BUFL |- *; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MU3 &
      WM3
                    & MI3 & ST3 & FC4 & SSP3 & ->).
    rewrite !unsigned_lit in MU3, ST3 by lia.
    apply implM_upd. rewrite !get_set, !set_set. cbn [so_lbf_nl so_first].
    destruct SSP3 as [GOT3 GUARD3].
    unfold emit_printf_c.emit_printf.got_ssp, emit_printf_c.emit_printf.ssp_guard in GOT3, GUARD3.
    assert (FR3 : rw_cells segs m3 (bv_unsigned sp + -32) [CB 8 jb; C8 canary; C8 s0; C8 ra]).
    { eapply (rw_cells_transport segs _ _ m3); [exact FR2 | exact MU3 | exact WM3 | cbn;
      unfold p12_STDIO_WRITE_DEPTH in *; lia]. }
    apply (evtF_evt segs allF).
    eapply (sow_ret segs 0x10000 (@img_top (HeapS.top SY)) ZA (HeapS.g___stack_chk_guard SY) F_STDIO_WRITE
      (HeapS.s___stack_chk_fail_local SY) allF (proj1 CODE) (proj2 CODE) R0 ltac:(lia) sowt_zir);
      [ exact FR3 | exact ST3 | exact GUARD3 | lia | lia | apply rng_allF; lia | apply rng_allF; lia | ].
    intros ST4. apply evtF_done.
    unfold p12_stdout_writefn_post, p12_so_after, p12_stdout_cells, p12_wfn_of, p12_lbf_of,
      emit_printf_c.emit_printf.file_cells. rewrite FIRST. cbn [so_first so_buf so_lbf_nl].
    change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
    sys_finish.
    + apply (munch_trans _ m m2 m3); [exact MUa |].
      eapply munch_weaken; [| exact MU3]. unfold sub_fp, p12_STDIO_WRITE_DEPTH, p12_STDOUT_WRITE_DEPTH; cbn [outside];
      intros; lia.
    + eapply wmono_trans; [eapply wmono_trans; [exact WM | exact WM2] | exact WM3].
    + split; [exact GOT3 | exact GUARD3].
    + rewrite ?set_set. reflexivity.
  - apply (implM_retb segs). unfold stdout_stdio_write. apply (implM_rdso segs get_so).
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232)] m) as MU.
    eapply implM_bind.
    { eapply SWR with (B := RSTDOUT_BUF) (fd := 1) (Fp := RSTDOUT) (buf := so_buf (get_so st)) (s := s) (S := S)
        (lo := lo) (canary := canary) (wend := RSTDOUT_BUF + 1024) (bufsize := 1024) (mode := mode)
        (lbf := if so_lbf_nl (get_so st) then 10 else 4294967295) (tail := tail) (flags := flags)
          (wfn := F_STDIO_WRITE);
        [ exact FC | exact BUFB | exact SRC | reflexivity | reflexivity | reflexivity | left; reflexivity | exact ST
        | unfold p12_STDIO_WRITE_DEPTH; lia | unfold emit_printf_c.emit_printf.GLOBALS_TOP; lia
        | split; [exact GOT | exact GUARD] | exact MI | lia | lia
        | unfold emit_printf_c.emit_printf.got_ssp; lia | unfold emit_printf_c.emit_printf.ssp_guard; lia | lia | lia
        | exact BUFL | lia | exact S0 | exact Shi | lia | lia | exact S47
        | destruct SEPS as [-> | [S1 S2]]; [left; reflexivity | right; split; lia]
        | right; unfold zlength in BUFL |- *; split; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 &
      WM2
                    & MI2 & ST2 & FC2 & SSP2 & ->).
    apply implM_upd. apply evt_done. rewrite ?get_set.
    unfold p12_stdout_writefn_post, p12_so_after, p12_stdout_cells, p12_wfn_of, p12_lbf_of,
      emit_printf_c.emit_printf.file_cells. rewrite FIRST. cbn [so_first so_buf so_lbf_nl].
    change (zlength (@nil Z)) with 0. rewrite Z.add_0_r.
    sys_finish.
    + eapply munch_weaken; [| exact MU2]. unfold sub_fp, p12_STDIO_WRITE_DEPTH, p12_STDOUT_WRITE_DEPTH; cbn [outside];
      intros; lia.
    + rewrite ?set_set. reflexivity.
Qed.

End SOWT.
End StdoutWriteT.

(** __stdio_write's closing part over HeapS.t: stdio_write_spec (module F_stdio_write of Plain/F_printf_ifaceAnd5More.v)
    over the contract's names, from __stdio_write's walk at the footprint allF. *)
Section StdioWriteT.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType LinuxProcessSem.State
  LinuxProcessSem.Run.
Import Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
Import Lib.Tac Lib.ITree Lib.Nodes Lib.Decode SysStepAndMonadX.SysStep SysStepAndMonadX.MonadX Lib.InitMem.
Import Stdio_pureAndMM_syscalls.Stdio_pure.
Import StepFAndExecF.ExecF.
Import Spec.Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import OffsetPairAnd3More.CodeAt SymPlainAnd3More.SymPlain.
Import Prog.HeapS.
Import P12w.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Import PerFun.ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Local Notation mem := (word -> option byte).

Section SWT.
Variable segs : list Segment.
Variable SY : HeapS.t.
Variable k5 : Z.
Local Notation ZA := (HeapS.s___stdio_write SY).
Local Notation ssp_cells := (emit_printf_c.emit_printf.ssp_cells segs SY).
Local Notation file_cells := (emit_printf_c.emit_printf.file_cells SY).
Local Notation got_ssp := (emit_printf_c.emit_printf.got_ssp SY).
Local Notation ssp_guard := (emit_printf_c.emit_printf.ssp_guard SY).
Local Notation post := (p12_stdio_write_post segs SY).
Context {St : Type}.

Hypothesis CODE : code_ok segs ZA (__stdio_write_items (HeapS.g___stack_chk_guard SY) (HeapS.s___syscall_ret SY)
  (HeapS.s___stack_chk_fail_local SY)).
Hypothesis SRO : sw_sro_stmt segs (HeapS.s___syscall_ret SY).
(* ORD: the stack guard's GOT slot and the stack guard below k5. Each link proves it by computation. *)
Hypothesis ORD : ((HeapS.g___stack_chk_guard SY + 8 <=? k5) && (HeapS.s___stack_chk_guard SY + 8 <=? k5)) = true.

Theorem p12_stdio_write_spec : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
    (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (buf s : list Z) (S lo : Z) (canary : word),
  rw_cells segs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
  bytes_at segs m B (to_bytes buf) ->
  bytes_at segs m S (to_bytes s) ->
  a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
  (fd = 1 \/ fd = 2) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - p12_STDIO_WRITE_DEPTH) ->
  (emit_printf_c.emit_printf.GLOBALS_TOP k5 <= lo) ->
  ssp_cells m canary -> mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo) ->
  (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
  (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
  (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
  (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
  (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
  (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
  implM segs (stdio_write (St:=St) fd buf s) st
        (post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
              (zlength s) lo canary m st)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 ZA) fc None m (seg_rom segs)).
Proof.
  intros until canary.
  intros FC BUFB SRC -> -> -> FD ST LO GLO SSP MI Fp0 FPLO FSEP1 FSEP2 B0 BS0 BUFLE BShi S0 Shi SP47 B47 S47 SEPS SEPB.
  pose proof ORD as H. apply andb_prop in H. destruct H as [O0 O1]. apply Z.leb_le in O0, O1.
  pose proof (HeapS.g___stack_chk_guard_rng SY) as R0. pose proof (HeapS.s___stack_chk_guard_rng SY) as R1.
  destruct SSP as [GOT GUARD].
  unfold emit_printf_c.emit_printf.got_ssp, emit_printf_c.emit_printf.ssp_guard in *.
  unfold emit_printf_c.emit_printf.GLOBALS_TOP, p12_STDIO_WRITE_DEPTH in *.
  unfold emit_printf_c.emit_printf.file_cells in FC. apply rw_cells_C4_CB4 in FC.
  eapply (sw_body segs ZA (HeapS.g___stack_chk_guard SY) (HeapS.s___syscall_ret SY) (HeapS.s___stack_chk_fail_local SY)
    (proj1 CODE) (proj2 CODE) SRO)
    with (flags := flags) (cl := HeapS.s___stdio_close SY) (wend := wend) (B := B) (bufsize := bufsize) (wfn := wfn)
         (sk := HeapS.s___stdio_seek SY) (mode := mode) (lbf := Z_to_bv 64 lbf) (tail := tail) (lo := lo)
         (gd := HeapS.s___stack_chk_guard SY) (canary := canary).
  all: lazymatch goal with
    | |- forall m' : mem, _ =>
        intros m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU WM MI' ST' FC' GOT' GRD';
        unfold p12_stdio_write_post; do 15 eexists; split; [cbv delta [mkR]; reflexivity|];
        split; [unfold p12_STDIO_WRITE_DEPTH; exact MU|]; split; [exact WM|]; split; [exact MI'|];
        split; [exact ST'|];
        split; [unfold emit_printf_c.emit_printf.file_cells; apply rw_cells_CB4_C4; exact FC'|];
        split; [split; [exact GOT' | exact GRD']|]; reflexivity
    | |- _ => first [ exact FC | eassumption | lia ]
    end.
Qed.
End SWT.
End StdioWriteT.
