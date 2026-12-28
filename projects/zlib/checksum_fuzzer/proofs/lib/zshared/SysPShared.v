(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: sysret_spec, read_spec, close_spec, open_spec of F_syscalls.v restated for any
   image and code address (8 functions stepped by the shared step from code hypotheses; 3 per-build addresses as section
   variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (lines 18-291: its
   definitions, tactics and lemmas, sysret_spec, read_spec, close_spec, open_spec among them), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address written out (the image's address range as section variables
   img_lo and img_hi, with the fact ZIMG that the image lies below ASan's low shadow); sysret_ok_spec added: the success
   path of __syscall_ret (sysret_spec's first case), in a section of its own over that function's code facts only, so
   that zshared/StwPShared.v calls it; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6 section
   lemmas; sysret_spec's walk moved to section SRET over the code facts of __syscall_ret and __errno_location only
   (sysret_spec_s, over the contract's sysret_post; sysret_spec applies it); closing theorem sysret_c_w (the contract
   over the family's symbol record); closing theorem sysret_cP_w (the plain build's contract over its own symbol
   record, from the same walk with every address allowed); Local aliases for the tactics sys_mem_unmaps and
   sys_mem_write, renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken; 2 comments are reworded; 1
   comment is removed. *)
(* SysPShared.v (shared walk): the proofs hold for any image [segs] and base addresses [za_sret], ..., [za_aioc] (one
   for each function) where the code hypotheses hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymTab SymCall SymRet SymAcc SymStore.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymTab SymCall SymRet SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require __syscall_ret_c.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac sys_mem_write := asan_agrees_alloc_forced_only.LibA.SysStepF.sys_mem_write_SysStepF.
Local Ltac sys_mem_unmaps := asan_agrees_alloc_forced_only.LibA.SysStepF.sys_mem_unmaps_SysStepF.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Definition __syscall_ret_items (c_28 : Z) : list item := [IW 0xfffff5b7; IW 0x0015859b; IW 0x02b56663; IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x40a0043b;
   IJ 1 c_28; IW 0x00852023; IW 0xfff00513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].
Definition read_items (c_36 s___syscall_ret : Z) : list item := [IW 0xff010113; IW 0x00113423; IW 0x00060693; IW 0x00058613; IW 0x00050593; IW 0x03f00513; IW 0x00000713;
   IW 0x00000793; IW 0x00000813; IJ 1 c_36; IW 0x00813083; IW 0x01010113; IJ 0 s___syscall_ret].
Definition close_items (c_8 c_40 s___syscall_ret : Z) : list item := [IW 0xff010113; IW 0x00113423; IJ 1 c_8; IW 0x00050593; IW 0x03900513; IW 0x00000613; IW 0x00000693;
   IW 0x00000713; IW 0x00000793; IW 0x00000813; IJ 1 c_40; IW 0x0005051b; IW 0x00450593; IW 0x0015b593;
   IW 0xfff58593; IW 0x00a5f533; IJ 1 s___syscall_ret; IW 0x0005051b; IW 0x00813083; IW 0x01010113; IW 0x00008067].
Definition open_items (d_32 c_124 s___syscall_ret c_224 : Z) : list item := [IW 0xfa010113; IW 0x02113423; IW 0x02813023; IW 0x00913c23; IW 0x00058413; IW 0x00050293; IW 0x05013823;
   IW 0x05113c23; IA 10 d_32; IL (load_word 3 9 10) d_32 4; IW 0x02c13823; IW 0x02d13c23; IW 0x04e13023;
   IW 0x04f13423; IW 0x0004b503; IW 0x0405f593; IW 0x00a13823; IW 0x00059c63; IW 0x00410537; IW 0x00a475b3;
   IW 0x00a58663; IW 0x00000713; IW 0x0080006f; IW 0x03016703; IW 0x000086b7; IW 0x00d466b3; IW 0x03800513;
   IW 0xf9c00593; IW 0x00028613; IW 0x00000793; IW 0x00000813; IJ 1 c_124; IW 0x02c41413; IW 0x00050693;
   IW 0x02045663; IW 0x80000537; IW 0xfff5051b; IW 0x00150593; IW 0x00b6f5b3; IW 0x00059c63; IW 0x00a6f533;
   IW 0x01900893; IW 0x00200593; IW 0x00100613; IW 0x00000073; IW 0x0006851b; IJ 1 s___syscall_ret; IW 0x0004b583;
   IW 0x01013603; IW 0x00c59e63; IW 0x0005051b; IW 0x02813083; IW 0x02013403; IW 0x01813483; IW 0x06010113;
   IW 0x00008067; IJ 1 c_224].
Definition syscall_cp_items (s_sccp : Z) : list item := [IJ 0 s_sccp].
Definition sccp_items : list item := [IW 0x00050893; IW 0x00058513; IW 0x00060593; IW 0x00068613; IW 0x00070693; IW 0x00078713; IW 0x00080793;
   IW 0x00000073; IW 0x00008067].
Definition errno_location_items : list item := [IW 0x00020513; IW 0xf5c50513; IW 0x00008067].
Definition aio_close_items : list item := [IW 0x00008067].
Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.

(* __syscall_ret's walk over its own code facts and those of __errno_location, the one function it calls. *)
Section SRET.
Variable segs : list Segment.
Variable za_sret : Z.
Variable za_errl : Z.
Hypothesis ZCA_sret : code_at segs za_sret (fill za_sret (__syscall_ret_items za_errl)).
Hypothesis ZOK_sret : items_okb za_sret 0 (__syscall_ret_items za_errl) = true.
Hypothesis ZCA_errl : code_at segs za_errl (fill za_errl errno_location_items).
Hypothesis ZOK_errl : items_okb za_errl 0 errno_location_items = true.
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA
  OK ]).
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __syscall_ret_items : simpl never.
Local Arguments errno_location_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.
Lemma sysret_spec_s : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  evtF segs RNG (A.Prog.__syscall_ret_c.sysret.sysret_post segs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0
    errv F fc
                   lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za_sret + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_sret za_errl ZCA_sret ZOK_sret ZCA_errl ZOK_errl.
  intros until lo. intros ST ERR MI LO SEP TP RSTK RERR.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  do 3 step. if_cases Hc; zify_cond Hc.
  -
    step. unfold A.Prog.__syscall_ret_c.sysret.sysret_post, sysret_val, sysret_errno. rewrite (errno_of_small a0) by
      lia.
    finish.
  - carve_frame 16%nat ST.
    do 14 step.
    pose proof (bv_unsigned_in_range 64 a0) as Ra0. unfold bv_modulus in Ra0.
    rewrite negw_errno in ERR by lia.
    unfold A.Prog.__syscall_ret_c.sysret.sysret_post, sysret_val, sysret_errno. rewrite (errno_of_big a0) by lia.
    release_frame FR ST (bv_unsigned sp).
    finish.
Qed.
End CANSEC1.
End SRET.

Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za_sret : Z.
Variable za_read : Z.
Variable za_close : Z.
Variable za_open : Z.
Variable za_scp : Z.
Variable za_sccp : Z.
Variable za_errl : Z.
Variable za_aioc : Z.
Variable c_224_open : Z.
Variable got_ssp : Z.
Variable ssp_guard : Z.
Hypothesis ZCA_sret : code_at segs za_sret (fill za_sret (__syscall_ret_items za_errl)).
Hypothesis ZOK_sret : items_okb za_sret 0 (__syscall_ret_items za_errl) = true.
Hypothesis ZCA_read : code_at segs za_read (fill za_read (read_items za_scp za_sret)).
Hypothesis ZOK_read : items_okb za_read 0 (read_items za_scp za_sret) = true.
Hypothesis ZCA_close : code_at segs za_close (fill za_close (close_items za_aioc za_scp za_sret)).
Hypothesis ZOK_close : items_okb za_close 0 (close_items za_aioc za_scp za_sret) = true.
Hypothesis ZCA_open : code_at segs za_open (fill za_open (open_items got_ssp za_scp za_sret c_224_open)).
Hypothesis ZOK_open : items_okb za_open 0 (open_items got_ssp za_scp za_sret c_224_open) = true.
Hypothesis ZCA_scp : code_at segs za_scp (fill za_scp (syscall_cp_items za_sccp)).
Hypothesis ZOK_scp : items_okb za_scp 0 (syscall_cp_items za_sccp) = true.
Hypothesis ZCA_sccp : code_at segs za_sccp (fill za_sccp sccp_items).
Hypothesis ZOK_sccp : items_okb za_sccp 0 sccp_items = true.
Hypothesis ZCA_errl : code_at segs za_errl (fill za_errl errno_location_items).
Hypothesis ZOK_errl : items_okb za_errl 0 errno_location_items = true.
Hypothesis ZCA_aioc : code_at segs za_aioc (fill za_aioc aio_close_items).
Hypothesis ZOK_aioc : items_okb za_aioc 0 aio_close_items = true.
Hypothesis ZRG_got_ssp : (img_lo <= got_ssp /\ got_ssp + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_ssp_guard : (img_lo <= ssp_guard /\ ssp_guard + 0x1000 <= img_hi)%Z.
Hypothesis ZOD_0 : (got_ssp + 0x8 <= ssp_guard)%Z.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_sret, za_read, za_close, za_open, za_scp, za_sccp,
  za_errl, za_aioc, c_224_open, got_ssp, ssp_guard, ZCA_sret, ZOK_sret, ZCA_read, ZOK_read, ZCA_close, ZOK_close,
  ZCA_open, ZOK_open, ZCA_scp, ZOK_scp, ZCA_sccp, ZOK_sccp, ZCA_errl, ZOK_errl, ZCA_aioc, ZOK_aioc, ZRG_got_ssp,
  ZRG_ssp_guard, ZOD_0, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= mpc; pcnorm; with_code ltac:(fun CA OK => first [ sstep8c CA OK | zswap; sstep8c CA OK ]).
Local Ltac StrwF.cur_mem_addr ::= with_code ltac:(fun CA OK => sym_cur_mem_addr CA).
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA OK ]).
Local Ltac step_ecall ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; let HF := fresh "ZHF" in sfetchq CA OK HF; eapply (evtF_ecall _ _ _ _ _ _ _ _ _ _ _ HF); [vm_compute; reflexivity | clear HF; simp_regs]).
Local Ltac sys_nret ::=
  cbv beta delta [efferr_ci eff0_ci efferr eff0];
  rewrite nret_MSsvc; rewrite ?mkR_set_a0; simp_regs;
  (lazymatch goal with
   | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?p + Z_to_bv 64 4)%bv _ _ _ _) =>
       replace ((Z_to_bv 64 p + Z_to_bv 64 4)%bv : word) with (Z_to_bv 64 (p + 4) : word)
         by (rewrite lit_add_lit; reflexivity); pcnorm
   | _ => idtac
   end);
  first [ rewrite apply_mem_none
        | rewrite apply_mem_delivered; sys_mem_write
        | rewrite apply_mem_write; sys_mem_write
        | rewrite apply_mem_zeros; sys_mem_zeros
        | rewrite apply_mem_unmaps; sys_mem_unmaps
        | idtac ].
Local Ltac if_true ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with true; [cbv iota | symmetry; solve_cond ..] end.
Local Ltac if_false ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    replace c with false; [cbv iota | symmetry; solve_cond ..] end.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __syscall_ret_items : simpl never.
Local Arguments read_items : simpl never.
Local Arguments close_items : simpl never.
Local Arguments open_items : simpl never.
Local Arguments syscall_cp_items : simpl never.
Local Arguments sccp_items : simpl never.
Local Arguments errno_location_items : simpl never.
Local Arguments aio_close_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.

Definition sysret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r errv : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (sysret_errno r errv)].

Lemma sysret_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  evtF segs RNG (sysret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 errv F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za_sret + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za_sret za_read za_close za_open za_scp za_sccp za_errl za_aioc c_224_open got_ssp
  ssp_guard ZCA_sret ZOK_sret ZCA_read ZOK_read ZCA_close ZOK_close ZCA_open ZOK_open ZCA_scp ZOK_scp ZCA_sccp ZOK_sccp
  ZCA_errl ZOK_errl ZCA_aioc ZOK_aioc ZRG_got_ssp ZRG_ssp_guard ZOD_0 ZIMG.
  exact (sysret_spec_s segs za_sret za_errl ZCA_sret ZOK_sret ZCA_errl ZOK_errl).
Qed.


Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.

Definition read_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells segs m' B [CB n junk]
                    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells segs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells segs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.

Lemma read_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (1 <= count <= 16777216)%Z ->
  (bv_unsigned a1 + count <= 2^47)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  rng RNG (bv_unsigned a1) count ->
  implA segs RNG (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epostF (read_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (za_read + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za_sret za_read za_close za_open za_scp za_sccp za_errl za_aioc c_224_open got_ssp
  ssp_guard ZCA_sret ZOK_sret ZCA_read ZOK_read ZCA_close ZOK_close ZCA_open ZOK_open ZCA_scp ZOK_scp ZCA_sccp ZOK_sccp
  ZCA_errl ZOK_errl ZCA_aioc ZOK_aioc ZRG_got_ssp ZRG_ssp_guard ZOD_0 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo;
  @img_hi; @za_sret; @za_read; @za_close; @za_open; @za_scp; @za_sccp; @za_errl; @za_aioc; @c_224_open; @got_ssp;
  @ssp_guard; @ZCA_sret; @ZOK_sret; @ZCA_read; @ZOK_read; @ZCA_close; @ZOK_close; @ZCA_open; @ZOK_open; @ZCA_scp;
  @ZOK_scp; @ZCA_sccp; @ZOK_sccp; @ZCA_errl; @ZOK_errl; @ZCA_aioc; @ZOK_aioc; @ZRG_got_ssp; @ZRG_ssp_guard; @ZOD_0;
  @ZIMG]). zport_use.
  intros until lo. intros ST DST ERR MI -> -> FD CNT CNT2 LO SEP1 SEP2 SEP3 TP RSTK RERR RDST.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (bv_unsigned a1, bv_unsigned a1 + Z.of_nat (Z.to_nat count));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  apply implF_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split. { at_nodeA_solve. }
  fstep_intro rsp RNG' ans HF Hdec. apply dec_read_Some in Hdec as [ci Hdec]; [|lia].
  destruct ans as [e|bs].
  - destruct Hdec as [-> He]. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call_entry ZCA_sret; call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    finish; lia.
  - destruct Hdec as [-> Hlen]. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call_entry ZCA_sret; call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    finish; lia.
Qed.


Lemma eintr_mask_errno : forall e, (1 <= e <= 4095)%Z ->
  Z_to_bv 64 (Z.land ((Z.b2z ((bv_unsigned (errno_ret e) + 4) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                     (bv_unsigned (errno_ret e)))
  = if (e =? 4)%Z then Z_to_bv 64 0 else errno_ret e.
Proof using . ltac2:(PinC.pin_clear [@segs; @za_sret; @za_read; @za_close; @za_open; @za_scp; @za_sccp; @za_errl;
  @za_aioc; @c_224_open; @got_ssp; @ssp_guard; @ZCA_sret; @ZOK_sret; @ZCA_read; @ZOK_read; @ZCA_close; @ZOK_close;
  @ZCA_open; @ZOK_open; @ZCA_scp; @ZOK_scp; @ZCA_sccp; @ZOK_sccp; @ZCA_errl; @ZOK_errl; @ZCA_aioc; @ZOK_aioc;
  @ZRG_got_ssp; @ZRG_ssp_guard; @ZOD_0; @ZIMG]).
  intros e He. rewrite unsigned_errno_ret by lia.
  destruct (Z.eqb_spec e 4) as [->|Hne].
  - replace ((2 ^ 64 - 4 + 4) mod 18446744073709551616)%Z with 0%Z by reflexivity.
    cbn. reflexivity.
  - assert (Hnz : ((2 ^ 64 - e + 4) mod 18446744073709551616 <? 1)%Z = false).
    { apply Z.ltb_ge. destruct (Z.ltb_spec0 e 4).
      - replace (2 ^ 64 - e + 4)%Z with ((4 - e) + 1 * 18446744073709551616)%Z by lia.
        rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite Hnz. cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616)%Z with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. change (2^64)%Z with 18446744073709551616%Z.
    rewrite Z.mod_small by lia. unfold errno_ret. rewrite <- (Z_to_bv_minus_mod (18446744073709551616 - e)). f_equal. lia.
Qed.

Definition close_ret (a : sret) : word :=
  match a with
  | SVal _ => Z_to_bv 64 0
  | SErr e => if (e =? EINTR)%Z then Z_to_bv 64 0 else Z_to_bv 64 (-1)
  end.
Definition close_errno (a : sret) (errv : word) : word :=
  match a with
  | SVal _ => errv
  | SErr e => if (e =? EINTR)%Z then errv else Z_to_bv 64 e
  end.

Definition close_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (a : sret) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (close_errno a errv)].

Lemma close_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  mem_inv segs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  implA segs RNG (enode (NClose fd) dec_close)
       (epostF (close_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (za_close + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za_sret za_read za_close za_open za_scp za_sccp za_errl za_aioc c_224_open got_ssp
  ssp_guard ZCA_sret ZOK_sret ZCA_read ZOK_read ZCA_close ZOK_close ZCA_open ZOK_open ZCA_scp ZOK_scp ZCA_sccp ZOK_sccp
  ZCA_errl ZOK_errl ZCA_aioc ZOK_aioc ZRG_got_ssp ZRG_ssp_guard ZOD_0 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo;
  @img_hi; @za_sret; @za_read; @za_close; @za_open; @za_scp; @za_sccp; @za_errl; @za_aioc; @c_224_open; @got_ssp;
  @ssp_guard; @ZCA_sret; @ZOK_sret; @ZCA_read; @ZOK_read; @ZCA_close; @ZOK_close; @ZCA_open; @ZOK_open; @ZCA_scp;
  @ZOK_scp; @ZCA_sccp; @ZOK_sccp; @ZCA_errl; @ZOK_errl; @ZCA_aioc; @ZOK_aioc; @ZRG_got_ssp; @ZRG_ssp_guard; @ZOD_0;
  @ZIMG]). zport_use.
  intros until lo. intros ST ERR MI -> FD LO SEP1 TP RSTK RERR.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  apply implF_enode.
  carve_frame 16%nat ST.
  do 20 step.
  step_ecall.
  split. { at_nodeA_solve. }
  fstep_intro rsp RNG' ans HF Hdec. apply dec_plain_Some in Hdec as [ci Hdec].
  destruct ans as [e|v].
  - destruct Hdec as [-> He]. sys_nret.
    do 2 step. rewrite sextw_errno by lia.
    do 4 zstep. rewrite eintr_mask_errno by lia. step.
    call_entry ZCA_sret; call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | solve_rng | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *.
    destruct (Z.eqb_spec e 4) as [->|Hne].
    + rewrite errno_of_lit in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. rewrite Z.eqb_refl. finish.
    + rewrite errno_of_errno_ret in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. replace (e =? 4)%Z with false by (symmetry; apply Z.eqb_neq; lia). finish.
  - destruct Hdec as (-> & Hv & _). apply Z.eqb_eq in Hv. subst v. sys_nret.
    do 6 zstep. rewrite Z.land_0_r. step.
    call_entry ZCA_sret; call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | solve_rng | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    do 4 step. release_frame FR ST (bv_unsigned sp).
    unfold close_post, close_ret, close_errno. finish.
Qed.




Definition open_ret (a : sret) : word :=
  match a with SVal fd => Z_to_bv 64 fd | SErr _ => Z_to_bv 64 (-1) end.
Definition open_errno (a : sret) (errv : word) : word :=
  match a with SVal _ => errv | SErr e => Z_to_bv 64 e end.

Definition open_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P : Z) (path : list byte) (errv canary : word) (lo : Z) (m : word -> option byte) (a : sret) (RNG' : footprint)
    : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (open_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (errno_addr tp) [C4 (open_errno a errv)]
    /\ bytes_at segs m' P (path ++ [Z_to_bv 8 0])
    /\ rw_cells segs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)]
    /\ rw_cells segs m' ssp_guard [C8 canary]
    /\ match a with SVal fd => (3 <= fd <= 4096)%Z | SErr e => (1 <= e <= 4095)%Z end.

Lemma open_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv canary : word) (lo : Z),
  stk segs m lo (bv_unsigned sp) ->
  bytes_at segs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells segs m ssp_guard [C8 canary] ->
  mem_inv segs m ->
  a1 = Z_to_bv 64 0 ->
  ~ In (Z_to_bv 8 0) path ->
  path_has_slash path = false ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  (* at_node NOpen's conjunct: the path and its NUL below TASK_SIZE *)
  (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z ->
  rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (errno_addr tp) 4 ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length path) + 1) ->
  rng RNG img_lo (img_hi - img_lo) ->
  implA segs RNG (enode (NOpen path) dec_open)
       (epostF (open_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) path errv canary lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (za_open + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za_sret za_read za_close za_open za_scp za_sccp za_errl za_aioc c_224_open got_ssp
  ssp_guard ZCA_sret ZOK_sret ZCA_read ZOK_read ZCA_close ZOK_close ZCA_open ZOK_open ZCA_scp ZOK_scp ZCA_sccp ZOK_sccp
  ZCA_errl ZOK_errl ZCA_aioc ZOK_aioc ZRG_got_ssp ZRG_ssp_guard ZOD_0 ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo;
  @img_hi; @za_sret; @za_read; @za_close; @za_open; @za_scp; @za_sccp; @za_errl; @za_aioc; @c_224_open; @got_ssp;
  @ssp_guard; @ZCA_sret; @ZOK_sret; @ZCA_read; @ZOK_read; @ZCA_close; @ZOK_close; @ZCA_open; @ZOK_open; @ZCA_scp;
  @ZOK_scp; @ZCA_sccp; @ZOK_sccp; @ZCA_errl; @ZOK_errl; @ZCA_aioc; @ZOK_aioc; @ZRG_got_ssp; @ZRG_ssp_guard; @ZOD_0;
  @ZIMG]). zport_use.
  intros until lo. intros ST SRC ERR GOT SSP MI -> NUL NSL LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP TS RSTK RERR RSRC RIMG.
  idtac.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BP. rewrite length_app in BP. cbn [length] in BP.
  apply implF_enode.
  carve_frame 96%nat ST.
  do 18 step. if_false. do 3 step. if_false. do 2 step.
  do 8 step. do 8 step.
  step_ecall.
  split. { at_nodeA_solve. }
  fstep_intro rsp RNG' ans HF Hdec. apply dec_plain_Some in Hdec as [ci Hdec].
  destruct ans as [e|fd].
  - destruct Hdec as [-> He]. sys_nret.
    do 4 step. if_true. step. rewrite sextw_errno by lia. step.
    call_entry ZCA_sret; call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | solve_rng | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    do 3 step. if_false. do 6 step. release_frame FR ST (bv_unsigned sp).
    unfold open_post, open_ret, open_errno. sys_finish; lia.
  - destruct Hdec as (-> & Hfd & Hrange). apply andb_prop in Hfd as [Hfd3 Hfd]. apply Z.leb_le in Hfd3. apply Z.leb_le in Hfd. sys_nret.
    do 4 step. if_true. step. first [ rewrite sextw_small by lia | rewrite Z.add_0_r, swrap32_small by lia ]. step.
    call_entry ZCA_sret; call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | solve_rng | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    do 3 step. if_false. step. first [ rewrite sextw_small by lia | rewrite Z.add_0_r, swrap32_small by lia ]. do 5 step. release_frame FR ST (bv_unsigned sp).
    unfold open_post, open_ret, open_errno. sys_finish; lia.
Qed.
End CANSEC1.
End ZPORT.

Section SRETOK.
Variable segs : list Segment.
Variable za_sret : Z.
Variable za_errl : Z.
Hypothesis ZCA_sret : code_at segs za_sret (fill za_sret (__syscall_ret_items za_errl)).
Hypothesis ZOK_sret : items_okb za_sret 0 (__syscall_ret_items za_errl) = true.
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za_sret, za_errl, ZCA_sret, ZOK_sret) as ZU; clear ZU.
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; first [ sstep8_1 CA OK | zswap; sstep8_1 CA
  OK ]).
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __syscall_ret_items : simpl never.

Section CANSEC1. Context {rc : runConstT}.
(* __syscall_ret's success path (sysret_spec's first case), for a walk that steps no other: a0 below the errno range
   comes back as it is. *)
Lemma sysret_ok_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
    t4 t5 t6 F fc m,
  (bv_unsigned a0 < 18446744073709547521)%Z ->
  evtF segs RNG (fun ms' => exists a1', ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                    s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom
                                                      segs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za_sret + 0x0)) fc None m (seg_rom segs)).
Proof using segs za_sret za_errl ZCA_sret ZOK_sret. ltac2:(PinC.pin_clear [@segs; @za_sret; @za_errl; @ZCA_sret;
  @ZOK_sret; @za_read; @za_close; @za_open; @za_scp; @za_sccp; @za_aioc; @c_224_open; @got_ssp; @ssp_guard; @ZCA_read;
  @ZOK_read; @ZCA_close; @ZOK_close; @ZCA_open; @ZOK_open; @ZCA_scp; @ZOK_scp; @ZCA_sccp; @ZOK_sccp; @ZCA_errl;
  @ZOK_errl; @ZCA_aioc; @ZOK_aioc; @ZRG_got_ssp; @ZRG_ssp_guard; @ZOD_0; @ZIMG]). zport_use.
  intros until m. intros OK.
  do 3 step. if_cases Hc; zify_cond Hc; [ | exfalso; lia ].
  step. apply evtF_done. eexists. reflexivity.
Qed.
End CANSEC1.
End SRETOK.

(** The contract [sysret_c] over the family's symbol record [SY]: section SRET's walk at the record's address, from
    the code facts of __syscall_ret ([CODE]) and of __errno_location ([CODE_errl], a callee with no contract). *)
Theorem sysret_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (CODE : code_ok segs (AsanS.s___syscall_ret SY) (__syscall_ret_items (AsanS.s____errno_location SY)))
    (CODE_errl : code_ok segs (AsanS.s____errno_location SY) errno_location_items) :
  A.Prog.__syscall_ret_c.sysret.sysret_c segs SY.
Proof.
  unfold A.Prog.__syscall_ret_c.sysret.sysret_c.
  rewrite <- (Z.add_0_r (AsanS.s___syscall_ret SY)).
  exact (sysret_spec_s segs (AsanS.s___syscall_ret SY) (AsanS.s____errno_location SY) (proj1 CODE) (proj2 CODE)
    (proj1 CODE_errl) (proj2 CODE_errl)).
Qed.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require HeapS __syscall_ret_c.

(** The plain build's contract [sysret_c] over its symbol record [SY]: section SRET's walk at the record's address,
    from the same two code facts, with every address allowed ([RNG] true), so that [evtF] gives [evt]. *)
Theorem sysret_cP_w (segs : list Segment) (SY : HeapS.HeapS.t)
    (CODE : code_ok segs (HeapS.HeapS.s___syscall_ret SY) (__syscall_ret_items (HeapS.HeapS.s____errno_location SY)))
    (CODE_errl : code_ok segs (HeapS.HeapS.s____errno_location SY) errno_location_items) :
  lib.Prog.__syscall_ret_c.sysret.sysret_c segs SY.
Proof.
  unfold lib.Prog.__syscall_ret_c.sysret.sysret_c.
  intros until lo. intros ST ERR MI LO SEP TP.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as L0.
  pose proof (bv_unsigned_in_range 64 sp) as RS. pose proof (bv_unsigned_in_range 64 tp) as RT.
  unfold bv_modulus in RS, RT. cbn [Z.of_N] in RS, RT.
  apply (evtF_evt segs (fun _ _ => True)).
  rewrite <- (Z.add_0_r (HeapS.HeapS.s___syscall_ret SY)).
  refine (sysret_spec_s segs (HeapS.HeapS.s___syscall_ret SY) (HeapS.HeapS.s____errno_location SY) (proj1 CODE)
    (proj2 CODE) (proj1 CODE_errl) (proj2 CODE_errl) (fun _ _ => True) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5
    a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo ST ERR MI LO SEP TP _ _);
    (split; [lia | split; [lia | intros; exact I]]).
Qed.
