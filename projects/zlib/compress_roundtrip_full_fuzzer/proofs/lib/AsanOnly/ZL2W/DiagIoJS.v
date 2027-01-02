(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoJS: the discharge of ZL2W/DiagIoIfaceJS.fstat_implJ, the v6 harness's fstat(fd, st) at J.  NEW.
    The shape is ZL2W/DiagIoJG.getcwd_implJ_ok: ZL2W/JLiftIo.JM_sys_of_node at the node lemma
    ZL2W/JLiftIoF.JM_node_fstat and the walk ZL2W/FstatWalkJ.fstat_walkJ (musl's fstat to the trap, then the walk
    back for each answer the decode accepts).  ART after the walk comes from af_frame: the walk writes only the stack
    below sp, the errno cell (client static) and the struct (client memory by the pre). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JLiftIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIoF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.DiagIoIfaceJS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.FstatWalkJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoJS.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

(** the runtime facts, and JLiftIoF's instance facts *)
Hypothesis AF : art_facts RT.
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_vm : forall mm mo, MR mm mo -> mm = JLiftIoF.with_vmF (m_vm mm) mo.
Hypothesis MR_pin : forall mm mo id sp, MR mm mo -> MR (with_statpin id sp mm) (with_statpin id sp mo).
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Hypothesis H_fstat_ns : forall fd sb, ~ silent (NFstat fd sb).
Hypothesis H_fstat : forall fd sb mo rsp mo' evs,
  step (NFstat fd sb) mo rsp mo' evs <-> nsafe (NFstat fd sb) mo /\ nstep_rt (NFstat fd sb) mo rsp mo' evs.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, TP_A, ERRNO_A in *; lia.

Theorem fstat_implJ_ok :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJS.fstat_implJ step nexit silent MR
  RT St.
Proof using AF ARTM_ms ARTM_vm MR_mat MR_vm MR_pin H_noexit H_fstat_ns H_fstat.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJS.fstat_implJ.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st fd SB lo
    Ha0 Ha1 HFD HSB0 HSBA CL (jk & DST) SER SSSP (errv & ERR0) HTP SSP ART0 MI0 CALL.
  subst a0 a1 tp.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct SSP as (g & G1 & G2).
  assert (EE : errno_cell (Z_to_bv 64 TP_A) = ERRNO_A) by (unfold errno_cell, ERRNO_A, TP_A; rewrite unsigned_lit by lia; lia).
  rewrite EE in ERR0, SER |- *.
  (* every byte of the struct is client memory above the caller's sp or below the window *)
  assert (BCL : forall i, 0 <= i < 128 -> usp <= SB + i \/ SB + i < rt_sp0 RT Σ - STACK_WIN).
  { intros i Hi. exact (aclient_split_h RT AF Σ m usp (SB + i) ART0 (CL i Hi)). }
  assert (BLO : SB + 128 <= lo \/ usp <= SB) by (pose proof (BCL 0 ltac:(lia)); pose proof (BCL 127 ltac:(lia)); ul).
  assert (LO0 : SEGTOP_A <= lo) by ul.
  (* the walk's writes keep ART: the stack below sp, the errno cell (client static), the struct (client memory) *)
  assert (ARTF : forall m', munch [(usp - RT_STACK, usp); (ERRNO_A, ERRNO_A + 4); (SB, SB + 128)] m m' ->
                 wmono asegs m m' -> ART RT Σ m').
  { intros m' MU WM. apply (af_frame RT AF Σ m m' (usp - RT_STACK) ART0); [ul| | exact WM].
    intros w Hw. apply MU. cbn. split; [intros Hin; apply Hw; left; ul|]. split.
    - intros Hin. apply Hw. right; left. apply client_static_intro. unfold ERRNO_A, TP_A in Hin. lia.
    - split; [| exact I]. intros Hin. apply Hw.
      pose proof (CL (bv_unsigned w - SB) ltac:(lia)) as AC1.
      replace (SB + (bv_unsigned w - SB)) with (bv_unsigned w) in AC1 by lia.
      destruct AC1 as [A1|A1]; [left; ul| right; exact A1]. }
  rewrite ESP at 1.
  apply (JLiftIo.JM_sys_of_node step nexit silent MR RT ARTM_ms MR_mat);
    [intros ms1 Hat; exact (JLiftIoF.JM_node_fstat step nexit silent MR RT ARTM_ms ARTM_vm MR_mat MR_vm MR_pin H_noexit
                              H_fstat_ns H_fstat _ _ _ _ _ _ Hat)|].
  eapply evt_mono; [exact (FstatWalkJ.fstat_walkJ usp SB fd ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m lo g errv jk ST LO0 LOR ltac:(ul) HFD HSB0 HSBA
                             G1 G2 MI0 ERR0 DST BLO SER SSSP)|].
  intros ms1 (Hat & Hk). split; [exact Hat|].
  intros rsp a Hdec. eapply evt_mono; [exact (Hk rsp a Hdec)|].
  intros ms' (m' & x & res & MODE & j1 & j2 & RS & MU & WM & MI & ST' & ERR' & SBc & MB & Hres & Ha).
  split; [reflexivity|]. exists m', x, res, MODE, j1, j2.
  split; [exact (ARTF m' MU WM)|].
  split; [exact MI|]. split; [exact WM|]. split; [exact ST'|].
  split; [rewrite ESP; exact RS|].
  split; [exact MU|]. split; [exact ERR'|]. split; [exact SBc|].
  split; [exact MB|]. split; [exact Hres| exact Ha].
Qed.

End DiagIoJS.
