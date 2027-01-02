(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.DiagIoJG (          ,           ;               item 4 /     section 4 /                     item 1): the
    discharge of ZL2W/DiagIoIfaceJG.getcwd_implJ, the v6 harness's getcwd(buf, 2) at J.  NEW.
    The shape is ZL2W/DiagIoJH.read_implJH_ok: ZL2W/JLiftIoGP.JM_sys_of_nodeP at the node lemma
    JLiftIoGP.JM_node_getcwdP (the answer named: [gc_ans]) and the walk ZL2W/GetcwdWalkJ.getcwd_walkJ (ASan's wrapper to
    the trap, then the walk back for each of lps's answers).  ART after the walk, and the runtime cells after the
    kernel's copy into the buffer (the walk's [HM2]), come from af_frame: the walk writes only the stack below sp, the
    errno cell (client static) and the buffer (client memory by checked_dst).  The runtime facts are DiagIoJH's (AF,
    AF_ICPT, AF_SHW, RIP) and [AF_GCW], REAL(getcwd)'s cell (TopA_iodefs' io_ro row,     F1; at RTBA
    ZL2W/DrvRtaGcwA.rtaD_gcw).  User: ZL2W/DrvJRtba's GETCWDJ_RTBA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.SysStep Asan.Lib.ImageA Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_thread.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHw2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readHe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.GzA.I_readH.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJAProofs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.ZL2W.JLiftIo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.JLiftIoG AsanOnly.ZL2W.JLiftIoGP
  AsanOnly.ZL2W.DiagIoIfaceJG AsanOnly.ZL2W.GetcwdWalkJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
(* lia keeps its div / mod support (team-lead     section 1) *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation asegs := RtImageA.rta_psegs.
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section DiagIoJG.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

(** the runtime facts (DiagIoJH's AF / AF_ICPT / AF_SHW / RIP) and REAL(getcwd)'s cell *)
Hypothesis AF : art_facts RT.
Hypothesis AF_ICPT : forall Σ m, ART RT Σ m -> icpt_consts m.
Hypothesis AF_SHW : forall Σ m p n, ART RT Σ m -> 0 < n -> rng_class RT Σ p n -> qc_words m p n /\ region_in_mem p n.
Hypothesis AF_GCW : forall Σ m, ART RT Σ m ->
  ro_cells asegs m (symaddr (RtSymsA.s__ZN14__interception11real_getcwdE + 0x0))
    [C8 (Z_to_bv 64 (symaddr (RtSymsA.s_getcwd + 0x0)))].
Hypothesis RIP : rip_stmt.
(** JLiftIoGP's instance facts *)
Hypothesis ARTM_ms : forall Σ, mat_stable (ARTM RT Σ).
Hypothesis ARTM_vm : forall Σ mo mo', vm_same mo mo' -> ARTM RT Σ mo -> ARTM RT Σ mo'.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_cwd : forall mm mo, MR mm mo -> m_cwd mo = m_cwd mm.
Hypothesis H_noexit : forall n mo code mo', match n with NExit _ => False | _ => True end -> ~ nexit n mo code mo'.
Hypothesis H_getcwd_ns : forall buf size, ~ silent (NGetcwd buf size).
Hypothesis H_getcwd : forall buf size mo rsp mo' evs,
  step (NGetcwd buf size) mo rsp mo' evs <-> nstep_rt (NGetcwd buf size) mo rsp mo' evs.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK, TP_A, ERRNO_A, kLowMemEnd, kHighShadowEnd,
  kHighMemEnd in *; lia.

Theorem getcwd_implJ_ok :
  @OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJG.getcwd_implJ step nexit silent
  MR RT St.
Proof using AF AF_ICPT AF_SHW AF_GCW RIP ARTM_ms ARTM_vm MR_mat MR_cwd H_noexit H_getcwd_ns H_getcwd.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.DiagIoIfaceJG.getcwd_implJ.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st B lo
    Ha0 Ha1 HB0 HBt CHK (jk & BUF) BER BSSP (errv & ERR0) HTP SSP ART0 MI0 CALL.
  subst a0 a1 tp.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct CALL as (ST & LOW & LOR & SPT & SPA).
  set (usp := bv_unsigned sp) in *.
  pose proof (bv_unsigned_in_range 64 sp) as USR. unfold bv_modulus in USR. change (bv_unsigned sp) with usp in USR.
  assert (ESP : sp = Z_to_bv 64 usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  destruct (AF_ICPT Σ m ART0) as (AI & _ & _ & _).
  pose proof (AF_GCW Σ m ART0) as RR.
  destruct SSP as (g & G1 & G2).
  destruct CHK as (CHKa & CHKcl & CHKwr). destruct (CHKa ltac:(lia)) as (ACCB & RCB).
  destruct (AF_SHW Σ m B 2 ART0 ltac:(lia) RCB) as (_ & RIMB).
  assert (EE : errno_cell (Z_to_bv 64 TP_A) = ERRNO_A) by (unfold errno_cell, ERRNO_A, TP_A; rewrite unsigned_lit by lia; lia).
  rewrite EE in ERR0, BER |- *.
  (* every byte of the buffer is client memory above the caller's sp or below the window *)
  assert (BCL : forall i, 0 <= i < 2 -> usp <= B + i \/ B + i < rt_sp0 RT Σ - STACK_WIN).
  { intros i Hi. exact (aclient_split_h RT AF Σ m usp (B + i) ART0 (CHKcl i Hi)). }
  assert (BLO : B + 2 <= lo \/ usp <= B) by (pose proof (BCL 0 ltac:(lia)); pose proof (BCL 1 ltac:(lia)); ul).
  assert (LO0 : SEGTOP_A <= lo) by ul.
  assert (LOK : kHighShadowEnd + 8 <= lo) by ul.
  (* the walk's writes keep ART: the stack below sp, the errno cell (client static), the buffer (client memory) *)
  assert (ARTF : forall m', munch [(usp - RT_STACK, usp); (ERRNO_A, ERRNO_A + 4); (B, B + 2)] m m' -> wmono asegs m m' ->
                 ART RT Σ m').
  { intros m' MU WM. apply (af_frame RT AF Σ m m' (usp - RT_STACK) ART0); [ul| | exact WM].
    intros w Hw. apply MU. cbn. split; [intros Hin; apply Hw; left; ul|]. split.
    - intros Hin. apply Hw. right; left. apply client_static_intro. unfold ERRNO_A, TP_A in Hin. lia.
    - split; [| exact I]. intros Hin. apply Hw.
      pose proof (CHKcl (bv_unsigned w - B) ltac:(lia)) as AC1.
      replace (B + (bv_unsigned w - B)) with (bv_unsigned w) in AC1 by lia.
      destruct AC1 as [A1|A1]; [left; ul| right; exact A1]. }
  (* the runtime cells after the kernel's copy: ART at the new memory *)
  assert (HM2 : forall m', munch [(usp - RT_STACK, usp); (ERRNO_A, ERRNO_A + 4); (B, B + 2)] m m' -> wmono asegs m m' ->
                m2s_cells m' /\ chk_ok m' B 2).
  { intros m' MU WM. pose proof (ARTF m' MU WM) as ART'.
    destruct (AF_ICPT Σ m' ART') as (_ & _ & M2S' & _).
    destruct (AF_SHW Σ m' B 2 ART' ltac:(lia) RCB) as (QW' & RIM').
    split; [exact M2S'|]. split; [| split; [exact QW'| intros _; split; [exact RIM'| lia]]].
    intros i Hi. destruct (ACCB i Hi) as (b & Hb & Hok). exists b. split; [| exact Hok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_of_munch _ _ _ _ MU). intros x Hx. cbn [length] in Hx.
    cbn. unfold shad, SHB in Hx. unfold region_in_mem in RIMB. split; [| split; [| split; [| exact I]]].
    + intros Hin. Z.div_mod_to_equations. ul.
    + intros Hin. Z.div_mod_to_equations. unfold ERRNO_A, TP_A in *. ul.
    + intros Hin. Z.div_mod_to_equations. ul. }
  rewrite ESP at 1.
  apply (JLiftIoGP.JM_sys_of_nodeP step nexit silent MR RT ARTM_ms MR_mat _ _ (fun _ rsp => JLiftIoGP.gc_ans B 2 rsp));
    [intros ms1 Hat; exact (JLiftIoGP.JM_node_getcwdP step nexit silent MR RT ARTM_ms ARTM_vm MR_mat MR_cwd H_noexit
                              H_getcwd_ns H_getcwd _ _ _ _ _ _ Hat)|].
  eapply evt_mono; [exact (GetcwdWalkJ.getcwd_walkJ RIP usp B ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                             s9 s10 s11 t3 t4 t5 t6 F fc m lo g errv jk ST LO0 LOK LOR ltac:(ul) ltac:(lia)
                             AI RR G1 G2 MI0 ERR0 BUF BLO BER BSSP HM2)|].
  intros ms1 (Hat & Hk). split; [exact Hat|].
  intros rsp a Hdec Hans. eapply evt_mono; [exact (Hk rsp a Hdec Hans)|].
  intros ms' (m' & x & res & jk' & RS & MU & WM & MI & ST' & ERR' & BUF' & Hres & Hx & Ha).
  split; [reflexivity|]. exists m', x, res.
  split; [exact (ARTF m' MU WM)|].
  split; [exact MI|]. split; [exact WM|]. split; [exact ST'|].
  split; [rewrite ESP; exact RS|].
  split; [exact MU|]. split; [exact ERR'|]. split; [exists jk'; exact BUF'|].
  split; [exact Hres|]. split; [exact Hx| exact Ha].
Qed.

End DiagIoJG.
