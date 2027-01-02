(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/HandoffStart.v, from W5A md5                                  *)
(* w5a-carry (       ,             's tool): A/HandoffStart.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3Sound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.SrzEqv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hk_fx : Core.PropExec.FPState := Core.PropExec.fx0.

Section Start.
Variables (A : atable) (nx0 : nat) (LIMIT : Z)
          (SINV : env -> (word -> option byte) -> Prop) (argH : env -> word -> bool) (fs : Fs).
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH fs E ch R FULL model.

Variables (RT : rt_sig) (OUT_rep : stdout_st -> mem -> Prop) (ERR_rep XENV LIB : mem -> Prop) (argvb : list (list byte)).

Variable (Σ : rts RT).
Hypothesis Hallow : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb (rt_allow RT Σ) p = true.
Hypothesis Hawf : A_wf (rt_allow RT Σ).
Hypothesis Hminv : MInv (rt_allow RT Σ) model.
Hypothesis Hartm : ARTM RT Σ model.

Hypothesis Hfd : a_fd ch = AP.FdStd.

(*                     (lps         ,                     CALL B;          's A form): START / OPEN carry the
   model's cwd (D_defs over PMfdc) and macct holds m_channel_reader = true (Lib/RzCPS); the hand-off takes both
   of the hole's model (the start-up reads them from the hole's frame: mstrip_cwd / mstrip_chan below). *)
Variable cwd : Fs.path.
Hypothesis Hcwd : m_cwd model = cwd.
Hypothesis Hchan : m_channel_reader model = true.

#[local] Notation m := (mH FULL model (rt_allow RT Σ)).

Variables (usp ap : Z).
Hypothesis R1 : getr R (Z_to_bv 5 1) = Z_to_bv 64 MAIN_RA.
Hypothesis R2 : getr R (Z_to_bv 5 2) = Z_to_bv 64 usp.
Hypothesis R4 : getr R (Z_to_bv 5 4) = Z_to_bv 64 TP_A.
Hypothesis R10 : getr R (Z_to_bv 5 10) = Z_to_bv 64 (Z.of_nat (length argvb)).
Hypothesis R11 : getr R (Z_to_bv 5 11) = Z_to_bv 64 ap.

Hypothesis Hart : ART RT Σ m.
Hypothesis Hinv : mem_inv asegs m.
Hypothesis Hclx : CLX OUT_rep ERR_rep XENV LIB stdout_init m.
Hypothesis Hargv : argv_rep argvb m ap.
(*                      (route B narrow): the hand-off establishes the ASTK window (D_defs). *)
Hypothesis Hstk : stk asegs m (rt_sp0 RT Σ - ASTK) usp.
Hypothesis Hsig : sigma0_ok RT Σ usp.
Hypothesis Husp : usp mod 16 = 0 /\ usp < ap /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp.

Theorem start_of_handoff : START RT OUT_rep ERR_rep XENV LIB argvb fs cwd (canon_cfg asegs R a_main FULL model).
Proof.
  unfold START.
  exists Σ, usp, ap,
    (getr R (Z_to_bv 5 3)), (getr R (Z_to_bv 5 5)), (getr R (Z_to_bv 5 6)), (getr R (Z_to_bv 5 7)), (getr R (Z_to_bv 5 8)),
    (getr R (Z_to_bv 5 9)), (getr R (Z_to_bv 5 12)), (getr R (Z_to_bv 5 13)), (getr R (Z_to_bv 5 14)), (getr R (Z_to_bv 5 15)),
    (getr R (Z_to_bv 5 16)), (getr R (Z_to_bv 5 17)), (getr R (Z_to_bv 5 18)), (getr R (Z_to_bv 5 19)), (getr R (Z_to_bv 5 20)),
    (getr R (Z_to_bv 5 21)), (getr R (Z_to_bv 5 22)), (getr R (Z_to_bv 5 23)), (getr R (Z_to_bv 5 24)), (getr R (Z_to_bv 5 25)),
    (getr R (Z_to_bv 5 26)), (getr R (Z_to_bv 5 27)), (getr R (Z_to_bv 5 28)), (getr R (Z_to_bv 5 29)), (getr R (Z_to_bv 5 30)),
    (getr R (Z_to_bv 5 31)), fp_regs, fcsr0_zero, m.
  split; [|split; [exact Hart|split; [exact Hinv|split; [exact Hclx|split; [exact Hargv|split; [exact Hstk|split; [exact Hsig|exact Husp]]]]]]].
  unfold ASTA, AST. split; [|split; [|split]].
  -   unfold macct. split; [exact Hawf|]. split; [exact Hminv|].
    split; [exact (hk_halted asegs A nx0 LIMIT SINV argH fs E ch R FULL model HC)|].
    split; [rewrite <- Hsegtop; exact (hk_ranges_from asegs A nx0 LIMIT SINV argH fs E ch R FULL model HC)|].
    split; [unfold SEGTOP_A; lia | exact Hchan].
  -
    unfold canon_cfg, canon_regs, entry_st, restrict, mkst, MS, mH. cbn [cfg_ms cfg_model].
    rewrite R1, R2, R4, R10, R11. reflexivity.
  -   split; [exact Hartm|]. unfold D_iface.PMfdc. split; [|exact Hcwd]. unfold PMfd. split.
    { pose proof (APS.co_fds _ _ _ _ _ _ _ _ _ _ _ _ HC) as F. rewrite Hfd in F. exact F. }
    exact (APS.co_fs _ _ _ _ _ _ _ _ _ _ _ _ HC).
  -   intros a Ha Hna. cbn [cfg_ms cfg_model canon_cfg mkst ms_mem] in *.
    exact (hk_HZ asegs A nx0 LIMIT SINV argH fs HULL_ok E ch R FULL model HC (rt_allow RT Σ) Hallow a Ha Hna).
Qed.

End Start.

(** CALL B at the start-up (        ): a hole carries the start-up frame [APS.mstrip model = APS.mstrip sm_model],
    which keeps the file-system state and the process state (the tid aside); so the hole's cwd and channel reader
    are the initial model's. *)
Lemma mstrip_cwd : forall m m', APS.mstrip m' = APS.mstrip m -> m_cwd m' = m_cwd m.
Proof.
  intros m0 m1 H. destruct (APS.mstrip_parts m1 m0 H) as (_ & _ & H3 & _). unfold m_cwd. rewrite H3. reflexivity.
Qed.

Lemma mstrip_chan : forall m m', APS.mstrip m' = APS.mstrip m -> m_channel_reader m' = m_channel_reader m.
Proof.
  intros m0 m1 H. destruct (APS.mstrip_parts m1 m0 H) as (_ & _ & _ & _ & _ & HP).
  specialize (HP (Z_to_bv 64 0)).
  change (m_channel_reader m1) with (m_channel_reader (with_tid (Z_to_bv 64 0) m1)).
  change (m_channel_reader m0) with (m_channel_reader (with_tid (Z_to_bv 64 0) m0)).
  unfold m_channel_reader. rewrite HP. reflexivity.
Qed.
