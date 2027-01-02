(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the hand-off to the main phase takes the run's whole launch input and reads its CONFIG_RSEQ flag off the kernel build, the start's stack window is the 0x5D0000-byte span the start state guarantees below sp instead of 8 MiB, and the table's bounds on the vDSO tail of the reserved list are premises; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/A/HandoffRT.v, lines 23-28, 33-34, 40-55, 63-80, 89-114. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump_raw_tape/proofs/lib/A/HandoffRT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 26 of its 62 lines of code are new or changed and 51 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/HandoffRT.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_iface D_defs I_iodefs X_xdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import HandoffKit HandoffStart HandoffImage HandoffArgv HandoffCLX HandoffA
  RT_state RT_rep RT_init RT_init_mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hrt_fx : PropExec.FPState := PropExec.fx0.

Section StartRT.
(* THE LAUNCH. The binders, their order and the hypotheses are A/HandoffA.v's Section Start
; FS0 (the certificate's and
   START's file system) and fs (the input's) are two variables. Then this Section's own: Hshoff, Hlim, and ARTM_A's
   form (F2): Hnresx, Hresxb. *)
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (FS0 : Fs).
Variables (ph : PhdrInfo) (apc : N) (sp : word) (rdraw : EntryDraw) (brk0 mbase : word) (argv envp : list (list byte))
  (fs : Fs) (stdin : InputStream) (uid gid hw : word) (groups : list word) (net : NetQueue) (nof sigm : word)
  (abt : bool) (urnd : InputStream) (kb : KernelBuild) (efn : list byte) (sigdef : bool).
#[local] Notation INP := (AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis Hfit : entry_stack_fits sp argv envp.
Hypothesis Hvl : valid_launch INP.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.
Hypothesis Hshoff : shadow_off A = SHB.
Hypothesis Hlim : LIMIT = VMLIMIT.
(* ARTM_A's form (F2): the table's bounds on the launch's reservation tail (the vDSO pair) *)
Hypothesis Hnresx : (n_resx A <= 2)%nat.
Hypothesis Hresxb : resx_bytes A <= 81920.

#[local] Notation SINV := (SINV0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
#[local] Notation argH := (argH0 sp rdraw argv envp kb efn).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Hypothesis HT : hs_start_ok (rseq_z (kb_rseq kb)) ch = true.
Hypothesis HTR : hs_rt_ok A ch = true.

Variable LIB : mem -> Prop.
#[local] Notation Σ0 := (sigma0 A E ch model).
Hypothesis HLIB : LIB (mH FULL model (rtA_allow Σ0)).

Theorem hs_start_rt : START RTA OUT_repA ERR_repA XENVA LIB argv FS0 (canon_cfg asegs R a_main FULL model).
Proof.
  assert (AH : forall E0 (a : word), argH E0 a = true -> CEIL <= bv_unsigned a)
    by (intros E1 a H; exact (argH0_high apc sp rdraw argv envp Hsp Hva kb efn E1 a H)).
  destruct (rt_init_glue A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok AH Hsegtop Hshoff Hlim Hnresx Hresxb E ch R FULL model HC HTR)
    as (Hallow & Hawf & Hminv & Hartm & Hsp0 & Hart & Hsig).
  assert (Husp : bv_unsigned (vm_init_sp (m_vmmaps model)) = bv_unsigned sp) by (eapply hsa_sp0; eassumption).
  rewrite Husp in Hsp0, Hsig.
  exact (hs_start A nx0 LIMIT FS0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn
           sigdef Hsp Hva Hve Hfit Hvl Hlau SEGS_in_hull HULL_ok Hsegtop E ch R FULL model HC HT
           RTA LIB Σ0 Hallow Hawf Hminv Hartm Hsp0 Hart Hsig HLIB).
Qed.

(* In the linux-process-semantics model, written (the replay named the Section's old variables): the canonical hole
   (HandoffKit.hole_of_canon) fed by hs_start_rt. *)
Theorem hs_hole_rt : forall T,
  (forall c, START RTA OUT_repA ERR_repA XENVA LIB argv FS0 c -> rz asegs c T) ->
  forall vsegs, tail_ok vsegs ->
  srealizes (asegs ++ vsegs) (APS.cfg_of (asegs ++ vsegs) R a_main FULL model) T.
Proof.
  intros T Hk vsegs Hv. unfold APS.cfg_of. apply (hole_of_canon (asegs ++ vsegs)). exact (Hk _ hs_start_rt vsegs Hv).
Qed.

End StartRT.
