(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the start hand-off takes the run's whole launch input, with its launch hypotheses, in place of argv, envp, uid and hw, and hs_start_ok takes the launch's CONFIG_RSEQ flag and passes it to hs_argv_ok; taken in part from projects/simdjson/fuzz_atpointer/proofs/lib/B/Zb9.v, 19 lines within its lines 22-95. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_ondemand/proofs/lib/B/HandoffA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 29 of its 82 lines of code are new or changed and 34 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/HandoffA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState Mem Frame Cells Step Arr Exec ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Canon Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs I_iodefs X_xdefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec ShapeAlg SpinAlg AsanAcct AxSymExec3 AxSymExec3Sound AsanPlanCore AsanPlan AsanPlanSound AsanInit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import HandoffKit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import HandoffStart HandoffImage HandoffArgv HandoffCLX. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hs_fx : PropExec.FPState := PropExec.fx0.

Definition hs_start_ok (rz : Z) (ch : acs) : bool :=
  (hs_regs_ok ch && hs_ro_ok bsegs ch && hs_stk_ok ch && hs_argv_ok rz ch && hs_clx_ok ch
   && match a_fd ch with FdStd => true | _ => false end)%bool.

Section Start.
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
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment bsegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.

#[local] Notation RZ := (rseq_z (kb_rseq kb)).
#[local] Notation SINV := (SINV0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
#[local] Notation argH := (argH0 sp rdraw argv envp kb efn).
#[local] Notation usp := (bv_unsigned sp).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model.
Hypothesis HT : hs_start_ok RZ ch = true.

Variables (RT : rt_sig) (LIB : mem -> Prop) (Σ : rts RT).
Hypothesis Hallow : forall p, page_allowedb (APS.allowA A E ch) p = true -> page_allowedb (rt_allow RT Σ) p = true.
Hypothesis Hawf : A_wf (rt_allow RT Σ).
Hypothesis Hminv : MInv (rt_allow RT Σ) model.
Hypothesis Hartm : ARTM RT Σ model.
Hypothesis Hsp0 : rt_sp0 RT Σ = usp.
#[local] Notation m := (mH FULL model (rt_allow RT Σ)).
Hypothesis Hart : ART RT Σ m.
Hypothesis Hsig : sigma0_ok RT Σ (usp - USP_OFF).
Hypothesis HLIB : LIB m.

Lemma hsa_argH_high : forall E (a : word), argH E a = true -> CEIL <= bv_unsigned a.
Proof. intros E1 a H. exact (argH0_high apc sp rdraw argv envp Hsp Hva kb efn E1 a H). Qed.

Lemma hsa_sp0 : bv_unsigned (vm_init_sp (m_vmmaps model)) = usp.
Proof.
  destruct (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as [I1 _]. rewrite I1.
  exact (SINV0_sp ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net Hsp Hva Hve Hfit
           nof sigm abt urnd kb efn sigdef Hlau E FULL (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC)).
Qed.

Lemma hsa_argc : ev E V_ARGC = Z_to_bv 64 (Z.of_nat (length argv)).
Proof.
  destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [Hv _]. rewrite (Hv V_ARGC) by (unfold V_ARGC, NX0; lia).
  reflexivity.
Qed.

Theorem hs_start : START RT OUT_repA ERR_repA XENVA LIB argv FS0 (canon_cfg bsegs R a_main FULL model).
Proof.
  unfold hs_start_ok in HT.
  apply andb_prop in HT as [H6 Hfd]. apply andb_prop in H6 as [H5 Hclx]. apply andb_prop in H5 as [H4 Hargv].
  apply andb_prop in H4 as [H3 Hstk]. apply andb_prop in H3 as [Hregs Hro].
  assert (Hfd' : a_fd ch = FdStd) by (destruct (a_fd ch); try reflexivity; discriminate Hfd).
  destruct (hi_regs bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model HC Hregs) as (R1 & R4 & R10 & R11 & R2).
  pose proof (hi_usp bsegs A nx0 LIMIT SINV argH FS0 E ch R FULL model HC Hregs) as (U1 & U2 & U3 & U4 & U5).
  rewrite hsa_sp0 in R11, R2, U1, U2, U3, U4, U5. rewrite hsa_argc in R10.
  apply (start_of_handoff A nx0 LIMIT SINV argH FS0 HULL_ok Hsegtop E ch R FULL model HC RT OUT_repA ERR_repA XENVA LIB argv Σ
           Hallow Hawf Hminv Hartm Hfd' (usp - USP_OFF) (usp + 8) R1 R2 R4 R10 R11 Hart).
  - exact (hi_mem_inv bsegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok hsa_argH_high E ch R FULL model HC (rt_allow RT Σ) Hallow Hro).
  - exact (hi_clx A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok hsa_argH_high E ch R FULL model HC (rt_allow RT Σ) Hallow LIB HLIB Hclx).
  - exact (hi_argv A nx0 LIMIT FS0 ph apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn
             sigdef Hsp Hva Hve Hfit Hvl Hlau SEGS_in_hull HULL_ok E ch R FULL model HC (rt_allow RT Σ) Hallow Hargv).
  - pose proof (hi_stk bsegs A nx0 LIMIT SINV argH FS0 SEGS_in_hull HULL_ok E ch R FULL model HC (rt_allow RT Σ) Hallow Hstk) as S.
    rewrite hsa_sp0 in S. rewrite Hsp0. exact S.
  - exact Hsig.
  - rewrite Hsp0. unfold USP_OFF in *. split; [exact U1|]. split; [lia|]. lia.
Qed.

End Start.
