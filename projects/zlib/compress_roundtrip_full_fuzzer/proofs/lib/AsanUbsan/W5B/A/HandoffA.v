(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/HandoffA.v, from W5A md5                                  *)
(* w5a-carry (       ,             's tool): A/HandoffA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run Fs StackLayout.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.MState
  ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Exec Asan.Lib.ImageA Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_iodefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_xdefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.SpinAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3Sound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlan.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanSound.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffStart.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffArgv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.HandoffCLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP.
Open Scope Z_scope.

Local Instance hs_fx : Core.PropExec.FPState := Core.PropExec.fx0.

Definition hs_start_ok (ch : acs) : bool :=
  (hs_regs_ok ch && hs_ro_ok asegs ch && hs_stk_ok ch && hs_argv_ok ch && hs_clx_ok ch
   && match a_fd ch with FdStd => true | _ => false end)%bool.

(*                      (route B narrow): D_defs' ASTK is the launch's STKW (W5B/AS/AsanPlanCore). *)
Lemma ASTK_STKW : ASTK = STKW. Proof. reflexivity. Qed.

Section Start.
Variables (A : atable) (nx0 : nat) (LIMIT : Z) (fs : Fs).
Variables (ph : PhdrInfo) (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
Local Notation argv := (in_argv inp).
Local Notation envp := (in_envp inp).
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv argv.
Hypothesis Hve : valid_envp envp.
Hypothesis VLAUNCH : valid_launch inp.
Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
Hypothesis SEGS_in_hull : forall a : word, APS.in_hull A (bv_unsigned a) = false -> find_segment asegs (bv_unsigned a) 1 = None.
Hypothesis HULL_ok : APS.hull_ok A.
Hypothesis Hsegtop : img_hi A = SEGTOP_A.

#[local] Notation SINV := (SINV0 A ph sp brk0 mbase inp draw).
#[local] Notation argH := (argH0 sp inp draw).
#[local] Notation usp := (bv_unsigned sp).

Variables (E : env) (ch : acs) (R : bvmap 5 word) (FULL : word -> option byte) (model : Model).
Hypothesis HC : APS.cs_ok asegs A nx0 LIMIT SINV argH fs E ch R FULL model.
Hypothesis HT : hs_start_ok ch = true.
(*                     (    item 4, CALL B): the hole's cwd and channel reader, for start_of_handoff *)
Variable cwd : Fs.path.
Hypothesis Hcwd : m_cwd model = cwd.
Hypothesis Hchan : m_channel_reader model = true.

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
Proof. intros E1 a H. eapply argH0_high; eassumption. Qed.

Lemma hsa_sp0 : bv_unsigned (vm_init_sp (m_vmmaps model)) = usp.
Proof using A nx0 LIMIT fs ph sp brk0 mbase inp draw Hsp Hva Hve LOK E ch R FULL model HC.
  destruct (APS.cs_isp _ _ _ _ _ _ _ _ _ _ _ _ HC) as [I1 _]. rewrite I1.
  eapply ha_sp0; eassumption.
Qed.

Lemma hsa_argc : ev E V_ARGC = Z_to_bv 64 (Z.of_nat (length argv)).
Proof.
  destruct (APS.co_sinv _ _ _ _ _ _ _ _ _ _ _ _ HC) as [Hv _]. rewrite (Hv V_ARGC) by (unfold V_ARGC, NX0; lia).
  reflexivity.
Qed.

Theorem hs_start : START RT OUT_repA ERR_repA XENVA LIB argv fs cwd (canon_cfg asegs R a_main FULL model).
Proof.
  unfold hs_start_ok in HT.
  apply andb_prop in HT as [H6 Hfd]. apply andb_prop in H6 as [H5 Hclx]. apply andb_prop in H5 as [H4 Hargv].
  apply andb_prop in H4 as [H3 Hstk]. apply andb_prop in H3 as [Hregs Hro].
  assert (Hfd' : a_fd ch = FdStd) by (destruct (a_fd ch); try reflexivity; discriminate Hfd).
  destruct (hi_regs asegs A nx0 LIMIT SINV argH fs E ch R FULL model HC Hregs) as (R1 & R4 & R10 & R11 & R2).
  pose proof (hi_usp asegs A nx0 LIMIT SINV argH fs E ch R FULL model HC Hregs) as (U1 & U2 & U3 & U4 & U5).
  rewrite hsa_sp0 in R11, R2, U1, U2, U3, U4, U5. rewrite hsa_argc in R10.
  apply (start_of_handoff A nx0 LIMIT SINV argH fs HULL_ok Hsegtop E ch R FULL model HC RT OUT_repA ERR_repA XENVA LIB argv Σ
           Hallow Hawf Hminv Hartm Hfd' cwd Hcwd Hchan (usp - USP_OFF) (usp + 8) R1 R2 R4 R10 R11 Hart).
  - exact (hi_mem_inv asegs A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok hsa_argH_high E ch R FULL model HC (rt_allow RT Σ) Hallow Hro).
  - exact (hi_clx A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok hsa_argH_high E ch R FULL model HC (rt_allow RT Σ) Hallow LIB HLIB Hclx).
  - eapply hi_argv; eassumption.
  - pose proof (hi_stk asegs A nx0 LIMIT SINV argH fs SEGS_in_hull HULL_ok E ch R FULL model HC (rt_allow RT Σ) Hallow Hstk) as S.
    rewrite hsa_sp0 in S. rewrite Hsp0. rewrite ASTK_STKW. exact S.
  - exact Hsig.
  - rewrite Hsp0. unfold STACK_WIN, ASTK, USP_OFF in *. split; [exact U1|]. split; [lia|]. lia.
Qed.

End Start.
