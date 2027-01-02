(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof SA_A28_proof.
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Frame Cells RunConst Walk MState Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require CurrentStringSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A48_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ShadowA RTlsA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ASpPresSAU A_vop_libA KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfStaticAU GzipPrintfNoteAU GzipPrintfOperandsAU GzipPrintfWidthAU SeekOperandModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.

Module O := GzipPrintfOperandsAU.
Module V := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vop_libA.
Local Notation MDX X := (MD PStateA AsanCtrl.aptr zt zobj X).
Local Lemma evaluate {A B:Type} (a:MDX A) (k:A->MDX B) d s v :
  a d s=mret v s -> bindD a k d s=k (fst v) (snd v) s.
Proof. intros eq;unfold bindD,mbind;cbv beta;rewrite eq;reflexivity. Qed.
Lemma first_reads {X:Type} (K:N->Z->MDX X) (d:DS) c s pay cfg :
  vm_rel hp pay cfg d c -> vm_wf d ->
  bindD (DslPrimD.dsl_choice 9) (fun k=> bindD DslPrimD.dsl_u32 (K k)) d s =
    K (Z.to_N (O.raw d c mod 9)) (fst (V.u32DSA (O.next_byte d c))) (O.next_word d c) s.
Proof.
  intros rel wf. rewrite (evaluate _ _ d s _ (SeekOperandModelAU.byte_model 9 d c pay cfg s rel wf ltac:(discriminate))).
  cbn [fst snd]. rewrite (evaluate _ _ _ s _ (V.dsl_u32_evalSA _ s)). pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as range.
  replace (Z.to_N (O.raw d c mod 9)) with (Z.to_N (O.raw d c) mod 9)%N.
  - unfold O.raw,O.next_word,O.next_byte. destruct (V.u32DSA _);reflexivity.
  - unfold O.raw. rewrite Z2N.inj_mod by lia;reflexivity.
Qed.

Lemma width_read {X:Type} (K:Z->MDX X) (d:DS) c s pay cfg :
  vm_rel hp pay cfg d c -> vm_wf d ->
  bindD DslPrimD.dsl_u16 K d s =
    K (GzipPrintfWidthAU.width d c) (sd_pc d (GzipPrintfWidthAU.pc d c)) s.
Proof.
  intros rel wf. rewrite (evaluate _ _ d s _ (SeekOperandModelAU.short_model d c pay cfg s rel wf));reflexivity.
Qed.

Lemma first_frame d c pay cfg :
  vm_rel hp pay cfg d c -> dinv d ->
  d_h (O.next_word d c)=d_h d /\
  dinv (O.next_word d c) /\ mfSA 0 d (O.next_word d c).
Proof.
  intros rel di. pose proof (di_wf _ di) as wf. pose proof rel as (_ & _ & ipc & _ & ife & _).
  pose proof (vw_cur _ wf) as cur.
  assert (bnd:d_pc d<=U_u8.u8_pc c<=d_fe d) by (unfold U_u8.u8_pc;destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c));lia).
  pose proof (SA_A28_proof.dinv_sd_pc28A d (U_u8.u8_pc c) di ltac:(lia)) as di1.
  set (b:=O.next_byte d c) in *. change (dinv b) in di1.
  set (bs:=to_bytes (d_prog d)) in *.
  assert (model:O.next_word d c=sd_pc b (snd (V.u32_funSA (d_fe b) bs (d_pc b)))).
  { unfold O.next_word. fold b. rewrite V.u32DSA_fun by (first [apply (vw_prog _ (di_wf _ di1))|cbn [b O.next_byte sd_pc d_pc d_fe];lia]).
    reflexivity. }
  assert (four:forall fe buf pc,V.u32_funSA fe buf pc=U_u32.u32_fun fe buf pc).
  { intros fe buf p0. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.u32_u16.
    unfold V.u32_funSA. destruct (H_u16.u16_fun fe buf p0) as [a c1]. cbn [fst snd]. destruct (H_u16.u16_fun fe buf c1);reflexivity. }
  rewrite four in model. pose proof (U_u32.u32_bounds (d_fe b) bs (d_pc b) ltac:(pose proof (vw_cur _ (di_wf _ di1));lia)) as [_ within].
  rewrite model. split;[reflexivity|]. split.
  - apply SA_A28_proof.dinv_sd_pc28A;[exact di1|pose proof (vw_cur _ (di_wf _ di1));lia].
  - eapply (mf_transA 0 0 _ b); [apply SA_A29_proof.mf_sd_pc29;[lia|exact bnd]|apply SA_A29_proof.mf_sd_pc29;[lia|exact within]|lia|lia].
Qed.
