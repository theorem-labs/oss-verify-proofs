(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Definition path_message := AddrAUS.d___str__89.
Definition fd_message := AddrAUS.d___str__90.
Section Report.
Context {rc:runConstT} (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (F:bvmap 5 word) (fc:bv 32).
Context (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word).
#[local] Abbreviation pc ofs := (wz (addr! (AddrAUS.f_dsl_step+ofs))).
#[local] Abbreviation vm := x27.
Let regs r1 r9 a0 a1 a2 a3 a4 a5 r21 r22 r23 r24 :=
  mkR r1 x2 x3 x4 x5 x6 x7 x8 r9 a0 a1 a2 a3 a4 a5 x16 x17 x18 x19 x20 r21 r22 r23 r24 x25 x26 x27 x28 x29 x30 x31.
Local Notation ev address reg := (evtF psegsAUS R Q (MS reg F address fc None m (seg_rom psegsAUS))).
Hypothesis image : rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo).
Lemma pathname_length :
  ev (wz AddrAUS.f___wrap_strlen) (regs (pc 0x076c) x9 x22 x11 x12 x13 x14 x15 x10 x22 x23 x24) ->
  ev (pc 0x0760) (regs x1 x9 x10 x11 x12 x13 x14 x15 x21 x22 x23 x24).
Proof. intros next. unfold regs in *. do 3 zstep. exact next. Qed.
Lemma pathname_count p : 0<=p<2^64 ->
  ev (wz AddrAUS.f_tramp_sysm_nfds) (regs (pc 0x0778) x9 x10 x11 x12 x13 x14 x15 (wz p) x10 x23 (wz (Z.b2z (0<?p)))) ->
  ev (pc 0x076c) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz p) x22 x23 x24).
Proof. intros range next. unfold regs in *. do 3 zstep. exact next. Qed.
Lemma pathname_note :
  ev (wz AddrAUS.f_dsl_note) (regs (pc 0x0798) x9 vm (wz path_message) x23 x22 x24 x10 x21 x22 x23 x24) ->
  ev (pc 0x0778) (regs x1 x9 x10 x11 x12 x13 x14 x15 x21 x22 x23 x24).
Proof. intros next. unfold regs in *. do 8 zstep. exact next. Qed.
Lemma descriptor_note p : 0<=p<2^64 ->
  ev (wz AddrAUS.f_dsl_note) (regs (pc 0x31d4) x9 vm (wz fd_message) x21 x22 x24 (wz (Z.b2z (0<?p))) x21 x22 (wz p) x24) ->
  ev (pc 0x31b0) (regs x1 x9 (wz p) x11 x12 x13 x14 x15 x21 x22 x23 x24).
Proof. intros range next. unfold regs in *. do 9 zstep. exact next. Qed.
Lemma pathname_null :
  ev (pc 0x3208) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz 1) x22 x23 x24) ->
  ev (pc 0x0798) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz 0) x22 x23 x24).
Proof. intros next. unfold regs in *. zstep. brF_f branch. do 2 zstep. exact next. Qed.
Lemma descriptor_null :
  ev (pc 0x3a3c) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz 1) x22 (wz 0) x24) ->
  ev (pc 0x31d4) (regs x1 x9 x10 x11 x12 x13 x14 x15 x21 x22 (wz 0) x24).
Proof. intros next. unfold regs in *. zstep. brF_t branch. do 2 zstep. exact next. Qed.
Lemma pathname_insert p sp rw : 0<p<2^64 -> 0<=rw<=2 -> 0<=sp -> sp+116<2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (sp+112) [C4 (wz rw)] -> rng R (sp+112) 4 ->
  ev (wz AddrAUS.f_dsl_hput) (regs (pc 0x07bc) (wz sp) vm (wz 5) (wz p) (wz (rw+Z.b2z (rw=?0))) x14 x15 (wz p) x22 x23 x24) ->
  ev (pc 0x0798) (regs x1 (wz sp) x10 x11 x12 x13 x14 x15 (wz p) x22 x23 x24).
Proof.
  intros pos mode low high inv cell range next. unfold regs in *. zstep. brF_t_by branch ltac:(Z.div_mod_to_equations;lia). assert (rw=0 \/ rw=1 \/ rw=2) as cases by lia. destruct cases as [E|[E|E]];subst rw;do 7 zstep;exact next.
Qed.
Lemma descriptor_insert p sp rw : 0<p<2^64 -> 0<=rw<=2 -> 0<=sp -> sp+116<2^64 -> mem_inv psegsAUS m ->
  rw_cells psegsAUS m (sp+112) [C4 (wz rw)] -> rng R (sp+112) 4 ->
  ev (wz AddrAUS.f_dsl_hput) (regs (pc 0x31f4) (wz sp) vm (wz 5) (wz p) (wz (rw+Z.b2z (rw=?0))) x14 x15 x21 x22 (wz p) x24) ->
  ev (pc 0x31d4) (regs x1 (wz sp) x10 x11 x12 x13 x14 x15 x21 x22 (wz p) x24).
Proof.
  intros pos mode low high inv cell range next. unfold regs in *. zstep. brF_f_by branch ltac:(Z.div_mod_to_equations;lia). assert (rw=0 \/ rw=1 \/ rw=2) as cases by lia. destruct cases as [E|[E|E]];subst rw;do 7 zstep;exact next.
Qed.
Lemma pathname_inserted :
  ev (pc 0x3208) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz 0) x22 x23 x24) ->
  ev (pc 0x07bc) (regs x1 x9 x10 x11 x12 x13 x14 x15 x21 x22 x23 x24).
Proof. intros next. unfold regs in *. do 2 zstep. exact next. Qed.
Lemma descriptor_inserted :
  ev (pc 0x3a3c) (regs x1 x9 x10 x11 x12 x13 x14 x15 (wz 0) x22 x23 x24) ->
  ev (pc 0x31f4) (regs x1 x9 x10 x11 x12 x13 x14 x15 x21 x22 x23 x24).
Proof. intros next. unfold regs in *. do 2 zstep. exact next. Qed.
End Report.
