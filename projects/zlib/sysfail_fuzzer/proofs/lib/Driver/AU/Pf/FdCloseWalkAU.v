(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation E := RERRNO_A.
Local Notation ES := (addr! (shadow_of RERRNO_A)).
Local Notation HGETRET := (addr! (AddrAUS.f_dsl_step + 0x904)).
Local Notation CLOSERET := (addr! (AddrAUS.f_dsl_step + 0x948)).
Local Notation SCAN := (addr! (AddrAUS.f_dsl_step + 0x3370)).
Unset Lia Cache.

Local Ltac known_branch :=
  lazymatch goal with
  | |- evtF ?sg ?r ?q (MS ?regs ?fr (if ?c then ?pc else _) ?fc ?rv ?m ?ro) =>
      replace c with true by (vm_compute; reflexivity);
      change (evtF sg r q (MS regs fr pc fc rv m ro))
  end.

 
Lemma fd_cells m a (w : word) :
  rw_cells psegsAUS m a [C8 w] -> rw_cells psegsAUS m a [C4 w].
Proof.
  intros [[_ H] W]. split; [split |].
  - cbn. tauto.
  - change (bytes_at psegsAUS m a (le8 w)) in H.
    rewrite <- (firstn_skipn 4 (le8 w)) in H.
    apply (proj1 (bytes_at_app psegsAUS m a _ _)) in H. exact (proj1 H).
  - eapply (InitMem.wr_at_sub psegsAUS m a 8 a 4); [exact W | lia | lia].
Qed.



Lemma errno_shadow m : shz0 psegsAUS m E 4 ->
  ov_read_bytes psegsAUS m (wa ES) 1 = Some [Z_to_bv 8 0].
Proof.
  intro SH. change (u8ro psegsAUS m ES [Z_to_bv 8 0]) in SH.
  exact (u8ro_read psegsAUS m ES [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ES)
           SH eq_refl ltac:(lia) eq_refl).
Qed.

 
Lemma errno_ranges (RNG : footprint) :
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
  rng RNG E 4 /\ rng RNG ES 1.
Proof.
  intros RI RS. split; [eapply rng_sub; [exact RI | |] | eapply rng_sub; [exact RS | |]];
    vm_compute; discriminate.
Qed.

Local Notation FORGETRET := (addr! (AddrAUS.f_dsl_step+0x3380)).
Local Notation NOTERET := (addr! (AddrAUS.f_dsl_step+0x339c)).

Lemma hit (RNG:footprint) (Q:machine_state->Prop) (s1 p fd:Z) (e0:word) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31:word) :
   0<=s1 ->
   s1+120<2^64 ->
   E+4<=s1+112 ->
   0<p<2^64 ->
   -2^31<=fd<2^31 ->
   rng RNG E 4 ->
   rng RNG ES 1 ->
   rng RNG (s1+112) 4 ->
   shz0 psegsAUS m E 4 ->
   rw_cells psegsAUS m E [C4 e0] ->
   rw_cells psegsAUS m (s1+112) [C8 (wz fd)] ->
   mem_inv psegsAUS m ->
   (forall mz, rw_cells psegsAUS mz E [C4 (wz 0)] -> munch [(E,E+4)] m mz -> wmono psegsAUS m mz -> mem_inv psegsAUS mz -> evtF psegsAUS RNG Q (MS (mkR (wz CLOSERET) x2 x3 (wz RATP_A) x5 x6 x7 x8 (wz s1) (wz fd) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) (wz E) x23 x24 x25 (wz ES) x27 x28 x29 x30 x31) FR (wz AddrAUS.f_tramp_sysm_close) fc None mz (seg_rom psegsAUS))) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 (wz RATP_A) x5 x6 x7 x8 (wz s1) (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31) FR (wz HGETRET) fc None m (seg_rom psegsAUS)).
Proof.
 intros SL ST AP PR FD RE RS RF SH CE CF MI K.
 pose proof (errno_shadow m SH) as RD. clear SH. apply fd_cells in CF.
 pose proof (munch_refl [(E,E+4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
 unfold RERRNO_A,RATP_A,SHB in *. zstep. brF_f BP. clear BP.
 do 5 zstep. zstep. try known_branch. do 2 zstep. zstep. try known_branch.
 do 2 zstep. zstep. zstep. try known_branch.
 zstep. zstep. rewrite (sx32_small fd) by lia. zstep. eapply K;eassumption.
Qed.

Lemma success (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz 0) (wz 0) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SCAN) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz CLOSERET) fc None m (seg_rom psegsAUS)).
Proof.
 intro K. do 2 zstep. if_false. do 2 zstep. exact K.
Qed.

Lemma failure (RNG:footprint) (Q:machine_state->Prop) (e:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31:word) :
   -2^31<=e<2^31 ->
   rng RNG E 4 ->
   rng RNG ES 1 ->
   shz0 psegsAUS m E 4 ->
   rw_cells psegsAUS m E [C4 (wz e)] ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz e) (wz (-1)) x24 x25 (wz ES) x27 x28 x29 x30 x31) FR (wz SCAN) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz E) x23 x24 x25 (wz ES) x27 x28 x29 x30 x31) FR (wz CLOSERET) fc None m (seg_rom psegsAUS)).
Proof.
 intros ER RE RS SH CE K. pose proof (errno_shadow m SH) as RD. clear SH. unfold RERRNO_A in *.
 zstep. zstep. try known_branch. zstep. zstep. try known_branch. zstep. rewrite (sx32_small e) by lia. zstep. exact K.
Qed.

Lemma forget_args (RNG:footprint) (Q:machine_state->Prop) (v p:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
   evtF psegsAUS RNG Q (MS (mkR (wz FORGETRET) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz 6) (wz p) x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz AddrAUS.f_slot_forget) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz p) x22 x23 x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz SCAN) fc None m (seg_rom psegsAUS)).
Proof.
 intro K. do 4 zstep. exact K.
Qed.

Lemma note_args (RNG:footprint) (Q:machine_state->Prop) (s1 v fd r e:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x28 x29 x30 x31:word) :
   0<=s1 ->
   s1+120<2^64 ->
   -2^31<=fd<2^31 ->
   rng RNG (s1+112) 4 ->
   rw_cells psegsAUS m (s1+112) [C8 (wz fd)] ->
   evtF psegsAUS RNG Q (MS (mkR (wz NOTERET) x2 x3 x4 x5 x6 x7 x8 (wz s1) (wz v) (wz AddrAUS.d___str__88) (wz fd) (wz r) (wz e) x15 x16 x17 x18 x19 x20 x21 (wz e) (wz r) x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz s1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz e) (wz r) x24 x25 x26 (wz v) x28 x29 x30 x31) FR (wz FORGETRET) fc None m (seg_rom psegsAUS)).
Proof.
 intros SL ST ZF R C K. apply fd_cells in C. zstep. rewrite (sx32_small fd) by lia. do 6 zstep. exact K.
Qed.

Lemma skip (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c1c))) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz HGETRET) fc None m (seg_rom psegsAUS)).
Proof.
 intro K. zstep. if_true. do 2 zstep. exact K.
Qed.

Lemma finish (RNG:footprint) (Q:machine_state->Prop) (r:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
   (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word) :
   r=0 \/ r= -1 ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if r=?0 then 0 else 1)) x22 (wz r) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (addr! (AddrAUS.f_dsl_step+0x3c1c))) fc None m (seg_rom psegsAUS)) ->
   evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz r) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz NOTERET) fc None m (seg_rom psegsAUS)).
Proof.
 intros [E|E] K; subst r;do 3 zstep;exact K.
Qed.
