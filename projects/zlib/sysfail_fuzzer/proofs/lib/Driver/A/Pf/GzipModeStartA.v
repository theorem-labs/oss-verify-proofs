(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipOpenInitializeA GzipModeReadA GzipModeTableA GzipModeStepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Module Init := GzipOpenInitializeA.
Module Step := GzipModeStepA.
Module Read := GzipModeReadA.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).

Definition loopframe p (l0 : list byte) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  [CB 8 l0; C8 (wz 3); C8 (wz 3); C8 (wz 7); C8 (wz 3); C8 (wz (p+120)); C8 (wz (shadow_of (p+128)));
    C8 (wz (p+128)); C8 (wz (shadow_of (p+120))); C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6;
    C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition entry_regs (sp : Z) (gp tp : word) (p ptr : Z) (fd path link s0 s1 s6 s7 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6 : word) :=
  mkR link (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) (wz 0) (wz (p+96)) (wz (p+100))
    (wz 0) (wz (shadow_of (p+64))) (wz (shadow_of (p+96))) (wz (shadow_of (p+100)))
    (wz (p+24)) fd path (wz ptr) (wz (p+64)) s7 (wz SHB) s9 s10 (wz (shadow_of (p+24))) t3 t4 t5 t6.

Definition releasing sp gp tp p (r : bvmap 5 word) :=
  exists ra t0 v1 t2 v8 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6,
    r=mkR ra (wz sp) gp tp t0 v1 t2 v8 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

Section Start.
Context {rc : runConstT} (R : footprint) (Q : machine_state -> Prop).
Variables (sp p ptr : Z) (gp tp fd path link s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra t0 t1 t2 t3 t4 t5 t6 : word)
  (F : bvmap 5 word) (fc : bv 32).
Local Abbreviation ev m off r := (evtF psegsAS R Q (MS r F (wz (AddrAS.f_gz_open+off)) fc None m (seg_rom psegsAS))).

Lemma start m c l0 l8 l16 l24 l32 :
  0<p -> p mod 8=0 -> 0<c<256 -> Read.readable R m ptr c ->
  0<=sp -> sp+176<=2^47 -> rng R sp 176 -> mem_inv psegsAS m ->
  rw_cells psegsAS m sp (Init.frame p l0 l8 l16 l24 l32 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall m' a1 scratch,
    rw_cells psegsAS m' sp (loopframe p l0 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
    Step.constant_slot m' sp -> munch [(sp,sp+176)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    ev m' 0x1c8 (Step.regs sp gp tp p ptr fd path gm_init a1 scratch (wz c))) ->
  ev m 0x140 (entry_regs sp gp tp p ptr fd path link s0 s1 s6 s7 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6).
Proof.
  intros positive aligned byte readable low high stack inv saved next.
  assert (mask : forall i, Z.land (p+i) 7=i mod 8).
  { intros i. change 7 with (Z.ones 3);rewrite Z.land_ones by lia;change (2^3) with 8. Z.div_mod_to_equations;lia. }
  assert (mask64 : forall i, Z.land (Z.land (p+i) 18446744073709551615) 7=i mod 8).
  { intros i. rewrite <- Z.land_assoc. change (Z.land 18446744073709551615 7) with 7. apply mask. }
  pose proof (munch_refl [(sp,sp+176)] m) as writes. pose proof (wmono_refl psegsAS m) as mono.
  unfold entry_regs. unfold Init.frame in saved. unfold loopframe,Step.regs in next.
  eapply Read.first; [exact readable|]. intros tmp k. zstep. zstep. brF_f nonzero.
  do 27 (zstep; repeat rewrite mask64; repeat rewrite mask; cbn [Z.modulo] in * |-).
  eapply next; first [eassumption|exact I].
Qed.

Lemma empty m j0 j28 j48 j68 j104 j124 j136 :
  0<p -> p mod 8=0 -> gz_blkA m p -> gz_fpA R p -> Read.readable R m ptr 0 ->
  rw_cells psegsAS m p (Step.state_fields gm_init j0 j28 j48 j68 j104 j124 j136) ->
  (forall (regs' : bvmap 5 word), releasing sp gp tp p regs' ->
    LinuxProcessSemantics.Riscv.Sem.reg_get regs' (Z_to_bv 5 8) = wz 0 -> ev m 0x648 regs') ->
  ev m 0x140 (entry_regs sp gp tp p ptr fd path link s0 s1 s6 s7 s9 s10 s11 t0 t1 t2 t3 t4 t5 t6).
Proof.
  intros positive aligned (_ & zero & legal) (data & shadow) readable state next.
  pose proof (Init.shadow_byte m p 24 ltac:(lia) aligned ltac:(lia) zero) as clean.
  assert (access : rng R (shadow_of (p+24)) 1).
  { rewrite nshz_248 in shadow by lia. eapply rng_sub; [exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia;change (2^3) with 8;cbn;Z.div_mod_to_equations;lia. }
  unfold Step.state_fields,Init.fields in state. cbn [gm_init gm_mode gm_level gm_strategy gm_direct] in state.
  unfold entry_regs. unfold shadow_of in *. eapply Read.first; [exact readable|]. intros tmp k.
  zstep. zstep. if_true. do 3 zstep. zstep. if_true.
  do 4 zstep. if_false. zstep. if_true. apply next; [repeat eexists|reflexivity].
Qed.
End Start.
