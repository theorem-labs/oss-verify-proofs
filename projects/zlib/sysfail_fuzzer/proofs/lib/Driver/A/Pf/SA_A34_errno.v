(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation E := RERRNO_A.
Local Notation ES := (addr! (shadow_of RERRNO_A)).
Local Notation HGETRET := (addr! (AddrAS.f_dsl_step + 0x9a8)).
Local Notation CLOSERET := (addr! (AddrAS.f_dsl_step + 0x9d8)).
Local Notation SCAN := (addr! (AddrAS.f_dsl_step + 0x3a84)).
Unset Lia Cache.

Local Ltac errno_shadow_taken34 :=
  lazymatch goal with
  | |- evtF ?sg ?r ?q (MS ?regs ?fr (if ?c then ?pc else _) ?fc ?rv ?m ?ro) =>
      replace c with true by (vm_compute; reflexivity);
      change (evtF sg r q (MS regs fr pc fc rv m ro))
  end.

 
Lemma sa34_fd_cells m a (w : word) :
  rw_cells psegsAS m a [C8 w] -> rw_cells psegsAS m a [C4 w].
Proof.
  intros [[_ H] W]. split; [split |].
  - cbn. tauto.
  - change (bytes_at psegsAS m a (le8 w)) in H.
    rewrite <- (firstn_skipn 4 (le8 w)) in H.
    apply (proj1 (bytes_at_app psegsAS m a _ _)) in H. exact (proj1 H).
  - eapply (InitMem.wr_at_sub psegsAS m a 8 a 4); [exact W | lia | lia].
Qed.



Lemma sa34_errno_shadow_read m : shz0 psegsAS m E 4 ->
  ov_read_bytes psegsAS m (wa ES) 1 = Some [Z_to_bv 8 0].
Proof.
  intro SH. change (u8ro psegsAS m ES [Z_to_bv 8 0]) in SH.
  exact (u8ro_read psegsAS m ES [Z_to_bv 8 0] 0 (Z_to_bv 8 0) (wa ES)
           SH eq_refl ltac:(lia) eq_refl).
Qed.

 
Lemma sa34_errno_ranges (RNG : footprint) :
  rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
  rng RNG (shadow_of AddrAS.img_lo) (shadow_of AddrAS.img_hi - shadow_of AddrAS.img_lo) ->
  rng RNG E 4 /\ rng RNG ES 1.
Proof.
  intros RI RS. split; [eapply rng_sub; [exact RI | |] | eapply rng_sub; [exact RS | |]];
    vm_compute; discriminate.
Qed.

Lemma sa34_hget_hit_close : forall (RNG : footprint) (Q : machine_state -> Prop)
    (s1 p fd : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32) (e0 : word)
    (x1 x2 x3 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
  0 <= s1 -> s1 + 120 < 2^64 -> E + 4 <= s1 + 112 ->
  0 < p < 2^64 -> -2^31 <= fd < 2^31 ->
  rng RNG E 4 -> rng RNG ES 1 -> rng RNG (s1 + 112) 4 ->
  shz0 psegsAS m E 4 -> rw_cells psegsAS m E [C4 e0] ->
  rw_cells psegsAS m (s1 + 112) [C8 (wz fd)] -> mem_inv psegsAS m ->
  (forall m', rw_cells psegsAS m' E [C4 (wz 0)] ->
    munch [(E, E + 4)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    evtF psegsAS RNG Q (MS (mkR (wz CLOSERET) x2 x3 (wz RATP_A) x5 x6 x7 x8 (wz s1)
        (wz fd) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz p) (wz E) (wz ES)
        x25 x26 (wz SHB) x28 x29 x30 x31) FR (wz AddrAS.f_tramp_sysm_close) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 (wz RATP_A) x5 x6 x7 x8 (wz s1) (wz p)
      x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
      FR (wz HGETRET) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros SL ST AP PR FD RE RS RF SH CE CF MI K.
  pose proof (sa34_errno_shadow_read m SH) as RD. clear SH.
  apply sa34_fd_cells in CF.
  pose proof (munch_refl [(E, E+4)] m) as MU.
  pose proof (wmono_refl psegsAS m) as WM.
  unfold RERRNO_A, RATP_A, SHB in *.
  zstep. brF_f BP. clear BP.
  

  do 8 zstep.
  zstep. zstep. errno_shadow_taken34.
   
  zstep. zstep. rewrite (sx32_small fd) by lia. zstep.
  eapply K; eassumption.
Qed.

 
Lemma sa34_close_ok : forall (RNG : footprint) (Q : machine_state -> Prop)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (wz 0) x22 (wz 0) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SCAN) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz CLOSERET) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intro K. zstep. zstep. try brF_f B. zstep. zstep. exact K.
Qed.



Lemma sa34_close_error : forall (RNG : footprint) (Q : machine_state -> Prop)
    (e : Z) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= e < 2^31 -> rng RNG E 4 -> rng RNG ES 1 ->
  shz0 psegsAS m E 4 -> rw_cells psegsAS m E [C4 (wz e)] ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (wz (-1)) x22 (wz e) (wz ES) x25 x26 x27 x28 x29 x30 x31) FR (wz SCAN) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 x21 x22 (wz E) (wz ES) x25 x26 x27 x28 x29 x30 x31) FR (wz CLOSERET) fc None m (seg_rom psegsAS)).
Proof.
  intros until x31. intros EB RE RS SH CE K.
  pose proof (sa34_errno_shadow_read m SH) as RD. clear SH. unfold RERRNO_A in *.
  zstep. zstep. try brF_t B. zstep. zstep. errno_shadow_taken34.
  zstep. rewrite (sx32_small e) by lia. zstep. exact K.
Qed.
