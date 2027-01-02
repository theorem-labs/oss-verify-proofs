(*                        (row A_S09_E,    ; api r2         , ASan pin          =                            , lps         ):
                             = the r2 ASan arena-release walk, ported from           's            edition of the 11-15        
   D17b/DUA/Sp/A_tr_E0.v (0 replay lines). The r2 code (read off the pin,            agrees):
     head  target_run+0x611c  ld a0,496(s1) ; ld a0,0(a0) ; ld s4,336(s1) ; ld s3,392(s1) ; beqz a0 -> target_run+0x6150
     body  target_run+0x6130  srl a1,a0,3 ; add a1,a1,s6 ; lbu a1,0(a1) ; bnez a1 -> target_run+0x63c4 (report) ; ld s2,0(a0) ;
                              jal __interceptor_trampoline_free (= __wrap_free), ra target_run+0x6148
     tail  target_run+0x6148  mv a0,s2 ; bnez s2 -> target_run+0x6130 ; falls through to target_run+0x6150
   r2 changes against the 11-15 text: the cut points (the e5 relabel left the body's entry UNMAPPED); the frame words (&V.arena
   at 496, s4 := word 336 (config_len), and the NEW load s3 := word 392 (8208), 11-15: 472 / 328 and no s3 load); the register
   file lregs0 (GP SPE S1 V FB) of              's r2 A_tr_J (174882b3: s6 = SHB, so the body's shadow check reads s6, 11-15 s8). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_REL0' : Z := AddrA.f_target_run + 0x611c.
Definition A_TR_E0B0 : Z := AddrA.f_target_run + 0x6130.
Definition A_TR_FRA0 : Z := AddrA.f_target_run + 0x6148.
Definition A_TR_SUM0 : Z := AddrA.f_target_run + 0x6150.

Section TrE0.
Context {rc : runConstT}.

(** the head: b = V.arena; s4 := config_len (word 336), s3 := word 392 (8208); test *)
Lemma A_tr_E0_head : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB CL K3 : Z) (v : vmc)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
  AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> VAT psegs m V v -> vmc_wf v -> rng RNG V VSIZE -> mem_inv psegs m ->
  0 <= S1 -> S1 + 704 <= 2^64 -> rng RNG S1 672 ->
  rw_cells psegs m (S1 + 336) [C8 (Z_to_bv 64 CL)] -> rw_cells psegs m (S1 + 392) [C8 (Z_to_bv 64 K3)] ->
  rw_cells psegs m (S1 + 496) [C8 (Z_to_bv 64 (V + 176))] ->
  (mv_arena v = 0 ->
     evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 K3)
                                  (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 A_TR_SUM0) fc None m (seg_rom psegs))) ->
  (mv_arena v <> 0 ->
     evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 K3)
                                  (Z_to_bv 64 CL) x28 x29 x30 x31)
                          F (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31)
                       F (Z_to_bv 64 A_TR_REL0') fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 S1B RS SCL S3L SVA KZ KN. unfold lregs0 in *. unfold VSIZE in *.
  pose proof (wf_arena v WF) as RA. unfold zu64 in RA.
  unfold A_TR_REL0', A_TR_SUM0, A_TR_E0B0 in *. vat_open V0.
  (* ld a0,496(s1) ; ld a0,0(a0) ; ld s4,336(s1) ; ld s3,392(s1) ; beqz a0 *)
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - brF_t Br. clear Br. rewrite E0 in *. apply KZ. reflexivity.
  - brF_f Br. clear Br. apply (KN N0).
Qed.

(** the body: shadow(b) = 0 (else the report stub at target_run+0x63c4); next = b->next (s2); to free's entry *)
Lemma A_tr_E0_body : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB A next t : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
  AddrA.img_hi <= A -> A + 16 <= 2^47 -> rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] -> rng RNG A 16 ->
  u8ro psegs m (shadow_of A) [Z_to_bv 8 0] -> rng RNG (shadow_of A) 1 -> mem_inv psegs m ->
  (forall y11 : word,
     evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_FRA0) x5 x6 x7 (Z_to_bv 64 A) y11 x12 x13 x14 x15 x16
                                  x17 (Z_to_bv 64 next) x19 x20 x28 x29 x30 x31)
                          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_SYM) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29
                               x30 x31)
                       F (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros AI AB CA RA SZA RSA MI K. unfold lregs0 in *.
  unfold A_TR_E0B0, A_TR_FRA0, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_SYM in *.
  assert (SH0 : 0 <= Z.shiftr A 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (RD : ov_read_bytes psegs m (wa (Z.shiftr A 3 + SHB)) 1 = Some [Z_to_bv 8 0]).
  { eapply (u8ro_read psegs m (shadow_of A) [Z_to_bv 8 0] 0); [exact SZA| reflexivity| lia|].
    unfold shadow_of. rewrite Z.add_0_r. reflexivity. }
  unfold shadow_of in RSA.
  (* srl ; add s6 ; lbu shadow(A) ; bnez *)
  zstep. zstep. zstep. zstep.
  brF_f Br. clear Br.
  (* ld s2,0(a0) ; jal free *)
  zstep. zstep.
  apply K.
Qed.

(** the tail: back from free; b = next; loop test *)
Lemma A_tr_E0_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB next : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next = 0 ->
     evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x19
                                  x20 x28 x29 x30 x31)
                          F (Z_to_bv 64 A_TR_SUM0) fc None m (seg_rom psegs))) ->
  (next <> 0 ->
     evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next)
                                  x19 x20 x28 x29 x30 x31)
                          F (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x19 x20 x28 x29
                               x30 x31)
                       F (Z_to_bv 64 A_TR_FRA0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros NR KZ KN. unfold lregs0 in *. unfold A_TR_FRA0, A_TR_SUM0, A_TR_E0B0 in *.
  zstep. zstep.
  destruct (Z.eq_dec next 0) as [E0|N0].
  - brF_f Br. clear Br. subst next. apply KZ. reflexivity.
  - brF_t Br. clear Br. apply (KN N0).
Qed.
End TrE0.
