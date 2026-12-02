(*                        (row AU_S09_E,     ; module D17b.DUAU.Tr2.Sp.A_tr_E0,               row 352; api r2         , ASAN+UBSAN pin          =                                  ,
   lps         ): the r2 ASan+UBSan arena-release WALK of segment AU_S09_E's frag_E0_stmtA, over the r2 AU vocabulary
   D17b/DUAU/Tr2/{ArmStmtA, ASpInv (lregsA), ASpFrags (A_TR_REL, A_TR_SUM), ShadowA, AsanW/ABase}. Route: the 11-15 ASan+UBSan
   walk       D17b/Both/DUA/Sp/A_tr_E0.v (0 replay lines) and            's r2 ASan walk (        ), same steps. The r2 AU code
   (read off the pin; symbol + offset):
     head  target_run+0x3b6c  ld a0,400(s1) [&V.arena] ; ld a0,0(a0) ; ld s3,392(s1) [the shadow base SHB] ; beqz a0 -> +0x3ba4
     body  target_run+0x3b7c  and a1,a0,7 ; bnez a1 -> target_run+0x3df4 (the UBSan trap) ; srl a1,a0,3 ; add a1,a1,s3 ;
                              lbu a1,0(a1) ; bnez a1 -> target_run+0x3e1c (the ASan report stub) ; ld s2,0(a0) ;
                              jal __interceptor_trampoline_free (= __wrap_free), ra target_run+0x3b9c
     tail  target_run+0x3b9c  mv a0,s2 ; bnez s2 -> target_run+0x3b7c ; falls through to target_run+0x3ba4 (A_TR_SUM)
   r2 changes against the 11-15 both walk: &V.arena is reloaded from slot 400 into a0 (11-15: slot 144 into s6); the shadow
   base is loaded into s3 from slot 392 in the head (11-15: s9 held it); the register file is lregsA. Both checks (alignment,
   shadow) are shown not taken, as in 11-15 (A mod 8 = 0: the node is an allocator block; shadow(A) = 0: AHEAP). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ASpInv ASpFrags.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation actxA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.actxA.
Local Notation ac_s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_s1.
Local Notation V_A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.V_A.
Local Notation lregsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpInv.lregsA.
Local Notation A_TR_REL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_REL.
Local Notation A_TR_SUM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrags.A_TR_SUM.

Definition A_TR_E0B0 : Z := (addr! (AddrAU.f_target_run + 0x3b7c)).   (** the release loop's body *)
Definition A_TR_FRA0 : Z := (addr! (AddrAU.f_target_run + 0x3b9c)).   (** back from free *)

Section TrE0.
Context {rc : runConstT}.

(** the head: b = V.arena (through slot 400); s3 := the shadow base (slot 392); test *)
Lemma A_tr_E0_head : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE : Z) (v : vmc)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= V_A F -> V_A F + VSIZE <= 2^64 -> VAT psegs m (V_A F) v -> vmc_wf v -> rng RNG (V_A F) VSIZE -> mem_inv psegs m ->
  0 <= ac_s1 F -> ac_s1 F + 504 <= 2^64 -> rng RNG (ac_s1 F) 504 ->
  rw_cells psegs m (ac_s1 F + 392) [C8 (Z_to_bv 64 SHB)] -> rw_cells psegs m (ac_s1 F + 400) [C8 (Z_to_bv 64 (V_A F + 176))] ->
  (mv_arena v = 0 ->
     evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20 x22 x25
                                  x28 x29 x30 x31)
                          FR (Z_to_bv 64 A_TR_SUM) fc None m (seg_rom psegs))) ->
  (mv_arena v <> 0 ->
     evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 (mv_arena v)) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20
                                  x22 x25 x28 x29 x30 x31)
                          FR (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x25 x28 x29 x30 x31)
                       FR (Z_to_bv 64 A_TR_REL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros VI VB V0 WF RV MI S10 S1B RS SSH SVA KZ KN.
  unfold lregsA in *. unfold VSIZE in *.
  pose proof (wf_arena v WF) as RA. unfold zu64 in RA.
  unfold A_TR_REL, A_TR_SUM, A_TR_E0B0 in *. vat_open V0.
  (* ld a0,400(s1) ; ld a0,0(a0) ; ld s3,392(s1) ; beqz a0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_arena v) 0) as [E0|N0].
  - brF_t Br. clear Br. rewrite E0 in *. apply KZ. reflexivity.
  - brF_f Br. clear Br. apply (KN N0).
Qed.

(** the body: the UBSan alignment check (A mod 8 = 0, else the trap at target_run+0x3df4); shadow(A) = 0 (else the report stub
    at target_run+0x3e1c); next = b->next (s2); to free's entry *)
Lemma A_tr_E0_body : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE A next t : Z)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x25 x28 x29 x30 x31 : word),
  AddrAU.img_hi <= A -> A + 16 <= 2^47 -> A mod 8 = 0 ->
  rw_cells psegs m A [C8 (Z_to_bv 64 next); C8 (Z_to_bv 64 t)] -> rng RNG A 16 ->
  u8ro psegs m (shadow_of A) [Z_to_bv 8 0] -> rng RNG (shadow_of A) 1 -> mem_inv psegs m ->
  (forall y11 : word,
     evtF psegs RNG Q (MS (lregsA F SPE (Z_to_bv 64 A_TR_FRA0) x5 x6 x7 (Z_to_bv 64 A) y11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next)
                                  (Z_to_bv 64 SHB) x20 x22 x25 x28 x29 x30 x31)
                          FR (Z_to_bv 64 ABase.AFREE_SYM) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 SHB) x20 x22 x25
                               x28 x29 x30 x31)
                       FR (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros AI AB AL8 CA RA SZA RSA MI K. unfold lregsA in *.
  unfold A_TR_E0B0, A_TR_FRA0, ABase.AFREE_SYM in *.
  assert (A0 : 0 <= A) by (pose proof AI; lia).
  pose proof (land7_mod8 A A0 AL8) as L7.
  assert (SH0 : 0 <= Z.shiftr A 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (RD : ov_read_bytes psegs m (wa (Z.shiftr A 3 + SHB)) 1 = Some [Z_to_bv 8 0]).
  { eapply (u8ro_read psegs m (shadow_of A) [Z_to_bv 8 0] 0); [exact SZA| reflexivity| lia|].
    unfold shadow_of. rewrite Z.add_0_r. reflexivity. }
  unfold shadow_of in RSA.
  (* and a1,a0,7 ; bnez a1 (not taken: the node is 8-aligned) *)
  zstep. zstep. brF_f Br0. clear Br0.
  (* srl ; add s3 ; lbu shadow(A) ; bnez (not taken) *)
  zstep. zstep. zstep. zstep. brF_f Br. clear Br.
  (* ld s2,0(a0) ; jal free *)
  zstep. zstep.
  apply K.
Qed.

(** the tail: back from free; b = next; loop test *)
Lemma A_tr_E0_tail : forall (RNG : footprint) (Q : machine_state -> Prop) (F : actxA) (SPE next : Z)
    (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x25 x28 x29 x30 x31 : word),
  0 <= next < 2^64 ->
  (next = 0 ->
     evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 0) x19 x20 x22 x25
                                  x28 x29 x30 x31)
                          FR (Z_to_bv 64 A_TR_SUM) fc None m (seg_rom psegs))) ->
  (next <> 0 ->
     evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 (Z_to_bv 64 next) x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x19 x20 x22
                                  x25 x28 x29 x30 x31)
                          FR (Z_to_bv 64 A_TR_E0B0) fc None m (seg_rom psegs))) ->
  evtF psegs RNG Q (MS (lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 next) x19 x20 x22 x25 x28 x29 x30 x31)
                       FR (Z_to_bv 64 A_TR_FRA0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros NR KZ KN. unfold lregsA in *. unfold A_TR_FRA0, A_TR_SUM, A_TR_E0B0 in *.
  (* mv a0,s2 ; bnez s2 *)
  zstep. zstep.
  destruct (Z.eq_dec next 0) as [E0|N0].
  - brF_f Br. clear Br. subst next. apply KZ. reflexivity.
  - brF_t Br. clear Br. apply (KN N0).
Qed.
End TrE0.
