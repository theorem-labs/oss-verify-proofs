(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Pf Require Import AU_A20_walk1.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition AU20_FMT_push : Z := AddrAU.d___str__63.    
Definition AU20_RET_N1 : Z := (addr! (AddrAU.f_target_run + 0x16a0)).
Definition AU20_RET_REP : Z := (addr! (AddrAU.f_target_run + 0x16c0)).
Definition AU20_RET_NC : Z := (addr! (AddrAU.f_target_run + 0x16cc)).
Definition AU20_RET_NM : Z := (addr! (AddrAU.f_target_run + 0x16d8)).
Definition AU20_RET_HN : Z := (addr! (AddrAU.f_target_run + 0x17e0)).     
Definition AU20_RET_X1 : Z := (addr! (AddrAU.f_target_run + 0x1808)).
Definition AU20_X2 : Z := (addr! (AddrAU.f_target_run + 0x180c)).
Definition AU20_RET_X2 : Z := (addr! (AddrAU.f_target_run + 0x182c)).
Definition AU20_X3 : Z := (addr! (AddrAU.f_target_run + 0x1830)).
Definition AU20_KEEP : Z := (addr! (AddrAU.f_target_run + 0x1850)).       
Definition AU20_RET_KP : Z := (addr! (AddrAU.f_target_run + 0x1868)).
Definition AU20_W_push : Z := AddrAU.d___str__104.     
Definition AU20_W_extra : Z := AddrAU.d___str__116.    
Definition AU20_W_name : Z := AddrAU.d___str__117.     
Definition AU20_W_comm : Z := AddrAU.d___str__118.     

 
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- LibA.ExecF.evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (LibA.ExecF.evtF s r q (MS R Fr a x y z w)) end
        | idtac ].

 
Ltac sh1 H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

 
 
Lemma zx32_small20 : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small v) by lia. rewrite Z.mod_small by lia.
  reflexivity.
Qed.


Lemma rcstat20 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1.
Proof.
  intros rcv R.
  destruct (Z.eq_dec rcv 0) as [->|N0]; [reflexivity|].
  destruct (Z.eq_dec rcv 1) as [->|N1]; [reflexivity|].
  replace ((rcv =? 0) || (rcv =? 1))%bool with false
    by (symmetry; apply Bool.orb_false_iff; split; apply Z.eqb_neq; assumption).
  assert (M : 2 <= rcv mod 18446744073709551616) by (Z.div_mod_to_equations; lia).
  replace (rcv mod 18446744073709551616 <? 2) with false by (symmetry; apply Z.ltb_ge; exact M).
  reflexivity.
Qed.
 
Lemma u8_unsigned20 : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. exact H.
Qed.


Lemma produced20 : forall oc aout, 0 <= aout <= oc -> oc < 2^31 ->
  (bv_swrap 32 (oc - bv_unsigned (sx32 (Z_to_bv 64 aout))) mod 18446744073709551616) mod 4294967296 = oc - aout.
Proof.
  intros oc aout A O. rewrite sx32_small by lia. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite (Z.mod_small aout) by lia. rewrite swrap32_id by lia.
  rewrite Z.mod_small by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

 

 
Definition au20_ctx2 (RNG : LibA.ExecF.footprint) (SP SCO DO : Z) : Prop :=
  0 <= SP /\ SP + 512 <= 2^64 /\ 0 <= SCO /\ SCO + 1224 <= 2^64 /\ 0 < DO < 2^64
  /\ LibA.ExecF.rng RNG SP 512 /\ LibA.ExecF.rng RNG (SCO + 1216) 8.

Ltac ctx20b CTX := destruct CTX as (SP0 & SPB & SCO0 & SCOB & DOR & RS & RO).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).
  Variables (SP vA SCO DO : Z).

   
  Lemma au20_n1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_REP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_W_push) x22 (wz DO) x21 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_N1) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S424 SOC K. unfold AU20_RET_N1, AU20_RET_REP, AU20_W_push in *. ctx20b CTX.
     
    do 8 zstep. first [ exact K | au20_probe 21 ].
  Qed.

   
  Lemma au20_cm : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra fn : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, fn) = (AU20_RET_REP, AU20_RET_NC, AddrAU.f_note_counters) \/ (pc, ra, fn) = (AU20_RET_NC, AU20_RET_NM, AddrAU.f_note_msg) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) x18 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz fn) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE K.
    destruct CASE as [E|E]; injection E as -> -> ->; unfold AU20_RET_REP, AU20_RET_NC, AU20_RET_NM in *;
       
      do 3 zstep; exact K.
  Qed.

   
  Lemma au20_h0 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB p8 : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 336) [C8 (wz HB)] -> rw_cells psegs m HB [C8 (wz 0)] -> rw_cells psegs m (SP + 152) [C8 (wz p8)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz 0) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_KEEP) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_NM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HB0 HBB RHB MI S336 HZ S152 K. unfold AU20_RET_NM, AU20_KEEP in *. ctx20b CTX.
     
    do 5 zstep. brF_t B1. try clear B1. first [ exact K | au20_probe 22 ].
  Qed.

  

  Lemma au20_x1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB bx lx : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 0 <= bx < 2^64 -> 0 <= lx < 2^32 ->
    mem_inv psegs m -> rw_cells psegs m (SP + 336) [C8 (wz HB)] ->
    rw_cells psegs m (HB + 8) [C8 (wz bx)] -> rw_cells psegs m (HB + 32) [C4 (wz lx)] ->
    (bx <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_X1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_W_extra) (wz 0) (wz bx) (wz lx)
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    (bx = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 (wz 0) x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_X2) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz (SP - 16)) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_HN) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HB0 HBB RHB BXR LXR MI S336 SB8 SL32 KN KZ.
    unfold AU20_RET_HN, AU20_RET_X1, AU20_X2, AU20_W_extra in *. ctx20b CTX.
     
    zstep. rewrite ?Z.sub_add. zstep. zstep. zstep.
    destruct (Z.eq_dec bx 0) as [E0|NZ].
    - subst bx. brF_t B1. try clear B1. first [ exact (KZ eq_refl) | au20_probe 23 ].
    - brF_f B1. try clear B1.
       
      do 6 zstep. rewrite ?(zx32_small20 lx) by lia. first [ exact (KN NZ) | au20_probe 24 ].
  Qed.

   
  Lemma au20_xr : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc nx HB : Z)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, nx) = (AU20_RET_X1, AU20_X2) \/ (pc, nx) = (AU20_RET_X2, AU20_X3) ->
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m -> rw_cells psegs m (SP + 336) [C8 (wz HB)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz nx) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX MI S336 K. ctx20b CTX.
    destruct CASE as [E|E]; injection E as -> ->; unfold AU20_RET_X1, AU20_X2, AU20_RET_X2, AU20_X3 in *;
       
      zstep; exact K.
  Qed.

  

  Lemma au20_xb : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pc ra nx w off lof HB bx lx : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (pc, ra, nx, w, off, lof) = (AU20_X2, AU20_RET_X2, AU20_X3, AU20_W_name, 16, 36)
    \/ (pc, ra, nx, w, off, lof) = (AU20_X3, AU20_KEEP, AU20_KEEP, AU20_W_comm, 24, 40) ->
    au20_ctx2 RNG SP SCO DO -> 0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 0 <= bx < 2^64 -> 0 <= lx < 2^32 ->
    mem_inv psegs m -> rw_cells psegs m (HB + off) [C8 (wz bx)] -> rw_cells psegs m (HB + lof) [C4 (wz lx)] ->
    (bx <> 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz ra) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz w) (wz 0) (wz bx) (wz lx)
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_report) fc None m (seg_rom psegs))) ->
    (bx = 0 -> LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 (wz 0) x14
                              x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz nx) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz HB) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz pc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CASE CTX HB0 HBB RHB BXR LXR MI SB SL KN KZ. ctx20b CTX.
    destruct CASE as [E|E]; injection E as -> -> -> -> -> ->;
      unfold AU20_X2, AU20_RET_X2, AU20_X3, AU20_KEEP, AU20_W_name, AU20_W_comm in *;
       
      zstep; zstep;
      (destruct (Z.eq_dec bx 0) as [E0|NZ];
       [ subst bx; brF_t B1; try clear B1; first [ exact (KZ eq_refl) | au20_probe 25 ]
       | brF_f B1; try clear B1;
          
         do 6 zstep; rewrite ?(zx32_small20 lx) by lia; first [ exact (KN NZ) | au20_probe 26 ] ]).
  Qed.

   
  Lemma au20_k : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> mem_inv psegs m ->
    rw_cells psegs m (SP + 424) [C8 (wz SCO)] -> rw_cells psegs m (SCO + 1216) [C8 (wz DO)] ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_KP) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz 1) (wz DO) x21 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_keep) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_KEEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX MI S424 SOC K. unfold AU20_KEEP, AU20_RET_KP in *. ctx20b CTX.
     
    do 6 zstep. first [ exact K | au20_probe 27 ].
  Qed.

  

  Lemma au20_r : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv rcv cap n flv FLA hb ai ao : Z)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x22 x23 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 ->
    (pv + 112 <= SP \/ SP + 512 <= pv) ->
    (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 14 <= SP \/ SP + 512 <= Z.shiftr pv 3 + SHB) ->
    -2^31 <= rcv < 2^31 -> 0 <= ao <= cap -> cap < 16385 -> 0 <= n < 2^64 -> 0 <= flv < 2^64 -> 0 < FLA < 2^64 ->
    0 <= hb < 256 -> 0 <= ai < 2^32 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 160) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
    rw_cells psegs m (SP + 232) [C8 (wz (pv + 32))] -> rw_cells psegs m (SP + 504) [C1 (Z_to_bv 8 hb)] ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> rw_cells psegs m (pv + 32) [C4 (wz ao)] ->
    u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    (LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_N1) (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz vA) (wz AU20_FMT_push)
                              (wz (hb - 64)) (wz flv) (wz n) (wz cap) (wz rcv) (wz ai)
                              (wz pv) (wz cap) x20 (wz (cap - ao)) (wz rcv) x23 (wz n) (wz flv) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) (wz rcv) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz cap) x20 (wz FLA) x22 x23 (wz n) (wz flv) (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_INF) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PV0 PVH P8 SEPS SEPSH SEPSHS RCR AOR CAPR NR FLVR FLAR HBR AIR MI S160 S232 S504 C8 C32
      SH8 SH32 RPV RSH K.
    unfold AU20_RET_INF, AU20_RET_N1, AU20_FMT_push in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rng14_20 pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rng14_20 pv 32 ltac:(lia) ltac:(lia)) as G32.
     
    zstep. zstep. zstep. brF_t B0. try clear B0.
    sh1 SH32.
     
    zstep. zstep. zstep. zstep. brF_t0 G1.
    sh1 SH8.
     
    zstep. zstep. zstep. zstep. brF_t0 G2.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(zx32_small20 ai) by lia.
    rewrite ?(produced20 cap ao) by lia.
    rewrite ?(swrap32_id (cap - ao)) by lia. rewrite ?(Z.mod_small (cap - ao) 18446744073709551616) by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(u8_unsigned20 hb) by lia. try replace (hb + -64) with (hb - 64) by lia.
    first [ eapply K | au20_probe 28 ].
  Qed.

  

  Lemma au20_xc : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (pv rcv v368 op : Z)
      (w0 w8 w24 w32 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x23 x24 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < pv -> pv + 112 <= 2^47 -> pv mod 8 = 0 ->
    (pv + 112 <= SP \/ SP + 512 <= pv) ->
    (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB) ->
    (Z.shiftr pv 3 + SHB + 14 <= SP \/ SP + 512 <= Z.shiftr pv 3 + SHB) ->
    -2^31 <= rcv < 2^31 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 136) [C8 (wz (Z.shiftr pv 3 + SHB)); C8 (wz (pv + 24))] ->
    rw_cells psegs m (SP + 160) [C8 (wz (Z.shiftr (pv + 32) 3 + SHB)); C8 (wz (Z.shiftr (pv + 8) 3 + SHB))] ->
    rw_cells psegs m (SP + 232) [C8 (wz (pv + 32))] ->
    rw_cells psegs m (SP + 360) [C8 (wz op); C8 (wz v368)] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (pv + 24) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (pv + 32) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz 0); C4 (wz 0)] -> rw_cells psegs m' (pv + 24) [C8 (wz 0); C4 (wz 0)] ->
       forall (y10 y11 y12 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) y10 y11 y12 x13 x14 x15 x16 x17
                                 (wz pv) x19 (wz (if ((rcv =? 0) || (rcv =? 1))%bool then 0 else 1)) (wz v368) (wz op)
                                 x23 x24 (wz (pv + 8)) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AU20_TAIL) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              (wz pv) x19 (wz (Z.shiftr (pv + 24) 3 + SHB)) x21 (wz rcv) x23 x24 (wz (pv + 8)) (wz vA)
                              x27 x28 x29 x30 x31)
                         F (wz AU20_RET_KP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX PV0 PVH P8 SEPS SEPSH SEPSHS RCR MI S136 S160 S232 S360 C0 C24 SH0 SH8 SH24 SH32 RPV RSH K.
    unfold AU20_RET_KP, AU20_TAIL in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA pv ltac:(lia)) as Q0. pose proof (shr3_rng14_20 pv 8 ltac:(lia) ltac:(lia)) as G8.
    pose proof (shr3_rng14_20 pv 24 ltac:(lia) ltac:(lia)) as G24.
    pose proof (shr3_rng14_20 pv 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (munch_refl [(pv, pv + 12); (pv + 24, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    sh1 SH0.
     
    zstep. zstep. zstep. brF_t0 G0. try clear SH0. zstep.
    sh1 SH8.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 G1. try clear SH8. zstep.
    sh1 SH24.
     
    zstep. zstep. brF_t0 G2. try clear SH24. zstep. zstep.
    sh1 SH32.
     
    zstep. zstep. zstep. brF_t0 G3. try clear SH32. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(rcstat20 rcv) by lia.
    first [ eapply K; eassumption | au20_probe 29 ].
  Qed.

  

  Lemma au20_h1 : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (HB hd p8 dn tx tm xf os el hc : Z)
      (ws0 ws8 : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    au20_ctx2 RNG SP SCO DO -> 0 < hd -> hd + 80 <= 2^47 -> hd mod 8 = 0 ->
    0 <= HB -> HB + 48 <= 2^64 -> LibA.ExecF.rng RNG HB 48 -> 16 <= SP -> LibA.ExecF.rng RNG (SP - 16) 16 ->
    -2^31 <= dn < 2^31 -> -2^31 <= tx < 2^31 -> 0 <= tm < 2^64 -> -2^31 <= xf < 2^31 -> -2^31 <= os < 2^31 ->
    -2^31 <= el < 2^31 -> -2^31 <= hc < 2^31 -> mem_inv psegs m ->
    rw_cells psegs m (SP + 336) [C8 (wz HB)] -> rw_cells psegs m HB [C8 (wz hd)] -> rw_cells psegs m (SP + 152) [C8 (wz p8)] ->
    rw_cells psegs m (SP + 392) [C8 (wz SHB)] -> rw_cells psegs m (SP - 16) [C8 ws0; C8 ws8] ->
    rw_cells psegs m hd [C4 (wz tx)] -> rw_cells psegs m (hd + 8) [C8 (wz tm)] -> rw_cells psegs m (hd + 16) [C4 (wz xf); C4 (wz os)] ->
    rw_cells psegs m (hd + 32) [C4 (wz el)] -> rw_cells psegs m (hd + 68) [C4 (wz hc); C4 (wz dn)] ->
    u8ro psegs m (Z.shiftr hd 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 8) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 16) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 20) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 32) 3 + SHB) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (hd + 68) 3 + SHB) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (hd + 72) 3 + SHB) [Z_to_bv 8 0] ->
    LibA.ExecF.rng RNG hd 80 -> LibA.ExecF.rng RNG (Z.shiftr hd 3 + SHB) 14 ->
    (forall m', munch [(SP - 16, SP)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' (SP - 16) [C8 (wz el); C8 (wz hc)] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz AU20_RET_HN) (wz (SP - 16)) x3 x4 (wz el) (wz SHB) x7 x8 (wz SP) (wz vA)
                                 (wz AddrAU.d___str__115) (wz AddrAU.d___str__64) (wz dn) (wz tx) (wz tm) (wz xf) (wz os)
                                 x18 x19 x20 x21 x22 x23 (wz 1) (wz p8) (wz vA) x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 (wz SP) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 (wz vA) x27 x28 x29 x30 x31)
                         F (wz AU20_RET_NM) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros CTX HD0 HDH HD8 HB0 HBB RHB SP16 RST DNR TXR TMR XFR OSR ELR HCR MI S336 SHD S152 S392 SST
      H0 H8 H16 H32 H68 SH0 SH8 SH16 SH20 SH32 SH68 SH72 RHD RHS K.
    unfold AU20_RET_NM, AU20_RET_HN in *. ctx20b CTX.
    pose proof (eq_refl : SHB = 2147450880) as ESHB.
    pose proof (shr3_leA hd ltac:(lia)) as Q0.
    pose proof (shr3_rng14_20 hd 8 ltac:(lia) ltac:(lia)) as G8. pose proof (shr3_rng14_20 hd 16 ltac:(lia) ltac:(lia)) as G16.
    pose proof (shr3_rng14_20 hd 20 ltac:(lia) ltac:(lia)) as G20. pose proof (shr3_rng14_20 hd 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_rng14_20 hd 68 ltac:(lia) ltac:(lia)) as G68. pose proof (shr3_rng14_20 hd 72 ltac:(lia) ltac:(lia)) as G72.
    pose proof (munch_refl [(SP - 16, SP)] m) as MU. pose proof (wmono_refl psegs m) as WM.
     
    zstep. zstep. zstep. zstep. zstep. brF_f B0. try clear B0.
     
    zstep. rewrite ?(land7_mod8A hd) by lia. zstep. brF_t0 G9.
    sh1 SH72.
     
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GA.
    sh1 SH0.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 GB.
    sh1 SH8.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 GC.
    sh1 SH16.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GD.
    sh1 SH20.
     
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GE.
    sh1 SH32.
     
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GF.
    sh1 SH68.
     
    zstep. zstep. zstep. zstep. zstep. zstep. brF_t0 GG.
    

    zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite ?(sx32_small el) in * by lia. rewrite ?(sx32_small hc) in * by lia.
     
    try replace (SP + -16) with (SP - 16) by lia.
    zstep. zstep. zstep. zstep.
    rewrite ?(sx32_small dn) in * by lia. rewrite ?(sx32_small tx) in * by lia. rewrite ?(sx32_small xf) in * by lia.
    rewrite ?(sx32_small os) in * by lia.
    first [ eapply K; eassumption | au20_probe 30 ].
  Qed.
End Seg.
