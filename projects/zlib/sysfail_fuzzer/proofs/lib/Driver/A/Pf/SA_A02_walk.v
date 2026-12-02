(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA2_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x132c)).
Definition SA2_LD : Z := (addr! (AddrAS.f_dsl_step + 0x1334)).
Definition SA2_NN1 : Z := (addr! (AddrAS.f_dsl_step + 0x1348)).
Definition SA2_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0x1358)).
Definition SA2_RET_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0x1370)).
Definition SA2_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x137c)).
Definition SA2_RET_FLAG : Z := (addr! (AddrAS.f_dsl_step + 0x13b8)).
Definition SA2_TWO : Z := (addr! (AddrAS.f_dsl_step + 0x13cc)).
Definition SA2_RET_UNC2 : Z := (addr! (AddrAS.f_dsl_step + 0x13dc)).
Definition SA2_ONE : Z := (addr! (AddrAS.f_dsl_step + 0x3f58)).
Definition SA2_J : Z := (addr! (AddrAS.f_dsl_step + 0x3f68)).
Definition SA2_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x3f8c)).
Definition SA2_RET_REP : Z := (addr! (AddrAS.f_dsl_step + 0x3fb4)).
Definition SA2_TAIL : Z := (addr! (AddrAS.f_dsl_step + 0x3fc8)).
Definition SA2_EXIT : Z := (addr! (AddrAS.f_dsl_step + 0x3fcc)).
Definition SA2_AUI8 : Z := (addr! (AddrAS.d_sc_in + 160)).     
Definition SA2_AUI10 : Z := (addr! (AddrAS.d_sc_out + 148)).   
Definition SA2_FMT : Z := AddrAS.d___str__42.     
Definition SA2_RFMT : Z := AddrAS.d___str__40.    

Lemma sa2_entry_arm : SA2_ENTRY = SA_ARM_ENTRY 2.
Proof. vm_compute. reflexivity. Qed.

Lemma bv_ltu_lit2A : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b A B. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.



Fixpoint chkA2 (f g : Z -> Z) (n : nat) (z : Z) : bool :=
  match n with
  | O => true
  | S n' => Z.eqb (f z) (g z) && chkA2 f g n' (Z.succ z)
  end.
Lemma chkA2_ok : forall f g n z, chkA2 f g n z = true -> forall v, z <= v < z + Z.of_nat n -> f v = g v.
Proof.
  intros f g n. induction n as [|n IH]; intros z C v Hv.
  - cbn [Z.of_nat] in Hv. lia.
  - cbn [chkA2] in C. apply andb_prop in C as [C1 C2].
    destruct (Z.eq_dec v z) as [->|Hne].
    + apply Z.eqb_eq. exact C1.
    + apply (IH (Z.succ z) C2). rewrite Nat2Z.inj_succ in Hv. lia.
Qed.

Ltac rn2A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA2Walk.
  Context {rc : runConstT}.

   
  Lemma sa2_sh0 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (b44 b48 : bv 8) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 44) [C1 b44] ->
    rw_cells psegsAS m (SFB + 48) [C1 b48] ->
    rng RNG (SFB + 44) 1 ->
    rng RNG (SFB + 48) 1 ->
    (forall m', munch [(SFB + 44, SFB + 45); (SFB + 48, SFB + 49)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 44) [C1 (Z_to_bv 8 0)] -> rw_cells psegsAS m' (SFB + 48) [C1 (Z_to_bv 8 0)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz SA2_LD) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C44 C48 R44 R48 K. unfold SA2_ENTRY, SA2_LD in *.
    pose proof (munch_refl [(SFB + 44, SFB + 45); (SFB + 48, SFB + 49)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 2 zstep.
    rn2A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 44) _ |- _ => rename H into D44 end | idtac "no44"];
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 48) _ |- _ => rename H into D48 end | idtac "no48"] end.
     
    lazymatch type of D44 with rw_cells _ _ _ [C1 ?b] =>
      assert (EB : b = Z_to_bv 8 0) by (apply bv_eq; reflexivity); try rewrite EB in D44; try rewrite EB in D48 end.
    lazymatch type of D48 with rw_cells _ _ _ [C1 ?b] =>
      assert (EB2 : b = Z_to_bv 8 0) by (apply bv_eq; reflexivity); try rewrite EB2 in D48 end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact D44| exact D48]
          | idtac "SH0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa2_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (ai : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= ai < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz ai)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (ai = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz ai) x12 x13 x14 x15 x16 x17
             x18 x19 x20 (wz 2) x22 x23 (wz SA2_AUI8) x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA2_EXIT) fc None m (seg_rom psegsAS))) ->
    (ai <> 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz ai) x12 x13 x14 x15 x16 x17
             x18 x19 x20 (wz 2) x22 x23 (wz SA2_AUI8) x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA2_NN1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_LD) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AIR MI AIC RIMG K0 K1. unfold SA2_LD, SA2_EXIT, SA2_NN1, SA2_AUI8 in *.
     
    do 4 zstep.
    destruct (Z.eq_dec ai 0) as [Z0|NZ].
    - subst ai. brF_f B0. try clear B0.   zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. exact (K1 NZ).
  Qed.

   
  Lemma sa2_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (ao : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= ao < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz ao)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (ao = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ao) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_EXIT) fc None m (seg_rom psegsAS))) ->
    (ao <> 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz ao) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_STAGE) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_NN1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AOR MI AOC RIMG K0 K1. unfold SA2_NN1, SA2_EXIT, SA2_STAGE, SA2_AUI10 in *.
     
    do 3 zstep.
    destruct (Z.eq_dec ao 0) as [Z0|NZ].
    - subst ao. brF_f B0. try clear B0.   zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. exact (K1 NZ).
  Qed.

   
  Lemma sa2_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 (wz 8192) (wz 2) x14 x15 x16 x17
             (wz FB) x19 (wz vA) (wz (FB + 352)) (wz (FB + 384)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          (wz FB) x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_STAGE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FB0 K. unfold SA2_STAGE, SA2_RET_STAGE in *.
     
    do 6 zstep. exact K.
  Qed.

   
  Lemma sa2_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x10 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_RET_STAGE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA2_RET_STAGE, SA2_RET_U16 in *.
     
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa2_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (ai ao fv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= ai < 2^64 ->
    0 <= ao < 2^64 ->
    0 <= fv < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz ai)] ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz ao)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (fv = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fv) (wz ao) (wz ai) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 (wz SA2_AUI8) (wz fv) (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_ONE) fc None m (seg_rom psegsAS))) ->
    (fv <> 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fv) (wz ao) (wz ai) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 (wz SA2_AUI8) (wz fv) (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_TWO) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fv) x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 (wz SA2_AUI8) x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
       FR (wz SA2_RET_FLAG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros AIR AOR FVR MI AIC AOC RIMG K0 K1.
    unfold SA2_RET_FLAG, SA2_ONE, SA2_TWO, SA2_AUI8, SA2_AUI10 in *.
     
    do 4 zstep.
    destruct (Z.eq_dec fv 0) as [Z0|NZ].
    - subst fv. brF_f B0. try clear B0.   zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0. exact (K1 NZ).
  Qed.

   
  Lemma sa2_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_UNC2) x2 x3 x4 x5 x6 x7 x8 x9 x11 x21 x12 x22 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_uncompress2) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_TWO) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA2_TWO, SA2_RET_UNC2 in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa2_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA2_J) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_RET_UNC2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA2_RET_UNC2, SA2_J in *.
     
    zstep. exact K.
  Qed.

   
  Lemma sa2_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_J) x2 x3 x4 x5 x6 x7 x8 x9 x11 x21 x12 x23 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_uncompress) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_ONE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA2_ONE, SA2_J in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa2_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (wsl : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    FB mod 8 = 0 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (FB + 384) [C8 wsl] ->
    rng RNG (FB + 384) 8 ->
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA2_FMT) x25 x23 wsl x10 x16 x17
             x18 x19 x20 x21 (wz (FB + 384)) x23 x10 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 (wz (FB + 384)) x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_J) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FB0 FB8 MI CSL RSL K. unfold SA2_J, SA2_RET_NOTE, SA2_FMT in *.
     
    do 9 zstep. exact K.
  Qed.

   
  Lemma sa2_s10 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB rcz dl ao : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    FB mod 8 = 0 ->
    0 <= rcz < 2^64 ->
    0 <= dl < 2^64 ->
    0 <= ao < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (FB + 352) [C8 (wz dl)] ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz ao)] ->
    rng RNG (FB + 352) 8 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (rcz <> 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (wz (FB + 352)) x22 x23 (wz rcz) x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_TAIL) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 -> 16384 < dl -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 16384) x11 x12 x13 (wz dl) x15 x16 x17
             x18 x19 x20 (wz (FB + 352)) x22 x23 (wz rcz) x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz SA2_TAIL) fc None m (seg_rom psegsAS))) ->
    (rcz = 0 -> dl <= 16384 -> evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA2_RFMT) (wz 0) (wz ao) (wz dl) x15 x16 x17
             x18 x19 x20 (wz (FB + 352)) x22 x23 (wz rcz) x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 (wz (FB + 352)) x22 x23 (wz rcz) x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
       FR (wz SA2_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FB0 FB8 RCR DLR AOR MI CDL AOC RDL RIMG K0 K1 K2.
    unfold SA2_RET_NOTE, SA2_TAIL, SA2_RET_REP, SA2_RFMT, SA2_AUI10 in *.
     
    zstep.
    destruct (Z.eq_dec rcz 0) as [Z0|NZ].
    - subst rcz. brF_f B0. try clear B0.
       
      do 3 zstep.
      rewrite (bv_ltu_lit2A 16384 dl) by lia.
      destruct (Z.ltb_spec 16384 dl) as [LT|GE].
      + cbn [negb]. try (brF_t B1; try clear B1). exact (K1 eq_refl LT).
      + cbn [negb]. try (brF_f B1; try clear B1).
         
        do 6 zstep. exact (K2 eq_refl GE).
    - brF_t B0. try clear B0. exact (K0 NZ).
  Qed.

   
  Lemma sa2_s11 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB dl ao : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    FB mod 8 = 0 ->
    0 <= dl < 2^64 ->
    0 <= ao < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (FB + 352) [C8 (wz dl)] ->
    rw_cells psegsAS m AddrAS.d_sc_out [C8 (wz ao)] ->
    rng RNG (FB + 352) 8 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (evtF psegsAS RNG Q (MS (mkR (wz SA2_TAIL) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 1) (wz ao) (wz dl) x14 x15 x16 x17
             x18 x19 x20 (wz (FB + 352)) x22 x23 x24 x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
          FR (wz AddrAS.f_keep) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 (wz (FB + 352)) x22 x23 x24 x25 (wz SA2_AUI10) x27 x28 x29 x30 x31)
       FR (wz SA2_RET_REP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FB0 FB8 DLR AOR MI CDL AOC RDL RIMG K. unfold SA2_RET_REP, SA2_TAIL, SA2_AUI10 in *.
     
    do 5 zstep. exact K.
  Qed.

   
  Lemma sa2_s12 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= rcz < 2^64 ->
    (evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (wz (Z.b2z (0 <? rcz))) x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
          FR (wz SA2_EXIT) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 x19 x20 x21 x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_TAIL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RCR K. unfold SA2_TAIL, SA2_EXIT in *.
     
    zstep. exact K.
  Qed.

   
  Lemma sa2_s13 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (b44 b48 : bv 8) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 64 <= 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (SFB + 44) [C1 b44] ->
    rw_cells psegsAS m (SFB + 48) [C1 b48] ->
    rng RNG (SFB + 44) 1 ->
    rng RNG (SFB + 48) 1 ->
    (forall m', munch [(SFB + 44, SFB + 45); (SFB + 48, SFB + 49)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 44) [C1 (Z_to_bv 8 (-8))] -> rw_cells psegsAS m' (SFB + 48) [C1 (Z_to_bv 8 (-8))] ->
       forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz SA_DEPI) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
          x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_EXIT) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C44 C48 R44 R48 K. unfold SA2_EXIT, SA_DEPI in *.
    pose proof (munch_refl [(SFB + 44, SFB + 45); (SFB + 48, SFB + 49)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    zstep.
     
    try replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
     
    do 3 zstep.
    rn2A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 44) _ |- _ => rename H into D44 end | idtac "no44"];
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 48) _ |- _ => rename H into D48 end | idtac "no48"] end.
     
    lazymatch type of D44 with rw_cells _ _ _ [C1 ?b] =>
      assert (EB : b = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity); try rewrite EB in D44; try rewrite EB in D48 end.
    lazymatch type of D48 with rw_cells _ _ _ [C1 ?b] =>
      assert (EB2 : b = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity); try rewrite EB2 in D48 end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact D44| exact D48]
          | idtac "S13GOAL"; match type of D44 with ?T => idtac "D44:" T end; match goal with |- ?G => idtac G end;
            fail 1].
  Qed.

   
  Lemma sa2_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB vA u n : Z) (w352 w384 : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB < 2^47 ->
    FB mod 8 = 0 ->
    0 <= u < 65536 ->
    0 <= n < 2^64 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (FB + 352) [C8 w352] ->
    rw_cells psegsAS m (FB + 384) [C8 w384] ->
    rng RNG (FB + 352) 8 ->
    rng RNG (FB + 384) 8 ->
    (forall m', munch [(FB + 352, FB + 360); (FB + 384, FB + 392)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 352) [C8 (wz (u mod 16385))] -> rw_cells psegsAS m' (FB + 384) [C8 (wz n)] ->
       forall y11 y12 : word,
       evtF psegsAS RNG Q (MS (mkR (wz SA2_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 x13 x14 x15 x16 x17
              x18 x19 (wz vA) (wz (FB + 352)) (wz (FB + 384)) (wz n) x24 x25 x26 x27 x28 x29 x30 x31)
           FR (wz AddrAS.f_dsl_flag) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
          x18 x19 (wz vA) (wz (FB + 352)) (wz (FB + 384)) (wz n) x24 x25 x26 x27 x28 x29 x30 x31)
       FR (wz SA2_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros FB0 FB8 UR NR MI C352 C384 R352 R384 K. unfold SA2_RET_U16, SA2_RET_FLAG in *.
    pose proof (munch_refl [(FB + 352, FB + 360); (FB + 384, FB + 392)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    

    do 11 zstep.
    first [
      lazymatch goal with |- context [Z_to_bv 64 (Z.land ?e0 65535)] =>
        let e := constr:(Z.land e0 65535) in
        let f := eval pattern u in e in
        lazymatch f with ?F u =>
          assert (EM : e = u mod 16385)
            by exact (chkA2_ok F (fun v => v mod 16385) (Z.to_nat 65536) 0 ltac:(vm_compute; reflexivity) u
                        ltac:(rewrite Z2Nat.id by lia; lia));
          rewrite EM
        end
      end
    | idtac "S4A0FORM"; match goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) => idtac R end; fail 1 ].
     
    do 4 zstep.
    rn2A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 352) _ |- _ => rename H into D352 end | idtac "no352"];
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 384) _ |- _ => rename H into D384 end | idtac "no384"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact D352| exact D384]
          | idtac "S4GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

End SA2Walk.
