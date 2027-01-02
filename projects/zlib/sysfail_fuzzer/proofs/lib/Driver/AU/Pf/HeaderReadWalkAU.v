(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition entry_pc : Z := addr! (AddrAUS.f_dsl_step + 0x1d50).
Definition want_ret : Z := addr! (AddrAUS.f_dsl_step + 0x1d60).
Definition alloc_ret : Z := addr! (AddrAUS.f_dsl_step + 0x1d7c).
Definition extra_ret : Z := addr! (AddrAUS.f_dsl_step + 0x1d94).
Definition name_ret : Z := addr! (AddrAUS.f_dsl_step + 0x1da4).
Definition comment_ret : Z := addr! (AddrAUS.f_dsl_step + 0x1db8).
Lemma entry : entry_pc=SAU_ARM_ENTRY 18. Proof. reflexivity. Qed.
Definition header_ret : Z := addr! (AddrAUS.f_dsl_step + 0x3894).
Definition note_ret : Z := addr! (AddrAUS.f_dsl_step + 0x38c0).
Section Run.
Context {rc:runConstT}.
Ltac rn18A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac]
  end.
  Lemma want : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz want_ret) x2 x3 x4 x5 x6 x7 x8 (wz S1) x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_inf) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz entry_pc) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold entry_pc, want_ret in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 4 zstep.
    rn18A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (S1 + 112) _ |- _ => rename H into C1 end | idtac] end.
    eapply K; [exact MU1| exact WM1| exact MI1| exact C1].
  Qed.
  Lemma allocate : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (pv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz alloc_ret) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 80) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz want_ret) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold want_ret, alloc_ret, SAU_DEPI in *.
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0. zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. zstep. exact (KC PNZ).
  Qed.
  Lemma extra : forall (Q : machine_state -> Prop) (RNG : footprint) (hb : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hb < 2^64 ->
    (hb = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz hb) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (hb <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz extra_ret) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 256) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz hb) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz hb) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz alloc_ret) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros HBR KS0 KC.
    unfold alloc_ret, extra_ret, SAU_DEPI in *.
    zstep.
    destruct (Z.eq_dec hb 0) as [HZ|HNZ].
    - subst hb. brF_f B0. try clear B0. zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
      zstep. zstep. zstep. zstep. exact (KC HNZ).
  Qed.
Lemma name (Q:machine_state->Prop) (R:footprint) (m:mem) (fr:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz name_ret) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 128) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz extra_ret) fc None m (seg_rom psegsAUS)).
Proof. intro next;unfold extra_ret,name_ret in *;do 4 zstep;exact next. Qed.
Lemma comment (Q:machine_state->Prop) (R:footprint) (m:mem) (fr:bvmap 5 word) (fc:bv 32)
  (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS R Q (MS (mkR (wz comment_ret) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 128) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x27 x26 x10 x28 x29 x30 x31) fr (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) fr (wz name_ret) fc None m (seg_rom psegsAUS)).
Proof. intro next;unfold name_ret,comment_ret in *;do 5 zstep;exact next. Qed.
  Lemma read_byte : forall (m : mem) A (w : word), rw_cells psegsAUS m A [C8 w] -> rw_cells psegsAUS m A [CB 8 (le8 w)].
  Proof.
    intros m A w H.
    eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| cbn; reflexivity| reflexivity].
  Qed.
  Lemma note : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 hnv me mn mc : Z) (rcw vm : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x26 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> 0 <= hnv < 2^64 ->
    rw_cells psegsAUS m (S1+88) [C8 vm] -> rng RNG (S1+88) 8 ->
    rw_cells psegsAUS m (S1 + 112) [C8 (wz hnv)] -> rng RNG (S1 + 112) 8 ->
    evtF psegsAUS RNG Q (MS (mkR (wz note_ret) x2 x3 x4 x5 x6 x7 x8 (wz S1) vm (wz AddrAUS.d___str__61)
                              (wz (hnv mod 256 + -64)) (wz me) (wz mn) (wz mc) rcw x17
                              x18 x19 x20 rcw x22 x23 (wz me) (wz mc) x26 (wz mn) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz me) (wz mc) x26 (wz mn) x28 x29 x30 x31)
                         FR (wz header_ret) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI HNR VM RV CH RH K.
    unfold header_ret, note_ret in *.
    apply read_byte in CH.
    do 3 zstep.

    rewrite (lbu_le8_0A hnv).
    do 3 zstep.
    do 5 zstep.
    exact K.
  Qed.
  Lemma finish : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 rcz : Z) (j0 j1 j2 j3 j4 j5 j6 j7 w72 w80 : word)
      (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> AddrAUS.img_hi <= S1 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m AddrAUS.d_ihdr [C8 j0; C8 j1; C8 j2; C8 j3; C4 j4; C4 j5; C4 j6; C4 j7] ->
    rng RNG AddrAUS.d_ihdr 48 -> rng RNG (S1 + 72) 16 ->
    rw_cells psegsAUS m (S1 + 72) [C8 w72] -> rw_cells psegsAUS m (S1 + 80) [C8 w80] ->
    (rcz <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 1) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (rcz = 0 -> forall (m' : mem) (y10 y11 : word),
       rw_cells psegsAUS m' AddrAUS.d_ihdr [C8 x22; C8 w72; C8 w80; C8 x23; C4 x24; C4 x27; C4 x25; C4 (wz 0)] ->
       munch [(AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz note_ret) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC S0 SB S8 IMG MI IH RI RF CS72 CS80 KE KO.
    unfold note_ret, SAU_DEPI in *.
    pose proof (munch_refl [(AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_t B0. try clear B0.
      do 3 zstep.

      do 5 zstep.
      do 5 zstep.
      eapply (KO eq_refl); eassumption.
    - brF_f B0. try clear B0.
      zstep. zstep. exact (KE RNZ).
  Qed.
End Run.
