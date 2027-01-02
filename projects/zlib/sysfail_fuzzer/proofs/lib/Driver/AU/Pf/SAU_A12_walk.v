(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SAU12_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x118c)).
Definition SAU12_RET_WD : Z := (addr! (AddrAUS.f_dsl_step + 0x119c)).      
Definition SAU12_RET_ZA : Z := (addr! (AddrAUS.f_dsl_step + 0x11b8)).      
Definition SAU12_RET_DC : Z := (addr! (AddrAUS.f_dsl_step + 0x11cc)).      
Definition SAU12_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x11e4)).    
Definition SAU12_RET_HPUT : Z := (addr! (AddrAUS.f_dsl_step + 0x34b0)).    
Definition SAU12_FMT : Z := AddrAUS.d___str__55.       

Lemma sau12_entry_arm : SAU12_ENTRY = SAU_ARM_ENTRY 12.
Proof. vm_compute. reflexivity. Qed.

Ltac rn12AU m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SAU12Walk.
  Context {rc : runConstT}.

   
  Lemma sau12_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 : Z) (w0 : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SAU12_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_def) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SAU12_ENTRY, SAU12_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    rn12AU m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (S1 + 112) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S0GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sau12_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
     
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
     
    (pv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SAU12_RET_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz 112) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_RET_WD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold SAU12_RET_WD, SAU12_RET_ZA, SAU_DEPI in *.
     
    zstep. zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. exact (KC PNZ).
  Qed.

   
  Lemma sau12_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv q : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= q < 2^64 ->
     
    (q = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
     
    (q <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SAU12_RET_DC) x2 x3 x4 x5 x6 x7 x8 x9 (wz q) (wz pv) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz q) (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_deflateCopy) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_RET_ZA) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros QR KS0 KC.
    unfold SAU12_RET_ZA, SAU12_RET_DC, SAU_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec q 0) as [QZ|QNZ].
    - subst q. brF_f B0. try clear B0.   zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. exact (KC QNZ).
  Qed.

  

  Lemma sau12_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (rcw : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SAU12_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x27 (wz SAU12_FMT) rcw x13 x14 x15 x16 x17
                              x18 x19 x20 rcw x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 rcw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_RET_DC) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU12_RET_DC, SAU12_RET_NOTE, SAU12_FMT in *.
    do 6 zstep.
    first [exact K | idtac "S3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sau12_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 rcz q : Z) (hw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 -> 0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (S1 + 112) [C8 hw] -> rng RNG (S1 + 112) 8 ->
     
    (rcz <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 1) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
     
    (rcz = 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SAU12_RET_HPUT) x2 x3 x4 x5 x6 x7 x8 (wz S1) x27 (wz 3) (wz q) hw x14 x15 x16 x17
                                 x18 x19 x20 (wz rcz) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz rcz) (wz q) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC S0 SB S8 MI HN RS KF KH.
    unfold SAU12_RET_NOTE, SAU12_RET_HPUT, SAU_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec rcz 0) as [RZ|RNZ].
    - subst rcz. brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      first [exact (KH eq_refl) | idtac "S4GOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep. exact (KF RNZ).
  Qed.

   
  Lemma sau12_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU12_RET_HPUT) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SAU12_RET_HPUT, SAU_DEPI in *.
    zstep. exact K.
  Qed.
End SAU12Walk.
