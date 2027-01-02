(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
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
Local Notation wz z := (Z_to_bv 64 z).

Definition SA13_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x1c34)).
Definition SA13_RET_WD : Z := (addr! (AddrAUS.f_dsl_step + 0x1c44)).      
Definition SA13_RET_RESET : Z := (addr! (AddrAUS.f_dsl_step + 0x1c54)).   
Definition SA13_JOIN : Z := (addr! (AddrAUS.f_dsl_step + 0x1c78)).        
Definition SA13_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x1cb8)).    
Definition SA13_RET_SET : Z := SA13_JOIN.
Definition SA13_FMT : Z := AddrAUS.d___str__56.

Lemma sa13_entry_arm : SA13_ENTRY = SAU_ARM_ENTRY 13.
Proof. vm_compute. reflexivity. Qed.

 
Ltac kmem13A K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAUS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAUS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| ] end end end end.

Section SA13Walk.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

   
  Lemma sa13_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA13_RET_WD) x2 x3 x4 x5 x6 x7 x8 (wz S1) x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_def) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold SA13_ENTRY, SA13_RET_WD in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    kmem13A K m. assumption.
  Qed.

  

  Lemma sa13_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
     
    (pv = 0 ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
     
    (pv <> 0 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA13_RET_RESET) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_RET_WD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PVR KS0 KC.
    unfold SA13_RET_WD, SA13_RET_RESET, SAU_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. zstep. zstep. exact (KS0 eq_refl).
    - brF_t B0. try clear B0.
       
      zstep. zstep. exact (KC PNZ).
  Qed.

  Lemma sa13_s2 (Q:machine_state->Prop) (RNG:footprint) (rcz hnv pv:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word):
    0<=S1 -> S1+120<=2^64 -> S1 mod 8=0 -> -2^31<=rcz<2^31 -> 0<=hnv<2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (S1+112) [C8 (wz hnv)] -> rng RNG (S1+112) 8 ->
    (rcz<>0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz rcz) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz pv) (wz rcz) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA13_JOIN) fc None m (seg_rom psegsAUS))) ->
    (rcz=0 -> evtF psegsAUS RNG Q (MS (mkR (wz SA13_RET_SET) x2 x3 x4 x5 x6 x7 x8 (wz S1)
           x27 (wz 3) (wz pv) (wz pv) (wz (Z.land hnv (-257))) x15 x16 x17 x18 x19
           x20 (wz pv) (wz rcz) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1)
           (wz rcz) x11 x12 x13 x14 x15 x16 x17 x18 x19
           x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA13_RET_RESET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros s0 top eight rr hr mi cell fr nz zero. unfold SA13_RET_SET,SA13_JOIN,SA13_RET_RESET in *.
    zstep. zstep. destruct (Z.eq_dec rcz 0) as [->|notzero].
    - brF_f B0. do 7 zstep. rewrite ?(land_m257A hnv hr). exact (zero eq_refl).
    - brF_t_by B0 ltac:(first [lia|apply (SA_A13_walk.land64_nz13 rcz);[lia|exact notzero|exact B0]]).
      exact (nz notzero).
  Qed.
  Lemma sa13_note : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (pv rcz ad : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2 ^ 47 -> pv mod 8=0 -> -2^31 <= rcz < 2^31 ->
    rw_cells psegsAUS m (pv + 96) [C8 (wz ad)] ->
    u8ro psegsAUS m (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0] ->
    rng RNG (pv + 96) 8 -> rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1 ->
    evtF psegsAUS RNG Q (MS (mkR (wz SA13_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA13_FMT) (wz rcz) (wz ad)
                              x14 x15 x16 x17 x18 x19 x20 (wz (if rcz =? 0 then 0 else 1))
                              (wz rcz) x23 x24 x25 (wz SHB) (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) (wz rcz) x23 x24 x25 (wz SHB) (wz vA) x28 x29 x30 x31)
                         FR (wz SA13_JOIN) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PV0 PVH AL RR CAD SH1 R1 RS1 K. unfold SA13_JOIN, SA13_RET_NOTE, SA13_FMT in *.
    pose proof (shr3_leA (pv + 96) ltac:(lia)) as Q1.
    assert (mask:Z.land pv 7=0) by (change 7 with (Z.ones 3);rewrite Z.land_ones by lia;exact AL).
    zstep. zstep. brF_t_by B0 ltac:(first [rewrite mask;reflexivity|lia]).
    sh1 SH1.
     
    zstep. zstep. zstep. zstep. zstep. brF_t0 B1.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
     
    rewrite ?(SA_A13_walk.snez_int13 rcz) by lia.
    exact K.
  Qed.

  Lemma sa13_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA13_RET_NOTE) fc None m (seg_rom psegsAUS)) .
  Proof.
    intros until x31. intros K. unfold SA13_RET_NOTE, SAU_DEPI in *.
    zstep. exact K.
  Qed.
End SA13Walk.
