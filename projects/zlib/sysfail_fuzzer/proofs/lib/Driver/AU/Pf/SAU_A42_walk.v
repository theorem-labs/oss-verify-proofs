(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require GzipUngetcPCAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA42_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x2874)).
Definition SA42_RET_HGET : Z := (addr! (AddrAUS.f_dsl_step + 0x2884)).     
Definition SA42_RET_BOUNDED : Z := (addr! (AddrAUS.f_dsl_step + 0x2894)).      
Definition SA42_RET_UNG := GzipUngetcPCAU.resume.
Definition SA42_ERR2 : Z := (addr! (AddrAUS.f_dsl_step + 0x28bc)).         
Definition SA42_RET_GZERR : Z := (addr! (AddrAUS.f_dsl_step + 0x28cc)).    
Definition SA42_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0x2eb0)).     
Definition SA42_NFMT : Z := AddrAUS.d___str__97.      
Definition SA42_ERRNO : Z := 224.                    
Definition SA42_ERRSH : Z := 28.                     

Lemma sa42_entry_arm : SA42_ENTRY = SAU_ARM_ENTRY 42.
Proof. vm_compute. reflexivity. Qed.

 
Lemma srlw_rc42A : forall rcz, -2^31 <= rcz < 2^31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (rcz mod 18446744073709551616)) 31) = if rcz <? 0 then 1 else 0.
Proof.
  intros rcz R.
  assert (E : bv_wrap 32 (rcz mod 18446744073709551616) = if rcz <? 0 then rcz + 4294967296 else rcz).
  { unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    destruct (Z.ltb_spec rcz 0) as [N|N].
    - rewrite <- (Z.mod_unique rcz 18446744073709551616 (-1) (rcz + 18446744073709551616)) by lia.
      symmetry. apply (Z.mod_unique _ _ 4294967295); lia.
    - rewrite (Z.mod_small rcz 18446744073709551616) by lia. apply Z.mod_small; lia. }
  rewrite E. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 31) with 2147483648.
  assert (H : forall z, -2147483648 <= z < 2147483648 -> bv_swrap 32 z = z).
  { intros z Rz. apply bv_swrap_small.
    unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 `div` 2) with (2 ^ 31). lia. }
  destruct (Z.ltb_spec rcz 0) as [N|N].
  - rewrite <- (Z.div_unique (rcz + 4294967296) 2147483648 1 (rcz + 2147483648)) by lia. apply H; lia.
  - rewrite (Z.div_small rcz 2147483648) by lia. apply H; lia.
Qed.

 
Ltac rn42A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA42Walk.
  Context {rc : runConstT}.

   
  Lemma sa42_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA42_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA42_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA42_ENTRY, SA42_RET_HGET in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa42_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (pv : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA42_RET_BOUNDED) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 257) x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 pv x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_bounded) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA42_RET_HGET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA42_RET_HGET, SA42_RET_BOUNDED in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa42_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= rcz < 2^31 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz <? 0 then 1 else 0)) x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA42_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RC K. unfold SA42_RET_NOTE, SAU_DEPI in *.
     
    do 2 zstep.
    first [rewrite (srlw_rc42A rcz RC)
          | idtac "TAILPRE"; match goal with |- ?G => idtac G end; fail 1].
    first [exact K | idtac "TAILGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa42_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 28) [C1 sb] -> rng RNG (SFB + 28) 1 ->
    (forall m', munch [(SFB + 28, SFB + 29)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 28) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA42_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA42_RET_UNG) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA42_RET_UNG, GzipUngetcPCAU.resume, SA42_ERR2 in *.
    pose proof (munch_refl [(SFB + 28, SFB + 29)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 3 zstep.
    rn42A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 28) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa42_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 224) [C4 w] ->
    rng RNG (FB + 224) 4 ->
    (forall m', munch [(FB + 224, FB + 228)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 224) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA42_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 224)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 224)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 224)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA42_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA42_ERR2, SA42_RET_GZERR in *.
    pose proof (munch_refl [(FB + 224, FB + 228)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    rn42A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 224) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa42_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 224) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 28) [C1 sb] ->
    rng RNG (FB + 224) 4 -> rng RNG (SFB + 28) 1 ->
    (forall m', munch [(SFB + 28, SFB + 29)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 28) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA42_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA42_NFMT) x23 x24 (wz e) x15
                                 x16 x17 x18 (wz SFB) x20 (wz (FB + 224)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 (wz (FB + 224)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA42_RET_GZERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA42_RET_GZERR, SA42_RET_NOTE, SA42_NFMT in *.
    pose proof (munch_refl [(SFB + 28, SFB + 29)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 2 zstep.
     
    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn42A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 28) _ |- _ => rename H into C1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in C1 | rewrite E8b in C1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "NOTEGOAL"; match type of C1 with ?T => idtac "C1:" T end; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa42_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (hv u FB : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hv < 2^64 -> 0 <= u <= 257 ->
    (hv = 0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                                         (wz FB) x19 x20 x21 (wz hv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                    FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (hv <> 0 -> forall t12 : word,
       evtF psegsAUS RNG Q (MS (mkR (wz SA42_RET_UNG) x2 x3 x4 x5 x6 x7 x8 x9 (wz (u - 1)) (wz hv) t12 x13 x14
                                 x15 x16 x17 (wz FB) x19 x20 (wz (FB + 224)) (wz hv) (wz (u - 1)) x24 x25 x26
                                 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzungetc) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 (wz hv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA42_RET_BOUNDED) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros HR UR K0 KC. unfold SA42_RET_BOUNDED, SA42_RET_UNG, GzipUngetcPCAU.resume, SAU_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec hv 0) as [HZ|HNZ].
    - subst hv. brF_f B0. try clear B0. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      do 5 zstep.
      rewrite bv_swrap_small by (unfold bv_half_modulus,bv_modulus;change (2^Z.of_N 32) with 4294967296;lia).
      replace (u + -1) with (u - 1) by lia.
      first [exact (KC HNZ _)
            | idtac "S2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA42Walk.
