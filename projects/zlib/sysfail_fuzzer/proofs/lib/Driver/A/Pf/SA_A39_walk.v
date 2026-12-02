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

Definition SA39_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x20ec)).
Definition SA39_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x20fc)).     
Definition SA39_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x2108)).      
Definition SA39_RET_FLAG : Z := (addr! (AddrAS.f_dsl_step + 0x2114)).     
Definition SA39_RET_READ : Z := (addr! (AddrAS.f_dsl_step + 0x2158)).     
Definition SA39_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x2164)).         
Definition SA39_RET_ERR : Z := (addr! (AddrAS.f_dsl_step + 0x2174)).      
Definition SA39_RET_EOF : Z := (addr! (AddrAS.f_dsl_step + 0x2188)).      
Definition SA39_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x21a8)).     
Definition SA39_RET_REP : Z := (addr! (AddrAS.f_dsl_step + 0x21d0)).      
Definition SA39_RET_KEEP : Z := (addr! (AddrAS.f_dsl_step + 0x21f0)).     
Definition SA39_STUB : Z := (addr! (AddrAS.f_dsl_step + 0x3e5c)).         
Definition SA39_SCIO : Z := AddrAS.d_sc_io.          
Definition SA39_NFMT : Z := AddrAS.d___str__92.      
Definition SA39_DATA : Z := AddrAS.d___str__93.      
Definition SA39_ERRNO : Z := 272.                    
Definition SA39_ERRSH : Z := 34.                     
Definition SA39_LENMOD : Z := 2 ^ 15 + 1.            

Lemma sa39_entry_arm : SA39_ENTRY = SA_ARM_ENTRY 39.
Proof. vm_compute. reflexivity. Qed.

Lemma sa39_errsh : SA39_ERRNO = 8 * SA39_ERRSH.
Proof. reflexivity. Qed.

 
Lemma srlw_rc39A : forall r, - 2 ^ 31 <= r < 2 ^ 31 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (r mod 2 ^ 64)) 31) = (if r <? 0 then 1 else 0).
Proof.
  intros r R. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
  rewrite Z.shiftr_div_pow2 by (vm_compute; discriminate).
  change (2 ^ 64) with 18446744073709551616 in *. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648 in *.
  destruct (Z.ltb_spec r 0).
  - assert (A : r mod 18446744073709551616 = r + 18446744073709551616)
      by (symmetry; apply Z.mod_unique_pos with (-1); lia).
    rewrite A.
    assert (B : (r + 18446744073709551616) mod 4294967296 = r + 4294967296).
    { symmetry. apply Z.mod_unique_pos with 4294967295; [lia|].
      change (4294967296 * 4294967295) with 18446744069414584320. lia. }
    rewrite B.
    replace ((r + 4294967296) / 2147483648) with 1
      by (apply Z.div_unique_pos with (r + 4294967296 - 2147483648); lia).
    reflexivity.
  - rewrite (Z.mod_small r 18446744073709551616) by lia. rewrite Z.mod_small by lia. rewrite Z.div_small by lia.
    reflexivity.
Qed.

 
Ltac rn39A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA39Walk.
  Context {rc : runConstT}.

   
  Lemma sa39_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_hget) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA39_ENTRY, SA39_RET_HGET in *.
     
    do 4 zstep. exact K.
  Qed.

   
  Lemma sa39_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 pv x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 pv x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA39_RET_HGET, SA39_RET_U16 in *.
     
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa39_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (uw : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_FLAG) x2 x3 x4 x5 x6 x7 x8 x9 x20 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 uw x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_flag) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 uw x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA39_RET_U16, SA39_RET_FLAG in *.
     
    do 3 zstep. exact K.
  Qed.

   
  Lemma sa39_stub : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    - 2 ^ 31 <= r < 2 ^ 31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if r <? 0 then 1 else 0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_STUB) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR K. unfold SA39_STUB, SA_DEPI in *.
     
    zstep.
    first [ match goal with |- context [bv_swrap 32 ?X] =>
              replace (bv_swrap 32 X) with (if r <? 0 then 1 else 0) by (symmetry; exact (srlw_rc39A r RR))
            end
          | idtac "STUBPRE"; match goal with |- ?G => idtac G end; fail 1].
     
    zstep.
    first [exact K | idtac "STUBGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa39_s3 : forall (Q : machine_state -> Prop) (RNG : footprint) (hv u FB : Z) (kw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= hv < 2^64 -> 0 <= u < 2^16 ->
    (hv = 0 -> evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 kw x11 x12 x13 x14 x15 x16 x17
                                         (wz FB) x19 x20 x21 x22 (wz hv) (wz u) x25 x26 x27 x28 x29 x30 x31)
                                    FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (hv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_READ) x2 x3 x4 x5 x6 x7 x8 x9 (wz hv) (wz SA39_SCIO)
                                 (wz (u mod SA39_LENMOD)) x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 x21 kw (wz hv) (wz (u mod SA39_LENMOD)) (wz (FB + 272)) x26
                                 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzread) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 kw x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 x21 x22 (wz hv) (wz u) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_FLAG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros HR UR K0 KC. unfold SA39_RET_FLAG, SA39_RET_READ, SA39_SCIO, SA39_LENMOD, SA_DEPI in *.
    change (2 ^ 16) with 65536 in UR.
     
    zstep.
    destruct (Z.eq_dec hv 0) as [HZ|HNZ].
    - subst hv. brF_f B0. try clear B0. zstep. exact (K0 eq_refl).
    - brF_t B0. try clear B0.
      

      do 15 zstep.
      first [reg16 24 u (fun x : Z => x mod (2 ^ 15 + 1))
            | idtac "S3REG"; match goal with |- ?G => idtac G end; fail 1].
      try (reg16 12 u (fun x : Z => x mod (2 ^ 15 + 1))).
      first [exact (KC HNZ)
            | idtac "S3GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 40 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 34) [C1 sb] -> rng RNG (SFB + 34) 1 ->
    (forall m', munch [(SFB + 34, SFB + 35)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 34) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x10 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA39_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_READ) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA39_RET_READ, SA39_ERR2 in *.
    pose proof (munch_refl [(SFB + 34, SFB + 35)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 3 zstep.
    rn39A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 34) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 288 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 272) [C4 w] ->
    rng RNG (FB + 272) 4 ->
    (forall m', munch [(FB + 272, FB + 276)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 272) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_ERR) x2 x3 x4 x5 x6 x7 x8 x9 x23 (wz (FB + 272)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 (wz (FB + 272)) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz (FB + 272)) x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA39_ERR2, SA39_RET_ERR in *.
    pose proof (munch_refl [(FB + 272, FB + 276)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn39A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 272) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa39_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 288 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 40 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 272) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 34) [C1 sb] ->
    rng RNG (FB + 272) 4 -> rng RNG (SFB + 34) 1 ->
    (forall m', munch [(SFB + 34, SFB + 35)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 34) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_EOF) x2 x3 x4 x5 x6 x7 x8 x9 x23 x11 x12 x13 x14 x15
                                 x16 x17 x18 (wz SFB) x20 x21 x22 x23 x24 (wz e) x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzeof) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 (wz (FB + 272)) x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_ERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA39_RET_ERR, SA39_RET_EOF in *.
    pose proof (munch_refl [(SFB + 34, SFB + 35)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 2 zstep.
     
    replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity).
    do 3 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn39A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 34) _ |- _ => rename H into C1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in C1 | rewrite E8b in C1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "S5GOAL"; match type of C1 with ?T => idtac "C1:" T end; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (v : word) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA39_NFMT) x24 x21 x25 v x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 v x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_EOF) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA39_RET_EOF, SA39_RET_NOTE, SA39_NFMT in *.
     
    do 8 zstep.
    first [exact K | idtac "S6GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_s7 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    - 2 ^ 31 <= r < 2 ^ 31 ->
    (r <= 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (if r <? 0 then 1 else 0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (0 < r ->
       evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_REP) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz SA39_DATA) (wz 0) (wz SA39_SCIO)
                                 (wz r) x15 x16 x17
                                 x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_report) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR KS KC. unfold SA39_RET_NOTE, SA39_RET_REP, SA39_DATA, SA39_SCIO in *.
     
    zstep.
    destruct (Z_lt_ge_dec 0 r) as [P|P].
    - brF_t B0. try clear B0.
       
      do 8 zstep.
      first [exact (KC P) | idtac "S7GOAL"; match goal with |- ?G => idtac G end; fail 1].
    - brF_f B0. try clear B0.
       
      zstep.
      first [apply (sa39_stub _ _ r); [exact RR|]; exact (KS ltac:(lia))
            | idtac "S7STUB"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_s8 : forall (Q : machine_state -> Prop) (RNG : footprint) (r kv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    - 2 ^ 31 <= r < 2 ^ 31 -> 0 <= kv < 2^64 ->
    (kv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (if r <? 0 then 1 else 0)) (wz kv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (kv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA39_RET_KEEP) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz 1) (wz SA39_SCIO) (wz r)
                                 x14 x15 x16 x17
                                 x18 x19 x20 (wz r) (wz kv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_keep) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) (wz kv) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_REP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR KR KS KC. unfold SA39_RET_REP, SA39_RET_KEEP, SA39_SCIO in *.
     
    zstep.
    destruct (Z.eq_dec kv 0) as [KZ|KNZ].
    - subst kv. brF_f B0. try clear B0.
       
      zstep.
      first [apply (sa39_stub _ _ r); [exact RR|]; exact (KS eq_refl)
            | idtac "S8STUB"; match goal with |- ?G => idtac G end; fail 1].
    - brF_t B0. try clear B0.
       
      do 6 zstep.
      first [exact (KC KNZ) | idtac "S8GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa39_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    - 2 ^ 31 <= r < 2 ^ 31 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if r <? 0 then 1 else 0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA39_RET_KEEP) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros RR K. unfold SA39_RET_KEEP in *.
     
    zstep.
    first [apply (sa39_stub _ _ r); [exact RR| exact K]
          | idtac "S9STUB"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA39Walk.
