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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_bounded.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA26_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x26a8)).        
Definition SA26_RET_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0x26c8)).    
Definition SA26_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x26d4)).      
Definition SA26_RET_C1 : Z := (addr! (AddrAS.f_dsl_step + 0x26fc)).       
Definition SA26_RET_C2 : Z := (addr! (AddrAS.f_dsl_step + 0x270c)).       
Definition SA26_RET_C3 : Z := (addr! (AddrAS.f_dsl_step + 0x2720)).       
Definition SA26_RET_C4 : Z := (addr! (AddrAS.f_dsl_step + 0x272c)).       
Definition SA26_RET_C5 : Z := (addr! (AddrAS.f_dsl_step + 0x2740)).       
Definition SA26_RET_C6 : Z := (addr! (AddrAS.f_dsl_step + 0x274c)).       
Definition SA26_RET_C7 : Z := (addr! (AddrAS.f_dsl_step + 0x2760)).       
Definition SA26_RET_C8 : Z := (addr! (AddrAS.f_dsl_step + 0x276c)).       
Definition SA26_RET_C9 : Z := (addr! (AddrAS.f_dsl_step + 0x2780)).       
Definition SA26_RET_C10 : Z := (addr! (AddrAS.f_dsl_step + 0x278c)).      
Definition SA26_RET_C11 : Z := (addr! (AddrAS.f_dsl_step + 0x27a0)).      
Definition SA26_RET_C12 : Z := (addr! (AddrAS.f_dsl_step + 0x27c0)).      
Definition SA26_RET_C13 : Z := (addr! (AddrAS.f_dsl_step + 0x27d8)).      
Definition SA26_RET_C14 : Z := (addr! (AddrAS.f_dsl_step + 0x27e4)).      
Definition SA26_RET_C15 : Z := (addr! (AddrAS.f_dsl_step + 0x27f8)).      
Definition SA26_RET_C16 : Z := (addr! (AddrAS.f_dsl_step + 0x2808)).      
Definition SA26_RET_C17 : Z := (addr! (AddrAS.f_dsl_step + 0x281c)).      
Definition SA26_RET_C18 : Z := (addr! (AddrAS.f_dsl_step + 0x2834)).      
Definition SA26_RET_C19 : Z := (addr! (AddrAS.f_dsl_step + 0x2840)).      
Definition SA26_RET_C20 : Z := (addr! (AddrAS.f_dsl_step + 0x2854)).      
Definition SA26_RET_N1 : Z := (addr! (AddrAS.f_dsl_step + 0x28a8)).       
Definition SA26_RET_N2 : Z := (addr! (AddrAS.f_dsl_step + 0x28c8)).       
Definition SA26_RET_N3 : Z := (addr! (AddrAS.f_dsl_step + 0x28f0)).       
Definition SA26_S8 : Z := AddrAS.d_sc_in + 1044.                           
Definition SA26_FMT1 : Z := AddrAS.d___str__74.    
Definition SA26_FMT2 : Z := AddrAS.d___str__75.    
Definition SA26_FMT3 : Z := AddrAS.d___str__76.    

Lemma sa26_entry_arm : SA26_ENTRY = SA_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.

 
Ltac s8lit26 := unfold SA26_S8 in *;
  let t := eval vm_compute in (AddrAS.d_sc_in + 1044) in change (AddrAS.d_sc_in + 1044) with t in *.

 
Ltac rnf26 m S1 :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"];
    first [lazymatch goal with H : rw_cells psegsAS mx (S1 + 16) _ |- _ => rename H into FR1 end | idtac "noFR"]
  end.

 
Tactic Notation "show26" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
Lemma agree26A_flag : forall a az c cz ac cc cg, 0 <= a -> 0 <= az -> 0 <= c -> 0 <= cz -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  Z.b2z (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg)) <? 1)
  = if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0.
Proof.
  intros a az c cz ac cc cg H1 H2 H3 H4 H5 H6 H7.
  assert (N : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lxor x y) by (intros x y Hx Hy; apply Z.lxor_nonneg; tauto).
  assert (M : forall x y, 0 <= x -> 0 <= y -> 0 <= Z.lor x y) by (intros x y Hx Hy; apply Z.lor_nonneg; tauto).
  remember (Z.lor (Z.lor (Z.lor (Z.lxor a az) (Z.lxor c cz)) (Z.lxor a ac)) (Z.lor (Z.lxor c cc) (Z.lxor c cg))) as X eqn:EX.
  assert (XN : 0 <= X) by (subst X; repeat first [apply M | apply N | assumption]).
  destruct ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool eqn:AG.
  - rewrite !Bool.andb_true_iff in AG. destruct AG as [[[[E1 E2] E3] E4] E5].
    apply Z.eqb_eq in E1, E2, E3, E4, E5. rewrite <- E1, <- E2, <- E3, <- E4, <- E5 in EX.
    rewrite !Z.lxor_nilpotent in EX. cbn in EX. subst X. reflexivity.
  - assert (XNZ : X <> 0).
    { intros X0. rewrite EX in X0.
      apply Z.lor_eq_0_iff in X0. destruct X0 as [X0 Y0].
      apply Z.lor_eq_0_iff in X0. destruct X0 as [X0 E3].
      apply Z.lor_eq_0_iff in X0. destruct X0 as [E1 E2].
      apply Z.lor_eq_0_iff in Y0. destruct Y0 as [E4 E5].
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E1. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E2.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E3. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E4.
      apply (proj1 (Z.lxor_eq_0_iff _ _)) in E5.
      assert (T : (a =? az) = true /\ (c =? cz) = true /\ (a =? ac) = true /\ (c =? cc) = true /\ (c =? cg) = true)
        by (repeat split; apply Z.eqb_eq; assumption).
      destruct T as (T1 & T2 & T3 & T4 & T5). rewrite T1, T2, T3, T4, T5 in AG. discriminate. }
    rewrite (proj2 (Z.ltb_ge X 1)) by lia. reflexivity.
Qed.

Section SA26Walk.
  Context {rc : runConstT}.

   
  Lemma sa26_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA D : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (D = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz D) x12 x13 x14 x15 x16 x17
                                   x18 x19 (wz vA) x21 x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                              FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (D <> 0 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_STAGE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz 8192) (wz 1)
                                   x14 x15 x16 x17 x18 x19 (wz vA) x21 x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_stage_bytes) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG KS KC.
    unfold SA26_ENTRY, SA26_RET_STAGE, SA_DEPI in *.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec D 0) as [DZ|DNZ].
    - subst D. brF_f B0. try clear B0.
       
      zstep. first [exact (KS eq_refl) | show26 "S0NULL"].
    - brF_t B0. try clear B0.
       
      zstep. zstep. zstep. zstep. first [exact (KC DNZ) | show26 "S0LIVE"].
  Qed.

   
  Lemma sa26_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA n : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_dsl_u16) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz n) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_STAGE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA26_RET_STAGE, SA26_RET_U16 in *.
     
    zstep. zstep. zstep. first [exact K | show26 "S1"].
  Qed.

   
  Lemma sa26_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (n u : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n <= 8192 -> 0 <= u < 65536 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C1) x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) (wz (u mod (n + 1))) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_adler32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz u) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR UR K. unfold SA26_RET_U16, SA26_RET_C1 in *.
     
    zstep. zstep. zstep. brF_t B0. try clear B0.
     
    zstep. zstep.
    first [rewrite (H_bounded.v_remuw_small u (n + 1)) by lia | show26 "S2REM"].
     
    zstep. zstep. zstep. zstep. first [exact K | show26 "S2"].
  Qed.

   
  Lemma sa26_c2 : forall (Q : machine_state -> Prop) (RNG : footprint) (n D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= n <= 8192 -> 0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C2) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz n) x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 (wz n) (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_adler32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros NR DR MI SC RIMG K. unfold SA26_RET_C1, SA26_RET_C2 in *. s8lit26.
     
    zstep. zstep.
    try replace (bv_swrap 32 (n + 0)) with n by (rewrite Z.add_0_r, swrap32_id by lia; reflexivity).
    try replace (bv_swrap 32 n) with n by (rewrite swrap32_id by lia; reflexivity).
    zstep. zstep. first [exact K | show26 "C2"].
  Qed.

   
   
  Lemma sa26_c3 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 (wz r); C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C3) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_adler32_z) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C2, SA26_RET_C3 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C3"].
  Qed.

   
  Lemma sa26_c4 : forall (Q : machine_state -> Prop) (RNG : footprint) (n D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C4) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz n) x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_adler32_z) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG K. unfold SA26_RET_C3, SA26_RET_C4 in *. s8lit26.
     
    zstep. zstep. zstep. first [exact K | show26 "C4"].
  Qed.

   
  Lemma sa26_c5 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 (wz r); C8 w56; C8 w64; C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C5) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_crc32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C4) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C4, SA26_RET_C5 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C5"].
  Qed.

   
  Lemma sa26_c6 : forall (Q : machine_state -> Prop) (RNG : footprint) (n D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C6) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz n) x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 (wz n) (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 (wz n) (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C5) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG K. unfold SA26_RET_C5, SA26_RET_C6 in *. s8lit26.
     
    zstep. zstep. zstep. first [exact K | show26 "C6"].
  Qed.

   
  Lemma sa26_c7 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 (wz r); C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C7) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_crc32_z) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C6) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C6, SA26_RET_C7 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C7"].
  Qed.

   
  Lemma sa26_c8 : forall (Q : machine_state -> Prop) (RNG : footprint) (n D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C8) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz n) x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32_z) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) x22 x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C7) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG K. unfold SA26_RET_C7, SA26_RET_C8 in *. s8lit26.
     
    zstep. zstep. zstep. first [exact K | show26 "C8"].
  Qed.

   
  Lemma sa26_c9 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 (wz r); C8 w64; C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C9) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_adler32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C8) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C8, SA26_RET_C9 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C9"].
  Qed.

   
  Lemma sa26_c10 : forall (Q : machine_state -> Prop) (RNG : footprint) (cut D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C10) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz cut) x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz cut) x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_adler32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz cut) x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C9) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG K. unfold SA26_RET_C9, SA26_RET_C10 in *. s8lit26.
     
    zstep. zstep. zstep. first [exact K | show26 "C10"].
  Qed.

   
  Lemma sa26_c11 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 (wz r)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C11) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_adler32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C10) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C10, SA26_RET_C11 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C11"].
  Qed.

   
  Lemma sa26_c12 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 n cut D r : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32) (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 ->
    0 <= cut <= n -> n <= 8192 -> 0 <= D -> D + n < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 (wz cut); C8 (wz n); C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C12) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) (wz (D + cut)) (wz (n - cut))
                                   x13 x14 x15 x16 x17 x18 x19 x20 (wz n) (wz cut) (wz (n - cut)) (wz SA26_S8) x25 x26
                                   (wz (n - cut)) x28 x29 x30 x31)
                              FR (wz AddrAS.f_adler32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz n) (wz cut) x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C11) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA CR NR DR DNR MI SC RIMG FW RF K. unfold SA26_RET_C11, SA26_RET_C12 in *. s8lit26.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    try replace (n + - cut) with (n - cut) by lia.
    try replace (bv_swrap 32 (n - cut)) with (n - cut) by (rewrite swrap32_id by lia; reflexivity).
     
    do 3 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C12"].
  Qed.

   
  Lemma sa26_c13 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> 0 <= r < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 (wz r); C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C13) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                   x18 x19 x20 x21 x22 x23 x24 x25 (wz r) x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_crc32) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C12) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA RR MI FW RF K. unfold SA26_RET_C12, SA26_RET_C13 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 6 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C13"].
  Qed.

   
  Lemma sa26_c14 : forall (Q : machine_state -> Prop) (RNG : footprint) (cut D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= D < 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C14) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz D) (wz cut) x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz cut) x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz cut) x23 (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C13) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros DR MI SC RIMG K. unfold SA26_RET_C13, SA26_RET_C14 in *. s8lit26.
     
    zstep. zstep. zstep. first [exact K | show26 "C14"].
  Qed.

   
  Lemma sa26_c15 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C15) x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) (wz 0) (wz 0) x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 (wz r) x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C14) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA26_RET_C14, SA26_RET_C15 in *.
     
    do 5 zstep. first [exact K | show26 "C15"].
  Qed.

   
  Lemma sa26_c16 : forall (Q : machine_state -> Prop) (RNG : footprint) (n cut D r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= cut <= n -> n <= 8192 -> 0 <= D -> D + n < 2^64 -> mem_inv psegsAS m ->
    rw_cells psegsAS m AddrAS.d_sc_in [C8 (wz D)] -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C16) x2 x3 x4 x5 x6 x7 x8 x9 (wz r) (wz (D + cut)) (wz (n - cut)) x13 x14 x15
                                x16 x17 x18 x19 x20 x21 (wz cut) (wz (n - cut)) (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz cut) (wz (n - cut)) (wz SA26_S8) x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C15) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros CR NR DR DNR MI SC RIMG K. unfold SA26_RET_C15, SA26_RET_C16 in *. s8lit26.
     
    zstep. zstep. zstep. zstep. first [exact K | show26 "C16"].
  Qed.

   
  Lemma sa26_c17 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r a1v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 (wz a1v)] ->
    rng RNG (S1 + 16) 72 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C17) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz a1v) x26 x27 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 (wz r) x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_adler32_combine) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA MI FW RF K. unfold SA26_RET_C16, SA26_RET_C17 in *.
     
    do 5 zstep. first [exact K | show26 "C17"].
  Qed.

   
  Lemma sa26_c18 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (w16 w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    (forall m', munch [(S1 + 16, S1 + 88)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 16) [C8 x25; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C18) x2 x3 x4 x5 x6 x7 x8 (wz S1) x25 x23 x27 x13 x14 x15 x16 x17
                                   x18 x19 x20 (wz r) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (wz AddrAS.f_crc32_combine) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C17) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA MI FW RF K. unfold SA26_RET_C17, SA26_RET_C18 in *.
    pose proof (munch_refl [(S1 + 16, S1 + 88)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 6 zstep.
    rnf26 m S1.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact FR1] | show26 "C18"].
  Qed.

   
  Lemma sa26_c19 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C19) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 (wz r) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32_combine_gen) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C18) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA26_RET_C18, SA26_RET_C19 in *.
     
    do 3 zstep. first [exact K | show26 "C19"].
  Qed.

   
  Lemma sa26_c20 : forall (Q : machine_state -> Prop) (RNG : footprint) (r : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_C20) x2 x3 x4 x5 x6 x7 x8 x9 x25 x23 (wz r) x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz r) x28 x29 x30 x31)
                           FR (wz AddrAS.f_crc32_combine_op) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C19) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA26_RET_C19, SA26_RET_C20 in *.
     
    do 5 zstep. first [exact K | show26 "C20"].
  Qed.

   
  Lemma sa26_n1 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA n cut a az c cz ac cc cg : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32) (w16 w40 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    0 <= a < 2^64 -> 0 <= az < 2^64 -> 0 <= c < 2^64 -> 0 <= cz < 2^64 -> 0 <= ac < 2^64 -> 0 <= cc < 2^64 ->
    0 <= cg < 2^64 ->
    rw_cells psegsAS m (S1 + 16)
      [C8 w16; C8 (wz cut); C8 (wz n); C8 w40; C8 (wz az); C8 (wz cz); C8 (wz c); C8 (wz a); C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_N1) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz SA26_FMT1)
                                (wz n) (wz cut) (wz a) (wz c)
                                (wz (if ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool then 1 else 0))
                                x17 x18 x19 (wz vA) (wz ac) (wz cc) x23 (wz az) (wz cg) (wz cz) x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz cg) x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) (wz ac) (wz cc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_C20) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA MI AR AZR CR CZR ACR CCR CGR FW RF K.
    unfold SA26_RET_C20, SA26_RET_N1, SA26_FMT1 in *.
    

    do 15 zstep.
    first [rewrite (agree26A_flag a az c cz ac cc cg) by lia | show26 "N1FLAG"].
     
    do 6 zstep. first [exact K | show26 "N1"].
  Qed.

   
  Lemma sa26_n2 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA a1v a2v : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32) (w16 w24 w32 w48 w56 w64 w72 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 w16; C8 w24; C8 w32; C8 (wz a2v); C8 w48; C8 w56; C8 w64; C8 w72; C8 (wz a1v)] ->
    rng RNG (S1 + 16) 72 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_N2) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz SA26_FMT2) x24 (wz a1v) (wz a2v)
                                x21 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_N1) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA MI FW RF K. unfold SA26_RET_N1, SA26_RET_N2, SA26_FMT2 in *.
     
    do 8 zstep. first [exact K | show26 "N2"].
  Qed.

   
  Lemma sa26_n3 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA c1v : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32) (w24 w32 w40 w48 w56 w64 w72 w80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^47 -> S1 mod 8 = 0 -> mem_inv psegsAS m ->
    rw_cells psegsAS m (S1 + 16) [C8 (wz c1v); C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80] ->
    rng RNG (S1 + 16) 72 ->
    evtF psegsAS RNG Q (MS (mkR (wz SA26_RET_N3) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz SA26_FMT3) x26 (wz c1v) x23
                                x22 x27 x25 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz AddrAS.f_dsl_note) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_N2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 SH SA MI FW RF K. unfold SA26_RET_N2, SA26_RET_N3, SA26_FMT3 in *.
    

    do 10 zstep. first [exact K | show26 "N3"].
  Qed.

   
  Lemma sa26_t : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           FR (wz SA26_RET_N3) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA26_RET_N3, SA_DEPI in *.
     
    do 2 zstep. first [exact K | show26 "T"].
  Qed.
End SA26Walk.
