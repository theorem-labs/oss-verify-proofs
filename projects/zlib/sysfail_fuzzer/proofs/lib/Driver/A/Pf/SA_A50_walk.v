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

 
 
 
Definition SA50_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x370)).        
Definition SA50_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x384)).     
Definition SA50_U8B : Z := (addr! (AddrAS.f_dsl_step + 0x2ab4)).         
Definition SA50_RET_U16 : Z := (addr! (AddrAS.f_dsl_step + 0x2b40)).     
Definition SA50_IDX : Z := (addr! (AddrAS.f_dsl_step + 0x2b48)).         
Definition SA50_CALL : Z := (addr! (AddrAS.f_dsl_step + 0x49d4)).        
Definition SA50_NEG : Z := (addr! (AddrAS.f_dsl_step + 0x49d0)).         
Definition SA50_MIN : Z := (addr! (AddrAS.f_dsl_step + 0x2b9c)).         
Definition SA50_TELLC : Z := (addr! (AddrAS.f_dsl_step + 0x49ac)).       
Definition SA50_RET_TELL : Z := (addr! (AddrAS.f_dsl_step + 0x49bc)).    
Definition SA50_X16 : Z := (addr! (AddrAS.f_dsl_step + 0x49a4)).         
Definition SA50_NX16 : Z := (addr! (AddrAS.f_dsl_step + 0x49cc)).        
Definition SA50_RET_SEEK : Z := (addr! (AddrAS.f_dsl_step + 0x49e4)).    
Definition SA50_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x49f0)).        
Definition SA50_RET_ERR : Z := (addr! (AddrAS.f_dsl_step + 0x4a00)).     
Definition SA50_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x4a28)).    
Definition SA50_JT : Z := AddrAS.a_dsl_step_8.                           
Definition SA50_NFMT : Z := AddrAS.d___str__114.                         
Definition SA50_N_OFF : Z := 112.     
Definition SA50_E_OFF : Z := 96.      
Definition SA50_E_SH : Z := 12.       

Lemma sa50_entry_arm : SA50_ENTRY = SA_ARM_ENTRY 50.
Proof. vm_compute. reflexivity. Qed.
Lemma sa50_jt_seek : SA50_JT = SA_SEEK_TABLE.
Proof. reflexivity. Qed.

 
Definition JT50A : list byte :=
  Eval vm_compute in
    map (fun i => match seg_rom psegsAS (wa (AddrAS.a_dsl_step_8 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
        (seq 0 20).
Lemma jt50A_bytes : forall m, mem_inv psegsAS m -> bytes_at psegsAS m AddrAS.a_dsl_step_8 JT50A.
Proof.
  intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
  apply ro_bytes_b_sound. vm_compute. reflexivity.
Qed.
Lemma jt50A_read : forall m (k : Z), mem_inv psegsAS m -> 0 <= k < 5 ->
  ov_read_bytes psegsAS m (wa (AddrAS.a_dsl_step_8 + 4 * k)) 4 = Some (firstn 4 (skipn (Z.to_nat (4 * k)) JT50A)).
Proof.
  intros m k MI Hk.
  pose proof (bytes_at_ov_read psegsAS m AddrAS.a_dsl_step_8 JT50A (Z.to_nat (4 * k)) 4 (jt50A_bytes m MI)) as R.
  rewrite Z2Nat.id in R by lia. apply R. cbn [length JT50A]. lia.
Qed.



Definition sa50_os (c6 fl : Z) : Z := if (fl =? 1) && (4 <=? c6) then c6 - 4 else c6.

Lemma sa50_os_range : forall c6 fl, 0 <= c6 < 6 -> 0 <= sa50_os c6 fl <= 5.
Proof.
  intros c6 fl R. unfold sa50_os.
  destruct ((fl =? 1) && (4 <=? c6)) eqn:E; [apply andb_prop in E as [_ E]; apply Z.leb_le in E|]; lia.
Qed.

 
Lemma sa50_srl63_sign : forall v, -2^63 <= v < 2^63 -> Z.shiftr (v mod 2^64) 63 = (if v <? 0 then 1 else 0).
Proof.
  intros v R. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec v 0).
  - rewrite <- (Z.mod_add v 1 (2^64)) by lia. rewrite Z.mod_small by lia.
    replace (v + 1 * 2^64) with (1 * 2^63 + (v + 2^63)) by lia.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small (v + 2^63)) by lia. reflexivity.
  - rewrite Z.mod_small by lia. apply Z.div_small. lia.
Qed.

 
Ltac rn50A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
Ltac eqm50 :=
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; try change (Z.of_N 64) with 64;
  rewrite ?Z.shiftl_mul_pow2 by lia; Z.div_mod_to_equations; lia.

 
Ltac wz_to x T tac :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with context [x] => idtac end;
    first [ constr_eq e T | rewrite (Z_to_bv_eqm e T) by tac ]
  end.
 
Ltac wz_lit_to T :=
  match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
    rewrite (Z_to_bv_eqm e T) by (vm_compute; reflexivity)
  end.

 
Ltac lit50 :=
  repeat match goal with |- context [Z_to_bv 64 ?e] =>
    lazymatch e with
    | context [Z.land] => idtac | context [Z.b2z] => idtac | context [Z.lxor] => idtac | context [Z.lor] => idtac
    | context [Z.modulo] => idtac | context [Z.ltb] => idtac | context [Z.mul] => idtac | context [Z.sub] => idtac
    | context [Z.opp] => idtac | context [bv_swrap] => idtac | context [bv_wrap] => idtac
    end;
    let v := eval vm_compute in e in
    lazymatch v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
    change e with v
  end.

 
Tactic Notation "dbg50" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section SA50WalkA.
  Context {rc : runConstT}.

   
  Lemma sa50_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 vA : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 224 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 w] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_HGET) x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz vA) (wz 5) (wz (S1 + 112)) x13 x14 x15
                                 x16 x17 x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_hget) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_ENTRY) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros A0 A1 A8 MI C RS K. unfold SA50_ENTRY, SA50_RET_HGET in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 5 zstep.
    repeat rewrite Z.add_0_r.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (S1 + 112) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg50 "S0GOAL"; fail 1].
  Qed.

   
  Lemma sa50_s4 : forall (Q : machine_state -> Prop) (RNG : footprint) (pv : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= pv < 2^64 ->
    (pv = 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA_DEPI) fc None m (seg_rom psegsAS))) ->
    (pv <> 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA50_IDX) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz pv) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_RET_U16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros PVR KS KC. unfold SA50_RET_U16, SA50_IDX, SA_DEPI in *.
     
    zstep.
    destruct (Z.eq_dec pv 0) as [PZ|PNZ].
    - subst pv. brF_f B0. try clear B0.
       
      zstep. zstep. zstep.
      first [exact (KS eq_refl) | dbg50 "S4GOAL"; fail 1].
    - brF_t B0. try clear B0.
      first [exact (KC PNZ) | dbg50 "S4BGOAL"; fail 1].
  Qed.

   
  Lemma sa50_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_SEEK) x2 x3 x4 x5 x6 x7 x8 x9 x21 x23 x22 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz AddrAS.f_gzseek) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_CALL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA50_CALL, SA50_RET_SEEK in *.
     
    do 4 zstep.
    first [exact K | dbg50 "S6GOAL"; fail 1].
  Qed.
End SA50WalkA.

Section SA50WalkB.
  Context {rc : runConstT}.

   

   
  Lemma sa50_o1 : forall (Q : machine_state -> Prop) (RNG : footprint) (mg : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz (- mg)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_CALL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz mg) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_NEG) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA50_NEG, SA50_CALL in *.
     
    zstep.
    first [wz_to mg (- mg) ltac:(eqm50) | dbg50 "O1PRE"; fail 1].
    first [exact K | dbg50 "O1GOAL"; fail 1].
  Qed.

   
  Lemma sa50_o2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz (- 2^63)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_CALL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_MIN) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA50_MIN, SA50_CALL in *.
     
    zstep. zstep. zstep.
    first [wz_lit_to (- 2^63) | dbg50 "O2PRE"; fail 1].
    first [exact K | dbg50 "O2GOAL"; fail 1].
  Qed.

   
  Lemma sa50_o3 : forall (Q : machine_state -> Prop) (RNG : footprint) (wh : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= wh < 4 ->
    (wh <> 1 -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz wh) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA50_CALL) fc None m (seg_rom psegsAS))) ->
    (wh = 1 ->
       evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 x21 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 (wz wh) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gztell) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 (wz wh) x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_TELLC) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros WR KN KT. unfold SA50_TELLC, SA50_CALL, SA50_RET_TELL in *.
     
    zstep. zstep.
    destruct (Z.eq_dec wh 1) as [W1|W1].
    - subst wh. brF_f B0. try clear B0.
       
      zstep. zstep.
      first [exact (KT eq_refl) | dbg50 "O3GOAL"; fail 1].
    - brF_t B0. try clear B0.
      first [exact (KN W1 _) | dbg50 "O3BGOAL"; fail 1].
  Qed.

  

  Lemma sa50_o3b : forall (Q : machine_state -> Prop) (RNG : footprint) (t : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^63 <= t < 2^63 ->
    (t <= 0 ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz t) x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA50_CALL) fc None m (seg_rom psegsAS))) ->
    (0 < t -> forall y10 : word,
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 (wz (2^63 - 1)) x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA50_CALL) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz t) x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_RET_TELL) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros TR KL KG. unfold SA50_RET_TELL, SA50_CALL in *.
     
    zstep.
    destruct (Z_le_gt_dec t 0) as [TL|TG].
    - brF_t B0. try clear B0.
      first [exact (KL TL) | dbg50 "O3BLGOAL"; fail 1].
    - brF_f B0. try clear B0.
       
      zstep. zstep. zstep.
      first [wz_lit_to (2^63 - 1) | dbg50 "O3BPRE"; fail 1].
      first [exact (KG ltac:(lia) _) | dbg50 "O3BGGOAL"; fail 1].
  Qed.

   
  Lemma sa50_o4 : forall (Q : machine_state -> Prop) (RNG : footprint) (mg : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= mg < 65536 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz (16 * mg)) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_CALL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz mg) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_X16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MG K. unfold SA50_X16, SA50_CALL in *.
     
    zstep. zstep.
    rewrite ?(unsigned_lit mg) by lia.
    first [wz_to mg (16 * mg) ltac:(eqm50) | dbg50 "O4PRE"; fail 1].
    first [exact K | dbg50 "O4GOAL"; fail 1].
  Qed.

   
  Lemma sa50_o5 : forall (Q : machine_state -> Prop) (RNG : footprint) (mg : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= mg < 65536 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz (- (16 * mg))) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_CALL) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz mg) x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_NX16) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros MG K. unfold SA50_NX16, SA50_CALL in *.
     
    zstep. zstep.
    rewrite ?(unsigned_lit mg) by lia.
    first [wz_to mg (- (16 * mg)) ltac:(eqm50) | dbg50 "O5PRE"; fail 1].
    first [exact K | dbg50 "O5GOAL"; fail 1].
  Qed.

   
  Lemma sa50_s9 : forall (Q : machine_state -> Prop) (RNG : footprint) (v : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
    -2^63 <= v < 2^63 ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if v <? 0 then 1 else 0)) x22 x23 x24 (wz v) x26 x27 x28 x29 x30 x31)
                         FR (wz SA_DEPI) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 (wz v) x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_RET_NOTE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VR K. unfold SA50_RET_NOTE, SA_DEPI in *.
     
    zstep.
    first [ rewrite (sa50_srl63_sign v VR)
          | match goal with |- context [Z.shiftr ?t 63] =>
              replace (Z.shiftr t 63) with (if v <? 0 then 1 else 0)
                by (rewrite <- (sa50_srl63_sign v VR); f_equal;
                    first [ reflexivity
                          | rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; reflexivity
                          | change 18446744073709551616 with (2^64); reflexivity
                          | change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; reflexivity ])
            end
          | dbg50 "S9PRE"; fail 1 ].
     
    zstep.
    first [exact K | dbg50 "S9GOAL"; fail 1].
  Qed.
End SA50WalkB.

Section SA50WalkC.
  Context {rc : runConstT}.

  

  Lemma sa50_s1 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y10 y14 y15 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                                 (wz (mv_frame_end v)) y14 y15 x16 x17
                                 x18 x19 (wz vA) x10 (wz (u8_val v P mod 4)) x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA50_U8B) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA50_RET_HGET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA50_RET_HGET, SA50_U8B in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
     
    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_t K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
         
        do 3 zstep.
        first [modk_mask b BR 4 3 | dbg50 "S1MASK"; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S1GOAL"; fail 1].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 3 zstep.
        first [modk_mask b BR 4 3 | dbg50 "S1BMASK"; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S1BGOAL"; fail 1].
    - brF_f K2. clear K2.
       
      zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 4) with 0 in K.
      unfold id in ESV. subst SV.
      first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S1CGOAL"; fail 1].
  Qed.
End SA50WalkC.

Section SA50WalkD.
  Context {rc : runConstT}.

  

  Lemma sa50_s2 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
    shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (forall (m' : mem) (y11 y12 y13 : word),
       VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
       shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
       munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
       evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_U16) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) y11 y12 y13 x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x22 x23 (wz (u8_val v P mod 6)) x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_u16) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (vA + 16)) (wz (Z.shiftr vA 3 + SHB + 2))
                              (wz (mv_frame_end v)) x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA50_U8B) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K. unfold SA50_U8B, SA50_RET_U16 in *.
    u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
     
    shz_rd SZV' 2. zstep. zstep. brlit.
    pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    vat_open V.
     
    zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - brF_f K2. clear K2.
      assert (EPC1 : u8_pc v = mv_pc v + 1)
        by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
       
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
       
      zstep. zstep. zstep. zstep. zstep. zstep.
      u8_opnd v r LAST EPB SZU NB NBR SPB.
       
      zstep.
      assert (EU : u8_val v P = zbyte_at P (mv_pc v))
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite EU, EPC1 in K.
      destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
      rewrite ZB in K. unfold id in ESV. subst SV.
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + subst ks. zstep. brlit.
        

        do 12 zstep.
        first [modk_any b BR 6 | dbg50 "S2MOD"; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S2GOAL"; fail 1].
      + assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
         
        zstep. brF_f K3. clear K3.
        zstep. zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        brlit. zstep.
        do 12 zstep.
        first [modk_any b BR 6 | dbg50 "S2BMOD"; fail 1].
        first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S2BGOAL"; fail 1].
    - brF_t K2. clear K2.
       
      zstep. zstep. zstep.
      assert (EU : u8_val v P = 0)
        by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
      assert (EPC : set_pc v (u8_pc v) = v).
      { unfold u8_pc. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia).
        destruct v; reflexivity. }
      rewrite EU, EPC in K. change (0 mod 6) with 0 in K.
      unfold id in ESV. subst SV.
      first [u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU | dbg50 "S2CGOAL"; fail 1].
  Qed.
End SA50WalkD.

 
Ltac os_done50 K :=
  eapply K;
  first [ left; split; reflexivity
        | right; left; split; reflexivity
        | right; right; left; split; reflexivity
        | right; right; right; left; split; reflexivity
        | right; right; right; right; left; split; reflexivity
        | right; right; right; right; right; split; reflexivity ].

Section SA50WalkE.
  Context {rc : runConstT}.

  

  Lemma sa50_s5 : forall (Q : machine_state -> Prop) (RNG : footprint) (S1 FB c6 mg n pv : Z) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= c6 < 6 -> 0 <= mg < 65536 -> 0 <= n < 2^64 -> 0 <= S1 -> S1 + 224 <= 2^64 -> S1 mod 8 = 0 -> 0 <= FB < 2^47 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (S1 + 112) [C8 (wz n)] -> rng RNG (S1 + 112) 8 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall (pc : Z) (y10 y11 : word),
       (sa50_os c6 (if n =? 2 then 1 else 0) = 0 /\ pc = SA50_CALL
        \/ sa50_os c6 (if n =? 2 then 1 else 0) = 1 /\ pc = SA50_NEG
        \/ sa50_os c6 (if n =? 2 then 1 else 0) = 2 /\ pc = SA50_MIN
        \/ sa50_os c6 (if n =? 2 then 1 else 0) = 3 /\ pc = SA50_TELLC
        \/ sa50_os c6 (if n =? 2 then 1 else 0) = 4 /\ pc = SA50_X16
        \/ sa50_os c6 (if n =? 2 then 1 else 0) = 5 /\ pc = SA50_NX16) ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) y10 y11 x12 x13 x14 x15 x16 x17
                                 (wz FB) x19 x20 (wz pv) x22 (wz mg) (wz (FB + 96)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz pc) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) (wz mg) x11 x12 x13 x14 x15 x16 x17
                              (wz FB) x19 x20 (wz pv) x22 x23 (wz c6) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_IDX) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros C6 MG NR A0 A1 A8 FB0 MI CQ RS RIMG K.
    unfold SA50_IDX in *.
    

    do 12 zstep.
    rewrite ?(unsigned_lit c6), ?(unsigned_lit mg), ?(unsigned_lit n) by lia.
     
    first [ match goal with |- context [Z.b2z ?c] =>
              lazymatch c with context [n] => set (fl := Z.b2z c) in * end end
          | dbg50 "S5FLFORM"; fail 1 ].
    assert (FL : fl = if n =? 2 then 1 else 0).
    { unfold fl. destruct (Z.eqb_spec n 2) as [->|NE]; [vm_compute; reflexivity|].
      first [ rewrite (proj2 (Z.ltb_ge _ _)); [reflexivity|]; Z.div_mod_to_equations; lia
            | match goal with |- Z.b2z ?c = 0 =>
                let E := fresh "E" in
                destruct c eqn:E; [exfalso; zify_cond E; Z.div_mod_to_equations; lia| reflexivity] end
            | dbg50 "S5FLPROOF"; fail 1 ]. }
    assert (FL01 : fl = 0 \/ fl = 1) by (rewrite FL; destruct (n =? 2); [right|left]; reflexivity).
    clearbody fl. rewrite <- FL in K. clear FL.
    assert (CC : c6 = 0 \/ c6 = 1 \/ c6 = 2 \/ c6 = 3 \/ c6 = 4 \/ c6 = 5) by lia.
    unfold SA50_CALL, SA50_NEG, SA50_MIN, SA50_TELLC, SA50_X16, SA50_NX16 in K.
    pose proof (jt50A_read m 0 MI ltac:(lia)) as RD0. vm_compute in RD0.
    pose proof (jt50A_read m 1 MI ltac:(lia)) as RD1. vm_compute in RD1.
    pose proof (jt50A_read m 2 MI ltac:(lia)) as RD2. vm_compute in RD2.
    pose proof (jt50A_read m 3 MI ltac:(lia)) as RD3. vm_compute in RD3.
    pose proof (jt50A_read m 4 MI ltac:(lia)) as RD4. vm_compute in RD4.
    destruct FL01 as [F0|F1]; subst fl;
      destruct CC as [E|[E|[E|[E|[E|E]]]]]; subst c6.
    

    all: lit50.
    all: zstep.
    all: first [ (let B := fresh "B" in brF_t B; try clear B); do 7 zstep; os_done50 K
               | (let B := fresh "B" in brF_f B; try clear B); zstep; os_done50 K
               | dbg50 "S5CASE"; fail 1 ].
  Qed.
End SA50WalkE.

Section SA50WalkF.
  Context {rc : runConstT}.

   
  Lemma sa50_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAS m -> rw_cells psegsAS m (SFB + 12) [C1 sb] -> rng RNG (SFB + 12) 1 ->
    (forall m', munch [(SFB + 12, SFB + 13)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 12) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x24 x10 x26 x27 x28 x29 x30 x31)
                            FR (wz SA50_ERR2) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_RET_SEEK) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA50_RET_SEEK, SA50_ERR2 in *.
    pose proof (munch_refl [(SFB + 12, SFB + 13)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 3 zstep.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 12) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg50 "ERR1GOAL"; fail 1].
  Qed.

   
  Lemma sa50_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAS m -> rw_cells psegsAS m (FB + 96) [C4 w] ->
    rng RNG (FB + 96) 4 ->
    (forall m', munch [(FB + 96, FB + 100)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (FB + 96) [C4 (wz 0)] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_ERR) x2 x3 x4 x5 x6 x7 x8 x9 x21 (wz (FB + 96)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 (wz (FB + 96)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_gzerror) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz (FB + 96)) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_ERR2) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA50_ERR2, SA50_RET_ERR in *.
    pose proof (munch_refl [(FB + 96, FB + 100)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
     
    do 4 zstep.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (FB + 96) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg50 "ERR2GOAL"; fail 1].
  Qed.

  

  Lemma sa50_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (FB + 96) [C4 (wz e)] -> rw_cells psegsAS m (SFB + 12) [C1 sb] ->
    rng RNG (FB + 96) 4 -> rng RNG (SFB + 12) 1 ->
    (forall m', munch [(SFB + 12, SFB + 13)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (SFB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAS RNG Q (MS (mkR (wz SA50_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA50_NFMT) x22 x23 x25 (wz e)
                                 x16 x17 x18 (wz SFB) (wz vA) x21 x22 x23 (wz (FB + 96)) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAS.f_dsl_note) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) (wz vA) x21 x22 x23 (wz (FB + 96)) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA50_RET_ERR) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA50_RET_ERR, SA50_RET_NOTE, SA50_NFMT in *.
    pose proof (munch_refl [(SFB + 12, SFB + 13)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    

    do 2 zstep.
     
    first [ replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac ].
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (SFB + 12) _ |- _ => rename H into CN end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CN | rewrite E8b in CN | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | idtac "NOTEGOAL"; match type of CN with ?T => idtac "CN:" T end; dbg50 "NOTEGOAL2"; fail 1].
  Qed.
End SA50WalkF.
