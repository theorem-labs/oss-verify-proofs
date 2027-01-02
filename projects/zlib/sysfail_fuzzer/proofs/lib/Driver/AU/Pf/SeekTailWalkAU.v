(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
Definition SA50_CALL := (addr! (AddrAUS.f_dsl_step + 0x39dc)).
Definition SA50_NEG := (addr! (AddrAUS.f_dsl_step + 0x39d8)).
Definition SA50_MIN := (addr! (AddrAUS.f_dsl_step + 0x424)).
Definition SA50_TELLC := (addr! (AddrAUS.f_dsl_step + 0x39b4)).
Definition SA50_RET_TELL := (addr! (AddrAUS.f_dsl_step + 0x39c4)).
Definition SA50_X16 := (addr! (AddrAUS.f_dsl_step + 0x39ac)).
Definition SA50_NX16 := (addr! (AddrAUS.f_dsl_step + 0x39d4)).
Definition SA50_RET_SEEK := (addr! (AddrAUS.f_dsl_step + 0x39ec)).
Definition SA50_ERR2 := (addr! (AddrAUS.f_dsl_step + 0x39f8)).
Definition SA50_RET_ERR := (addr! (AddrAUS.f_dsl_step + 0x3a08)).
Definition SA50_RET_NOTE := (addr! (AddrAUS.f_dsl_step + 0x3a30)).
Definition SA50_NFMT := AddrAUS.d___str__115.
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
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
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

Section SA50WalkA. Context {rc : runConstT}.
  Lemma sa50_s6 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA50_RET_SEEK) x2 x3 x4 x5 x6 x7 x8 x9 x21 x23 x22 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz AddrAUS.f_gzseek) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS)).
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
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz (- mg)) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz mg) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_NEG) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA50_NEG, SA50_CALL in *.
    
    zstep.
    first [wz_to mg (- mg) ltac:(eqm50) | dbg50 "O1PRE"; fail 1].
    first [exact K | dbg50 "O1GOAL"; fail 1].
  Qed.

  
  Lemma sa50_o2 : forall (Q : machine_state -> Prop) (RNG : footprint) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz (- 2^63)) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_MIN) fc None m (seg_rom psegsAUS)).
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
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 (wz wh) x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS))) ->
    (wh = 1 ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA50_RET_TELL) x2 x3 x4 x5 x6 x7 x8 x9 x21 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 (wz wh) x25 x26 x20 x28 x29 x30 x31)FR (wz AddrAUS.f_gztell) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 (wz wh) x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_TELLC) fc None m (seg_rom psegsAUS)).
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
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz t) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS))) ->
    (0 < t -> forall y10 : word,
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz (2^63 - 1)) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz t) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_RET_TELL) fc None m (seg_rom psegsAUS)).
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
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz (16 * mg)) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz mg) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_X16) fc None m (seg_rom psegsAUS)).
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
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz (- (16 * mg))) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_CALL) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 (wz mg) x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_NX16) fc None m (seg_rom psegsAUS)).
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
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 (wz (if v <? 0 then 1 else 0)) x23 x24 x22 (wz v) x26 x20 x28 x29 x30 x31)FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 x24 x22 (wz v) x26 x20 x28 x29 x30 x31)FR (wz SA50_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros VR K. unfold SA50_RET_NOTE, SAU_DEPI in *.
    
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

Section SA50WalkF.
  Context {rc : runConstT}.

  
  Lemma sa50_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 12) [C1 sb] -> rng RNG (SFB + 12) 1 ->
    (forall m', munch [(SFB + 12, SFB + 13)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 12) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB) x27 x21 x23 x24 x22 x10 x26 x20 x28 x29 x30 x31)FR (wz SA50_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB) x27 x21 x23 x24 x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_RET_SEEK) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA50_RET_SEEK, SA50_ERR2 in *.
    pose proof (munch_refl [(SFB + 12, SFB + 13)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    
    do 3 zstep.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 12) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg50 "ERR1GOAL"; fail 1].
  Qed.

  
  Lemma sa50_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 96) [C4 w] ->
    rng RNG (FB + 96) 4 ->
    (forall m', munch [(FB + 96, FB + 100)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 96) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA50_RET_ERR) x2 x3 x4 x5 x6 x7 x8 x9 x21 (wz (FB + 96)) x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 (wz (FB + 96)) x22 x25 x26 x20 x28 x29 x30 x31)FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x21 x23 (wz (FB + 96)) x22 x25 x26 x20 x28 x29 x30 x31)FR (wz SA50_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA50_ERR2, SA50_RET_ERR in *.
    pose proof (munch_refl [(FB + 96, FB + 100)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    
    do 4 zstep.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 96) _ |- _ => rename H into CN end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | dbg50 "ERR2GOAL"; fail 1].
  Qed.

  
  Lemma sa50_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 96) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 12) [C1 sb] ->
    rng RNG (FB + 96) 4 -> rng RNG (SFB + 12) 1 ->
    (forall m', munch [(SFB + 12, SFB + 13)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 12) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA50_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA50_NFMT) x22 x23 x25 (wz e) x16 x17 x18 (wz SFB) x27 x21 x23 (wz (FB + 96)) x22 x25 x26 (wz vA) x28 x29 x30 x31)FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz SFB) x27 x21 x23 (wz (FB + 96)) x22 x25 x26 (wz vA) x28 x29 x30 x31)FR (wz SA50_RET_ERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA50_RET_ERR, SA50_RET_NOTE, SA50_NFMT in *.
    pose proof (munch_refl [(SFB + 12, SFB + 13)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    
    do 2 zstep.
    
    first [ replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac ].
    do 8 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn50A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 12) _ |- _ => rename H into CN end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CN | rewrite E8b in CN | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CN]
          | idtac "NOTEGOAL"; match type of CN with ?T => idtac "CN:" T end; dbg50 "NOTEGOAL2"; fail 1].
  Qed.
End SA50WalkF.
