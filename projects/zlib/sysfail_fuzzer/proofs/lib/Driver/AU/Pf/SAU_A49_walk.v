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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition SA49_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0xe24)).
Definition SA49_RET_HGET : Z := (addr! (AddrAUS.f_dsl_step + 0xe34)).      
Definition SA49_U8 := (addr! (AddrAUS.f_dsl_step + 0xe40)).
Definition SA49_NULLCHK : Z := (addr! (AddrAUS.f_dsl_step + 0xe40)).      
Definition SA49_RET_GZFL : Z := (addr! (AddrAUS.f_dsl_step + 0xe7c)).     
Definition SA49_ERR2 : Z := (addr! (AddrAUS.f_dsl_step + 0xe88)).         
Definition SA49_RET_GZERR : Z := (addr! (AddrAUS.f_dsl_step + 0xe98)).    
Definition SA49_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0xebc)).     
Definition SA49_FMT : Z := AddrAUS.d___str__114.                            

Lemma sa49_entry_arm : SAU_ARM_ENTRY 49 = SA49_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
Ltac rn49A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
Ltac u8_close49 K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU :=
  eapply K;
  [ first [ reflexivity | (f_equal; lia)
          | (idtac "S1EQ"; match goal with |- ?G => idtac G end; fail 1) ]
  | vat_close; exact V | exact PB | exact MI
  | unfold shz0, VSIZE; rewrite N81; unfold shadow_of; first [exact SZV' | unfold id in ESV; rewrite <- ESV; exact SZV']
  | exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
  | exact MU | exact WM ].

Section SA49Walk.
  Context {rc : runConstT}.

   
  Lemma sa49_s0 : forall (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x20 x28 x29 x30 x31 : word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA49_RET_HGET) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz 5) (wz 0) x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA49_ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros K. unfold SA49_ENTRY, SA49_RET_HGET in *.
     
    do 4 zstep. exact K.
  Qed.

  

  Lemma enter_read : forall (Q : machine_state -> Prop) (RNG:footprint) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word),
    evtF psegsAUS RNG Q (MS (mkR (wz SA49_U8) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA49_RET_HGET) fc None m (seg_rom psegsAUS)).
  Proof. intros until x31. intros K. unfold SA49_U8,SA49_RET_HGET in *. do 3 zstep. exact K. Qed.
  Lemma sa49_s2 : forall (Q : machine_state -> Prop) (RNG:footprint) (pv FB b:Z) (m:mem) (FR:bvmap 5 word) (fc:bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31:word),
    0<=pv<2^64 -> 0<=b<256 -> (pv=0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
    (forall aux:word, pv<>0 -> evtF psegsAUS RNG Q (MS (mkR (wz SA49_RET_GZFL) x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz (b mod 9-1)) aux x13 x14 x15 x16 x17 (wz FB) x19 x20 (wz (FB+112)) (wz pv) (wz (b mod 9-1)) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzflush) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 (wz FB) x19 x20 x21 (wz pv) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SA49_NULLCHK) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros PR BR K0 K. unfold SA49_NULLCHK,SA49_RET_GZFL,SAU_DEPI in *.
    zstep. destruct (Z.eq_dec pv 0) as [E|E].
    - subst pv. brF_f B0. zstep. apply K0;reflexivity.
    - brF_t B0. do 13 zstep.
      lazymatch goal with |- context [Z.land ?e 255] => replace (Z.land e 255) with (b mod 9) by (clear - BR;byte_eq20 b BR) end.
      apply K;exact E.
  Qed.
  Lemma sa49_err1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB : Z) (sb : bv 8) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 14) [C1 sb] -> rng RNG (SFB + 14) 1 ->
    (forall m', munch [(SFB + 14, SFB + 15)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 14) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x22 x23 x10 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz SA49_ERR2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA49_RET_GZFL) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 S1 MI C RS K. unfold SA49_RET_GZFL, SA49_ERR2 in *.
    pose proof (munch_refl [(SFB + 14, SFB + 15)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 3 zstep.
    rn49A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 14) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa49_err2 : forall (Q : machine_state -> Prop) (RNG : footprint) (FB : Z) (w : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 112) [C4 w] ->
    rng RNG (FB + 112) 4 ->
    (forall m', munch [(FB + 112, FB + 116)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (FB + 112) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA49_RET_GZERR) x2 x3 x4 x5 x6 x7 x8 x9 x22 (wz (FB + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 (wz (FB + 112)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (FB + 112)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA49_ERR2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros F0 F1 F8 MI C RS K. unfold SA49_ERR2, SA49_RET_GZERR in *.
    pose proof (munch_refl [(FB + 112, FB + 116)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    rn49A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (FB + 112) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "ERR2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  

  Lemma sa49_note : forall (Q : machine_state -> Prop) (RNG : footprint) (vA FB SFB e : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= FB -> FB + 256 <= 2^64 -> FB mod 8 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m (FB + 112) [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 14) [C1 sb] ->
    rng RNG (FB + 112) 4 -> rng RNG (SFB + 14) 1 ->
    (forall m', munch [(SFB + 14, SFB + 15)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 14) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA49_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz SA49_FMT) x23 x24 (wz e) x15
                                 x16 x17 x18 (wz SFB) x20 (wz (FB + 112)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                            FR (wz AddrAUS.f_dsl_note) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 (wz (FB + 112)) x22 x23 x24 x25 x26 (wz vA) x28 x29 x30 x31)
                         FR (wz SA49_RET_GZERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER F0 F1 F8 S0 S1 MI CE C RE RS K. unfold SA49_RET_GZERR, SA49_RET_NOTE, SA49_FMT in *.
    pose proof (munch_refl [(SFB + 14, SFB + 15)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 2 zstep.
     
    first [replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac "noNEG8"].
     
    do 7 zstep.
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn49A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 14) _ |- _ => rename H into CS1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in CS1 | rewrite E8b in CS1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact CS1]
          | idtac "NOTEGOAL"; match type of CS1 with ?T => idtac "CS1:" T end; fail 1].
  Qed.

   
  Lemma sa49_tail : forall (Q : machine_state -> Prop) (RNG : footprint) (rcz : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= rcz < 2^64 ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 (wz (if rcz =? 0 then 0 else 1)) x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz rcz) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA49_RET_NOTE) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros RB K. unfold SA49_RET_NOTE, SAU_DEPI in *.
    assert (EB : Z.b2z (0 <? rcz) = (if rcz =? 0 then 0 else 1)).
    { destruct (Z.eqb_spec rcz 0) as [E|E]; [subst rcz; reflexivity|].
      rewrite (proj2 (Z.ltb_lt 0 rcz)) by lia. reflexivity. }
     
    do 3 zstep.
    first [ (rewrite EB; exact K)
          | exact K
          | (destruct (Z.eq_dec rcz 0) as [E|E];
             [ subst rcz; exact K
             | rewrite (proj2 (Z.eqb_neq rcz 0) E) in K;
               first [ rewrite (proj2 (Z.ltb_lt 0 rcz)) by lia | idtac ]; exact K ])
          | (idtac "TAILGOAL"; match goal with |- ?G => idtac G end;
             match type of K with ?T => idtac "TAILK" T end; fail 1) ].
  Qed.
End SA49Walk.
