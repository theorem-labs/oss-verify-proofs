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

Definition SA15_HSET     : Z := (addr! (AddrAS.f_dsl_step + 0x510c)).    
Definition SA15_HLOOP    : Z := (addr! (AddrAS.f_dsl_step + 0x511c)).    
Definition SA15_HNONE    : Z := (addr! (AddrAS.f_dsl_step + 0x56e0)).    
Definition SA15_HFOUND   : Z := (addr! (AddrAS.f_dsl_step + 0x56e8)).    
Definition SA15_NOTE_H   : Z := (addr! (AddrAS.f_dsl_step + 0x33d4)).    

 
Fixpoint hfind4 (hs : list (Z * Z * Z)) (pv : Z) : option nat :=
  match hs with
  | [] => None
  | (k, p, _) :: t => if (k =? 4) && (p =? pv) then Some 0%nat else option_map S (hfind4 t pv)
  end.
Lemma hfind4_cons : forall k p n t pv,
  hfind4 ((k, p, n) :: t) pv = if (k =? 4) && (p =? pv) then Some 0%nat else option_map S (hfind4 t pv).
Proof. reflexivity. Qed.

Lemma shr3_slotA : forall vA j c, vA mod 8 = 0 -> 0 <= vA -> 0 <= j -> 0 <= c ->
  Z.shiftr (vA + 24 * j + 8 * c) 3 = Z.shiftr vA 3 + (3 * j + c).
Proof.
  intros vA j c Hm H0 Hj Hc. rewrite <- (shr3_off vA (3 * j + c) 0) by lia. f_equal. lia.
Qed.

Ltac wzeqH :=
  first [ reflexivity
        | f_equal; lia
        | apply bv_eq; rewrite ?Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with 18446744073709551616;
          Z.div_mod_to_equations; lia
        | idtac "WZEQH"; match goal with |- ?G => idtac G end; fail 1 ].

Ltac rn15H m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

Section SA15HWalk.
  Context {rc : runConstT}.

   
  Lemma sa15_hset0 : forall (Q : machine_state -> Prop) (RNG : footprint) (nwb : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz (nwb + 64)) (wz 0) x13 (wz 4) (wz 384) x16 x17
                              x18 x19 x20 x21 x22 x23 (wz nwb) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_HLOOP) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz nwb) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_HSET) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA15_HSET, SA15_HLOOP in *.
    do 4 zstep.
    first [exact K | idtac "HSET0"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa15_hloop : forall (post : list (Z * Z * Z)) (Q : machine_state -> Prop) (RNG : footprint) (vA pv n64 j : Z) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x16 x17 x18 x19 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    (1 <= length post)%nat -> 0 <= j -> j + Z.of_nat (length post) = 16 ->
    vA mod 8 = 0 -> 0 <= vA -> vA + 648 <= 2^47 -> 0 <= pv < 2^64 -> Forall h_wf post ->
    mem_inv psegsAS m -> rw_cells psegsAS m (vA + 24 * j + 192) (hcells post) ->
    u8ro psegsAS m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) -> 0 <= Z.shiftr vA 3 + SHB ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 ->
    (forall (i : nat) (z10 z12 z13 z16 : word), hfind4 post pv = Some i ->
       z12 = wz (24 * (j + Z.of_nat i)) -> z13 = wz (vA + 24 * (j + Z.of_nat i)) ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz n64) z12 z13 (wz 4) (wz 384) z16 x17
                                 x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_HFOUND) fc None m (seg_rom psegsAS))) ->
    (forall (z10 z12 z13 z16 : word), hfind4 post pv = None ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz n64) z12 z13 (wz 4) (wz 384) z16 x17
                                 x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_HNONE) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz n64) (wz (24 * j)) x13 (wz 4) (wz 384) x16 x17
                              x18 x19 (wz vA) (wz pv) x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA15_HLOOP) fc None m (seg_rom psegsAS)).
  Proof.
    induction post as [|[[hk hp] hn] post IH];
      intros Q RNG vA pv n64 j m FR fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x13 x16 x17 x18 x19 x22 x23 x24 x25 x26 x28 x29 x30 x31
             LEN J0 J16 VM8 V0 V47 PVR HW MI VH SZV SV0 RV RVS KF KN;
      [cbn in LEN; lia|].
    unfold SA15_HLOOP, SA15_HFOUND, SA15_HNONE in *.
    cbn [length] in LEN, J16.
    pose proof (Forall_inv HW) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof (Forall_inv_tail HW) as HW'.
    change (hcells ((hk, hp, hn) :: post)) with (hcells ([] ++ (hk, hp, hn) :: post)) in VH.
    apply (proj1 (hcells_split3 psegsAS m _ [] (hk, hp, hn) post)) in VH. destruct VH as (_ & VE & VH').
    cbn [length] in VE, VH'.
    replace (vA + 24 * j + 192 + 24 * Z.of_nat 0) with (vA + 24 * j + 192) in VE by lia.
    replace (vA + 24 * j + 192 + 24 * Z.of_nat 0 + 24) with (vA + 24 * (j + 1) + 192) in VH' by lia.
    unfold hcell in VE.
    assert (SH0 : Z.shiftr (vA + 24 * j + 192) 3 + SHB = Z.shiftr vA 3 + SHB + (3 * j + 24)).
    { replace (vA + 24 * j + 192) with (vA + 24 * j + 8 * 24) by lia. rewrite (shr3_slotA vA j 24) by lia. lia. }
    assert (SH1 : Z.shiftr (vA + 24 * j + 200) 3 + SHB = Z.shiftr vA 3 + SHB + (3 * j + 25)).
    { replace (vA + 24 * j + 200) with (vA + 24 * j + 8 * 25) by lia. rewrite (shr3_slotA vA j 25) by lia. lia. }
     
    zstep. zstep. zstep. zstep.
    first [rewrite SH0 | idtac "HLOOP_SH0"; match goal with |- ?G => idtac G end; fail 1].
    shz_rd SZV (3 * j + 24).
     
    zstep. zstep. brlit.
     
    zstep. rewrite (sx32_small hk) by lia.
    zstep.
    destruct (Z.eq_dec hk 4) as [K4|K4].
    - subst hk. brlit.
       
      zstep. zstep. zstep.
      first [rewrite SH1 | idtac "HLOOP_SH1"; match goal with |- ?G => idtac G end; fail 1].
      shz_rd SZV (3 * j + 25).
      zstep. zstep. brlit.
       
      zstep. zstep.
      destruct (Z.eq_dec hp pv) as [PE|PN].
      + subst hp. brF_t B1. try clear B1.
        first [ eapply (KF 0%nat); [cbn [hfind4]; rewrite Z.eqb_refl, Z.eqb_refl; reflexivity | wzeqH | wzeqH]
              | idtac "HLOOP_FOUND"; match goal with |- ?G => idtac G end; fail 1 ].
      + brF_f B1. try clear B1.
         
        zstep. zstep.
        destruct post as [|e post'].
        * cbn [length Z.of_nat] in J16. assert (JE : j = 15) by lia. subst j.
          brlit.
           
          zstep.
          first [ eapply KN; cbn [hfind4]; rewrite Z.eqb_refl; cbn [andb];
                  replace (hp =? pv) with false by (symmetry; apply Z.eqb_neq; exact PN); reflexivity
                | idtac "HLOOP_NONE4"; match goal with |- ?G => idtac G end; fail 1 ].
        * cbn [length] in J16. brF_t B2. try clear B2.
          replace (24 * j + 24) with (24 * (j + 1)) by lia.
          eapply (IH Q RNG vA pv n64 (j + 1)); [cbn [length]; lia| lia| cbn [length] in J16 |- *; lia| lia| lia| lia| lia
            | exact HW'| exact MI| exact VH'| exact SZV| exact SV0| exact RV| exact RVS| |].
          -- intros i z10 z12 z13 z16 HF E12 E13. eapply (KF (S i)).
             ++ rewrite hfind4_cons, Z.eqb_refl. cbn [andb].
                replace (hp =? pv) with false by (symmetry; apply Z.eqb_neq; exact PN). rewrite HF. reflexivity.
             ++ rewrite E12. f_equal. lia.
             ++ rewrite E13. f_equal. lia.
          -- intros z10 z12 z13 z16 HF. eapply KN.
             rewrite hfind4_cons, Z.eqb_refl. cbn [andb].
             replace (hp =? pv) with false by (symmetry; apply Z.eqb_neq; exact PN). rewrite HF. reflexivity.
    - brF_t B0. try clear B0.
       
      zstep. zstep.
      destruct post as [|e post'].
      + cbn [length Z.of_nat] in J16. assert (JE : j = 15) by lia. subst j.
        brlit.
        zstep.
        first [ eapply KN; cbn [hfind4];
                replace (hk =? 4) with false by (symmetry; apply Z.eqb_neq; exact K4); reflexivity
              | idtac "HLOOP_NONEK"; match goal with |- ?G => idtac G end; fail 1 ].
      + cbn [length] in J16. brF_t B2. try clear B2.
        replace (24 * j + 24) with (24 * (j + 1)) by lia.
        eapply (IH Q RNG vA pv n64 (j + 1)); [cbn [length]; lia| lia| cbn [length] in J16 |- *; lia| lia| lia| lia| lia
          | exact HW'| exact MI| exact VH'| exact SZV| exact SV0| exact RV| exact RVS| |].
        * intros i z10 z12 z13 z16 HF E12 E13. eapply (KF (S i)).
          -- rewrite hfind4_cons. replace (hk =? 4) with false by (symmetry; apply Z.eqb_neq; exact K4). cbn [andb].
             rewrite HF. reflexivity.
          -- rewrite E12. f_equal. lia.
          -- rewrite E13. f_equal. lia.
        * intros z10 z12 z13 z16 HF. eapply KN.
          rewrite hfind4_cons. replace (hk =? 4) with false by (symmetry; apply Z.eqb_neq; exact K4). cbn [andb].
          rewrite HF. reflexivity.
  Qed.

  

  Lemma sa15_hfound : forall (Q : machine_state -> Prop) (RNG : footprint) (vA i n64 nwb : Z) (w : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> 0 <= vA -> vA + 648 <= 2^47 -> 0 <= i <= 15 ->
    mem_inv psegsAS m -> rw_cells psegsAS m (vA + 24 * i + 208) [C8 w] ->
    u8ro psegsAS m (Z.shiftr vA 3 + SHB) (repeat (Z_to_bv 8 0) 81) -> 0 <= Z.shiftr vA 3 + SHB ->
    rng RNG vA 648 -> rng RNG (Z.shiftr vA 3 + SHB) 81 ->
    (forall (m' : mem) (z10 z12 : word),
       munch [(vA + 24 * i + 208, vA + 24 * i + 216)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (vA + 24 * i + 208) [C8 (wz n64)] ->
       evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 z10 (wz n64) z12 (wz (vA + 24 * i)) x14 x15 x16 x17
                                 x18 x19 (wz vA) x21 x22 (wz nwb) (wz nwb) (wz 0) x26 (wz SHB) x28 x29 x30 x31)
                            FR (wz SA15_NOTE_H) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz n64) x12 (wz (vA + 24 * i)) x14 x15 x16 x17
                              x18 x19 (wz vA) x21 x22 x23 (wz nwb) x25 x26 (wz SHB) x28 x29 x30 x31)
                         FR (wz SA15_HFOUND) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros VM8 V0 V47 IR MI C SZV SV0 RV RVS K. unfold SA15_HFOUND, SA15_NOTE_H in *.
    pose proof (munch_refl [(vA + 24 * i + 208, vA + 24 * i + 216)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    assert (SH2 : Z.shiftr (vA + 24 * i + 208) 3 + SHB = Z.shiftr vA 3 + SHB + (3 * i + 26)).
    { replace (vA + 24 * i + 208) with (vA + 24 * i + 8 * 26) by lia. rewrite (shr3_slotA vA i 26) by lia. lia. }
     
    zstep. zstep. zstep.
    first [rewrite SH2 | idtac "HFOUND_SH2"; match goal with |- ?G => idtac G end; fail 1].
    shz_rd SZV (3 * i + 26).
    zstep. zstep. brlit.
     
    zstep. zstep.
    rn15H m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAS mx (vA + 24 * i + 208) _ |- _ => rename H into C1 end | idtac "noC"] end.
    zstep. zstep.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "HFOUNDGOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

   
  Lemma sa15_hnone : forall (Q : machine_state -> Prop) (RNG : footprint) (nwb : Z) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 (wz nwb) (wz nwb) (wz 0) x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_NOTE_H) fc None m (seg_rom psegsAS)) ->
    evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 (wz nwb) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA15_HNONE) fc None m (seg_rom psegsAS)).
  Proof.
    intros until x31. intros K. unfold SA15_HNONE, SA15_NOTE_H in *.
    do 4 zstep.
    first [exact K | idtac "HNONE"; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA15HWalk.
