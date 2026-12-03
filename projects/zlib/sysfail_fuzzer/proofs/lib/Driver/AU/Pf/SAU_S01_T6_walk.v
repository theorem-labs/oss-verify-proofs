(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T5z_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_T6_MID : Z := (addr! (AddrAUS.f_target_run + 0x2c4)).
 
Definition SAU_FNV_BASIS : Z := 1469598103934665603.
Lemma SAU_FNV_BASIS_image : option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS SAU_FNV_BASIS_A 8) = Some SAU_FNV_BASIS.
Proof. vm_compute. reflexivity. Qed.
 
Definition SAU_STEP0 : Z := 1024.

 
Definition t6_wrSAU (SP : Z) : list (Z * Z) :=
  [(SP + 24, SP + 288); (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1);
   (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)].



Definition t6_slotsSAU (Fk X : Z) (q56 q64 q96 q144 q152 q160 q176 q264 : word) : list cell :=
  [C8 (Z_to_bv 64 (Fk + 128)); C8 (Z_to_bv 64 (Z.lxor ((Fk + 224) mod 2 ^ 64) (2 ^ 64 - 1)));
   C8 (Z_to_bv 64 (Fk + 112)); C8 (Z_to_bv 64 Fk); C8 q56; C8 q64; C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 SAU_FMT_SNAP); C8 (Z_to_bv 64 SAU_FMT_ALLOCS); C8 q96; C8 (Z_to_bv 64 AddrAUS.d_ihdr);
   C8 (Z_to_bv 64 (Fk + 48)); C8 (Z_to_bv 64 (Z.shiftl SAU_STEP0 (Z.land (Z.shiftr X 2) 6 mod 64)));
   C8 (Z_to_bv 64 (Z.land (Z.shiftr X 2) 1)); C8 (Z_to_bv 64 (Z.land X 3 + 1)); C8 q144; C8 q152; C8 q160;
   C8 (Z_to_bv 64 (Z.land X 3)); C8 q176; C8 (Z_to_bv 64 (Fk + 136)); C8 (Z_to_bv 64 (Fk + 120));
   C8 (Z_to_bv 64 (Fk + 816)); C8 (Z_to_bv 64 SAU_FMT_SHORT); C8 (Z_to_bv 64 (Fk + 208));
   C8 (Z_to_bv 64 SAU_SCW_BASE); C8 (Z_to_bv 64 SAU_SCD_BASE); C8 (Z_to_bv 64 SAU_SCO_BASE);
   C8 (Z_to_bv 64 SAU_SCI_BASE); C8 (Z_to_bv 64 SAU_STR_TRUNC); C8 q264; C8 (Z_to_bv 64 SAU_FNV_PRIME);
   C8 (Z_to_bv 64 SAU_FNV_BASIS)].

Section TrT6.
Context {rc : runConstT}.



Lemma SAU_tr_T6b : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP Fk X : Z)
    (q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q176 q184 q192 q200 q208 q216
     q224 q232 q240 q248 q256 q264 q272 q280 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  0 <= X < 256 -> AddrAUS.img_hi <= SP -> SP + 288 <= 2^47 -> ExecF.rng RNG SP 288 ->
  rw_cells psegsAUS m (SP + 24)
    [C8 q24; C8 q32; C8 q40; C8 q48; C8 q56; C8 q64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120;
     C8 q128; C8 q136; C8 q144; C8 q152; C8 q160; C8 (Z_to_bv 64 (Z.land X 3)); C8 q176; C8 q184; C8 q192; C8 q200;
     C8 q208; C8 q216; C8 q224; C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte) (a1' a2' a3' a4' a5' a6' : word),
     rw_cells psegsAUS m' (SP + 24) (t6_slotsSAU Fk X q56 q64 x22 q144 q152 q160 q176 q264) ->
     munch [(SP + 24, SP + 288)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' x17
                (Z_to_bv 64 (Fk + 224)) (Z_to_bv 64 16) (Z_to_bv 64 Fk) x21 x22 x23 x24 (Z_to_bv 64 (Fk + 32))
                (Z_to_bv 64 1) (Z_to_bv 64 (Fk + 608)) x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_REPEAT_HEAD) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 (Z_to_bv 64 (Z.shiftr X 2))
             (Z_to_bv 64 (Z.land (Z.shiftr X 2) 6)) (Z_to_bv 64 SAU_STEP0) x14 x15 x16 x17
             x18 x19 (Z_to_bv 64 Fk) x21 x22 x23 x24 (Z_to_bv 64 (Fk + 32)) x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T6_MID) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros X0 S0 S1B RS FRM MI RIMG K.
  pose proof sau_tr_words as (_ & W1 & _).
  pose proof (munch_refl [(SP + 24, SP + 288)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold t6_slotsSAU, SAU_T6_MID, SAU_REPEAT_HEAD, SAU_FNV_BASIS_A, SAU_FNV_BASIS, SAU_STEP0 in *.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; eassumption.
Qed.



Lemma SAU_tr_T6 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP Fk X : Z)
    (q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208
     q216 q224 q232 q240 q248 q256 q264 q272 q280 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (armed far : bv 8),
  0 <= X < 256 -> AddrAUS.img_hi <= SP -> SP + 288 <= 2^47 -> ExecF.rng RNG SP 288 ->
  rw_cells psegsAUS m (SP + 24)
    [C8 q24; C8 q32; C8 q40; C8 q48; C8 q56; C8 q64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120;
     C8 q128; C8 q136; C8 q144; C8 q152; C8 q160; C8 q168; C8 q176; C8 q184; C8 q192; C8 q200;
     C8 q208; C8 q216; C8 q224; C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280] ->
  rw_cells psegsAUS m AddrAUS.d_dsl_alloc_armed [C1 armed] -> rw_cells psegsAUS m AddrAUS.d_fa_ready [C1 far] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte) (a1' a2' a3' a4' a5' a6' : word),
     rw_cells psegsAUS m' (SP + 24) (t6_slotsSAU Fk X x19 q64 x22 q144 q152 q160 q176 q264) ->
     rw_cells psegsAUS m' AddrAUS.d_dsl_alloc_armed [C1 (if bv_unsigned armed =? 0 then armed else Z_to_bv 8 0)] ->
     rw_cells psegsAUS m' AddrAUS.d_fa_ready [C1 (if bv_unsigned armed =? 0 then far else Z_to_bv 8 1)] ->
     munch (t6_wrSAU SP) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' x17
                (Z_to_bv 64 (Fk + 224)) (Z_to_bv 64 16) (Z_to_bv 64 Fk) x21 x22 x23 x24 (Z_to_bv 64 (Fk + 32))
                (Z_to_bv 64 1) (Z_to_bv 64 (Fk + 608)) x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_REPEAT_HEAD) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 X) x19 (Z_to_bv 64 Fk) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_AE_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until far. intros X0 S0 S1B RS FRM AR FA MI RIMG K.
  unfold SAU_T_AE_RA, t6_wrSAU in *.
  pose proof (munch_refl [(SP + 24, SP + 288); (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1);
                          (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
   
  zstep. zstep. zstep.
   
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_read psegsAUS _ _ _ 0%nat _ AR eq_refl) as RDA.
  cbn [csize cbytes Z.of_nat] in RDA. rewrite Z.add_0_r in RDA.
  zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (bv_unsigned armed) 0) as [A0|A1].
  -  
    brF_t K0. clear K0.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => change pc with SAU_T6_MID end.
    eapply (SAU_tr_T6b RNG Q SP Fk X); [exact X0| exact S0| exact S1B| exact RS| exact FRM| exact MI| exact RIMG| ].
    clear FRM MI. intros m2 a1' a2' a3' a4' a5' a6' FRM MU2 WM2 MI.
    pose proof (rw_cells_transport psegsAUS _ _ _ _ _ AR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as AR'. clear AR. rename AR' into AR.
    pose proof (rw_cells_transport psegsAUS _ _ _ _ _ FA MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA'. clear FA. rename FA' into FA.
    assert (SUB : sub_fp [(SP + 24, SP + 288)]
                    [(SP + 24, SP + 288); (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1);
                     (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)])
      by (intros ?x (Hx & _); split; [exact Hx| exact I]).
    pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MU2)) as MUn. clear MU SUB. rename MUn into MU.
    pose proof (wmono_trans psegsAUS _ _ _ WM WM2) as WMn. clear WM. rename WMn into WM.
    rewrite (proj2 (Z.eqb_eq _ 0) A0) in K.
    eapply K; [exact FRM| exact AR| exact FA| exact MU| exact WM| exact MI].
  -  
    brF_f K0. clear K0.
    zstep.
    lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAUS _ _ _ 0%nat _ (C1 (Z_to_bv 8 0)) AR eq_refl eq_refl I) as Hn;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAUS _ _ _ 0%nat _ 1%nat AR eq_refl eq_refl) as HSt;
      change (Z.of_nat 0%nat) with 0 in *; change (cbytes (C1 (Z_to_bv 8 0))) with bs in Hn;
      clear AR; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in Hn; rename Hn into AR
    | _ => idtac
    end.
     
    zstep. zstep.
    zstep.
    lazymatch goal with
    | |- ExecF.evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ ?bs) _) =>
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_write psegsAUS _ _ _ 0%nat _ (C1 (Z_to_bv 8 1)) FA eq_refl eq_refl I) as Hn;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells_store_ok psegsAUS _ _ _ 0%nat _ 1%nat FA eq_refl eq_refl) as HSt;
      change (Z.of_nat 0%nat) with 0 in *; change (cbytes (C1 (Z_to_bv 8 1))) with bs in Hn;
      clear FA; store_done; try clear HSt; cbn [cell_upd csize Nat.eqb Nat.sub] in Hn; rename Hn into FA
    | _ => idtac
    end.
    lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ (Z_to_bv 64 ?pc) _ _ _ _) => change pc with SAU_T6_MID end.
    eapply (SAU_tr_T6b RNG Q SP Fk X); [exact X0| exact S0| exact S1B| exact RS| exact FRM| exact MI| exact RIMG| ].
    clear FRM MI. intros m2 a1' a2' a3' a4' a5' a6' FRM MU2 WM2 MI.
    pose proof (rw_cells_transport psegsAUS _ _ _ _ _ AR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as AR'. clear AR. rename AR' into AR.
    pose proof (rw_cells_transport psegsAUS _ _ _ _ _ FA MU2 WM2 ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia)) as FA'. clear FA. rename FA' into FA.
    assert (SUB : sub_fp [(SP + 24, SP + 288)]
                    [(SP + 24, SP + 288); (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1);
                     (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)])
      by (intros ?x (Hx & _); split; [exact Hx| exact I]).
    pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MU2)) as MUn. clear MU SUB. rename MUn into MU.
    pose proof (wmono_trans psegsAUS _ _ _ WM WM2) as WMn. clear WM. rename WMn into WM.
    rewrite (proj2 (Z.eqb_neq _ 0) A1) in K.
    eapply K; [exact FRM| exact AR| exact FA| exact MU| exact WM| exact MI].
Qed.
End TrT6.
