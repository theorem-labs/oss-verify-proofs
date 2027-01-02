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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S11_XR_walk SAU_S01_T0_walk SAU_S01_T0f_walk
  SAU_S01_T1_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition t01_wrSAU (SPE : Z) : list (Z * Z) :=
  [(SPE - SAU_TR_FRAME, SPE - SAU_TR_FRAME + 8); (SPE - SAU_TR_SAVES, SPE);
   (sau_tr_s1 SPE + 144, sau_tr_s1 SPE + 184)].

 
Local Ltac trS H MU WM :=
  let H' := fresh in
  pose proof (rw_cells_transport psegsAUS _ _ _ _ _ H MU WM
                ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.

Section TrT01.
Context {rc : runConstT}.

Lemma SAU_tr_T01 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SPE : Z)
    (w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1 j144 j152 j176 : word)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  SAU_TR_FRAME <= SPE -> SPE mod 16 = 0 -> AddrAUS.img_hi <= sau_tr_s1 SPE -> SPE <= 2^47 ->
  ExecF.rng RNG (SPE - SAU_TR_FRAME) SAU_TR_FRAME -> ExecF.rng RNG (sau_tr_s1 SPE) 184 ->
  rw_cells psegsAUS m (SPE - SAU_TR_FRAME) [C8 w0] ->
  rw_cells psegsAUS m (SPE - SAU_TR_SAVES) (sau_saves_cells j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1) ->
  rw_cells psegsAUS m (sau_tr_s1 SPE + 144) [C8 j144; C8 j152] ->
  rw_cells psegsAUS m (sau_tr_s1 SPE + 176) [C8 j176] ->
  rw_cells psegsAUS m SAU_TR_UAR_GOT [C8 (Z_to_bv 64 A_UAR)] -> rw_cells psegsAUS m A_UAR [C4 (Z_to_bv 64 1)] ->
  rw_cells psegsAUS m SAU_TR_SHB_GOT [C8 (Z_to_bv 64 A_SHVAR)] -> rw_cells psegsAUS m A_SHVAR [C8 (Z_to_bv 64 SHB)] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SPE - SAU_TR_FRAME) [C8 (Z_to_bv 64 0)] ->
     rw_cells psegsAUS m' (SPE - SAU_TR_SAVES) (sau_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1) ->
     rw_cells psegsAUS m' (sau_tr_s1 SPE + 144) [C8 x12; C8 x13] ->
     rw_cells psegsAUS m' (sau_tr_s1 SPE + 176) [C8 x11] ->
     munch (t01_wrSAU SPE) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_SM_RA) (Z_to_bv 64 (sau_tr_s1 SPE)) x3 x4 x5 x6 x7 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (sau_tr_s1 SPE)) (Z_to_bv 64 SAU_TR_FKN) (Z_to_bv 64 A_SHVAR) (Z_to_bv 64 1)
                x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 SHB) x10 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SM5) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SPE) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_ENTRY) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S00 M16 S0 S1B RFR RS C0 SAV SL1 SL2 G1 FL G2 SB MI RIMG K.
  assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448).
  { destruct (sau_tr_s1_cases SPE ltac:(unfold SAU_TR_FRAME in S00; lia) M16) as ([E|E] & _); lia. }
  eapply (SAU_tr_T0f RNG Q SPE w0 j27 j26 j25 j24 j23 j22 j21 j20 j19 j18 j9 j8 j1);
    [exact S00| unfold SAU_TR_FRAME; lia| exact S1B| exact RFR| exact C0| exact SAV| exact MI| ].
  clear C0 SAV MI. intros m1 C0 SAV MU1 WM1 MI.
  unfold t0f_wrSAU, t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES, sau_saves_cells, SAU_TR_UAR_GOT, SAU_TR_SHB_GOT, A_UAR,
    A_SHVAR in *.
   
  trS SL1 MU1 WM1. trS SL2 MU1 WM1. trS G1 MU1 WM1. trS FL MU1 WM1. trS G2 MU1 WM1. trS SB MU1 WM1.
  eapply (SAU_tr_T1 RNG Q (sau_tr_s1 SPE) j144 j152 j176);
    [exact S0| lia| exact RS| exact SL1| exact SL2| exact G1| exact FL| exact G2| exact SB| exact MI| exact RIMG| ].
  clear SL1 SL2 MI. intros m2 SL1 SL2 MU2 WM2 MI.
  unfold t1_wrSAU in MU2.
   
  trS C0 MU2 WM2. trS SAV MU2 WM2.
  assert (SUB1 : sub_fp [(SPE - 448, SPE - 448 + 8); (SPE - 104, SPE)]
                   [(SPE - 448, SPE - 448 + 8); (SPE - 104, SPE); (sau_tr_s1 SPE + 144, sau_tr_s1 SPE + 184)])
    by (intros ?x (H1 & H2 & _); split; [exact H1| split; [exact H2| exact I]]).
  assert (SUB2 : sub_fp [(sau_tr_s1 SPE + 144, sau_tr_s1 SPE + 184)]
                   [(SPE - 448, SPE - 448 + 8); (SPE - 104, SPE); (sau_tr_s1 SPE + 144, sau_tr_s1 SPE + 184)])
    by (intros ?x (_ & _ & H3 & _); split; [exact H3| exact I]).
  pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB1 MU1) (munch_weaken _ _ _ _ SUB2 MU2)) as MU.
  pose proof (wmono_trans psegsAUS _ _ _ WM1 WM2) as WM.
  eapply K; [exact C0| exact SAV| exact SL1| exact SL2| exact MU| exact WM| exact MI].
Qed.
End TrT01.
