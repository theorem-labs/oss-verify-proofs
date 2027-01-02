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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T3_walk SAU_S01_T4_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section TrT4c.
Context {rc : runConstT}.

Lemma SAU_tr_T4 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SF : Z)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SF -> SF + 140 <= 2^47 ->
  rw_cells psegsAUS m (SF + 85)
    [C1 c0; C1 c1; C1 c2; C1 c3; C1 c4; C1 c5; C1 c6; C1 c7; C1 c8; C1 c9; C1 c10; C1 c11; C1 c12; C1 c13; C1 c14; C1 c15; C1 c16; C1 c17; C1 c18; C1 c19; C1 c20; C1 c21; C1 c22; C1 c23; C1 c24; C1 c25; C1 c26; C1 c27; C1 c28; C1 c29; C1 c30; C1 c31; C1 c32; C1 c33; C1 c34; C1 c35; C1 c36; C1 c37; C1 c38; C1 c39; C1 c40; C1 c41; C1 c42; C1 c43; C1 c44; C1 c45; C1 c46; C1 c47; C1 c48; C1 c49; C1 c50; C1 c51; C1 c52; C1 c53; C1 c54] ->
  mem_inv psegsAUS m -> ExecF.rng RNG (SF + 85) 55 ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SF + 85) (shcellsSAU SAU_TR_SH_TAIL) ->
     munch [(SF + 85, SF + 140)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_00_RA) x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SF + 4)) (Z_to_bv 64 81) (Z_to_bv 64 (-14)) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SET_00) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (Z_to_bv 64 SF) (Z_to_bv 64 (SF + 4)) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_F8_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros SF0 SFB SH MI RSH K.
  eapply (SAU_tr_T4a RNG Q SF c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54);
    [exact SF0| exact SFB| exact SH| exact MI| exact RSH| ].
  clear SH MI. intros m1 SH MU1 WM1 MI.
  eapply (SAU_tr_T4b RNG Q SF c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35 c36 c37 c38 c39 c40 c41 c42 c43 c44 c45 c46 c47 c48 c49 c50 c51 c52 c53 c54);
    [exact SF0| exact SFB| exact SH| exact MI| exact RSH| ].
  clear SH MI. intros m2 SH MU2 WM2 MI.
  eapply K; [exact SH| exact (munch_trans _ _ _ _ MU1 MU2)| exact (wmono_trans psegsAUS _ _ _ WM1 WM2)| exact MI].
Qed.
End TrT4c.
