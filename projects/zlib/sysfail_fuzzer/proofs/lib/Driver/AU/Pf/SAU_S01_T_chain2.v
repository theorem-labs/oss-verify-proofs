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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T1_walk SAU_S01_T2_walk SAU_S01_T3_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition t23_wrSAU (SP FB : Z) : list (Z * Z) :=
  [(SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 4)].

 
Local Ltac trS H MU WM :=
  let H' := fresh in
  pose proof (rw_cells_transport psegsAUS _ _ _ _ _ H MU WM
                ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.

Section TrT23.
Context {rc : runConstT}.

Lemma SAU_tr_T23 : forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP FB : Z)
    (jfr h0 h1 h2 : word) (b0 b1 b2 b3 : bv 8) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SP -> SP + 320 <= 2^47 -> ExecF.rng RNG SP 320 ->
  AddrAUS.img_hi <= FB -> FB + 24 <= 2^47 -> ExecF.rng RNG FB 24 ->
  (FB + 24 <= SP + 312 \/ SP + 320 <= FB) ->
  AddrAUS.img_hi <= shadow_of FB -> shadow_of FB + 4 <= 2^47 -> ExecF.rng RNG (shadow_of FB) 4 ->
  (shadow_of FB + 4 <= SP + 312 \/ SP + 320 <= shadow_of FB) ->
  (shadow_of FB + 4 <= FB \/ FB + 24 <= shadow_of FB) ->
  rw_cells psegsAUS m (SP + 312) [C8 jfr] ->
  rw_cells psegsAUS m FB [C8 h0; C8 h1; C8 h2] ->
  rw_cells psegsAUS m (shadow_of FB) [C1 b0; C1 b1; C1 b2; C1 b3] ->
  mem_inv psegsAUS m ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte),
     rw_cells psegsAUS m' (SP + 312) [C8 (Z_to_bv 64 FB)] ->
     rw_cells psegsAUS m' FB fkhdrSAU_cells ->
     rw_cells psegsAUS m' (shadow_of FB) (shcellsSAU SAU_TR_SH_LEFT) ->
     munch (t23_wrSAU SP FB) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_F8_RA) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (shadow_of FB + 4)) (Z_to_bv 64 81) (Z_to_bv 64 SAU_TARGET_RUN) x13 x14 x15 x16 x17
                x18 (Z_to_bv 64 FB) (Z_to_bv 64 FB) (Z_to_bv 64 SHB) x22 (Z_to_bv 64 (shadow_of FB))
                (Z_to_bv 64 (shadow_of FB + 4)) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SAU_SET_F8) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 FB) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (Z_to_bv 64 SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_SM_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros until x31. intros S0 S1B RS F0 F1 RF D1 SF0 SFB RSH D2 D3 SL HD SH MI RIMG K.
  eapply (SAU_tr_T2 RNG Q SP FB jfr h0 h1 h2);
    [exact S0| exact S1B| exact RS| exact F0| exact F1| exact RF| exact D1| exact SL| exact HD| exact MI| exact RIMG| ].
  clear SL HD MI. intros m1 SL HD MU1 WM1 MI.
  unfold t2_wrSAU, t23_wrSAU, fkhdrSAU_cells in *.
   
  trS SH MU1 WM1.
  eapply (SAU_tr_T3 RNG Q (shadow_of FB) b0 b1 b2 b3); [exact SF0| exact SFB| exact SH| exact MI| exact RSH| ].
  clear SH MI. intros m2 SH MU2 WM2 MI.
   
  trS SL MU2 WM2. trS HD MU2 WM2.
  assert (SUB1 : sub_fp [(SP + 312, SP + 320); (FB, FB + 24)]
                   [(SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 4)])
    by (intros ?x (H1 & H2 & _); split; [exact H1| split; [exact H2| exact I]]).
  assert (SUB2 : sub_fp [(shadow_of FB, shadow_of FB + 4)]
                   [(SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 4)])
    by (intros ?x (_ & _ & H3 & _); split; [exact H3| exact I]).
  pose proof (munch_trans _ _ _ _ (munch_weaken _ _ _ _ SUB1 MU1) (munch_weaken _ _ _ _ SUB2 MU2)) as MU.
  pose proof (wmono_trans psegsAUS _ _ _ WM1 WM2) as WM.
  eapply K; [exact SL| exact HD| exact SH| exact MU| exact WM| exact MI].
Qed.
End TrT23.
