(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T0_walk SAU_S01_T1_walk SAU_S01_T2_walk SAU_S01_T3_walk SAU_S01_T4_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T_chain2 SAU_S01_T_chain3 SAU_S01_T_calls SAU_S01_T5z_walk SAU_S01_T5_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import setshA_spec_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Definition t25_wrSAU (SP FB : Z) : list (Z * Z) :=
  [(SP + 64, SP + 72); (SP + 160, SP + 168); (SP + 312, SP + 320);
   (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)].

 
Local Ltac trS H MU WM :=
  let H' := fresh in
  pose proof (rw_cells_transport psegsAUS _ _ _ _ _ H MU WM
                ltac:(cbn [disjoint_from];
                      repeat match goal with
                             | |- context [Z.of_nat (cells_size ?cs)] =>
                                 let v := eval vm_compute in (Z.of_nat (cells_size cs)) in
                                 change (Z.of_nat (cells_size cs)) with v
                             end;
                      repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.
 
Local Ltac roS H MU :=
  let H' := fresh in
  pose proof (ro_cells_transport psegsAUS _ _ _ _ _ H MU
                ltac:(cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                      repeat split; try exact I; lia)) as H';
  clear H; rename H' into H.
 
Local Ltac subw :=
  let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside fst snd] in H |- *; repeat split; try exact I; (clear - H; lia).

 
Local Ltac shl :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
  unfold amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia.

Section TrT25.
Context {rc : runConstT}.

 
Lemma cell_munch_out25 : forall W (m m' : word -> option byte) a w v,
  munch W m m' -> (forall x, a <= x < a + Z.of_nat w -> outside W x) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell psegsAUS m a w v ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell psegsAUS m' a w v.
Proof.
  intros W m m' a w v MU D A0 AW C. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in *. rewrite <- C.
  destruct w as [|w']; [reflexivity|].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn_ext.
  - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small by lia. lia.
  - intros x Hx. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.u_zw_small in Hx by lia. apply MU.
    apply D. lia.
Qed.

 
Lemma rt_real_memset_munch25 : forall W (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m -> munch W m m' ->
  (forall x, 0 <= x < AddrAUS.img_hi -> outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m'.
Proof.
  intros W m m' (R1 & R2) MU O.
  assert (G : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_GOT_REAL_MEMSET
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_GOT_REAL_MEMSET + 8 <= AddrAUS.img_hi
              /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_REAL_MEMSET
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_REAL_MEMSET + 8 <= AddrAUS.img_hi
              /\ AddrAUS.img_hi <= 2^64) by (repeat split; vm_compute; discriminate).
  destruct G as (G1 & G2 & G3 & G4 & G5).
  split.
  - eapply (cell_munch_out25 W m m' _ 8%nat _ MU); [| exact G1| change (Z.of_nat 8) with 8; lia| exact R1].
    intros x Hx. change (Z.of_nat 8) with 8 in Hx. apply O. lia.
  - eapply (cell_munch_out25 W m m' _ 8%nat _ MU); [| exact G3| change (Z.of_nat 8) with 8; lia| exact R2].
    intros x Hx. change (Z.of_nat 8) with 8 in Hx. apply O. lia.
Qed.

Lemma SAU_tr_T25 : setshA_f8_r2_stmt -> setshA_00_r2_stmt ->
  forall (RNG : ExecF.footprint) (Q : machine_state -> Prop) (SP FB cfgA Lc : Z)
    (jfr h0 h1 h2 j64 j160 : word) (b0 b1 b2 b3 c0 c1 : bv 8)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 e54 : bv 8)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrAUS.img_hi <= SP -> SP + 320 <= 2^47 -> ExecF.rng RNG SP 320 ->
  AddrAUS.img_hi <= FB -> FB + 24 <= 2^47 -> ExecF.rng RNG FB 24 ->
  AddrAUS.img_hi <= shadow_of FB -> shadow_of FB + 140 <= 2^47 -> ExecF.rng RNG (shadow_of FB) 140 ->
  0 < cfgA -> cfgA + 2 <= 2^47 -> 0 <= Lc <= 2^26 ->
  amem_rng SP 320 -> amem_rng FB 1120 -> amem_rng cfgA 2 -> FB mod 8 = 0 ->
  (FB + 1120 <= SP \/ SP + 320 <= FB) -> (cfgA + 2 <= SP \/ SP + 320 <= cfgA) ->
  (cfgA + 2 <= FB \/ FB + 1120 <= cfgA) ->
  rw_cells psegsAUS m (SP + 312) [C8 jfr] ->
  rw_cells psegsAUS m FB [C8 h0; C8 h1; C8 h2] ->
  rw_cells psegsAUS m (shadow_of FB) [C1 b0; C1 b1; C1 b2; C1 b3] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (shadow_of FB + 4) 81 ->
  rw_cells psegsAUS m (shadow_of FB + 85)
    [C1 e0; C1 e1; C1 e2; C1 e3; C1 e4; C1 e5; C1 e6; C1 e7; C1 e8; C1 e9; C1 e10; C1 e11; C1 e12; C1 e13; C1 e14; C1 e15; C1 e16; C1 e17; C1 e18; C1 e19; C1 e20; C1 e21; C1 e22; C1 e23; C1 e24; C1 e25; C1 e26; C1 e27; C1 e28; C1 e29; C1 e30; C1 e31; C1 e32; C1 e33; C1 e34; C1 e35; C1 e36; C1 e37; C1 e38; C1 e39; C1 e40; C1 e41; C1 e42; C1 e43; C1 e44; C1 e45; C1 e46; C1 e47; C1 e48; C1 e49; C1 e50; C1 e51; C1 e52; C1 e53; C1 e54] ->
  rw_cells psegsAUS m (SP + 64) [C8 j64] -> rw_cells psegsAUS m (SP + 160) [C8 j160] ->
  rw_cells psegsAUS m (SP + 176) [C8 (Z_to_bv 64 Lc)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m cfgA [C1 c0; C1 c1] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m (shadow_of cfgA) [C1 (Z_to_bv 8 0)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.ro_cells psegsAUS m (shadow_of (cfgA + 1)) [C1 (Z_to_bv 8 0)] ->
  mem_inv psegsAUS m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m ->
  ExecF.rng RNG cfgA 2 -> ExecF.rng RNG (shadow_of cfgA) 1 -> ExecF.rng RNG (shadow_of (cfgA + 1)) 1 ->
  ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
  (forall (m' : word -> option byte)
          (t0' t1' t2' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' v160 : word),
     rw_cells psegsAUS m' (SP + 312) [C8 (Z_to_bv 64 FB)] ->
     rw_cells psegsAUS m' FB fkhdrSAU_cells ->
     rw_cells psegsAUS m' (shadow_of FB) (shcellsSAU SAU_TR_SH_LEFT) ->
     rw_cells psegsAUS m' (shadow_of FB + 85) (shcellsSAU SAU_TR_SH_TAIL) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m' (shadow_of FB + 4) (shadow_of FB + 4 + 81)
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) ->
     rw_cells psegsAUS m' (SP + 64) [C8 (Z_to_bv 64 (shadow_of FB + 4))] ->
     rw_cells psegsAUS m' (SP + 160) [C8 v160] ->
     rw_cells psegsAUS m' (SP + 176) [C8 (Z_to_bv 64 Lc)] ->
     v160 = Z_to_bv 64 (if Lc <? 2 then SAU_RNG_XOR else Z.lxor (bv_unsigned c1) SAU_RNG_XOR) ->
     munch (t25_wrSAU SP FB) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     ExecF.evtF psegsAUS RNG Q
       (MS (mkR (Z_to_bv 64 SAU_T_AE_RA) (Z_to_bv 64 SP) x3 x4 t0' t1' t2' x8 (Z_to_bv 64 SP)
                (Z_to_bv 64 (if Lc <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if Lc <? 3 then 0 else Lc - 2)) a2'
                a3' a4' a5' a6' a7'
                (Z_to_bv 64 (if Lc =? 0 then 0 else bv_unsigned c0)) (Z_to_bv 64 FB) (Z_to_bv 64 FB)
                (Z_to_bv 64 SHB) (Z_to_bv 64 cfgA) (Z_to_bv 64 (shadow_of FB)) (Z_to_bv 64 (shadow_of FB + 4))
                x25 x26 x27 t3' t4' t5' t6')
           F (Z_to_bv 64 SAU_AE) fc None m' (seg_rom psegsAUS))) ->
  ExecF.evtF psegsAUS RNG Q
    (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 SP) (Z_to_bv 64 FB) x11 x12 x13 x14 x15 x16 x17
             x18 x19 x20 (Z_to_bv 64 SHB) (Z_to_bv 64 cfgA) x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 SAU_T_SM_RA) fc None m (seg_rom psegsAUS)).
Proof.
  intros SETF8 SET00. intros until x31.
  intros S0 S1B RS F0 F1 RF SF0 SFB RSH C0 C1B LC AMS AMF AMC FB8 OA1 OA2 OA3 SL HD SH MP TL S64 S160 S176
         CB SC0 SC1 MI RTM RC RSC0 RSC1 RIMG K.
  unfold t25_wrSAU in *.
   
  assert (D1 : FB + 24 <= SP \/ SP + 320 <= FB) by (clear - OA1; lia).
  assert (D2 : shadow_of FB + 140 <= SP \/ SP + 320 <= shadow_of FB) by (clear - AMS AMF; shl).
  assert (D3 : shadow_of FB + 140 <= FB \/ FB + 24 <= shadow_of FB) by (clear - AMF; shl).
  assert (DC : (cfgA + 2 <= FB \/ FB + 24 <= cfgA) /\ (cfgA + 2 <= shadow_of FB \/ shadow_of FB + 140 <= cfgA))
    by (clear - OA3 AMC AMF; shl).
  assert (DS0 : (shadow_of cfgA + 1 <= SP \/ SP + 320 <= shadow_of cfgA)
                /\ (shadow_of cfgA + 1 <= FB \/ FB + 24 <= shadow_of cfgA)
                /\ (shadow_of cfgA + 1 <= shadow_of FB \/ shadow_of FB + 140 <= shadow_of cfgA))
    by (clear - AMS AMF AMC OA3 FB8; shl).
  assert (DS1 : (shadow_of (cfgA + 1) + 1 <= SP \/ SP + 320 <= shadow_of (cfgA + 1))
                /\ (shadow_of (cfgA + 1) + 1 <= FB \/ FB + 24 <= shadow_of (cfgA + 1))
                /\ (shadow_of (cfgA + 1) + 1 <= shadow_of FB \/ shadow_of FB + 140 <= shadow_of (cfgA + 1)))
    by (clear - AMS AMF AMC OA3 FB8; shl).
  clear AMS AMF AMC FB8 OA1 OA3.
  assert (OUTW : forall x, 0 <= x < AddrAUS.img_hi ->
            outside [(SP + 64, SP + 72); (SP + 160, SP + 168);
                     (SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)] x)
    by (intros x Hx; clear - Hx S0 F0 SF0; cbn [outside fst snd]; repeat split; try exact I; lia).
   
  eapply (SAU_tr_T23 RNG Q SP FB jfr h0 h1 h2 b0 b1 b2 b3);
    [exact S0| lia| exact RS| exact F0| exact F1| exact RF| lia| exact SF0| lia
    | eapply ExecF.rng_sub; [exact RSH| lia| lia]| lia| lia| exact SL| exact HD| exact SH| exact MI| exact RIMG| ].
  clear SL HD SH MI. intros m1 SL HD SH MU1 WM1 MI.
  unfold t23_wrSAU in *.
  trS TL MU1 WM1. trS S64 MU1 WM1. trS S160 MU1 WM1. trS S176 MU1 WM1.
  roS CB MU1. roS SC0 MU1. roS SC1 MU1.
  assert (SUB1 : sub_fp [(SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 4)]
                   [(SP + 64, SP + 72); (SP + 160, SP + 168);
                    (SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)]) by subw.
  pose proof (munch_weaken _ _ _ _ SUB1 MU1) as MUa. clear SUB1.
  assert (MP1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m1 (shadow_of FB + 4) 81).
  { intros x Hx.
    assert (O : outside [(SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 4)] (bv_unsigned x))
      by (clear - Hx D2 D3; cbn [outside fst snd]; repeat split; try exact I; lia).
    rewrite (MU1 x O). exact (MP x Hx). }
   
  eapply (SAU_tr_F8call SETF8 RNG Q);
    [lia| lia| lia| exact MP1| exact (rt_real_memset_munch25 _ _ _ RTM MUa OUTW)| exact MI| exact RIMG
    | eapply ExecF.rng_sub; [exact RSH| lia| lia]| ].
  clear MI MP1. intros t0a t1a t2a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a m2 MU2 WM2 MI FIL2.
  trS TL MU2 WM2. trS S64 MU2 WM2. trS S160 MU2 WM2. trS S176 MU2 WM2.
  trS SL MU2 WM2. trS HD MU2 WM2. trS SH MU2 WM2.
  roS CB MU2. roS SC0 MU2. roS SC1 MU2.
  assert (SUB2 : sub_fp [(shadow_of FB + 4, shadow_of FB + 4 + 81)]
                   [(SP + 64, SP + 72); (SP + 160, SP + 168);
                    (SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)]) by subw.
  pose proof (munch_trans _ _ _ _ MUa (munch_weaken _ _ _ _ SUB2 MU2)) as MUb. clear MUa.
  pose proof (wmono_trans psegsAUS _ _ _ WM1 WM2) as WMb. clear WM1.
   
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_chain3.SAU_tr_T4 RNG Q (shadow_of FB)
            e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 e54);
    [exact SF0| exact SFB| exact TL| exact MI| eapply ExecF.rng_sub; [exact RSH| lia| lia]| ].
  clear TL MI. intros m3 TL MU3 WM3 MI.
  trS S64 MU3 WM3. trS S160 MU3 WM3. trS S176 MU3 WM3.
  trS SL MU3 WM3. trS HD MU3 WM3. trS SH MU3 WM3.
  roS CB MU3. roS SC0 MU3. roS SC1 MU3.
  assert (MP3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m3 (shadow_of FB + 4) 81).
  { intros x Hx. rewrite (MU3 x) by (cbn [outside fst snd]; split; [lia| exact I]).
    rewrite (FIL2 x) by lia. discriminate. }
  assert (SUB3 : sub_fp [(shadow_of FB + 85, shadow_of FB + 140)]
                   [(SP + 64, SP + 72); (SP + 160, SP + 168);
                    (SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)]) by subw.
  pose proof (munch_trans _ _ _ _ MUb (munch_weaken _ _ _ _ SUB3 MU3)) as MUc. clear MUb.
  pose proof (wmono_trans psegsAUS _ _ _ WMb WM3) as WMc. clear WMb.
   
  eapply (SAU_tr_00call SET00 RNG Q);
    [lia| lia| lia| exact MP3| exact (rt_real_memset_munch25 _ _ _ RTM MUc OUTW)| exact MI| exact RIMG
    | eapply ExecF.rng_sub; [exact RSH| lia| lia]| ].
  clear MI MP3 FIL2. intros t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m4 MU4 WM4 MI FIL4.
  trS S64 MU4 WM4. trS S160 MU4 WM4. trS S176 MU4 WM4.
  trS SL MU4 WM4. trS HD MU4 WM4. trS SH MU4 WM4. trS TL MU4 WM4.
  roS CB MU4. roS SC0 MU4. roS SC1 MU4.
  pose proof (munch_trans _ _ _ _ MUc (munch_weaken _ _ _ _ SUB2 MU4)) as MUd. clear MUc.
  pose proof (wmono_trans psegsAUS _ _ _ WMc WM4) as WMd. clear WMc.
   
  eapply (SAU_tr_T5 RNG Q SP cfgA Lc j64 j160 c0 c1);
    [exact C0| exact C1B| exact LC| lia| lia| lia| exact S0| lia| exact S64| exact S160| exact S176
    | exact CB| exact SC0| exact SC1| exact MI| eapply ExecF.rng_sub; [exact RS| lia| lia]| exact RC| exact RSC0
    | exact RSC1| exact RIMG| ].
  clear S64 S160 S176 MI. intros m5 a2e v160 S64 S160 S176 EV MU5 WM5 MI.
  unfold t5_wrSAU in MU5.
  trS SL MU5 WM5. trS HD MU5 WM5. trS SH MU5 WM5. trS TL MU5 WM5.
  assert (FIL5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m5 (shadow_of FB + 4) (shadow_of FB + 4 + 81)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0)).
  { intros x Hx.
    assert (O : outside [(SP + 64, SP + 72); (SP + 160, SP + 168)]
                  (bv_unsigned x))
      by (clear - Hx D2; cbn [outside fst snd]; repeat split; try exact I; lia).
    rewrite (MU5 x O). apply FIL4. exact Hx. }
  assert (SUB5 : sub_fp [(SP + 64, SP + 72); (SP + 160, SP + 168)]
                   [(SP + 64, SP + 72); (SP + 160, SP + 168);
                    (SP + 312, SP + 320); (FB, FB + 24); (shadow_of FB, shadow_of FB + 140)]) by subw.
  pose proof (munch_trans _ _ _ _ MUd (munch_weaken _ _ _ _ SUB5 MU5)) as MUe. clear MUd.
  pose proof (wmono_trans psegsAUS _ _ _ WMd WM5) as WMe. clear WMd.
  eapply K; [exact SL| exact HD| exact SH| exact TL| exact FIL5| exact S64| exact S160| exact S176| exact EV
            | exact MUe| exact WMe| exact MI].
Qed.
End TrT25.
