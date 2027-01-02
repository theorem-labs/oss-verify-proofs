(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2StmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import B_i1Stmt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac disj := cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.


Local Ltac arith_onlyB :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch T with
             | @eq Z _ _ => fail | @eq nat _ _ => fail | @eq N _ _ => fail | @eq positive _ _ => fail
             | Z.le _ _ => fail | Z.lt _ _ => fail | Z.ge _ _ => fail | Z.gt _ _ => fail | le _ _ => fail | lt _ _ => fail
             | _ /\ _ => fail | _ \/ _ => fail | ~ _ => fail
             | _ => clear H
             end
         end.
Local Ltac disjB :=
  first [ (cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize Nat.add length];
           rewrite ?repeat_length; repeat match goal with H : id _ |- _ => unfold id in H end;
           arith_onlyB; repeat split; try exact I; lia)
        | disj ].



Definition bi1_ztail : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 40; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 96; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 640; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 576; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 2888; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 2888; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 16].

Lemma bi1_zsplit : forall (m : word -> option byte) S,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 7176 (repeat (Z_to_bv 8 0) 7176)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_z 4] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 12) bi1_ztail.
Proof.
  intros m S H.
  assert (J : rw_cells psegsAUS m S ([ai2_z 8; ai2_z 4] ++ bi1_ztail)).
  { eapply InitMem.rw_cells_recast; [exact H| | |].
    - unfold bi1_ztail, ai2_z. cbn [app cells_wf cell_wf].
      repeat (split; [apply repeat_length|]). exact I.
    - unfold bi1_ztail, ai2_z. cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - reflexivity. }
  apply Startup_kit.rw_cells_app in J. exact J.
Qed.

Lemma bi1_zglue : forall (m : word -> option byte) S pv,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 16180)] -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (S + 12) bi1_ztail ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2StmtS.ai2_zstate pv).
Proof.
  intros m S pv H1 H2.
  change (ai2_zstate pv) with ([C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180)] ++ bi1_ztail).
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 16180)] bi1_ztail)).
  split; [exact H1| exact H2].
Qed.

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Lemma bi1_za0_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.B_i1Stmt.bi1_za0.
Proof.
  unfold bi1_za0.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I1_RA_ZA, bi1_frame, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  zstep. if_true. zstep. zstep. zstep. do 11 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 80)] => replace (a + 80) with sp by lia end.
  apply K. exact ST.
Qed.



Lemma bi1_r2_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.B_i1Stmt.bi1_r2.
Proof.
  unfold bi1_r2.
  intros RNG F fc sp lo pv Q m x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  unfold A_I1_RA_R2, bi1_frame, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  zstep. if_true. zstep. zstep. do 11 zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 80)] => replace (a + 80) with sp by lia end.
  apply K. exact ST.
Qed.



Lemma bi1_enter_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.B_i1Stmt.bi1_enter.
Proof.
  unfold bi1_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st zah zfh opq
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZA ZAE ZF ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_II, A_I1_RA_ZA, II_STATE_SIZE, bi1_frame, aii_strm, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 80, sp); (pv + 48, pv + 56)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
   
  zstep. carve_frame 80%nat ST. do 3 zstep. do 3 zstep. do 2 zstep. do 2 zstep.
  zstep. zstep. brF_f K0. clear K0.
   
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAUS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAUS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAUS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAUS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
   
  destruct VOK as [V0|(V1 & V2)];
    [ subst vk; zstep; if_false
    | zstep; brF_t K0; clear K0;
      zstep; zstep; replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia); clear K0 ].
   
  all: zstep; zstep; if_false; zstep; zstep; zstep; if_false.
   
  all: zstep; brF_f K2; clear K2; zstep; zstep; brF_f KTa; clear KTa.
   
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep.
  

  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
       zstep; zstep; zstep; brF_t K4; clear K4.
   
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
       zstep; zstep; brF_t K5; clear K5.
   
  all: sh_rd SZP 8; zstep; zstep; if_false; zstep;
       zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false.
   
  all: (do 7 zstep); rewrite ret_pc_even by lia.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegsAUS mm pv 112)
           by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.



Lemma bi1Z_enter_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.B_i1Stmt.bi1Z_enter.
Proof.
  unfold bi1Z_enter.
  intros RNG F fc sp lo pv Q m VER vk msg st opq
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS SZP MR SR ZO VR VB VSH VOK VKR RV RVS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_II, A_I1_RA_ZA, II_STATE_SIZE, bi1_frame, aii_strm, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  unfold shz0 in SZP. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP.
  unfold shadow_of in SZP, RPVS, RVS, VSH |- *. unfold SHB in SZP, RPVS, RVS, VSH, SHV |- *.
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVR : 0 <= Z.shiftr VER 3 + 2147450880 /\ Z.shiftr VER 3 + 2147450880 + 1 <= sp - 80)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SPA : Z.shiftr pv 3 + 2147450880 + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVA : Z.shiftr VER 3 + 2147450880 + 1 <= pv \/ pv + 112 <= Z.shiftr VER 3 + 2147450880)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVV := Z.shiftr VER 3 + 2147450880) in *.
  assert (ESVV : id (SVV = Z.shiftr VER 3 + 2147450880)) by reflexivity. clearbody SVV.
  pose proof (munch_refl [(sp - 80, sp); (pv + 48, pv + 56); (pv + 64, pv + 88)] m) as MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7.
  zstep. carve_frame 80%nat ST. do 3 zstep. do 3 zstep. do 2 zstep. do 2 zstep.
  zstep. zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep. zstep.
  replace (Z.shiftr VER 3 + 2147450880) with SVV by (unfold id in ESVV; rewrite ESVV; reflexivity).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RDV : ov_read_bytes psegsAUS mm (wa SVV) 1 = Some [Z_to_bv 8 vk])
      by (unfold u8ro in VSH; pose proof (bytes_at_read psegsAUS mm SVV _ 0 1 VSH ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R);
    assert (RDB : ov_read_bytes psegsAUS mm (wa VER) 1 = Some [Z_to_bv 8 49])
      by (pose proof (bytes_at_read psegsAUS mm VER _ 0 1 VB ltac:(lia) ltac:(cbn; lia)) as R;
          rewrite Z.add_0_r in R; exact R)
  end.
  zstep. rewrite (sxb_small vk) by (destruct VOK as [?|[? ?]]; lia).
  destruct VOK as [V0|(V1 & V2)];
    [ subst vk; zstep; if_false
    | zstep; brF_t K0; clear K0;
      zstep; zstep; replace (Z.land VER 7) with (VER mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
      pose proof (Z.mod_pos_bound VER 8 ltac:(lia)) as VM8;
      brF_t_by K0 ltac:(rewrite !signed_small64 in K0 by lia; lia); clear K0 ].
  all: zstep; zstep; if_false; zstep; zstep; zstep; if_false.
  all: zstep; brF_f K2; clear K2; zstep; zstep; brF_f KTa; clear KTa.
  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 48) 6; sh_rd SZP 6; zstep; zstep; if_false; zstep.
  

  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 64) 8; sh_rd SZP 8; zstep; zstep; if_false;
       zstep; zstep; zstep; if_false.
  

  all: sh_rd SZP 8; zstep; zstep; if_false; zstep; zstep; zstep.
  all: zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false; zstep.
  

  all: zstep; zstep; zstep; sh_atx ESVP SVP pv (pv + 72) 9; sh_rd SZP 9; zstep; zstep; if_false;
       zstep; zstep; if_false;
       sh_rd SZP 9; zstep; zstep; if_false; zstep; zstep; zstep.
   
  all: sh_rd SZP 8; zstep; zstep; if_false; zstep;
       zstep; zstep; sh_atx ESVP SVP pv (pv + 80) 10; sh_rd SZP 10; zstep; zstep; if_false.
   
  all: do 7 zstep.
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZP1 := fresh "SZP1" in let RT1 := fresh "RT1" in
         assert (SZP1 : shz0 psegsAUS mm pv 112)
           by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
               unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP);
         assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mm)
           by (apply (rt_cellsA_eq_on m mm RT); intros x Hx; apply MU; cbn [outside]; repeat split; try exact I; lia);
         replace (SVP + 9) with (Z.shiftr (pv + 72) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         replace (SVP + 10) with (Z.shiftr (pv + 80) 3 + 2147450880)
           by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]);
         eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact SZP1]
       end.
Qed.



Lemma bi1_zaS_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.B_i1Stmt.bi1_zaS.
Proof.
  unfold bi1_zaS.
  intros MSR RNG F fc sp lo pv S Q m st zah zfh opq body x1 x8 x9 x18 x19 x20 x21 x22 x23 x24
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y19 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BS ST MI RT SZ0 FR ZS SZP ZA ZF ZFE ZO SB BL SZS AWIN K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS).
  destruct BS as (S0 & S8 & SM & SI & SST & SPV & RS & RSS & RWIN).
  unfold A_I1_RA_ZA, A_I1_RA_R2, II_STATE_SIZE, I1_BELOW in *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *.
  change (Z.to_nat 7176) with 7176%nat in SB, BL. change (7176 / 8) with 897 in RSS.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
   
  pose proof (A_dkitF.win_nshzG (sp - 80) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (NS : Z.of_nat (nshz S 7176) = 897) by (rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NP : Z.of_nat (nshz pv 112) = 14) by (rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (NL : Z.of_nat (nshz (sp - 80 - 4240) 144) = 18)
    by (rewrite (nshz_al (sp - 80 - 4240) 144) by (Z.div_mod_to_equations; lia); reflexivity).
  assert (SHS : 2147450880 <= shadow_of S /\ shadow_of S + 897 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHP : 2147450880 <= shadow_of pv /\ shadow_of pv + 14 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHW : 2147450880 <= shadow_of (sp - 80 - 4096) /\ shadow_of (sp - 80 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SHL : 2147450880 <= shadow_of (sp - 80 - 4240) /\ shadow_of (sp - 80 - 4240) + 18 = shadow_of (sp - 80 - 4096))
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (WS : shadow_of S + 897 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of S).
  { pose proof (A_dkitF.sh_apart_rng S 7176 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - SST LO; lia)) as D.
    rewrite NS in D. exact D. }
  assert (WP : shadow_of pv + 14 <= shadow_of (sp - 80 - 4096) \/ shadow_of (sp - 80 - 4096) + 512 <= shadow_of pv).
  { pose proof (A_dkitF.sh_apart_rng pv 112 (sp - 80 - 4096) 4096 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(reflexivity) ltac:(clear - PVA LO; lia)) as D.
    rewrite NP in D. exact D. }
  unfold bi1_frame, aii_strm in FR, ZS.
   
  zstep. brF_f K0. clear K0.
  zstep. zstep. zstep. zstep.
   
  assert (SH0 : 0 < 7176 -> shz psegsAUS m S 7176 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m S 7176)
    by (intros _; split; [exact (shz0_shz psegsAUS m S 7176 ltac:(lia) ltac:(lia) SZS) | exact AWIN]).
  assert (SZW : stk_shz0 psegsAUS m (sp - 80) 4096)
    by (unfold stk_shz0 in *; apply (shz0_sub psegsAUS m (sp - 80 - (144 + 4096)) (144 + 4096));
        [lia | lia | lia | lia | lia | exact SZ0]).
  pose proof (proj2 (stk_split psegsAUS m lo (sp - 80 - 4096) (sp - 80) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (sp - 80 - 4096) 4096)
    by (eapply A_dkitF.stk_mappedA; [exact STW| lia| lia| lia]).
  assert (RSTKW : rng RNG (sp - 80 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (A_dkitF.amsR MSR RNG Q _ F fc) with (spc := sp - 80) (D := S) (c := 0) (n := 7176) (junk := body);
    [ f_equal; lia | lia | lia | lia | lia | lia | exact SB | exact SH0 | exact RT | exact MI
    | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia | lia | exact SZW | exact MAPW
    | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; clear - SST LO; lia
    | exact RIMG | exact RSTKW | exact RS | intros _; exact RWIN | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NW in MU1.
  rewrite ret_pc_even by lia.
  replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) with (Z_to_bv 8 0) in DC by (apply bv_eq; reflexivity).
   
  assert (FR1 : rw_cells psegsAUS m1 (sp - 80)
                  [C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
    by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| disj]).
  assert (ZS1 : rw_cells psegsAUS m1 (pv + 48)
                  [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)])
    by (eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| disj]).
  assert (SZP1 : shz0 psegsAUS m1 pv 112) by (eapply A_dkitF.shz0_transport; [exact SZP| exact MU1| rewrite NP; disj]).
  assert (SZS1 : shz0 psegsAUS m1 S 7176) by (eapply A_dkitF.shz0_transport; [exact SZS| exact MU1| rewrite NS; disj]).
  assert (ST1 : stk psegsAUS m1 lo (sp - 80)) by (eapply A_dkitF.stk_wmonoA; [exact ST| lia| exact WM1]).
  destruct (bi1_zsplit m1 S DC) as (HD & TL). clear DC. unfold ai2_z in HD.
   
  assert (MUt : munch [(sp - 80 - 4096, sp); (shadow_of (sp - 80 - 4096), shadow_of (sp - 80)); (pv + 56, pv + 64);
                       (S, S + 7176)] m m1).
  { rewrite EW. eapply munch_weaken; [| exact MU1]. unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx;
      intuition lia. }
  clear MU1 FR ZS SB SZP SZS ST.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 12)] m1) as MUa. pose proof (wmono_refl psegsAUS m1) as WMa.
  hide TL. hide SZ1. hide SZ0.
   
  unfold shz0 in SZP1, SZS1. rewrite (nshz_al pv 112) in SZP1 by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS1 by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP1. change (Z.to_nat (7176 / 8)) with 897%nat in SZS1.
  unfold shadow_of in SZP1, SZS1, RPVS, RSS |- *. unfold SHB in SZP1, SZS1, RPVS, RSS |- *.
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP1 7. zstep. zstep. if_false.
   
  zstep. zstep. zstep. brF_f KT0. clear KT0.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS1 0. zstep. zstep. if_false. zstep. zstep.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS1 1. zstep. rewrite ?(sxb_small 0) by lia. zstep. if_false.
  zstep. zstep. zstep.
   
  zstep. zstep.
  replace (SVP + 7) with (Z.shiftr (pv + 56) 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof ESVP as E'; unfold id in E'; apply (shb_off pv); [lia | lia | exact E' | lia | lia]).
  

  unhide TL; unhide SZ1; unhide SZ0.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (TL2 : rw_cells psegsAUS mf (S + 12) bi1_ztail)
      by (eapply rw_cells_transport; [exact TL| exact MUa| exact WMa|
          

          first [ (change (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size bi1_ztail)) with 7164; disjB)
                | (unfold bi1_ztail, ai2_z; disjB) ] ])
  end.
   
  pose proof WM1 as WMf.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (RTf : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mf)
      by (eapply A_dkitF.rt_cellsA_hiW; [exact RT| exact MUt| exact WMf|]; rewrite EW; repeat constructor; cbn [fst]; lia)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZf : stk_shz0 psegsAUS mf (sp - 80) (144 + 4096))
  end.
  {  
    unfold stk_shz0 in *.
    lazymatch goal with |- shz0 _ ?mf _ _ =>
      assert (LOW : shz0 psegsAUS mf (sp - 80 - 4240) 144);
      [ eapply A_dkitF.shz0_transport; [| exact MUt|];
        [ apply (shz0_sub psegsAUS m (sp - 80 - (144 + 4096)) (144 + 4096)); [lia | lia | lia | lia | lia | exact SZ0]
        | rewrite NL, EW; disjB ]
      | ]
    end.
    lazymatch goal with |- shz0 _ ?mf _ _ =>
      assert (UP : shz0 psegsAUS mf (sp - 80 - 4096) 4096)
        by (eapply A_dkitF.shz0_transport; [exact SZ1| exact MUa| rewrite NW; disjB])
    end.
    replace (sp - 80 - (144 + 4096)) with (sp - 80 - 4240) by lia.
    apply shz0_app; [lia | lia | lia | clear - SP16; Z.div_mod_to_equations; lia
                    | clear - SP16; Z.div_mod_to_equations; lia | lia | exact LOW |].
    replace (sp - 80 - 4240 + 144) with (sp - 80 - 4096) by lia. exact UP. }
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZPf : shz0 psegsAUS mf pv 112)
      by (unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia); change (Z.to_nat (112 / 8)) with 14%nat;
          unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP1)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (SZSf : shz0 psegsAUS mf S 7176)
      by (unfold shz0; rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia); change (Z.to_nat (7176 / 8)) with 897%nat;
          unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS1)
  end.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    eapply K; [ exact MUt | exact WMf | exact MI1 | exact RTf | exact ST1 | exact SZf | exact FR1 | exact ZS1
              | exact SZPf | exact (bi1_zglue mf S pv HD TL2) | exact SZSf ]
  end.
Qed.

End Walk.
