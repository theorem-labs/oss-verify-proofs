(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require Import A_drkF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac disj := cbn [disjoint_from cells_size csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

 
Definition drk_ws (sp pv S : Z) : list (Z * Z) :=
  [(sp - 48 - 4096, sp); (shadow_of (sp - 48 - 4096), shadow_of (sp - 48));
   (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12); (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)].

 
Lemma sh_apart_win : forall P len sp, 0 <= P -> 0 < len -> 0 <= sp - 48 - 4096 -> sp mod 16 = 0 ->
  (P + len <= sp - 48 - 4096 \/ sp - 48 <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of (sp - 48 - 4096) \/ shadow_of (sp - 48) <= shadow_of P.
Proof.
  intros P len sp P0 L S0 H16 H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma win_nshz : forall sp, sp mod 16 = 0 -> 0 <= sp - 48 - 4096 ->
  Z.of_nat (nshz (sp - 48 - 4096) 4096) = 512 /\ shadow_of (sp - 48) = shadow_of (sp - 48 - 4096) + 512.
Proof.
  intros sp H16 H0. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

 
Lemma drk_neg_mod : forall w, Z_to_bv 64 (0 - w mod 18446744073709551616) = Z_to_bv 64 (- w).
Proof.
  intros w. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Section Walk.
Context {rc : runConstT}.
Hypothesis AD0 : adler0_runA.
Hypothesis CK0 : crc0_runA.

 
Local Ltac trc H MUc WMc :=
  lazymatch type of H with rw_cells ?sg ?m0 ?A ?cs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : rw_cells sg m1 A cs) by (eapply rw_cells_transport; [exact H| exact MUc| exact WMc| disj]);
      clear H; rename H' into H
    end
  end.
Local Ltac trb H MUc :=
  lazymatch type of H with u8ro ?sg ?m0 ?A ?bs =>
    lazymatch type of MUc with munch _ _ ?m1 =>
      let H' := fresh in
      assert (H' : u8ro sg m1 A bs) by (unfold u8ro in *; eapply bytes_at_transport; [exact H| exact MUc| disj]);
      clear H; rename H' into H
    end
  end.



Lemma adrk_st : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st pb W : Z) (adl lf gz : word) (lv mt : Z)
    (x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 t0 t1 t2 a1 a2 a3 a5 a6 a7 y18 t3 t4 t5 t6 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drkA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drkA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (sp - 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 2)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (pv + 96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 adl] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 32) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 W)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 76) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 lf] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 gz] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 196) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 lv)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (S + 5928) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 mt)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S 5968 ->
  0 <= W < 2 ^ 31 -> -2 ^ 31 <= lv < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 32 - 4096, sp - 32); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' lo (sp - 32) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (pv + 88) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 2)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (pv + 96) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (if W =? 2 then 0 else 1))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 (if W =? 2 then 57 else 42))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 16) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 32) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 pb); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 W)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 76) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 (-2))] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 0)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 196) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 lv)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' (S + 5928) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 mt)] ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' S 5968 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.A_DRK_RA) (Z_to_bv 64 (sp - 32)) x3 x4 y5 y6 y7 (Z_to_bv 64 S)
                (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB)
                (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
                (Z_to_bv 64 (if lv =? 0 then mt else 0)) x19 x20 x21 x22 x23 x24 x25 x26 x27
                y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f__tr_init) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 32)) x3 x4 t0 t1 t2 (Z_to_bv 64 S) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 pv)
             a1 a2 a3 (Z_to_bv 64 W) a5 a6 a7 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.A_DRK + 0x1d8)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st pb W adl lf gz lv mt x3 x4 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 t0 t1 t2 a1 a2 a3
    a5 a6 a7 y18 t3 t4 t5 t6 GEO FP ST MI RT CSZ CDT CAD C0 C16 C32 C76 C56 C196 C5928 SZP SZS WR LVR MTR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  unfold A_DRK, A_DRK_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(sp - 32 - 4096, sp - 32); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
   
  zstep. rewrite swrap32_id by lia. zstep. zstep. zstep.
  destruct (Z.eq_dec W 2) as [W2|W2].
  -  
    brF_t K6. clear K6. zstep.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
     
    zstep. zstep. zstep. zstep. brF_f K7. clear K7.
     
    zstep. zstep. zstep. zstep.
    assert (RSc : rng RNG (sp - 32 - 144) 144) by (eapply rng_sub; [exact RSTK| lia| lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
      assert (RTc : rt_cellsA M2) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (CK0 RNG F fc (sp - 32) lo Q _);
      [ lia | lia | lia | unfold HIGHMEM_LO; lia | exact ST | exact MI | exact RTc | exact RIMG | exact RSc | ].
    intros mc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MUc WMc MIc RTc' STc.
    rewrite ret_pc_even by lia.
    trc CSZ MUc WMc. trc CDT MUc WMc. trc CAD MUc WMc. trc C0 MUc WMc. trc C16 MUc WMc. trc C32 MUc WMc.
    trc C76 MUc WMc. trc C56 MUc WMc. trc C196 MUc WMc. trc C5928 MUc WMc. trb SZP MUc. trb SZS MUc.
    assert (MU' : munch [(sp - 32 - 4096, sp - 32); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m mc)
      by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUc]];
          unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
    clear MU MUc. rename MU' into MU.
    pose proof (wmono_trans psegs _ _ _ WM WMc) as WM'. clear WM. rename WM' into WM.
    clear ST MI. rename STc into ST. rename MIc into MI.
     
    zstep.
     
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP 12. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small lv) by lia. zstep.
    rewrite (proj2 (Z.eqb_eq W 2) W2) in K.
    destruct (Z.eq_dec lv 0) as [LV0|LV0].
    +  
      rewrite (proj2 (Z.eqb_eq lv 0) LV0) in K. subst lv.
      brF_t K8. clear K8.
      zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small mt) by lia.
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
    +  
      rewrite (proj2 (Z.eqb_neq lv 0) LV0) in K.
      brF_f K8. clear K8. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
  -  
    brF_f K6. clear K6. zstep. zstep.
    zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false.
     
    zstep. zstep. zstep. zstep. brF_t K7. clear K7.
     
    zstep. zstep. zstep. zstep.
    assert (RSc : rng RNG (sp - 32 - 176) 176) by (eapply rng_sub; [exact RSTK| lia| lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M2 _) =>
      assert (RTc : rt_cellsA M2) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (AD0 RNG F fc (sp - 32) lo Q _);
      [ lia | lia | lia | unfold HIGHMEM_LO; lia | exact ST | exact MI | exact RTc | exact RIMG | exact RSc | ].
    intros mc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MUc WMc MIc RTc' STc.
    rewrite ret_pc_even by lia.
    trc CSZ MUc WMc. trc CDT MUc WMc. trc CAD MUc WMc. trc C0 MUc WMc. trc C16 MUc WMc. trc C32 MUc WMc.
    trc C76 MUc WMc. trc C56 MUc WMc. trc C196 MUc WMc. trc C5928 MUc WMc. trb SZP MUc. trb SZS MUc.
    assert (MU' : munch [(sp - 32 - 4096, sp - 32); (pv + 96, pv + 104); (S + 8, S + 12); (S + 76, S + 80); (S + 56, S + 64)] m mc)
      by (eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MUc]];
          unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia).
    clear MU MUc. rename MU' into MU.
    pose proof (wmono_trans psegs _ _ _ WM WMc) as WM'. clear WM. rename WM' into WM.
    clear ST MI. rename STc into ST. rename MIc into MI.
     
    zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 96) 12. sh_rd SZP 12. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep. zstep.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small lv) by lia. zstep.
    rewrite (proj2 (Z.eqb_neq W 2) W2) in K.
    destruct (Z.eq_dec lv 0) as [LV0|LV0].
    +  
      rewrite (proj2 (Z.eqb_eq lv 0) LV0) in K. subst lv.
      brF_t K8. clear K8.
      zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 5928) 741. sh_rd SZS 741. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small mt) by lia.
      zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
    +  
      rewrite (proj2 (Z.eqb_neq lv 0) LV0) in K.
      brF_f K8. clear K8. zstep. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M3 _) =>
        assert (RT3 : rt_cellsA M3) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
      end.
      eapply K; [ exact MU | exact WM | exact MI | exact RT3 | exact ST | exact CSZ | exact CDT | exact CAD | exact C0
                | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
                | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP;
                  exact SZP
                | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
                  change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS;
                  exact SZS ].
Qed.



Lemma adrk_tail : forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (tin : word) (tom : list byte) (za zf : Z) (dt adl : word) (st pb : Z) (po pend : word) (wr : Z) (lf gz : word)
    (lv mt : Z)
    (y1 x3 x4 t0 t1 t2 y8 a1 a3 a5 a6 a7 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drkA_geo sp lo pv S -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drkA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m lo (sp - 32) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_strm m pv S tin tom za zf dt adl -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_state m pv S st pb po pend wr lf ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_state14 m S gz lv mt ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S 5968 ->
  0 <= pb < 2 ^ 64 -> -2 ^ 31 < wr < 2 ^ 31 -> -2 ^ 31 <= lv < 2 ^ 31 -> -2 ^ 31 <= mt < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 32 - 4096, sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12);
            (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] m m' ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' lo (sp - 32) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_strm m' pv S (Z_to_bv 64 0) (repeat (Z_to_bv 8 0) 16) za zf (Z_to_bv 64 2) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_adler wr)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_state m' pv S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status wr) pb (Z_to_bv 64 pb) (Z_to_bv 64 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_wrap wr) (Z_to_bv 64 (-2)) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_state14 m' S (Z_to_bv 64 0) lv mt ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' pv 112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' S 5968 ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.A_DRK_RA) (Z_to_bv 64 (sp - 32)) x3 x4 y5 y6 y7 (Z_to_bv 64 S)
                (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB)
                (Z_to_bv 64 S) y11 y12 y13 y14 y15 y16 y17
                (Z_to_bv 64 (if lv =? 0 then mt else 0)) x19 x20 x21 x22 x23 x24 x25 x26 x27
                y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f__tr_init) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 32)) x3 x4 t0 t1 t2 y8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 pv)
             a1 (Z_to_bv 64 (pv + 56)) a3 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 56))) a5 a6 a7
             y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd.A_drkStmt.A_DRK + 0xdc)) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m tin tom za zf dt adl st pb po pend wr lf gz lv mt y1 x3 x4 t0 t1 t2 y8 a1 a3 a5 a6 a7 y18
    x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 GEO FP ST MI RT STRM STATE STATE14 SZP SZS PBR WRR LVR MTR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS & RWIN).
  destruct STRM as (CTI & CTO & CSZ & CDT & CAD).
  destruct STATE as (C0 & C16 & C32 & C76).
  destruct STATE14 as (C56 & C196 & C5928).
  unfold A_DRK, A_DRK_RA in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
   
  pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS.
  unfold shadow_of, SHB.
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SVPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= SVS /\ SVS + 746 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS, Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(sp - 32 - 4096, sp - 32); (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 104); (S + 8, S + 12);
                          (S + 32, S + 52); (S + 76, S + 80); (S + 56, S + 64)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 40) 5. sh_rd SZP 5. zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 16) 2. sh_rd SZP 2. zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 48) 6. sh_rd SZP 6. zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 88) 11. sh_rd SZP 11. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. zstep.
   
  sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false. zstep.
  zstep. brF_f KTa. clear KTa. zstep. zstep. brF_f KTb. clear KTb.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5. zstep. zstep. if_false. zstep.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. zstep. if_false.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 32) 4. sh_rd SZS 4. zstep. zstep. if_false.
  

  zstep. zstep. zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. rewrite (sx32_small wr) by lia. zstep.
  destruct (Z_lt_le_dec wr 0) as [WN|WP].
  - 

    brF_f K5. clear K5.
    zstep. rewrite (drk_neg_mod wr). zstep. rewrite (swrap_negw_mod wr) by lia. zstep. brF_f KTc. clear KTc.
    sh_rd SZS 6. zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. zstep.
    assert (EWR : drk_wrap wr = - wr) by (unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia).
    replace (Z_to_bv 64 (- wr)) with (Z_to_bv 64 (drk_wrap wr)) in * by (rewrite EWR; reflexivity).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (RT1 : rt_cellsA M1) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (adrk_st RNG F fc sp lo pv S Q _ za zf st pb (drk_wrap wr));
      [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact CSZ | exact CDT | exact CAD | exact C0
      | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
      | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
      | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS
      | unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia | exact LVR | exact MTR | ].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 CSZ2 CDT2 CAD2 C02 C162 C322
      C762 C562 C1962 C59282 SZP2 SZS2.
    assert (CTI2 : rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)])
      by (eapply rw_cells_transport; [exact CTI| exact MU2| exact WM2| disj]).
    assert (CTO2 : rw_cells psegs m' (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)]).
    { eapply InitMem.rw_cells_recast; [eapply rw_cells_transport; [exact CTO| exact MU2| exact WM2| disj]| | |].
      - split; [apply repeat_length| exact I].
      - vm_compute. reflexivity.
      - reflexivity. }
    eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM2) | exact MI2 | exact RT2 | exact ST2
              | split; [exact CTI2| split; [exact CTO2| split; [exact CSZ2| split; [exact CDT2| exact CAD2]]]]
              | split; [exact C02| split; [exact C162| split; [exact C322| exact C762]]]
              | split; [exact C562| split; [exact C1962| exact C59282]] | exact SZP2
              | exact SZS2 ].
    eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
  -  
    brF_t K5. clear K5.
    assert (EWR : drk_wrap wr = wr) by (unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia).
    replace (Z_to_bv 64 wr) with (Z_to_bv 64 (drk_wrap wr)) in * by (rewrite EWR; reflexivity).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (RT1 : rt_cellsA M1) by (eapply rt_cellsA_hiW; [exact RT| exact MU| exact WM|]; repeat constructor; cbn [fst]; lia)
    end.
    eapply (adrk_st RNG F fc sp lo pv S Q _ za zf st pb (drk_wrap wr));
      [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT1 | exact CSZ | exact CDT | exact CAD | exact C0
      | exact C16 | exact C32 | exact C76 | exact C56 | exact C196 | exact C5928
      | unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP
      | unfold shz0; rewrite (nshz_al S 5968) by (Z.div_mod_to_equations; lia);
        change (Z.to_nat (5968 / 8)) with 746%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS
      | unfold drk_wrap; destruct (Z.ltb_spec wr 0); lia | exact LVR | exact MTR | ].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 CSZ2 CDT2 CAD2 C02 C162 C322
      C762 C562 C1962 C59282 SZP2 SZS2.
    assert (CTI2 : rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)])
      by (eapply rw_cells_transport; [exact CTI| exact MU2| exact WM2| disj]).
    assert (CTO2 : rw_cells psegs m' (pv + 40) [CB 16 (repeat (Z_to_bv 8 0) 16)]).
    { eapply InitMem.rw_cells_recast; [eapply rw_cells_transport; [exact CTO| exact MU2| exact WM2| disj]| | |].
      - split; [apply repeat_length| exact I].
      - vm_compute. reflexivity.
      - reflexivity. }
    eapply K; [ | exact (wmono_trans psegs _ _ _ WM WM2) | exact MI2 | exact RT2 | exact ST2
              | split; [exact CTI2| split; [exact CTO2| split; [exact CSZ2| split; [exact CDT2| exact CAD2]]]]
              | split; [exact C02| split; [exact C162| split; [exact C322| exact C762]]]
              | split; [exact C562| split; [exact C1962| exact C59282]] | exact SZP2
              | exact SZS2 ].
    eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

End Walk.

 
Section Enter.
Context {rc : runConstT}.
Theorem adrkA_enter_ok : adrkA_enter.
Proof.
  unfold adrkA_enter.
  intros MSR AD0 CK0 RNG F fc sp lo pv S Q m tin tom za zf dt adl st pb po pend wr lf gz lv mt
    x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT SSTK STRM STATE STATE14 SZP SZS AWIN ZA ZF SOK PBR WRR LVR MTR K.
  pose proof GEO as GEO0. pose proof FP as FP0.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  destruct STRM as (CTI & CTO & CSZ & CDT & CAD).
  destruct STATE as (C0 & C16 & C32 & C76).
  destruct STATE14 as (C56 & C196 & C5928).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
   
  pose proof (win_nshzG (sp - 32) ltac:(clear - SP16; Z.div_mod_to_equations; lia) ltac:(lia)) as (NW & EW).
  assert (SHW : 2147450880 <= shadow_of (sp - 32 - 4096) /\ shadow_of (sp - 32 - 4096) + 512 <= 17594333495296)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
   
  eapply adrk_head;
    [ exact GEO0 | exact FP0 | exact ST | exact MI | exact RT | exact CSZ | exact C0 | exact SZP | exact SZS | exact ZA
    | exact ZF | exact SOK | ].
  intros m0 a5 a6 MU0 WM0 MI0 RT0 ST0 FR0 CSZ0 C00 SZP0 SZS0.
  assert (CTI0 : rw_cells psegs m0 (pv + 16) [C8 tin]) by (eapply rw_cells_transport; [exact CTI| exact MU0| exact WM0| disj]).
  assert (CTO0 : rw_cells psegs m0 (pv + 40) [CB 16 tom]) by (eapply rw_cells_transport; [exact CTO| exact MU0| exact WM0| disj]).
  assert (CDT0 : rw_cells psegs m0 (pv + 88) [C4 dt]) by (eapply rw_cells_transport; [exact CDT| exact MU0| exact WM0| disj]).
  assert (CAD0 : rw_cells psegs m0 (pv + 96) [C8 adl]) by (eapply rw_cells_transport; [exact CAD| exact MU0| exact WM0| disj]).
  assert (C160 : rw_cells psegs m0 (S + 16) [C8 (Z_to_bv 64 pb)])
    by (eapply rw_cells_transport; [exact C16| exact MU0| exact WM0| disj]).
  assert (C320 : rw_cells psegs m0 (S + 32) [C8 po; C8 pend; C4 (Z_to_bv 64 wr)])
    by (eapply rw_cells_transport; [exact C32| exact MU0| exact WM0| disj]).
  assert (C760 : rw_cells psegs m0 (S + 76) [C4 lf]) by (eapply rw_cells_transport; [exact C76| exact MU0| exact WM0| disj]).
  assert (C560 : rw_cells psegs m0 (S + 56) [C8 gz]) by (eapply rw_cells_transport; [exact C56| exact MU0| exact WM0| disj]).
  assert (C1960 : rw_cells psegs m0 (S + 196) [C4 (Z_to_bv 64 lv)])
    by (eapply rw_cells_transport; [exact C196| exact MU0| exact WM0| disj]).
  assert (C59280 : rw_cells psegs m0 (S + 5928) [C4 (Z_to_bv 64 mt)])
    by (eapply rw_cells_transport; [exact C5928| exact MU0| exact WM0| disj]).
  assert (SST0 : stk_shz0 psegs m0 (sp - 32) 4096)
    by (unfold stk_shz0; eapply shz0_transport; [exact SSTK| exact MU0| rewrite NW; disj]).
   
  eapply (adrk_tail AD0 CK0);
    [ exact GEO0 | exact FP0 | exact ST0 | exact MI0 | exact RT0
    | split; [exact CTI0| split; [exact CTO0| split; [exact CSZ0| split; [exact CDT0| exact CAD0]]]]
    | split; [exact C00| split; [exact C160| split; [exact C320| exact C760]]]
    | split; [exact C560| split; [exact C1960| exact C59280]] | exact SZP0 | exact SZS0 | exact PBR
    | exact WRR | exact LVR | exact MTR | ].
  intros m2 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU2 WM2 MI2 RT2 ST2 STRM2 STATE2 STATE142 SZP2 SZS2.
  assert (SST2 : stk_shz0 psegs m2 (sp - 32) 4096)
    by (unfold stk_shz0 in *; eapply shz0_transport; [exact SST0| exact MU2| rewrite NW; disj]).
  assert (FR2 : drkA_frame sp m2 x1 x8 x9 x18)
    by (unfold drkA_frame in *; eapply rw_cells_transport; [exact FR0| exact MU2| exact WM2| disj]).
  eapply K;
    [ | exact (wmono_trans psegs _ _ _ WM0 WM2) | exact MI2 | exact RT2 | exact ST2 | exact SST2 | exact FR2
      | exact STRM2 | exact STATE2 | exact STATE142 | exact SZP2 | exact SZS2 ].
  eapply munch_trans; [eapply munch_weaken; [| exact MU0]| eapply munch_weaken; [| exact MU2]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.

End Enter.
