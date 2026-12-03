(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
Import -(notations) DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import A_u16.

    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2_proof.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).



Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition i1_vA (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc v).

Lemma set_pc_idIA : forall v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

Definition A_STG : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_stage_bytes.                           
Definition A_STG_HGET : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_stage_bytes + 0x58)).    
Definition A_STG_FILL : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_stage_bytes + 0x88)).    
Definition A_STG_TAKE : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_stage_bytes + 0xcc)).    

Section HeadA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Lemma stg_headA : forall (Q : machine_state -> Prop) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (sp vA lo D cap kind : Z) (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc)
      (P : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pre vA v P ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> lo + 64 <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE <= sp - 64) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v <= lo -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= vA ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v))) ->
    0 <= D < 2^64 -> 0 <= cap < 2^64 -> 0 <= kind < 2^64 ->
    (forall (pick : Z) (pc' : Z) (m' : mem) (junk : list byte) (y1 y10 y11 y12 y13 y14 y15 : word),
       pick = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val v P mod 3 ->
       pc' = (if pick =? 1 then A_STG_TAKE else if pick =? 2 then A_STG_FILL else A_STG_HGET) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA (i1_vA v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) P -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 48) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (sp - 48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 8 junk; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1] ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' vA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_prog_len v) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(vA + 16, vA + 24); (sp - 64, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m' ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz D) (wz cap) y10 y11 y12 y13 y14 y15 x16 x17
                                 (wz vA) (wz kind) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz pc') fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS RNG Q (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz vA) (wz D) (wz cap) (wz kind) x14 x15 x16 x17 x18 x19
                              x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_STG) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros until x31.
    intros V PB MI PRE ST LO LOA SEPV SEPP PLP SHB0 SZV SZP RV RP VIM FIMG FST FV FVS FP FPS DR CR KR K.
    unfold A_STG, A_STG_TAKE, A_STG_FILL, A_STG_HGET in *.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (u8_val_range v P) as BR.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in GOT, SHV.
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (SV1 : Z.shiftr vA 3 + SHB + 81 <= sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr vA 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU0. pose proof (wmono_refl psegsAUS m) as WM0.
     
    assert (Vh : id (VAT psegsAUS m vA v)) by exact V. assert (PBh : id (u8ro psegsAUS m (mv_prog v) P)) by exact PB.
    let T1 := type of GOT in let T2 := type of SHV in
    assert (GOTh : id T1) by exact GOT; assert (SHVh : id T2) by exact SHV.
    assert (SZVh : id (shz0 psegsAUS m vA 648)) by exact SZV.
    assert (SZPh : id (shz psegsAUS m (mv_prog v) (mv_prog_len v))) by exact SZP.
    clear V PB GOT SHV SHB0 SZV SZP.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    unfold id in Vh, PBh, GOTh, SHVh, SZVh, SZPh.
    lazymatch goal with M : munch _ m ?mf, W : wmono _ m ?mf |- _ =>
      rename M into MU1; rename W into WM1;
      assert (V1 : VAT psegsAUS mf vA v)
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MU1| exact WM1|]; rewrite vcells_size; cbn;
            unfold VSIZE; lia);
      assert (PB1 : u8ro psegsAUS mf (mv_prog v) P)
        by (unfold u8ro in PBh |- *; eapply bytes_at_transport; [exact PBh| exact MU1| cbn; lia]);
      assert (SHB1 : shbase_ok psegsAUS mf)
        by (split; [eapply rw_cells_transport; [exact GOTh| exact MU1| exact WM1| cbn]
                   | eapply rw_cells_transport; [exact SHVh| exact MU1| exact WM1| cbn]];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT,
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR; clear - LO LOA ALO; lia);
      assert (SZV1 : shz0 psegsAUS mf vA 648)
        by (unfold shz0 in SZVh |- *; rewrite N81 in SZVh |- *; unfold shadow_of in *; unfold u8ro in *;
            eapply bytes_at_transport; [exact SZVh| exact MU1| rewrite repeat_length; cbn; lia]);
      assert (SZP1 : shz psegsAUS mf (mv_prog v) (mv_prog_len v))
    end.
    { destruct SZPh as (r & LAST & SZU). exists r. split; [exact LAST|]. unfold u8ro in *.
      assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                    = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1).
      { unfold shz_bytes, nshz. rewrite length_app, repeat_length. cbn [length].
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
      eapply bytes_at_transport; [exact SZU| exact MU1|]. cbn [disjoint_from]. rewrite NBv.
      unfold shadow_of, amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [| exact I]. Z.div_mod_to_equations. lia. }
    clear Vh PBh GOTh SHVh SZVh SZPh.
    assert (LO' : lo + 16 <= sp + -48) by lia.
    assert (SEPV' : sp + -48 <= vA \/ vA + 648 <= sp + -48 - 16) by lia.
    assert (FST' : rng RNG lo (sp + -48 - lo)) by (eapply rng_sub'; [exact FST| lia]).
    lazymatch goal with FRf : rw_cells psegsAUS _ (sp + -48) _ |- _ => rename FRf into FR1 end.
    eapply evtF_cut;
      [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA v P lo);
       try eassumption; unfold VSIZE; lia|].
    cbv beta. intros ms2 (u1 & u11 & u12 & u13 & u14 & u15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2
                          & SHB2 & SZV2 & SZP2).
    rewrite (ret_pc_even (addr! (AddrAUS.f_stage_bytes + 0x2c))) by (cbn; lia).
     
    lazymatch type of FR1 with rw_cells _ _ ?A ?cs =>
      assert (FR2 : rw_cells psegsAUS m2 A cs) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; lia]) end.
    assert (MU : munch [(vA + 16, vA + 24); (sp - 64, sp)] m m2)
      by (eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
          unfold sub_fp; cbn [outside]; intros; lia).
    assert (WM : wmono psegsAUS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
    replace (sp + -48) with (sp - 48) in * by lia.
     
    assert (KK : forall (pk0 pcx : Z) (w10 w11 w12 : word), pk0 = u8_val v P mod 3 ->
      pcx = (if pk0 =? 1 then addr! (AddrAUS.f_stage_bytes + 0xcc)
             else if pk0 =? 2 then addr! (AddrAUS.f_stage_bytes + 0x88) else addr! (AddrAUS.f_stage_bytes + 0x58)) ->
      evtF psegsAUS RNG Q (MS (mkR u1 (wz (sp - 48)) x3 x4 x5 x6 x7 (wz D) (wz cap) w10 w11 w12 u13 u14 u15 x16 x17
                                (wz vA) (wz kind) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz pcx) fc None m2 (seg_rom psegsAUS))).
    { intros pk0 pcx w10 w11 w12 E1 E2.
      eapply (K pk0 pcx m2); [exact E1| exact E2| exact V2| exact PB2| exact MI2| exact ST2| exact FR2| exact SHB2
                             | exact SZV2| exact SZP2| exact MU| exact WM]. }
    clear K.
     
    remember (u8_val v P) as X eqn:EX.
    do 8 zstep.
    lazymatch goal with |- context [wz (Z.land ?ee 255)] =>
      let ee' := eval pattern X in ee in
      lazymatch ee' with ?f _ =>
        let EQ := fresh "EQ" in
        assert (EQ : forall x, 0 <= x < 256 -> Z.land (f x) 255 = x mod 3)
          by (let xx := fresh "xx" in let Hxx := fresh "Hxx" in
              intros xx Hxx; apply Z.eqb_eq; apply (checkNA_sound 256 (fun x => Z.land (f x) 255 =? x mod 3));
              [vm_compute; reflexivity| exact Hxx]);
        replace (Z.land ee 255) with (X mod 3) by (symmetry; apply (EQ X); exact BR);
        clear EQ
      end
    end.
    pose proof (Z.mod_pos_bound X 3 ltac:(lia)) as M3.
    remember (X mod 3) as pk eqn:Epk.
     
    zstep. zstep.
    destruct (Z.eq_dec pk 1) as [E1|N1].
    - first [brF_t Bx; try clear Bx | if_true].
      eapply (KK pk); [reflexivity| rewrite E1; vm_compute; reflexivity].
    - first [brF_f Bx; try clear Bx | if_false].
       
      zstep.
      destruct (Z.eq_dec pk 0) as [E0|N0].
      + first [brF_f By; try clear By | if_false].
        eapply (KK pk); [reflexivity| rewrite E0; vm_compute; reflexivity].
      + assert (E2 : pk = 2) by lia.
        first [brF_t By; try clear By | if_true].
        eapply (KK pk); [reflexivity| rewrite E2; vm_compute; reflexivity].
  Qed.
End HeadA.
