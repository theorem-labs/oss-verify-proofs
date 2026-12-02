(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP ZliftSKitP AddrPS TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRdOpsP GzReadNrPK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsNrP GzRdOpsNrUP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
Import ListNotations.
Open Scope Z_scope.
 
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
 
Local Ltac brboth K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K
  end.

Section NrPK39.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZREADX_DEPTH_S : Z.
   
  Hypothesis HD48 : 48 <= GZREADX_DEPTH_S.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc DPSImg.psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc DPSImg.psegsS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc DPSImg.psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME DPSImg.psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DPSImg.psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DPSImg.psegsS gz_infrep.

  

  Lemma gzread_nr_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a0 = p -> gz_mode g = GZ_WRITE ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk DPSImg.psegsS m lo q -> lo <= q - 48 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a3' a4' : word),
       munch [(q - 48, q)] m m' -> wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzread) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha0 Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    pose proof (munch_refl [(q - 48, q)] m) as MU. pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. brboth K0.
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc
                                | first [reflexivity | (vm_compute; reflexivity)]].
    - zstep. zstep. zstep. zstep. brc.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc
                                | first [reflexivity | (vm_compute; reflexivity)]].
  Qed.

   
  Theorem gzread_nr_specPK :
    @GzReadNrPK.gzread_nr_stmtPK rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep AddrPS.f_gzread GZREADX_DEPTH_S.
  Proof.
    intros p g b len. unfold GzRdOpsP.rdo_contractX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (Ha0 & _ & _).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
     
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & _ & _ & _ & HMD & _).
    assert (HW : gz_mode g = GZ_WRITE) by (destruct HMD as [HMD | HMD]; [contradiction | exact HMD]).
    apply GzRdOpsNrP.nr_implM with (r := (-1, [], g)).
    { unfold GzReadM.gzread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
     
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
     
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (gzread_nr_machine ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha0 HW Hc L1 L2 L3 L4
             HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a3' a4' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (GzRdOpsNrUP.munch1_word m m' (q - 48) q x MU Hx)).
    assert (MA : DrvAgree.magree DPSImg.psegsS (fun a => a < q - 48 \/ q <= a) m m')
      by exact (GzRdOpsNrUP.magree_of_munch1 m m' (q - 48) q MU WM).
    exists t0, t1, t2, a1, a2, a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [first [reflexivity | (vm_compute; reflexivity)]|].
    split; [| split; [reflexivity|]].
    - unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      rewrite !(unsigned_lit q) by lia.
      split; [|exact (conj (conj HFRM HBRK) (conj HND HIDS))].
      split; [exact MI'|]. split; [exact ST'|].
      split; [apply (GZ_RAUXV_FRAME m m' B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m' HR WM); intros x Hx; apply Uq; lia|].
      split; [exact HL|].
      split; [apply (GZ_RPRES_STK (LB ++ LBL) lo q _ m m' HATOP (fun k Hk => proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hk))) WM);
              intros x Hx; apply Uq; lia|].
      split; [apply (SysCellsP.sys_cells_magree DPSImg.psegsS SYS_B _ m m' _ MA); [| exact HSYS];
              intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
      split; [apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m m' _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
      split; [apply (GZ_SCHED_FRAME m m' d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      exact (fun k Hk => or_introl Hk).
    - unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
      assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
      { intros a Ha. apply Uq. rewrite wa_unsigned.
        + destruct Ha as [Ha | (b0 & k & Hb & Hbs & Hk & Ha)]; [lia|].
          destruct HIH as (_ & HIN & _). destruct (HIN b0 Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
        + destruct Ha as [Ha | (b0 & k & Hb & Hbs & Hk & Ha)]; [lia|].
          destruct HIH as (_ & HIN & _). destruct (HIN b0 Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
          pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). lia. }
      split; [exact (gzrep_agree DPSImg.psegsS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP)|].
      intros (HWK & HIN136). split; [exact HWK|]. intros HSZ. destruct (HIN136 HSZ) as (b0 & s & k & Hin & Hk & Hcell).
      exists b0, s, k. split; [exact Hin|]. split; [exact Hk|].
      apply (DrvAgree.rw_cells_magree DPSImg.psegsS _ m m' _ _ MA Hcell). unfold c8. cbn [cells_size csize].
      intros a Ha. cbn in Ha. lia.
  Qed.
End NrPK39.
