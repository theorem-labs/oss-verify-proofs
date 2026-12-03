(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzRdOpsP ZliftSKitP AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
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
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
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

 
Lemma nr_implM : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt DPSImg.psegsS (Q (r, d) st) ms ->
  implM DPSImg.psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free DPSImg.psegsS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM DPSImg.psegsS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

Section Nr.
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
  Variables GZGETC_DEPTH_S GZFREAD_DEPTH_S : Z.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.

   
  Lemma nr_post : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X : Z -> Prop),
    @GzCallP.gz_call_pre rc DPSImg.psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    GzCallP.gz_call_post DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m st d
      m LBL fc B.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X Hpre.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & _ & (HSYS & HSTK & _ & HMI & _) & (HERR & _) & HSCH & _ & HBRK).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
     
    exact (conj (conj HMI (conj HSTK (conj HAUX (conj HR (conj HL (conj (RPRES_REFL _ _ _ _) (conj HSYS (conj HERR
                  (conj HSCH (fun k Hk => or_introl Hk)))))))))) (conj (conj HFRM HBRK) (conj HND HIDS))).
  Qed.

   
  Lemma nr_mode : forall m L p g, GzReadP.rep DPSImg.psegsS gz_defrep gz_infrep m L p g -> gz_mode g <> GZ_READ ->
    gz_mode g = GZ_WRITE.
  Proof.
    intros m L p g Hrep Hm. unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & _ & _ & _ & HMD & _).
    destruct HMD as [HMD | HMD]; [contradiction | exact HMD].
  Qed.

  

  Lemma gzgetc_nr_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a0 = p -> gz_mode g = GZ_WRITE ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    (forall a0' a1' a2' a3', a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzgetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha0 Hmode Hc L1 L2 L3 L4 HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    zstep. zstep. brboth K0.
    - zstep. zstep. apply evt_done. apply HP. reflexivity.
    - zstep. zstep. zstep. zstep. brc.
      zstep. zstep. apply evt_done. apply HP. reflexivity.
  Qed.

  

  Lemma gzfread_nr_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a3 = p -> gz_mode g = GZ_WRITE ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    (forall a0' a4' a5', a0' = Z_to_bv 64 0 ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzfread) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha3 Hmode Hc L1 L2 L3 L4 HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    zstep. brboth K0.
    - zstep. zstep. apply evt_done. apply HP. reflexivity.
    - zstep. zstep. zstep. zstep. brc.
      zstep. zstep. apply evt_done. apply HP. reflexivity.
  Qed.

  

  Lemma gzungetc_nr_machine : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a1 = p -> gz_mode g = GZ_WRITE ->
    rw_cells DPSImg.psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk DPSImg.psegsS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv DPSImg.psegsS m ->
    (forall (m' : mem) (a0' a1' : word),
       munch [(q - 32, q)] m m' -> wmono DPSImg.psegsS m m' -> mem_inv DPSImg.psegsS m' -> stk DPSImg.psegsS m' lo q ->
       rw_cells DPSImg.psegsS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom DPSImg.psegsS))) ->
    evt DPSImg.psegsS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 AddrPS.f_gzungetc) fc None m (seg_rom DPSImg.psegsS)).
  Proof.
    intros until P. intros Ha1 Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl DPSImg.psegsS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. brboth K0.
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
    - zstep. zstep. zstep. zstep. zstep. zstep. brc.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
  Qed.

   
  Theorem gzgetc_nr_spec :
    @GzRdOpsP.gzgetc_nr_stmtP rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep AddrPS.f_gzgetc GZGETC_DEPTH_S.
  Proof.
    intros p g. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep _ Hm _ _.
    unfold GzRdOpsP.no_args3 in Hargs.
    pose proof (nr_mode _ _ _ _ Hrep Hm) as HW.
    apply nr_implM with (r := (-1, g)).
    { unfold GzRdOpsM.gzgetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    apply (gzgetc_nr_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hargs HW Hc L1 L2 L3 L4).
    intros a0' a1' a2' a3' Ha0'. subst a0'. cbv beta iota.
    exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
    split; [reflexivity|]. split; [exact (nr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre)|].
    unfold GzRdOpsP.rdo_nrpost. exact (conj eq_refl (conj eq_refl (conj Hrep (fun H => H)))).
  Qed.

  Theorem gzfread_nr_spec :
    @GzRdOpsP.gzfread_nr_stmtP rc DPSImg.psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
      bmapS gz_defrep gz_infrep AddrPS.f_gzfread GZFREAD_DEPTH_S.
  Proof.
    intros p g b size nitems. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep _ Hm _ _.
    destruct Hargs as (_ & _ & _ & Ha3).
    pose proof (nr_mode _ _ _ _ Hrep Hm) as HW.
    apply nr_implM with (r := (0, [], g)).
    { unfold GzRdOpsM.gzfread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    apply (gzfread_nr_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 HW Hc L1 L2 L3 L4).
    intros a0' a4' a5' Ha0'. subst a0'. cbv beta iota.
    exists t0, t1, t2, a1, a2, a3, a4', a5', a6, a7, t3, t4, t5, t6, F, fc, m, LBL.
    split; [reflexivity|]. split; [exact (nr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpre)|].
    unfold GzRdOpsP.rdo_nrpost. exact (conj eq_refl (conj eq_refl (conj Hrep (fun H => H)))).
  Qed.
End Nr.
