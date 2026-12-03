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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzRdOpsP ZliftSKitP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzRdOpsSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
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

 
Lemma land7_ptrU : forall p, GzHandleSU.gz_ptrU p -> Z.land p 7 = 0.
Proof. intros p (_ & HM8). change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact HM8. Qed.

 
Lemma munch1_wordU : forall (m m' : mem) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.
Lemma magree_of_munch1U : forall (m m' : mem) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsUS m m' ->
  DrvAgree.magree psegsUS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

 
Lemma nr_implMU : forall (A : Type) (model : GH -> SMG A) (r : A) (d : DS) (st : PState)
    (Q : A * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt psegsUS (Q (r, d) st) ms ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM psegsUS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                           (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

Section NrSU.
  Context {rc : runConstT}.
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
  Variables GZGETC_DEPTH_SU GZFREAD_DEPTH_SU GZUNGETC_DEPTH_SU : Z.
   
  Hypothesis HDG : 32 <= GZGETC_DEPTH_SU.
  Hypothesis HDF : 48 <= GZFREAD_DEPTH_SU.
  Hypothesis HDU : 32 <= GZUNGETC_DEPTH_SU.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

   
  Lemma nr_callpost : forall (D TICKS k : Z) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B q : Z) (X : Z -> Prop),
    bv_unsigned sp = q -> 0 <= k <= D ->
    @GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < q - k \/ q <= a) m m' ->
    Frame.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m
      st d m' LBL fc B.
  Proof.
    intros D TICKS k m m' st d LB LBL ra sp tp fc lo B q X Hq Hk Hpre Uq MA WM MI' ST'. subst q.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [|exact (conj (conj HFRM HBRK) (conj HND HIDS))].
    split; [exact MI'|]. split; [exact ST'|].
    split; [apply (GZ_RAUXV_FRAME m m' B HAUX WM); intros x Hx; apply Uq; lia|].
    split; [apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m' HR WM); intros x Hx; apply Uq; lia|].
    split; [exact HL|].
    split; [apply (GZ_RPRES_STK (LB ++ LBL) lo (bv_unsigned sp) _ m m' HATOP
                     (fun k Hk => proj2 (proj2 (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hk))) WM);
            intros x Hx; apply Uq; lia|].
    split; [apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m m' _ MA); [| exact HSYS];
            intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
    split; [apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
    split; [apply (GZ_SCHED_FRAME m m' d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
    exact (fun k Hk => or_introl Hk).
  Qed.

   
  Lemma nr_reppost : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (st : PState) (LB : list block)
      (lo q k : Z),
    0 <= p -> 0 <= k -> ATOP <= lo -> lo <= q - k -> q < 2^64 ->
    RHEAP st LB m -> GzStateP.gz_in_heap L g LB ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m L p g ->
    (forall x : word, (bv_unsigned x < q - k \/ q <= bv_unsigned x) -> m' x = m x) ->
    DrvAgree.magree psegsUS (fun a => a < q - k \/ q <= a) m m' -> Frame.wmono psegsUS m m' ->
    GzReadP.rep psegsUS gz_defrep gz_infrep m' L p g /\
    (GzCallP.gz_whinv psegsUS m L p g -> GzCallP.gz_whinv psegsUS m' L p g).
  Proof.
    intros m m' L p g st LB lo q k Hp H0k HATOP Hlo Hq HR HIH Hrep Uq MA WM.
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & _).
    assert (HPB : p + 248 <= ATOP).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (_ & _ & HBk). lia. }
    assert (UFP : forall a, gzfp L p g a -> m' (wa a) = m (wa a)).
    { intros a Ha. apply Uq. rewrite wa_unsigned.
      + destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (_ & _ & HBk). lia.
      + destruct Ha as [Ha | (b & k0 & Hb & Hbs & Hk & Ha)]; [lia|].
        destruct HIH as (_ & HIN & _). destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st LB m k0 HR Hin) as (HA0 & _ & HBk). lia. }
    split; [exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP)|].
    intros (HWK & HIN136). split; [exact HWK|]. intros HSZ. destruct (HIN136 HSZ) as (b & s & k0 & Hin & Hk & Hcell).
    exists b, s, k0. split; [exact Hin|]. split; [exact Hk|].
    apply (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ MA Hcell). unfold c8. cbn [cells_size csize].
    intros a Ha. cbn in Ha. lia.
  Qed.

  

  Lemma gzgetc_nr_machineU : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_WRITE ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv psegsUS m ->
    (forall (m' : mem) (a0' a1' a2' a3' : word),
       munch [(q - 32, q)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
       rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrUS.f_gzgetc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until P. intros Ha0 HPU Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    pose proof (land7_ptrU _ HPU) as HA7.
    pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. brboth K0.
    - zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
    - zstep. zstep. rewrite HA7. brc.
      zstep. zstep. zstep. zstep. brc.
      zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
  Qed.

  

  Lemma gzfread_nr_machineU : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a3 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_WRITE ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk psegsUS m lo q -> lo <= q - 48 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv psegsUS m ->
    (forall (m' : mem) (a0' a4' a5' : word),
       munch [(q - 48, q)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
       rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 0 ->
       P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrUS.f_gzfread) fc None m (seg_rom psegsUS)).
  Proof.
    intros until P. intros Ha3 HPU Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    pose proof (land7_ptrU _ HPU) as HA7.
    pose proof (munch_refl [(q - 48, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brboth K0.
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
    - zstep. zstep. rewrite HA7. brc.
      zstep. zstep. zstep. zstep. brc.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
  Qed.

  

  Lemma gzungetc_nr_machineU : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned a1 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_WRITE ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    stk psegsUS m lo q -> lo <= q - 32 -> 0 <= q < 2^64 -> p + 248 <= lo ->
    mem_inv psegsUS m ->
    (forall (m' : mem) (a0' a1' : word),
       munch [(q - 32, q)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo q ->
       rw_cells psegsUS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 AddrUS.f_gzungetc) fc None m (seg_rom psegsUS)).
  Proof.
    intros until P. intros Ha1 HPU Hmode Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_WRITE in Hc. subst p.
    pose proof (land7_ptrU _ HPU) as HA7.
    pose proof (munch_refl [(q - 32, q)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brboth K0.
    - zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
    - zstep. zstep. zstep. zstep. rewrite HA7. brc.
      zstep. zstep. zstep. zstep. brc.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST q. zstep.
      apply evt_done. apply HP; [exact MU | exact WM | exact MI | exact ST | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_WRITE; exact Hc | reflexivity].
  Qed.

   
  Lemma nr_modeU : forall m L p g, GzReadP.rep psegsUS gz_defrep gz_infrep m L p g -> gz_mode g <> GZ_READ ->
    gz_mode g = GZ_WRITE.
  Proof.
    intros m L p g Hrep Hm. unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & _ & _ & _ & _ & _ & _ & _ & _ & HMD & _).
    destruct HMD as [HMD | HMD]; [contradiction | exact HMD].
  Qed.
  Lemma nr_belowU : forall m L p g st LB, GzReadP.rep psegsUS gz_defrep gz_infrep m L p g -> RHEAP st LB m ->
    GzStateP.gz_in_heap L g LB -> p + 248 <= ATOP.
  Proof.
    intros m L p g st LB Hrep HR HIH. unfold GzReadP.rep, gzrep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hself & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
    destruct Hself as (k' & Hk' & Ha & Hsz). rewrite Hk in Hk'. injection Hk' as <-.
    pose proof (GZ_RHEAP_BELOW st LB m k HR Hin) as (_ & _ & HBk). lia.
  Qed.

   
  Theorem gzgetc_nr_specSU :
    @GzRdOpsSU.gzgetc_nr_stmtSU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZGETC_DEPTH_SU.
  Proof.
    intros p g. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    unfold GzRdOpsP.no_args3 in Hargs. destruct Hm as (HPU & Hm).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Hargs in A0R.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof (nr_modeU _ _ _ _ Hrep Hm) as HW.
    apply nr_implMU with (r := (-1, g)).
    { unfold GzRdOpsM.gzgetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (nr_belowU _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (gzgetc_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Hargs HPU HW Hc L1 L2 L3 L4
             HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a1' a2' a3' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (munch1_wordU m m' (q - 32) q x MU Hx)).
    pose proof (magree_of_munch1U m m' (q - 32) q MU WM) as MA.
    exists t0, t1, t2, a1', a2', a3', a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZGETC_DEPTH_SU 0 32 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl ltac:(lia) Hpre Uq MA WM MI' ST')|].
    unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' L p g st (LB ++ LBL) lo q 32 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.

  Theorem gzfread_nr_specSU :
    @GzRdOpsSU.gzfread_nr_stmtSU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZFREAD_DEPTH_SU.
  Proof.
    intros p g b size nitems. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (_ & _ & _ & Ha3). destruct Hm as (HPU & Hm).
    pose proof (bv_unsigned_in_range _ a3) as A3R. unfold bv_modulus in A3R. cbn in A3R. rewrite Ha3 in A3R.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof (nr_modeU _ _ _ _ Hrep Hm) as HW.
    apply nr_implMU with (r := (0, [], g)).
    { unfold GzRdOpsM.gzfread_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (nr_belowU _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (gzfread_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 HPU HW Hc L1 L2 L3 L4
             HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a4' a5' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (munch1_wordU m m' (q - 48) q x MU Hx)).
    pose proof (magree_of_munch1U m m' (q - 48) q MU WM) as MA.
    exists t0, t1, t2, a1, a2, a3, a4', a5', a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZFREAD_DEPTH_SU 0 48 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl ltac:(lia) Hpre Uq MA WM MI' ST')|].
    unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' L p g st (LB ++ LBL) lo q 48 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.

  Theorem gzungetc_nr_specSU :
    @GzRdOpsSU.gzungetc_nr_stmtSU rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZUNGETC_DEPTH_SU.
  Proof.
    intros p g c Hc32. unfold GzReadP.rdo_contract.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hm _ _.
    destruct Hargs as (Ha0 & Ha1). destruct Hm as (HPU & Hm).
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R. rewrite Ha1 in A1R.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    pose proof (nr_modeU _ _ _ _ Hrep Hm) as HW.
    apply nr_implMU with (r := (-1, g)).
    { unfold GzRdOpsM.gzungetc_m. destruct (gz_mode g =? GZ_READ) eqn:E.
      - apply Z.eqb_eq in E. contradiction.
      - reflexivity. }
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & _).
    destruct Hdpre as (HR & _ & _ & _ & _ & HSYSP & _ & _ & HATOP & _).
    destruct HSYSP as (_ & HSTK & HLOD & HMI & _ & _).
    pose proof (nr_belowU _ _ _ _ _ _ Hrep HR HIH) as HPB.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    rewrite Esp.
    apply (gzungetc_nr_machineU ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha1 HPU HW Hc L1 L2 L3 L4
             HSTK ltac:(lia) ltac:(lia) ltac:(lia) HMI).
    intros m' a0' a1' MU WM MI' ST' Hc' Ha0'. subst a0'. cbv beta iota.
    rewrite <- Esp.
    assert (Uq : forall x : word, (bv_unsigned x < q - 32 \/ q <= bv_unsigned x) -> m' x = m x)
      by (intros x Hx; exact (munch1_wordU m m' (q - 32) q x MU Hx)).
    pose proof (magree_of_munch1U m m' (q - 32) q MU WM) as MA.
    exists t0, t1, t2, a1', a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [reflexivity|].
    split; [exact (nr_callpost GZUNGETC_DEPTH_SU 0 32 m m' st d LB LBL ra sp tp fc lo B q _ eq_refl ltac:(lia) Hpre Uq MA WM MI' ST')|].
    unfold GzRdOpsP.rdo_nrpost. split; [reflexivity|]. split; [reflexivity|].
    exact (nr_reppost m m' L p g st (LB ++ LBL) lo q 32 ltac:(lia) ltac:(lia) HATOP ltac:(lia) ltac:(lia) HR HIH Hrep Uq MA WM).
  Qed.
End NrSU.
