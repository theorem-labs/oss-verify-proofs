(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees
  TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require GzipResetStreamA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRows14U ZdRdiRkU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

 

Lemma drk14_raw : forall ds z, deflateStateCheck ds = false ->
  Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z, Z_OK).
Proof.
  intros ds z CHK.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.drk_ok ds z CHK) as E. unfold Api14.deflateResetKeep14_m in E.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) as R.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false in R
    by (rewrite <- CHK; reflexivity).
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) as [s rc].
  cbn [snd] in R. subst rc. apply (f_equal fst) in E. cbn [fst] in E. subst s. reflexivity.
Qed.

Lemma dr14_ok : forall ds z, deflateStateCheck ds = false ->
  Api14.deflateReset14_m ds (mkZCall [] 0 z)
  = (Api14.lm_init14 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z), zret_of_cs (ds_strm (Api14.lm_init14 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z))) Z_OK).
Proof.
  intros ds z CHK. unfold Api14.deflateReset14_m, Api14.deflateReset14. rewrite (drk14_raw ds z CHK). reflexivity.
Qed.

Definition writes L pv ds lo (sp : word) :=
  (pv+16,pv+24) :: (pv+40,pv+112) :: (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds) ++ [(lo,bv_unsigned sp)]).

Section R.
Context {rc : runConstT}.

 
Theorem dr_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc 4208 -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp 4208 -> DeflPremA.dcfg_okA m -> deflateStateCheck X = false ->
  -2 ^ 31 <= ds_matches X < 2 ^ 31 ->
  evtF psegsAUS RNG
    (fun ms' => let '(ds', zr) := Api14.deflateReset14_m X (mkZCall [] 0 z) in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
         4208 m (zr_rc zr)
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p 0 /\ munch (writes L pv X lo sp) m m') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z X za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) DCF CHK MTR.
  unfold ZdStmtA.stk_apartA in SAP.

  change (48 + (48 + 16 + 4096)) with 4208 in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  rewrite (dr14_ok X z CHK). cbv beta iota.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (GzipResetStreamA.dr_walkA RNG F fc za zf hdr m L HA pv z X S p gh lo spz QQ
           ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB DCF CHK MTR).
  intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU narrow WM MI' RT' ST' SS' SR'.
  unfold QQ. rewrite <- ESP. cbv beta.
  unfold ZdStmtA.zd_retA. exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split; [exact SS'|].
  cbn [zr_strm zret_of_cs]. exact (conj SR' narrow).
Qed.





Theorem run : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv : Z) (z : zstrm) (ds : deflate_state) ,
  let rep := ZdRepA.srep_defA_hz (ZRepA.hka_za GzRepsCAU.HKA_ZC) (ZRepA.hka_zf GzRepsCAU.HKA_ZC)
    (ZRepA.hka_hdr GzRepsCAU.HKA_ZC) in
  rep m L HA pv z ds ->
  ZdStmtA.zd_preA m lo sp ra fc 4208 -> ZdStmtA.stk_apartA L pv ds lo sp ->
  ZdStmtA.zd_fpA RNG m L pv ds sp 4208 -> DeflPremA.dcfg_okA m ->
  evtF psegsAUS RNG
    (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv ds)
         4208 m (zr_rc zr)
         (fun m' => rep m' L HA pv (zr_strm zr) ds' /\ munch (writes L pv ds lo sp) m m') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAUS.f_deflateReset) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z ds rep SR ZP SAP FPA DCF.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).    
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL2 & _ & DZ2 & _ & _ & _ & _ & _ & _ & _ & _ & DI2 & _).
  assert (DEQR : snd (Api14.deflateReset14_m ds (mkZCall [] 0 z)) = snd (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))
                 /\ DEQs (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)))
                         (fst (Api14.deflateReset14_m ds2 (mkZCall [] 0 z)))).
  { pose proof (proj1 DQ) as DR.
    pose proof (proj1 DR) as C. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateDeq.dcoreq in C.
    injection C; intros.
    destruct DR as (_ & _ & _ & (_ & _ & Lh & _ & Llf & _ & Ldf & _ & Lbf & _) & _).
    destruct TL2 as (T1 & _ & T2 & _ & T3 & _).
    destruct DZ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hl & _ & _).
    destruct DI2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & Hw & _).
    apply (ZdRows14U.deq_reset14_core ds ds2 (mkZCall [] 0 z) DQ);
      [congruence | unfold L_CODES; lia | unfold D_CODES; lia | unfold BL_CODES; lia | lia]. }
  destruct DEQR as (ERC & DQF).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EMT : ds_matches ds2 = ds_matches ds) by ZdTwinU.deq_eq DQ.
  assert (MTRX : -2 ^ 31 <= ds_matches ds2 < 2 ^ 31)
    by (rewrite EMT; destruct R4b as (_ & MT & _); clear - MT; lia).
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp 4208)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (H0 : 0 <= ZRepA.hka_hdr GzRepsCAU.HKA_ZC) by (apply Z.leb_le; reflexivity).
  assert (ZA : 0 < ZRepA.hka_za GzRepsCAU.HKA_ZC < 2 ^ 64) by (split; apply Z.ltb_lt; reflexivity).
  assert (ZF : 0 < ZRepA.hka_zf GzRepsCAU.HKA_ZC < 2 ^ 64) by (split; apply Z.ltb_lt; reflexivity).
  eapply evtF_mono.
  { exact (dr_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX DCF CHKX MTRX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))) in H.
  rewrite (surjective_pairing (Api14.deflateReset14_m ds (mkZCall [] 0 z))).
  cbv beta iota in H |- *.
  rewrite EIV in H. rewrite ERC.
  pose proof (ZdRows14U.RS_reset14 ds (mkZCall [] 0 z) R4) as R4'. cbv zeta in R4'.
  pose proof (ZdRdiRkU.rdi_reset ds z R4 RDX) as RD'. cbv zeta in RD'. rewrite ERC in RD'.    
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' [SAm narrow]. split; [|unfold writes in *; now rewrite <-EDB].
  exists (fst (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))).
  split; [exact DQF|]. split; [exists S, p, 0; exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.

End R.
