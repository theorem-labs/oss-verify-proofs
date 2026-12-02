(*                      (                   ;                          ): D17b/DUAU/Tr2/Zd/ZdReset2A4.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/ZdReset2A4.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 1 border Require(s) re-pointed at the twin's D17b/ texts, 4 line(s) changed; nothing else differs *)
(*              (ASan deflate): RESET, ZdStmt2A.deflateReset_stmtA for srep_defA (U's ZdLiftU.deflateReset_lift over
   ZdReset2U.deflateReset_stmtU0_ok, on this image). dr_twinA: the call on the twin at its witnesses, in the statement's
   form (ZdReset2A3.dr_walkA at sp, the post as zd_retA); the lift moves the result to the model state with the DEQ
   row, and srep_defA's model-side facts of the result come from the RS row. srep_defA says the model state passes
   deflateStateCheck (dsk_legalA), so the rejected path never runs here.
   W4c (       ,           ): srep_defA r1's dsk_rdi of the result from Reset's RDI row, as U's ZdLiftU r17.
   zlib 1.4 (                 ): the model row is Api14.deflateReset14_m (ZdStmt2A). dr14_ok gives its accepted value
   (Api14.lm_init14 (ZdResetU.rk_end X z)) from U's ZdResetU.drk_ok. The three model-level facts the last step needs
   are at 1.3.1        's ZdDeqResetU.deq_reset_core (ZdReset2A1.deq_reset_okA), ZdLiftU.RS_reset and the RDI row
   ZdRdiStmtU.RDI_RESET. The RS row at 1.4 is ZdRs14A.RS_reset14 (mine, model level); the 1.4 forms of the other two
   do not exist yet, so they are Section hypotheses here (DEQ_R14, RDI_R14), as the RDI row already was: a consumer
   closes them when the model-level lemmas land. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees
  TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmt2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdReset2A3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRs14A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* W4c: dsk_rdi *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** ** the 1.4 model row on an accepted state *)

Lemma drk14_raw : forall ds z, deflateStateCheck ds = false ->
  Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end ds z, Z_OK).
Proof.
  intros ds z CHK.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.drk_ok ds z CHK) as E. unfold Api14.deflateResetKeep14_m in E.
  pose proof (Api14.deflateResetKeep14_ret (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) as R.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false in R
    by (rewrite <- CHK; reflexivity).
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) as [s rc].
  cbn [snd] in R. subst rc. apply (f_equal fst) in E. cbn [fst] in E. subst s. reflexivity.
Qed.

Lemma dr14_ok : forall ds z, deflateStateCheck ds = false ->
  Api14.deflateReset14_m ds (mkZCall [] 0 z)
  = (Api14.lm_init14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end ds z), zret_of_cs (ds_strm (Api14.lm_init14 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end ds z))) Z_OK).
Proof.
  intros ds z CHK. unfold Api14.deflateReset14_m, Api14.deflateReset14. rewrite (drk14_raw ds z CHK). reflexivity.
Qed.

Section R.
Context {rc : runConstT}.

(** deflateReset on the twin [X] at its witnesses *)
Theorem dr_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.RESET_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.RESET_STACK_A -> DeflPremA.dcfg_okA m -> deflateStateCheck X = false ->
  -2 ^ 31 <= ds_matches X < 2 ^ 31 ->
  evtF psegs RNG
    (fun ms' => let '(ds', zr) := Api14.deflateReset14_m X (mkZCall [] 0 z) in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
         ZdStmt2A.RESET_STACK_A m (zr_rc zr)
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p 0) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATERESET) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z X za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) DCF CHK MTR.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A in SPL, SSH, RF.
  change (48 + (48 + 16 + 4096)) with 4208 in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  rewrite (dr14_ok X z CHK). cbv beta iota.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdReset2A3.dr_walkA RNG F fc za zf hdr m L HA pv z X S p gh lo spz QQ
           ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB DCF CHK MTR).
  intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' RT' ST' SS' SR'.
  unfold QQ. rewrite <- ESP. cbv beta.
  unfold ZdStmtA.zd_retA. exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split; [unfold ZdStmt2A.RESET_STACK_A, ZdStmt2A.RESETKEEP_STACK_A; exact SS'|].
  cbn [zr_strm zret_of_cs]. exact SR'.
Qed.

(** zlib 1.4: the two model-level facts of the 1.4 row the last step still takes as hypotheses (see the head of this
    text). DEQ_R14 is the 1.4 form of        's ZdDeqResetU.deq_reset_core with ds1's shape from the twin (the 1.3.1
    text's ZdReset2A1.deq_reset_okA), RDI_R14 of the RDI row ZdRdiStmtU.RDI_RESET (W4c). *)
(*                   (board       ): the form of s2's DU/Zd/ZdRows14U.deq_reset14_core (1.3.1's core premises: head's
   length, the three tree lengths, 0 <= high_water, all of ds1), so that text discharges it as is; this text derives
   them from the twin's sizes / invariants the way the 1.3.1 ZdReset2A1.deq_reset_okA did *)
Hypothesis DEQ_R14 : forall ds1 ds2 zc, DEQs ds1 ds2 ->
  arr_len (ds_head ds1) = ds_hash_size ds1 ->
  L_CODES <= arr_len (ds_dyn_ltree_fc ds1) -> D_CODES <= arr_len (ds_dyn_dtree_fc ds1) ->
  BL_CODES <= arr_len (ds_bl_tree_fc ds1) ->
  0 <= ds_high_water ds1 ->
  snd (Api14.deflateReset14_m ds1 zc) = snd (Api14.deflateReset14_m ds2 zc)
  /\ DEQs (fst (Api14.deflateReset14_m ds1 zc)) (fst (Api14.deflateReset14_m ds2 zc)).
Hypothesis RDI_R14 : forall (ds : deflate_state) (z : zstrm),
  ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds -> ZdRdiDefU.dsk_rdi ds z ->
  let r := Api14.deflateReset14_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).

(** the statement for srep_defA *)
Theorem deflateReset_stmtA_ok : ZdStmt2A.deflateReset_stmtA.
Proof.
  unfold ZdStmt2A.deflateReset_stmtA.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z ds SR ZP SAP FPA DCF.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).   (* W4c: and dsk_rdi *)
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL2 & _ & DZ2 & _ & _ & _ & _ & _ & _ & _ & _ & DI2 & _).
  assert (DEQR : snd (Api14.deflateReset14_m ds (mkZCall [] 0 z)) = snd (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))
                 /\ DEQs (fst (Api14.deflateReset14_m ds (mkZCall [] 0 z)))
                         (fst (Api14.deflateReset14_m ds2 (mkZCall [] 0 z)))).
  { pose proof (proj1 DQ) as DR.
    pose proof (proj1 DR) as C. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateDeq.dcoreq in C.
    injection C; intros.
    destruct DR as (_ & _ & _ & (_ & _ & Lh & _ & Llf & _ & Ldf & _ & Lbf & _) & _).
    destruct TL2 as (T1 & _ & T2 & _ & T3 & _).
    destruct DZ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hl & _ & _).
    destruct DI2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & Hw & _).
    apply (DEQ_R14 ds ds2 (mkZCall [] 0 z) DQ);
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
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.RESET_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (dr_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX DCF CHKX MTRX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))) in H.
  rewrite (surjective_pairing (Api14.deflateReset14_m ds (mkZCall [] 0 z))).
  cbv beta iota in H |- *.
  rewrite EIV in H. rewrite ERC.
  pose proof (ZdRs14A.RS_reset14 ds (mkZCall [] 0 z) R4) as R4'. cbv zeta in R4'.
  pose proof (RDI_R14 ds z R4 RDX) as RD'. cbv zeta in RD'. rewrite ERC in RD'.   (* W4c *)
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' SAm.
  exists (fst (Api14.deflateReset14_m ds2 (mkZCall [] 0 z))).
  split; [exact DQF|]. split; [exists S, p, 0; exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.

End R.
