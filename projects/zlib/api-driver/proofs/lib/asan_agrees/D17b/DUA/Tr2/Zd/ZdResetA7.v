(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdResetA7.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdResetA7.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). Same names. *)
(*              (ASan deflate): RESETKEEP, ZdStmt2A.deflateResetKeep_stmtA for srep_defA (U's ZdLiftU.deflateResetKeep_lift
   over ZdResetU.deflateResetKeep_stmtU0_ok, on this image). drk_twinA: the call on the twin at its witnesses, in the
   statement's form (ZdResetA6.drk_walkA at sp, the post as zd_retA); deq_resetkeep_okA:        's
   ZdDeqResetU.deq_resetkeep_core with ds1's tree lengths read from the twin's tree_lens through DREL; the lift moves
   the result to the model state, and srep_defA's model-side facts of the result come from ZdLiftU.RS_resetkeep. srep_defA
   says the model state passes deflateStateCheck (dsk_legalA), so the rejected path never runs here.
   W4c (       ,           ): srep_defA r1's dsk_rdi of the result from ResetKeep's RDI row (Section hypothesis
   RDI_RKA : ZdRdiStmtU.RDI_RESETKEEP; the proof is ZdRdiRkU.rdi_resetkeep), under ZdStmt2A r3's ghost bound, as U's
   ZdLiftU r17.
   zlib 1.4 (                 ; STATEMENT CHANGES with ZdStmt2A's 1.4 row Api14.deflateResetKeep14_m, board       ):
   drk_twinA speaks of the 1.4 row (U's ZdResetU.drk_ok at 1.4 gives its value, the state ZdResetU.rk_end) and of the
   header address witness 0 after the call; it takes the twin's matches as an int (ZdResetA6.drk_walkA's new premise).
   The lift's last step cited three model-level facts of the 1.3.1 row (       's DEQ core, ZdLiftU.RS_resetkeep, the
   RDI row). The RS row at 1.4 is ZdRs14A.RS_resetkeep14 (mine, model level). The 1.4 forms of the DEQ core and of
   the RDI row are not in the tree yet (asked in                   ), so deflateResetKeep_stmtA_ok is closed under
   them as Section hypotheses DEQ_RK14 / RDI_RK14, the way it already was under the RDI row. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A ZdResetA6 ZdRs14A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdHzNewU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdRdiDefU.   (* W4c: dsk_rdi *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Section RK.
Context {rc : runConstT}.

(** deflateResetKeep on the twin [X] at its witnesses *)
Theorem drk_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.RESETKEEP_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.RESETKEEP_STACK_A -> deflateStateCheck X = false ->
  -2 ^ 31 <= ds_matches X < 2 ^ 31 ->
  evtF psegs RNG
    (fun ms' => let '(ds', zr) := Api14.deflateResetKeep14_m X (mkZCall [] 0 z) in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv X)
         ZdStmt2A.RESETKEEP_STACK_A m (zr_rc zr)
         (fun m' => ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zr_strm zr) ds' S p 0) ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATERESETKEEP) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z X za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) CHK MTR.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.RESETKEEP_STACK_A in SPL, SSH, RF. change (48 + 16 + 4096) with 4160 in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  rewrite (ZdResetU.drk_ok X z CHK). cbv beta iota.
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdResetA6.drk_walkA RNG F fc za zf hdr m L HA pv z X S p gh lo spz QQ
           ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           SA H0 ZA ZF MI RTC ST SPL LIH LHM SP47 SP16 SSH SAP RI RF RV RB CHK MTR).
  intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' RT' ST' SS' SR'.
  unfold QQ. rewrite <- ESP. cbv beta.
  unfold ZdStmtA.zd_retA. exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, fc, m'.
  change (bv_unsigned sp) with spz.
  split; [reflexivity|]. split; [exact FRM|]. split; [cbn [zr_rc zret_of_cs]; unfold Z_OK; clear; lia|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
  split; [unfold ZdStmt2A.RESETKEEP_STACK_A; exact SS'|].
  cbn [zr_strm zret_of_cs]. exact SR'.
Qed.

(** zlib 1.4: the two model-level facts of the 1.4 row the last step still takes as hypotheses (see the head of this
    text). DEQ_RK14 is the 1.4 form of        's ZdDeqResetU.deq_resetkeep_core with the twin's tree lengths (the
    1.3.1 text's deq_resetkeep_okA), RDI_RK14 of the RDI row ZdRdiStmtU.RDI_RESETKEEP (W4c). *)
(*                   (board       , s2's       ): the form of s2's DU/Zd/ZdRows14U.deq_resetkeep14_tl. 1.4's
   keep-reset stores block_start := strstart mod 2^32 and DEQs asks block_start <= strstart, so the row needs
   0 <= ds_strstart ds1; no guard premise (1.4 keeps matches at level 0) *)
(* the new guard (                 , with s2b's flip): DEQ_RK14 is the flipped ZdRows14U.deq_resetkeep14_tl word
   for word: it takes ZdHzNewU.KEEP_NOBUF ds1 (no buffered input), the statement's new last premise; RDI_RK14 loses
   the old guard's premise `ds_level ds = 0 -> ds_matches ds = 0` (ZdRdiStmtU.RDI_RESETKEEP's new form) *)
Hypothesis DEQ_RK14 : forall ds1 ds2 zc, tree_lens ds2 -> 0 <= ds_strstart ds1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdHzNewU.KEEP_NOBUF ds1 -> DEQs ds1 ds2 ->
  snd (Api14.deflateResetKeep14_m ds1 zc) = snd (Api14.deflateResetKeep14_m ds2 zc)
  /\ DEQs (fst (Api14.deflateResetKeep14_m ds1 zc)) (fst (Api14.deflateResetKeep14_m ds2 zc)).
Hypothesis RDI_RK14 : forall (ds : deflate_state) (z : zstrm),
  ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds -> ZdRdiDefU.dsk_rdi ds z ->
  ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->
  let r := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).

(** the statement for srep_defA *)
Theorem deflateResetKeep_stmtA_ok : ZdStmt2A.deflateResetKeep_stmtA.
Proof.
  unfold ZdStmt2A.deflateResetKeep_stmtA.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv z ds SR ZP SAP FPA BR LA0.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).   (* W4c: and dsk_rdi *)
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & TL2 & RG2 & _).
  assert (ESS : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (SS0 : 0 <= ds_strstart ds)
    by (rewrite <- ESS; destruct RG2 as (_ & _ & _ & _ & RSS0 & _); clear - RSS0; lia).
  destruct (DEQ_RK14 ds ds2 (mkZCall [] 0 z) TL2 SS0 LA0 DQ) as (ERC & DQF).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EMT : ds_matches ds2 = ds_matches ds) by ZdTwinU.deq_eq DQ.
  assert (MTRX : -2 ^ 31 <= ds_matches ds2 < 2 ^ 31)
    by (rewrite EMT; destruct R4b as (_ & MT & _); clear - MT; lia).
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.RESETKEEP_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (drk_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX CHKX MTRX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (Api14.deflateResetKeep14_m ds2 (mkZCall [] 0 z))) in H.
  rewrite (surjective_pairing (Api14.deflateResetKeep14_m ds (mkZCall [] 0 z))).
  cbv beta iota in H |- *.
  rewrite EIV in H. rewrite ERC.
  pose proof (ZdRs14A.RS_resetkeep14 ds (mkZCall [] 0 z) R4) as R4'. cbv zeta in R4'.
  pose proof (RDI_RK14 ds z R4 RDX BR) as RD'. cbv zeta in RD'. rewrite ERC in RD'.   (* W4c *)
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' SAm.
  exists (fst (Api14.deflateResetKeep14_m ds2 (mkZCall [] 0 z))).
  split; [exact DQF|]. split; [exists S, p, 0; exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.

End RK.
