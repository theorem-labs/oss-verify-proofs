(*                      (                     writer;                      (                   /        /       ; AU_A08 Section hypothesis ZdStmt2A.deflateSetHeader_stmtA)): D17b/DUAU/Tr2/Zd/ZdSetHeaderA3.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                                 md5                                   paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: none (r14 printed no REVIEW line). Its theorem deflateSetHeader_stmtA_ok states ZdStmt2A.deflateSetHeader_stmtA BY NAME, which the relabel points at the AU                           (About in                     , round sh1). Literal scans (                   , self-tested): no complement of an old image address, no LAYOUT literal (old symbol distance / segment size that moves on AU). This text walks no zlib code and names no deflateSetHeader address (deflateSetHeader is NOT byte-equal ASan vs AU: AddrA fz 396, AddrAU fz 428). *)
(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdSetHeaderA3.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (ASan deflate): SETHEADER, ZdStmt2A.deflateSetHeader_stmtA for srep_defA (U's ZdLiftU.deflateSetHeader_lift
   over ZdSmallU.deflateSetHeader_stmtU0_holds, on this image). ash_twinA: the call on the twin at its witnesses
   (ZdSetHeaderA1.ash_walkA; not gzip: only the frame written, the representation kept; gzip: state->gzhead := head,
   ZdSetHeaderA2.srep_ghA); the lift with        's ZdDeqSmallU.deq_setheader_ok and ZdLiftU.RS_sethdr. srep_defA says the
   model state passes deflateStateCheck, so the rejected path never runs here.
   W4c (       ,           ): srep_defA r1's dsk_rdi of the result from SetHeader's RDI row (Section hypothesis
   RDI_SHA : ZdRdiStmtU.RDI_SETHDR; the proof is ZdRdiPostU.rdi_sethdr), as U's ZdLiftU r17. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA ZdStmtA ZdStmt2A A_dkitF ZdSetHeaderA1 ZdSetHeaderA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKitA.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdLiftKit2A.   (*         the general lemmas of the setdict lift texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqSmallU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRs14A.   (*         the RS rows, walk-free (was ZdLiftU) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU.   (* W4c: the RDI row (statement only) *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Section SH.
Context {rc : runConstT}.

(** deflateSetHeader on the twin [X] at its witnesses *)
Theorem ash_twinA : forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv hp hid : Z) (z : zstrm) (X : deflate_state) za zf hdr S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  ZdStmtA.zd_preA m lo sp ra fc ZdStmt2A.SETHEADER_STACK_A -> ZdStmtA.stk_apartA L pv X lo sp ->
  ZdStmtA.zd_fpA RNG m L pv X sp ZdStmt2A.SETHEADER_STACK_A ->
  0 < hid -> HA hid = Some hp -> 0 < hp < 2 ^ 64 -> deflateStateCheck X = false ->
  evtF psegs RNG
    (fun ms' => let '(ds', rcv) := deflateSetHeader_m X hid in
       ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA X)) ZdStmt2A.SETHEADER_STACK_A m rcv
         (fun m' => ZdRepA.srep_defA0_hz za zf hdr m' L HA pv z ds') ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2A.A_DEFLATESETHEADER) fc None m (seg_rom psegs)).
Proof.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv hp hid z X za zf hdr S p gh SA H0 ZA ZF (MI & RTC & ST & SPL & LIH & LHM & SP47 & SP16 & SSH & RA2 & FRM) SAP
    (RI & RS & RF & RV & RB) HID HAh HPR CHK.
  unfold ZdStmtA.stk_apartA in SAP.
  unfold ZdStmt2A.SETHEADER_STACK_A in SPL, SSH, RF.
  set (spz := bv_unsigned sp) in *.
  assert (ESP : sp = Z_to_bv 64 spz) by (unfold spz; symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (proj1 (ZdModelU.deflateStateCheck_false X) CHK) as SOK.
  destruct (ZdSetHeaderA2.ash_entryA RNG za zf hdr m L HA pv z X S p gh lo spz SA H0 SPL LIH LHM SP47 SP16 SAP RI RF RV RB)
    as (GEO & FP & ZSc & SCc & WRc & GHc & SZP & SZS & WRR).
  (* the representation's parts for the post *)
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as DI0.
  destruct DI0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & S47 & SAM & _ & _ & _ & _ & _ & _ & _ & _
                   & _ & _ & _ & _ & _ & _ & _ & BAM & STI & STA & _ & _).
  rewrite PS in STI, STA.
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47, SAM.
  pose proof BL as BL0. destruct BL0 as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  pose proof AP as AP0. unfold ZdRepA.dsk_apartA in AP0.
  change ZdRepA.DS_SIZE_A with 5968 in GS, AP0.
  cbn [ZdRepA.all_apartA] in AP0. destruct AP0 as (AV & AS & _).
  apply Forall_cons_iff in AV as [AVS _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVS, ASW, ASP, ASH, ASB.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IS GS) as KS.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdLiftKit2A.grant_stkA hdr L pv X lo spz _ _ _ H0 SAP IB GB) as KB.
  assert (KV : pv >= spz \/ pv + 112 <= lo).
  { unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [SV _]. cbn [fst snd] in SV. exact SV. }
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S 5968 H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  pose proof SAM as SAMu. pose proof STA as STAu. unfold amem_rng in SAMu, STAu.
  unfold stk_shz0 in SSH.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 16, spz)] x).
  { intros x Hx. cbn [outside]. clear - Hx LHM SPL. repeat split; try exact I; lia. }
  assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO -> outside [(spz - 16, spz); (S + 56, S + 64)] x).
  { intros x Hx. cbn [outside]. clear - Hx LHM SPL SAMu. repeat split; try exact I; lia. }
  (* the model: a legal stream; gzip or not *)
  unfold deflateSetHeader_m. rewrite CHK. cbn [orb].
  match goal with |- evtF _ _ ?Q0 _ => set (QQ := Q0) end. rewrite ESP.
  apply (ZdSetHeaderA1.ash_walkA RNG F fc spz lo pv S QQ m za zf (ds_status X) (ds_wrap X) hp (Z_to_bv 64 gh)
           ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           GEO FP ST MI RTC ZSc SCc WRc GHc SZP SZS ZA ZF SOK WRR).
  - (* not gzip: Z_STREAM_ERROR, only the frame written *)
    intros m' y12 y13 y14 y15 y16 y17 MU WM MI' RT' ST' W2.
    unfold QQ. rewrite <- ESP. rewrite (proj2 (Z.eqb_neq (ds_wrap X) 2) W2). cbn [negb]. cbv beta iota.
    unfold ZdStmtA.zd_retA.
    exists t0, t1, t2, (Z_to_bv 64 hp), y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m'.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_STREAM_ERROR; clear; lia|].
    split.
    { eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [_ Hx2].
      cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl SPL. split; [lia | exact I]. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0, ZdStmt2A.SETHEADER_STACK_A.
      exact (A_u32.shz0_munch psegs _ m m' (spz - 16) 16 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
               ltac:(clear - SP47; lia) ltac:(clear; lia) BAND1 SSH MU). }
    exists S, p, gh.
    apply (ZdLiftKitA.srep_keepA za zf hdr m m' L HA pv z X S p gh _ SA MU WM);
      [..| exact (ZdLiftKitA.dsk_shA_munchA m m' _ X X S p SH MU BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl)];
      cbn [disjoint_from];
      first [ (clear - KV SPL; repeat split; lia) | (clear - KS SPL; repeat split; lia)
            | (clear - KW SPL; repeat split; lia) | (clear - KP SPL; repeat split; lia)
            | (clear - KH SPL; repeat split; lia) | (clear - KB SPL; repeat split; lia) ].
  - (* gzip: state->gzhead := head, Z_OK *)
    intros m' y12 y13 y14 y15 y16 y17 MU WM MI' RT' ST' W2 CG.
    unfold QQ. rewrite <- ESP. rewrite (proj2 (Z.eqb_eq (ds_wrap X) 2) W2). cbn [negb]. cbv beta iota.
    unfold ZdStmtA.zd_retA.
    exists t0, t1, t2, (Z_to_bv 64 hp), y12, y13, y14, y15, y16, y17, t3, t4, t5, t6, fc, m'.
    change (bv_unsigned sp) with spz.
    split; [reflexivity|]. split; [exact FRM|]. split; [unfold Z_OK; clear; lia|].
    split.
    { eapply munch_weaken; [| exact MU]. intros x Hx. apply ZdLiftKitA.outside_appA in Hx as [Hx1 Hx2].
      pose proof (ZdLiftKitA.outside_inA _ _ _ _ Hx1 IBS) as NS.
      cbn [outside] in Hx2 |- *. destruct Hx2 as (Hl & _). clear - Hl NS LS1 LS2 SPL.
      repeat split; try exact I; lia. }
    split; [exact WM|]. split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|].
    split.
    { unfold stk_shz0, ZdStmt2A.SETHEADER_STACK_A.
      exact (A_u32.shz0_munch psegs _ m m' (spz - 16) 16 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia)
               ltac:(clear - SP47; lia) ltac:(clear; lia) BAND2 SSH MU). }
    exists S, p, hp.
    apply (ZdSetHeaderA2.srep_ghA za zf hdr m m' L HA pv z X S p gh hid hp _ SA MU WM).
    + cbn [disjoint_from]. clear - KV AVS SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KS SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KS SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KW ASW SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KP ASP SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KH ASH SPL. repeat split; lia.
    + cbn [disjoint_from]. clear - KB ASB SPL. repeat split; lia.
    + exact (ZdLiftKitA.dsk_shA_munchA m m' _ X X S p SH MU BAND2 DI DZ eq_refl eq_refl eq_refl eq_refl).
    + exact CG.
    + unfold ZRepA.gzh_addrA. rewrite (proj2 (Z.eqb_neq hid 0) ltac:(clear - HID; lia)).
      exact (conj HID (conj HAh HPR)).
Qed.

(** W4c: the result's dsk_rdi *)
Hypothesis RDI_SHA : ZdRdiStmtU.RDI_SETHDR.

(** the statement for srep_defA *)
Theorem deflateSetHeader_stmtA_ok : ZdStmt2A.deflateSetHeader_stmtA.
Proof.
  unfold ZdStmt2A.deflateSetHeader_stmtA.
  intros RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    lo pv hp hid z ds SR ZP SAP FPA HID HAh HPR.
  destruct SR as (ds2 & DQ & (S & p & gh & SAt) & R4a & R4b & R4c & RDX).   (* W4c: and dsk_rdi *)
  pose proof (conj R4a (conj R4b R4c)) as R4.
  pose proof R4 as (_ & (CHK & _) & _).
  destruct (ZdDeqSmallU.deq_setheader_ok ds ds2 hid DQ) as (ERC & DQF).
  assert (EST : ds_status ds2 = ds_status ds) by ZdTwinU.deq_eq DQ.
  assert (EDB : LibRepA.def_blksA ds2 = LibRepA.def_blksA ds) by exact (ZdLiftKitA.def_blksA_deq _ _ DQ).
  assert (EIV : ZdStmtA.strm_ivlsA L pv ds2 = ZdStmtA.strm_ivlsA L pv ds)
    by (unfold ZdStmtA.strm_ivlsA; rewrite EDB; reflexivity).
  assert (SAPX : ZdStmtA.stk_apartA L pv ds2 lo sp) by (unfold ZdStmtA.stk_apartA in *; rewrite EIV; exact SAP).
  assert (FPX : ZdStmtA.zd_fpA RNG m L pv ds2 sp ZdStmt2A.SETHEADER_STACK_A)
    by (unfold ZdStmtA.zd_fpA in *; rewrite EDB; exact FPA).
  assert (CHKX : deflateStateCheck ds2 = false) by (unfold deflateStateCheck; rewrite EST; exact CHK).
  assert (H0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbn; unfold A_hookStmt.HOOK_HDR_A; lia).
  assert (ZA : 0 < ZRepA.hka_za ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZALLOC; lia).
  assert (ZF : 0 < ZRepA.hka_zf ZRepA.HKA_FA < 2 ^ 64) by (cbn; unfold A_hookStmt.A_FA_ZFREE; lia).
  eapply evtF_mono.
  { exact (ash_twinA RNG L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 lo pv hp hid z ds2 _ _ _ S p gh SAt H0 ZA ZF ZP SAPX FPX HID HAh HPR CHKX). }
  intros ms' H. cbv beta in H.
  rewrite (surjective_pairing (deflateSetHeader_m ds2 hid)) in H.
  rewrite (surjective_pairing (deflateSetHeader_m ds hid)).
  cbv beta iota in H |- *.
  rewrite EDB in H. rewrite ERC.
  pose proof (ZdRs14A.RS_sethdrA ds hid R4) as R4'. cbv zeta in R4'.
  pose proof (RDI_SHA ds z hid R4 RDX HID) as RD'.   (* W4c *)
  eapply ZdLiftKitA.zd_retA_mono; [exact H |]. intros m' SAm.
  exists (fst (deflateSetHeader_m ds2 hid)).
  split; [exact DQF|]. split; [exact SAm|].
  destruct R4' as (Q1 & Q2 & Q3). exact (conj Q1 (conj Q2 (conj Q3 RD'))).
Qed.

End SH.
