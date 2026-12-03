(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwR.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals (rules r7), return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case R, the DSL half,           ): inflate_R_stmtA from the machine half (A_infwJR's
   infw_jrA, the one Section hypothesis) and the model's congruence on ivar_16 (InflateIeq16.SEQ_INFL16, proved). The
   twin of U's ZiInflProofU.infl_R_shape + infl_R_core: with no request the model run
   under hooksD logs nothing (ZiInflHmU.hm_noask_brel), so zliftD replays nothing and only bumps alloc_n to itself; the
   machine half runs the state's SEQ twin; the model's lemmas carry its result back to the hm result (zret_eq,
   brel_SEQ, inflate_p_ibw, head0_p, car_inflate).
   r4b: statements r4b (the fake region's ablk, amem_rng outp, case R without a SYNC entry) and A_infwStmt r5's
   bufs_keptA hd hd', from the model leaf HD0 (a Section hypothesis: at hp = 0 inflate_hm gives the record back). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwRStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateIeqApi InflateInvCall
  InflateCarrier InflateHmBridge InflateCarInflate InflateIeq16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** at hp = 0 the change set does not read the header record *)
Lemma infXA_hp0 : forall BM HA pv ist outp ocap hd hd' a,
  infXA BM HA pv ist outp ocap 0 hd' a -> infXA BM HA pv ist outp ocap 0 hd a.
Proof.
  intros BM HA pv ist outp ocap hd hd' a H. unfold infXA in *.
  destruct H as [H|[H|[H|[(H & _)|H]]]];
    [left | right; left | right; right; left | exfalso; apply H; reflexivity | right; right; right; right]; exact H.
Qed.

Section InfwR.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  (** the machine half *)
  Hypothesis JR : A_infwJR.infw_jrA AI RESV.
  (** r4b, the model leaf for A_infwStmt r4's same_bufsA at hp = 0: with no header record inflate_hm gives the record
      back (head_upd is a no-op at is_head = 0, which no arm changes). A model lemma over InflateHead discharges it *)
  Hypothesis HD0 : forall iv St (hk : zhooks St) s zc fl hd g r g',
    InflateHead.inflate_hm iv hk s zc fl hd g = Prog.MRet (r, g') -> is_head s = 0 -> snd r = hd.

  Theorem inflate_R_A : A_infwRStmt.inflate_R_stmtA AI RESV.
  Proof.
    unfold A_infwRStmt.inflate_R_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE H0 NSY NOASK.
    subst hp.
    (* the twin srep_infA keeps in memory, and its header address 0 *)
    pose proof SREP as (sT & SQP & S & W & h & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQP) as SQ.   (* zlib 1.4: the twin's relation is SEQr *)
    pose proof SAt as (ZS & GA & _).
    assert (EhT : is_head sT = is_head ist).
    { destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
    assert (H0i : is_head ist = 0).
    { unfold head_atA in HAT. destruct (Z.eqb_spec (is_head ist) 0) as [E|E]; [exact E|].
      exfalso. unfold ZRepA.gzh_addrA in GA. rewrite EhT in GA.
      destruct (Z.eqb_spec (is_head ist) 0) as [E'|E']; [exact (E E')|].
      destruct GA as (_ & GA & GA'). rewrite HAT in GA. injection GA as <-. lia. }
    assert (H0T : is_head sT = 0) by (rewrite EhT; exact H0i).
    assert (Eh : h = 0).
    { unfold ZRepA.gzh_addrA in GA. rewrite H0T in GA. cbn in GA. exact GA. }
    subst h.
    (* the call's model facts *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (N4' : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
    assert (ASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = None)
      by (rewrite EASK; exact NOASK).
    pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
    pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
    destruct (ZiInflHmU.hm_noask_brel req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) None G NOASK) as (x & RUN & BR & HT).
    (* the machine half *)
    pose proof (JR L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap 0 inb z ist hd junk sT S W None
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE
                  eq_refl SQ NSY SAt ASK) as J.
    cbv zeta in J.
    set (pJ := HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) in *.
    set (pM := HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) in *.
    (* the DSL side: zliftD replays nothing *)
    unfold zliftD. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_getD. cbv beta.
    rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookF.implMDA_ret_then.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    eapply evtF_mono; [exact J|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & EMS
                & FRM0 & HEAP & AEF & MI & RT & STK & STZ & FRAME & SRJ & CURJ & OUTJ & CONS & OLEN & RCR & BYT).
    (* the model: the twin's result is the hm result's *)
    destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HT |- *.
    pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
    assert (EZ : snd (fst pJ) = zr).
    { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
    assert (H0M : is_head (fst (fst pM)) = 0) by exact (ZiInflHmU.head0_p ivar_16 None ist (mkZCall inb out_cap z) flush H0i).
    pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
    (* zlib 1.4 (SEQr): the exit twin holds the model's requested pair: the plain run keeps it on both sides
       (ZiKeepRq), the hm result has the plain run's (brel), the entries share it (SQP) *)
    pose proof (ZiKeepRq.noask_rqp ivar_16 None (ist', zr) ist sT (mkZCall inb out_cap z) flush BR
                  (ZiSeqR.seqr_rqp _ _ SQP)) as RQJ.
    cbn [fst] in RQJ.
    pose proof (ZiInflHmU.inflate_p_ibw ivar_16 None sT (mkZCall inb out_cap z) flush ASK) as IBJ.
    pose proof (ZiInflHmU.head0_p ivar_16 None sT (mkZCall inb out_cap z) flush H0T) as H0J.
    fold pJ in IBJ, H0J.
    unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
    destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
    pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
    destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
    assert (EBL : LibRepA.inf_blksA ist' = LibRepA.inf_blksA ist).
    { unfold LibRepA.inf_blksA. rewrite <- ESBq, <- EWBq, ESBJ, EWBJ, ESB0, EWB0. reflexivity. }
    assert (EhM : is_head ist' = is_head ist).
    { rewrite H0i. destruct SQJ as (ECh & _). unfold InflateIeq.icoreq in ECh. rewrite <- H0J. congruence. }
    pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ((ist', zr), hd') (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  eq_refl ZC N4' RUN CARi) as CAR'. cbn [fst] in CAR'.
    rewrite EZ in EMS, SRJ, CURJ, OUTJ, CONS, OLEN, RCR, BYT.
    (* r4b: the record comes back unchanged at hp = 0 (HD0), so it keeps its buffers (A_infwStmt r5's bufs_keptA) *)
    assert (SB : ZtSyncA.bufs_keptA hd hd').
    { pose proof (HD0 _ _ _ _ _ _ _ _ _ _ RUN H0i) as E. cbn [snd] in E. rewrite E.
      unfold ZtSyncA.bufs_keptA, ZtSyncA.buf_keptA.
      split; [destruct (gzh_extra hd) as [l|]; [exists l; split; reflexivity | exact I]|].
      split; [destruct (gzh_name hd) as [l|]; [exists l; split; reflexivity | exact I]|].
      split; [destruct (gzh_comment hd) as [l|]; [exists l; split; reflexivity | exact I]|].
      split; [reflexivity|]. split; reflexivity. }
    (* infw_postA *)
    unfold infw_postA. split; [apply ITreeAU2.fp_le_refl|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', [], [].
    split; [exact EMS|]. split; [exact FRM0|].
    split; [destruct d; reflexivity|]. split; [destruct d; cbn; lia|].
    split; [intros b Hb; destruct Hb|]. split; [constructor|].
    split; [cbn; exact I|].
    split; [exact HEAP|]. split; [reflexivity|].
    split; [replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity); exact AEF|].
    split; [exact MI|]. split; [exact RT|]. split; [exact STK|]. split; [exact STZ|].
    split; [intros a Ha HC HX; exact (FRAME a Ha HC (fun X => HX (infXA_hp0 _ _ _ _ _ _ _ _ _ X)))|].
    split; [exact RCR|].
    split; [rewrite EBL; apply Permutation_refl|].
    split; [exists (fst (fst pJ)); split; [exact (conj SQJ RQJ) | exists S, W, 0; exact SRJ]|].
    split; [exact CURJ|]. split; [exact OUTJ|]. split; [exact CONS|]. split; [exact OLEN|]. split; [exact BYT|].
    split; [intros X; exfalso; exact (X eq_refl)|].
    split; [exact CAR'|]. split; [exact EhM | exact SB].
  Qed.
End InfwR.
