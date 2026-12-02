(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwH.v (b5 (                ), seat of             ,           ), handed in in
                            NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals (rules r7), return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (inflate() G6 the header layer, H4,           ): case H-R's DSL half, inflate_HR_stmtA from the machine
   half (A_infwHJR.infw_jrHA, the one Section hypothesis). The twin of g-residue's A_infwR at hp <> 0, with U's
   ZiInflRHU.infl_R_core_h for the model: the hm run asks nothing (ZiInflHmU.hm_noask_brel), so zliftD replays
   nothing; its record is the header loop's (InflateIeqHW.inflate_hm_hd + hloop_model_j6u); the machine's exit state
   sh, inflate_p's on the head-erased twin up to the length, is the hm result's SEQ twin at sh's length (SEQ_relenA,
   with the NAME / COMMENT length tie hltie_hpA); bufs_keptA from ZiHdKept.hrel through hrepA's buffer bound. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHRStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateIeqApi InflateInvCall
  InflateCarrier InflateHmBridge InflateCarInflate InflateIeq16 InflateIeqH InflateIeqHW InflateHpTie InflatePHead
  InflateInvApi InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU ZiHdKept ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** a record's buffers are short (hrepA's bound) *)
Lemma hshort_of_hrepA : forall m HA id g, hrepA m HA id g -> ZiHdKept.hshort g.
Proof.
  intros m HA id g (_ & _ & BX & BN & BC). unfold ZiHdKept.hshort, ZiHdKept.bshort. split; [| split].
  - destruct (gzh_extra g) as [l|]; cbn [obuf_cells0A] in BX |- *; [| exact I].
    destruct BX as (p & _ & _ & _ & _ & Z & _). lia.
  - destruct (gzh_name g) as [l|]; cbn [obuf_cells0A] in BN |- *; [| exact I].
    destruct BN as (p & _ & _ & _ & _ & Z & _). lia.
  - destruct (gzh_comment g) as [l|]; cbn [obuf_cells0A] in BC |- *; [| exact I].
    destruct BC as (p & _ & _ & _ & _ & Z & _). lia.
Qed.

(** F1 at hp <> 0 (U's ZiInflRHU.hltie_hp, without U's names): a hooked call's NAME / COMMENT exit has its header
    loop's length, which hlenq ties to J6U's header loop's *)
Lemma hltie_hpA : forall flush ist sT zc hd hp {St} (hooks : zhooks St) (g g' : St) x,
  InflateIeqHW.IDISP_HL ivar_16 flush -> InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 -> hp <> 0 ->
  Inflate.inflateStateCheck ist = false -> InflateHead.inflate_hm ivar_16 hooks ist zc flush hd g = Prog.MRet (x, g') ->
  InflateIeq.hlen_live (is_mode (fst (fst x))) = true ->
  is_length (fst (fst x)) = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
    (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall zc))) hp, hd))))).
Proof.
  intros flush ist sT zc hd hp St hooks g g' x IDH CARi ZC N4 SQ HL H0 HP0 Hc E HM.
  destruct (InflateHpTie.hm_exit_len ivar_16 hooks ist zc flush hd g x g' Hc E HM) as (stop & w & EL0 & EL & EM).
  rewrite InflateHmBridge.went_W1M in EL0.
  (* zlib 1.4 (                 ): hloop_model_j6u relates the exit records at SOME total_in tq (the lead's 1.4
     statement); the length clause does not look at it *)
  destruct (InflateIeqHW.hloop_model_j6u flush ist sT zc hd hp IDH CARi ZC N4 SQ HL H0 HP0)
    as (_ & _ & (tq & HW & _)).
  destruct HW as (_ & (_ & _ & (_ & HLQ & _))).
  rewrite EL0 in HLQ. cbn [fst snd] in HLQ.
  assert (ETS : forall w0 t0, w_s (InflateInvC.wpad (InflatePad.tin_set w0 t0)) = w_s (InflateInvC.wpad w0))
    by (intros [? ? ?] ?; reflexivity).
  rewrite ?(ETS w tq) in HLQ.
  rewrite EL. symmetry. apply HLQ. change (InflateIeqH.hlenM (is_mode (w_s w)) = true). rewrite <- EM. exact HM.
Qed.

(** SEQ through the bridge onto a twin at a chosen length (U's ZiInflRHU.SEQ_relen) *)
Lemma SEQ_relenA : forall x p c l, InflateHmBridge.brel x p -> InflateIeq.SEQ (fst p) c ->
  (InflateIeq.live_length (fst x) = true \/ InflateIeq.hlen_live (is_mode (fst x)) = true -> l = is_length (fst x)) ->
  InflateIeq.SEQ (fst x) (iset_length c l).
Proof.
  intros [hs hz] [ps pz] c l (B1 & _ & _ & _) SQp HL. cbn [fst] in B1, SQp, HL |- *.
  assert (Eh : hs = iset_length ps (is_length hs)).
  { rewrite <- (ZiInflHmU.iset_length_eta0 hs) at 1.
    change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
    rewrite B1. reflexivity. }
  revert HL. rewrite Eh. intros HL.
  unfold InflateIeq.SEQ, InflateIeq.SEQX in SQp |- *. destruct SQp as (H1 & H2 & H3 & Hr).
  split; [exact H1|]. split; [exact H2|]. split; [| exact Hr].
  intros X. exact (HL X).
Qed.

Section InfwHR.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  (** the machine half *)
  Hypothesis JRH : A_infwHJR.infw_jrHA AI RESV.

  Theorem inflate_HR_A : A_infwHRStmt.inflate_HR_stmtA AI RESV.
  Proof.
    unfold A_infwHRStmt.inflate_HR_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 NSY NOASK.
    (* the twin srep_infA keeps in memory, and its header address hp *)
    pose proof SREP as (sT & SQP & S & W & h & SAt).
    pose proof (ZiSeqR.seqr_seq _ _ SQP) as SQ.   (* zlib 1.4: the twin's relation is SEQr *)
    pose proof SAt as (ZS & GA & _).
    assert (EhT : is_head sT = is_head ist).
    { destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
    pose proof HAT as HAT0. unfold head_atA in HAT.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|HI0]; [exfalso; exact (HP0 HAT)|].
    assert (Eh : h = hp).
    { unfold ZRepA.gzh_addrA in GA. rewrite EhT in GA.
      destruct (Z.eqb_spec (is_head ist) 0) as [E'|E']; [exfalso; exact (HI0 E')|].
      destruct GA as (_ & GA & _). rewrite HAT in GA. injection GA as <-. reflexivity. }
    subst h.
    (* the call's model facts *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (N4' : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
    destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
    (* sT's run, and the head-erased twin's *)
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
    pose proof (InflatePHead.inflate_p_head ivar_16 None sT (mkZCall inb out_cap z) flush 0) as EHP.
    pose proof (ZiInflHmU.inflate_p_ibw ivar_16 None sT (mkZCall inb out_cap z) flush) as IBJ.
    pose proof (InflateIeq16.inflate_p_keephead ivar_16 None sT (mkZCall inb out_cap z) flush) as KHJ.
    assert (ASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = None)
      by (rewrite EASK; exact NOASK).
    assert (ASKJ : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = None).
    { rewrite EHP. destruct (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) as [[sx zx] ax].
      exact ASK. }
    specialize (IBJ ASK).
    (* the hm run asks nothing, and its record is the header loop's *)
    pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
    pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
    destruct (ZiInflHmU.hm_noask_brel req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) None G NOASK) as (x & RUN & BR & _).
    assert (Hc : Inflate.inflateStateCheck ist = false).
    { destruct Ui as ((SR & _) & _). destruct SR as (Mr & _). change (is_mode (iset_head ist 0)) with (is_mode ist) in Mr.
      unfold Inflate.inflateStateCheck. unfold HEAD, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; lia. }
    pose proof (InflateHpTie.idisp_hl flush) as IDH.
    pose proof (InflateHpTie.seq_hlenq ist sT SQ) as HLq.
    assert (HD : snd x = snd (snd (InflateHead.inf_loop_h ivar_16 flush
                   (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                          (icall_of_zcall (mkZCall inb out_cap z)))) hp, hd)))).
    { rewrite (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ x Hc RUN).
      rewrite InflateHmBridge.went_W1M.
      destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
        as (_ & EG & _).
      exact EG. }
    assert (HLT : InflateIeq.hlen_live (is_mode (fst (fst x))) = true ->
                  is_length (fst (fst x)) = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
                    (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                           (icall_of_zcall (mkZCall inb out_cap z)))) hp, hd)))))).
    { intros HM. exact (hltie_hpA flush ist sT (mkZCall inb out_cap z) hd hp _ _ _ _ IDH CARi ZC N4' SQ HLq HI0 HP0 Hc
                          RUN HM). }
    (* the machine half *)
    pose proof (JRH L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W None
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT0 HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE
                  HP0 SQ NSY SAt ASKJ) as J.
    cbv zeta in J.
    set (xH := InflateHead.inf_loop_h ivar_16 flush
                 (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                        (icall_of_zcall (mkZCall inb out_cap z)))) hp, hd)) in *.
    pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) x (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  eq_refl ZC N4' RUN CARi) as CAR'.
    (* the DSL side: zliftD replays nothing *)
    unfold zliftD. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_getD. cbv beta.
    rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookF.implMDA_ret_then.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_modify_ret.
    eapply evtF_mono; [exact J|].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & sh
                & EMS & FRM0 & HEAP & AEF & MI & RT & STK & STZ & FRAME & BRJ & HLF & SRJ & CURJ & OUTJ & CONS & OLEN
                & RCR & BYT & HRP & HREL).
    (* the model: the twin's result is the hm result's *)
    destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HD, HLT, CAR' |- *. subst hd'.
    destruct (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) as [[sTs zT] aT] eqn:EPT.
    cbn [fst snd] in ZEQ, SQR, EDT, EHP, IBJ, KHJ.
    rewrite EHP in EMS, BRJ, SRJ, CURJ, OUTJ, CONS, OLEN, RCR, BYT. cbn [fst snd] in EMS, BRJ, SRJ, CURJ, OUTJ, CONS,
      OLEN, RCR, BYT.
    pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
    assert (EZ : zT = zr) by (rewrite (ZiInflHmU.zret_eq _ zT ZEQ EDT); exact (eq_sym BR4)).
    rewrite EZ in EMS, BRJ, SRJ, CURJ, OUTJ, CONS, OLEN, RCR, BYT.
    unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ0 EWBJ0 EWLJ0.
    (* the machine's exit state with the model's head is the hm result's SEQ twin *)
    destruct BRJ as (B1 & B2 & B3 & _). cbn [fst snd] in B1, B2, B3.
    assert (Eh : sh = iset_length (iset_head sTs 0) (is_length sh)).
    { rewrite <- (ZiInflHmU.iset_length_eta0 sh) at 1.
      change (iset_length sh (is_length sh)) with (iset_length (iset_length sh 0) (is_length sh)). rewrite B1. reflexivity. }
    assert (EHI : is_head sTs = is_head ist) by (rewrite KHJ; exact EHD).
    set (sJ := iset_head sh (is_head sT)) in *.
    assert (EsJ : sJ = iset_length sTs (is_length sh)).
    { unfold sJ. rewrite Eh at 1. rewrite EhT, <- EHI. destruct sTs; reflexivity. }
    assert (SQJ : InflateIeq.SEQ ist' sJ).
    { rewrite EsJ. apply (SEQ_relenA (ist', zr) _ sTs (is_length sh) BR SQR). cbn [fst].
      destruct (InflateIeq.hlen_live (is_mode ist')) eqn:HH.
      - intros _. rewrite HLF. symmetry. exact (HLT eq_refl).
      - intros [XL|XH]; [| discriminate XH].
        (* off NAME / COMMENT: the live length, the plain run's, the twin's and the machine's *)
        pose proof BR as (B1' & B2' & _). cbn [fst] in B1', B2'.
        set (P := fst (fst (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush))) in *.
        assert (XP : InflateIeq.live_length P = true).
        { change (InflateIeq.live_length (iset_length P 0) = true). rewrite <- B1'. exact XL. }
        pose proof SQR as (CS & _ & SL & _).
        assert (XT : InflateIeq.live_length sTs = true).
        { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in CS.
          replace (is_mode sTs) with (is_mode P) by congruence. replace (is_flags sTs) with (is_flags P) by congruence.
          exact XP. }
        assert (XT0 : InflateIeq.live_length (iset_head sTs 0) = true) by exact XT.
        transitivity (is_length (iset_head sTs 0)); [exact (B2 XT0)|]. change (is_length (iset_head sTs 0))
          with (is_length sTs). rewrite (B2' XP). exact (SL (or_introl XP)). }
    (* zlib 1.4 (SEQr): the exit twin holds the model's requested pair: the plain run keeps it on both sides
       (ZiKeepRq), the hm result has the plain run's (brel), the entries share it (SQP) *)
    assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
    { rewrite EsJ, ZiKeepRq.rqp_set_length.
      pose proof (ZiKeepRq.noask_rqp ivar_16 None (ist', zr) ist sT (mkZCall inb out_cap z) flush BR
                    (ZiSeqR.seqr_rqp _ _ SQP)) as K.
      rewrite EPT in K. cbn [fst] in K. exact K. }
    pose proof SQJ as SQJ0. rewrite EsJ in SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQJ0.
    destruct SQJ0 as (ECJ & _). change (InflateIeq.icoreq sTs = InflateIeq.icoreq ist') in ECJ.
    unfold InflateIeq.icoreq in ECJ. injection ECJ as _ _ _ _ _ _ _ EHq _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
    assert (EBL : LibRepA.inf_blksA ist' = LibRepA.inf_blksA ist).
    { unfold LibRepA.inf_blksA. rewrite <- ESBq, <- EWBq, ESBJ0, EWBJ0, ESB0, EWB0. reflexivity. }
    assert (EhM : is_head ist' = is_head ist) by (rewrite <- EHq; exact EHI).
    (* bufs_keptA: hrel, through hrepA's buffer bound *)
    assert (SB : ZtSyncA.bufs_keptA hd (snd (snd xH)))
      by exact (ZiHdKept.hrel_short hd (snd (snd xH)) HREL (hshort_of_hrepA m' HA (is_head ist) _ HRP)).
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
    split; [exact FRAME|].
    split; [exact RCR|].
    split; [rewrite EBL; apply Permutation_refl|].
    split; [exists sJ; split; [exact (conj SQJ RQJ) | exists S, W, hp; exact SRJ]|].
    split; [exact CURJ|]. split; [exact OUTJ|]. split; [exact CONS|]. split; [exact OLEN|]. split; [exact BYT|].
    split; [intros _; exact HRP|].
    split; [exact CAR'|]. split; [exact EhM | exact SB].
  Qed.
End InfwHR.
