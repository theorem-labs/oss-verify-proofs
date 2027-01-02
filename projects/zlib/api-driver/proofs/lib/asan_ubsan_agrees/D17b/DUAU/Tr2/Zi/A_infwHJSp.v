(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(*                   (      's S branch, given by its stop lines of           /          ;             's
   marker of       ): the BOTH edition of                     (the      tree's bytes of           ). Started by
                            every module path moved to its Both/ twin where the twin exists (           and
   the model / kit modules have none and stay).
   Changed by hand: the saved registers' slots in inflate's frame are 32 higher on both (ra 664 .. s11 568;
         's shape 9): 13 `sv Dsv` lines.
   The template's comment follows. *)
(*              (inflate() G6 the header layer, H4 H-S,           ): infw_jsHA (A_infwHJS) from the J6A legs and the
   two bridges, as g-residue's A_infwJSp does for case S and A_infwHJRp for case H-R. From A_INFLATE:
   InflA_CallE.inf_entryA to __asan_stack_malloc_0's return with the fake frame F; there ENTS-H (A_infwHSE, Section
   hypothesis ENTSH) gives the J6A world at v = infw_cvAh .. hp and the record at the J6A level;
   InflA_SyncC.call_syncA runs the entry, the dispatch head's default and the return block (a0 = Z_STREAM_ERROR); the
   entry's change set misses the record (InflA_CallAh.hrepA6_entry); EXT-H (A_infwHJRx r1, Section hypothesis EXTH)
   gives the post, with the header loop stopping at once at SYNC (inf_loop_h_syncA: the record and the J6A state given
   back) and inflate_p's result the head-erased twin unchanged (A_infwJSp.inflate_p_syncA). EXT-H's KEEP and FLAGS come
   from the entry's frame through A_infwK, as in case S. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHSE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateInvCall InflatePadOk InflateArms InflateInvApi InflateCarrier InflatePHead InflateHmBridge InflateInvC InflatePadObliv InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_SyncC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
#[local] Set Keyed Unification.   (*                   , as in the placed A twin                            (the AU                  sets it #[local]) *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

(** the header loop at a SYNC record (U's ZiInflProofHU.inf_loop_h_sync with its stop, restated over
    A_infwJSp.dispatch_syncA so that no U image enters the ASan cone): the first dispatch is SYNC's, the record and the
    state come back *)
Lemma inf_loop_h_syncA : forall iv fl w hd, is_mode (w_s w) = SYNC ->
  0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  InflateHead.inf_loop_h iv fl (w, hd) = (InflateArms.SRet Z_STREAM_ERROR, (w, hd)).
Proof.
  intros iv fl w hd HS H1 H2.
  assert (E : InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet Z_STREAM_ERROR (w, hd)).
  { unfold InflateHead.dispatch_h, InflateHead.hbind, InflateHead.hgs, InflateHead.hlift. cbv beta iota zeta.
    cbn [fst]. rewrite HS. cbv [SYNC HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC Z.eqb Pos.eqb].
    rewrite (A_infwJSp.dispatch_syncA iv fl w HS). reflexivity. }
  unfold InflateHead.inf_loop_h. rewrite iterZ_step by (cbn [fst]; lia). cbv beta. rewrite E. reflexivity.
Qed.

Section HJSp.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  (** U's MR (zmsgU of the result): inflate keeps strm->msg NULL or one of its own messages *)
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.
  Hypothesis ENTSH : A_infwHSE.infw_entrySHA AI RESV.
  Hypothesis EXTH : A_infwHJRx.infw_exitHA AI RESV.
  (** the heap laws the keep facts' reading needs *)
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.

  (** a saved register read back: Dsv at (q, o), then the two getr_mkR facts *)
  Local Ltac sv Dsv q o g r :=
    pose proof (Dsv q o ltac:(unfold InflCtx6a.ia_saved; cbn [In]; repeat (first [left; reflexivity | right]))) as SV;
    match type of g with ?gg _ ?k = _ =>
      let KK := fresh "KK" in assert (KK : Z_to_bv 5 q = k) by (apply bv_eq; reflexivity);
      rewrite KK in SV; clear KK; rewrite <- g, <- r; exact SV end.

  Theorem infw_jsH_ok : A_infwHJS.infw_jsHA AI RESV.
  Proof.
    unfold A_infwHJS.infw_jsHA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK HP0 SQ YS SAt ASK.
    pose proof (ENTSH L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK
                  HP0 SQ YS SAt ASK) as EN.
    pose proof (EXTH L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W ans
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK
                  HP0 SQ SAt ASK) as EX.
    cbv zeta in EN, EX |- *.
    pose proof PRE as (HEAP & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & TP & RAE & FRM0 & RLO & _ & RIMG & _).
    subst tp.
    (* the numbers inf_entryA asks *)
    assert (PVA : pv + 112 <= ATOP)
      by exact (A_infwJSp.in_blocks_atop AI L RNG (psa_m s) (LB ++ LBL) FK m pv 112 HEAP PVB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof SAt as (ZS & _). pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _).
    assert (UPV : bv_unsigned (wz pv) < 2 ^ 63)
      by (change (wz pv) with (SymEx2Expr.zw pv); rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (UFL : bv_unsigned (wz flush) <= 6)
      by (unfold Z_NO_FLUSH, Z_TREES in FLR; change (wz flush) with (SymEx2Expr.zw flush);
          rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (ILO : AddrAU.img_hi <= lo) by (unfold HIGHMEM_LO in HML; lia).
    unfold INFW_STACK_A in LOSP, STZ.
    (* from A_INFLATE to __asan_stack_malloc_0's return *)
    eapply evtF_eq; [| eapply (InflA_CallE.inf_entryA AI HSM0 _ m L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK)
                                (bv_unsigned sp) lo ra gp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc ILO ATL ltac:(lia) SP16 SPL SPT UPV UFL
                                STK MI RT HEAP STZ SMF RLO RIMG AFK)].
    { rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF
      KP.
    rewrite Z_to_bv_bv_unsigned in Csv.
    assert (FOK : A_infwEntry.infw_fkokA L F) by (split; [exact F0|]; split; [exact F64|]; split; [exact FBK|]; split; lia).
    destruct (EN m' F AG KP GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW RWF)
      as (hb & HBOF & HCX & HFT & HR6 & C & FP & HM & FKP & KEEP & WSH).
    set (v := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                (zs_total_out z) F L hp) in *.
    set (L0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)) in *.
    set (flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F) in *.
    (* the call's model facts *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    (* the head-erased twin at a SYNC entry; UIc and WCL from the carrier (       's A_ientX.car_twinX) *)
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & RG & _).
    pose proof SQ as (EC & _). unfold InflateIeq.icoreq in EC.
    injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etot Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits Elc Edc
      Enext Esane Eback Eself.
    assert (YT : is_mode (iset_head sT 0) = SYNC) by (cbn [is_mode iset_head]; clear - Emode YS; congruence).
    assert (ESE : InflateInvApi.s_entryM (iset_head sT 0) = iset_head sT 0)
      by (unfold InflateInvApi.s_entryM; rewrite YT; reflexivity).
    pose proof (A_ientX.car_twinX ist sT CARi SQ RG) as CT.
    destruct (proj1 (InflateCarrier.CAR_UIc sT) CT) as (UT & WT & _ & _ & _).
    assert (WT0 : InflateInvW.WCL (iset_head sT 0)) by exact WT.
    assert (CM : InflA_CallH.callmA v (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0]).
    { unfold InflA_CallH.callmA. cbn [v A_infwHJRe.infw_cvAh InflCtx6a.ca_NI InflCtx6a.ca_NO InflCtx6a.ca_TOT0
                                      InflCtx6a.ca_WN zc_input zc_avail_out zc_strm].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact UT|]. split; [exact WT0|]. split; [exact ZC|]. split; [lia|]. split; [lia|].
      split; [exact InflatePadOk.pad_bytes_zero | right; reflexivity]. }
    destruct (InflA_CallH.loopA_pad v ENTRYC PADC (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0] CM) as (PI & _).
    fold c in PI.
    pose proof PI as (_ & LRq & SIq & _).
    pose proof UT as ((_ & (Bb & Bh) & _) & _).
    assert (Hbits : 0 <= is_bits (iset_head sT 0) < 64) by (clear - Bb; lia).
    assert (Hhold : 0 <= is_hold (iset_head sT 0) < 2 ^ 64)
      by (split; [clear - Bh; lia | eapply Z.lt_le_trans; [exact (proj2 Bh) | apply Z.pow_le_mono_r; clear - Bb; lia]]).
    pose proof (zlength_nonneg inb) as ZL0.
    assert (Hni : ic_next_in c = 4) by reflexivity.
    assert (Hno : ic_next_out c = 0) by reflexivity.
    assert (Hai : ic_avail_in c = InflCtx6a.ca_NI v - 4)
      by (change (ic_avail_in c) with (zlength inb); cbn [v A_infwHJRe.infw_cvAh InflCtx6a.ca_NI]; clear; lia).
    assert (Hao : ic_avail_out c = InflCtx6a.ca_NO v) by reflexivity.
    (* the whole call: the entry, the default, the return block; ENTS-H's KEEP read at the entry record *)
    destruct (@InflA_SyncC.call_syncA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkFP FR fc) v C RNG (iset_head sT 0) c R
                m' flagp FP HM Csv WSH R2 R8 R9 R18 R21 R25 R10 R3 R4 F0 eq_refl
                eq_refl ltac:(exact SPL) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) YT Hhold Hbits
                Hni Hno Hai Hao FKP
                (fun M2 HK HG => proj1 (KEEP M2 hd 0 (proj1 OCAP) (fun x H => H)
                                          (fun x Hx => HK x (fun B => Hx (or_introl B))) HG)))
      as (R' & M' & RUN & HLMA & D2 & D10 & Dsv & D3 & D4 & AGe & GR2 & FKF).
    (* the model's stop: the header loop gives the entry record and state back, Z_STREAM_ERROR *)
    set (W0 := InflA_En5a.W1A (iset_head sT 0) c) in *.
    assert (EQL : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd W0 hp, hd)
                  = (InflateArms.SRet Z_STREAM_ERROR, (InflatePHead.whd W0 hp, hd))).
    { apply inf_loop_h_syncA.
      - change (is_mode (InflateInvApi.s_entryM (iset_head sT 0)) = SYNC). rewrite ESE. exact YT.
      - change (0 <= ic_avail_in c). change (ic_avail_in c) with (zlength inb). exact ZL0.
      - change (0 <= ic_avail_out c). change (ic_avail_out c) with out_cap. exact (proj1 OCAP). }
    set (x' := (InflatePHead.whd W0 hp, hd)) in *.
    set (w' := InflatePHead.whd (fst x') 0).
    assert (EW : w' = W0).
    { unfold w', x', W0, InflatePHead.whd, InflA_En5a.W1A. cbn [fst w_s w_c w_r]. rewrite ESE. reflexivity. }
    assert (EF : InflA_CallG.finA v (InflateArms.SRet Z_STREAM_ERROR) w' = (w', Z_STREAM_ERROR)) by reflexivity.
    assert (PS : HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush
                 = ((iset_head sT 0, zret_of_icall (icall_of_zcall (mkZCall inb out_cap z)) Z_STREAM_ERROR), None))
      by (apply A_infwJSp.inflate_p_syncA; [exact YT | cbn [zc_avail_out]; exact (proj1 OCAP)]).
    assert (FR2 : zret_of_icall (InflCallC.cunpad (w_c w')) Z_STREAM_ERROR
                  = snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush))).
    { rewrite EW, PS. cbn [fst snd W0 InflA_En5a.W1A w_c]. unfold c, InflA_CallH.cpA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.zret_cunpadq. }
    assert (BRL : InflateHmBridge.brel (w_s w', zret_of_icall (InflCallC.cunpad (w_c w')) Z_STREAM_ERROR)
                    (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush))).
    { rewrite FR2, EW. unfold W0. rewrite PS. cbn [fst snd InflA_En5a.W1A w_s]. rewrite ESE.
      apply InflateHmBridge.brel_refl. }
    assert (LEN : is_length (w_s w') = is_length (w_s (fst x'))) by reflexivity.
    assert (LRq' : InflateInv.LRNGq (zlength inb + 4) out_cap (arr_len (is_window sT)) (zs_total_out z) w')
      by (rewrite EW; exact LRq).
    assert (SIq' : InflateInv.sinv (w_s w')) by (rewrite EW; exact SIq).
    assert (HNX : forall rc0, InflateArms.SRet Z_STREAM_ERROR = InflateArms.SRet rc0 ->
                              ic_next_out (w_c w') = ir_put (w_r w')) by (intros rc0 _; reflexivity).
    assert (HLM : InflCtx6a.LMEMANS v w' M')
      by (rewrite EW; exact (InflCtx6a.LMEMANS_of v W0 M' (InflCtx6a.LMEMAN_of v W0 M' HLMA))).
    assert (FRM : forall x : word, ~ InflA_CallAh.bodyXAH v hb (snd x') (ir_put (w_r W0)) (ir_put (w_r w'))
                                         (bv_unsigned x) ->
                                   ~ (W <= bv_unsigned x < W + arr_len (is_window sT)) -> M' x = m' x).
    { intros x Hx _. apply (InflA_SyncC.en_bodyA v m' M' AGe x). intros B. apply Hx.
      unfold InflA_CallAh.bodyXAH. left. exact B. }
    assert (MV : zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                              flush))))
                   = MSG_NULL
                 \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0)
                                                     (mkZCall inb out_cap z) flush))))
                       <= 27).
    { apply (MSGV ans (iset_head sT 0) (mkZCall inb out_cap z) flush UT WT0 ZC). cbn [zc_strm].
      pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
      unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left; exact E | right; exact E]. }
    (* the record: the entry's change set misses it *)
    pose proof (InflA_CallAh.hrepA6_entry v C RNG m' M' hb hd HCX HR6 AGe GR2) as HRP.
    (* the entry's frame, read as EXT-H's KEEP and FLAGS (the record's ranges only widen the object writes) *)
    assert (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
                   F L L0 0 m' M')
      by (intros x Hx _ _; exact (InflA_SyncC.en_body0A (A_infwK.icv_lbA v (FKBo0 F :: L0)) m' M' AGe x Hx)).
    assert (PU : 0 <= out_cap) by exact (proj1 OCAP).
    assert (LOSP' : lo + 17152 <= bv_unsigned sp) by (clear - LOSP; lia).
    assert (SPH : bv_unsigned sp <= 2 ^ 47) by (clear - SPL; lia).
    pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) L0 m' F HEAP' FKA) as HBL.
    pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' M' KC PU HBL ATL LOSP' SPH) as KEEPX0.
    assert (KEEPX : FrameA.fk_keep_out ([(S, 7176); (pv, 112); (outp, out_cap); (W, arr_len (is_window sT)); (F, 64);
                                         (shadow_of F, 8)] ++ ZtRepA.head_rangesA HA (is_head ist, hd)) L0 m' M').
    { intros a Ha HnO HB. apply KEEPX0; [exact Ha | | exact HB].
      intros X. apply HnO. apply A_infwHJRp.in_franges_app. left. exact X. }
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: L0) m' 0 F
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & _ & _ & _ & _ & _ & FFL & FFH).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    assert (EKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (FAT : F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize in FFH. change (2 ^ (6 + 0)) with 64 in FFH.
      clear - FFH AFT EKS. lia. }
    (* the body's four objects lie in blocks of the list, so off the fixed bytes (FBLK) *)
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & BK & _ & _ & IV & _).
    pose proof IV as (_ & _ & _ & _ & _ & _ & WIFF & _).
    destruct BK as (BKS & BKW).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := A_infwX6.inblk_of_blocks LB LBL FK F pv 112 PVB).
    pose proof (InflCtx6a.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [A_infwHJRe.infw_cvAh InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    assert (APART : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
                              < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 36864 ->
              ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + out_cap)
              /\ ~ (W <= a < W + arr_len (is_window sT))).
    { intros a Ha.
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' S 7176 FBLK HEAP' BS a Ha)|].
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' pv 112 FBLK HEAP' BP a Ha)|].
      split.
      - destruct (Z_lt_le_dec 0 out_cap) as [Hp|Hp]; [| clear - Hp; lia].
        exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' outp out_cap FBLK HEAP'
                 (A_infwX6.inblk_of_blocks LB LBL FK F outp out_cap (proj1 (proj2 (OPOS Hp)))) a Ha).
      - destruct (Z_lt_le_dec 0 (arr_len (is_window sT))) as [Hw|Hw]; [| clear - Hw; lia].
        assert (HW : W <> 0) by (clear - CWB Hw; lia).
        destruct (is_window_blk sT) as [bw|] eqn:EB; [| exfalso; apply HW; apply (proj2 WIFF); reflexivity].
        exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' W _ FBLK HEAP'
                 (A_infwX6.inblk_of_grant _ LB LBL FK F _ _ W _ BKW H0hdr) a Ha). }
    destruct (A_infwK.flags_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' M' KC PU ATL LOSP' SPH FFL FAT FG APART)
      as (HDS & FLS).
    destruct (EX m' F hb (InflateArms.SRet Z_STREAM_ERROR) x' w' Z_STREAM_ERROR M' AG GR MI' RT' STK' STZ' FOK HEAP'
                 SHZ SHW C FP HM HBOF HCX HFT HR6 EQL EF BRL LEN LRq' SIq' HNX HLM FRM GR2 FKF eq_refl HRP
                 (ZiHdKept.hrel_refl hd) KP KEEPX HDS FLS MV)
      as (HEAP2 & AEF2 & MI2 & RT2 & STK2 & STZ2 & FRAME2 & SRJ & CURJ & OUTJ & CONS & OLEN & RCR & BYT & HRA).
    (* the header loop's run from the padded entry is the statement's (wpad form) *)
    assert (EW1 : InflA_En5a.W1A (iset_head sT 0) c
                  = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))).
    { change (InflA_En5a.W1A (iset_head sT 0) c)
        with (InflatePadObliv.spad [0; 0; 0; 0] (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                    (icall_of_zcall (mkZCall inb out_cap z))))).
      exact (InflatePadOk.spad_zero_wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))
               (zc_input (mkZCall inb out_cap z)) eq_refl). }
    assert (EXH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M
                    (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))) hp, hd)
                  = (InflateArms.SRet Z_STREAM_ERROR, x')).
    { rewrite <- EW1. exact EQL. }
    rewrite EXH. cbn [fst snd].
    (* the exit state: a full register file with the saved registers back *)
    pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG _ _ RUN) HRF) as HR'.
    cbn [ms_regs PropExec.mkst] in HR'.
    destruct HR' as (y1 & y2 & y3 & y4 & y5 & y6 & y7 & y8 & y9 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y18
                     & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & ER').
    subst R'.
    destruct (BridgeKit.getr_mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23
                y24 y25 y26 y27 y28 y29 y30 y31)
      as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
          & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
    (* the entry registers' values, and the saved ones read back *)
    destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19
          & r20 & r21 & r22 & r23 & r24 & r25 & r26 & r27 & r28 & r29 & r30 & r31).
    change (InflCtx6a.ca_R0 v) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv, D3, D4, RUN.
    assert (E1 : y1 = ra) by (sv Dsv 1 664 g1 r1).
    assert (E8 : y8 = s0) by (sv Dsv 8 656 g8 r8).
    assert (E9 : y9 = s1) by (sv Dsv 9 648 g9 r9).
    assert (E18 : y18 = s2) by (sv Dsv 18 640 g18 r18).
    assert (E19 : y19 = s3) by (sv Dsv 19 632 g19 r19).
    assert (E20 : y20 = s4) by (sv Dsv 20 624 g20 r20).
    assert (E21 : y21 = s5) by (sv Dsv 21 616 g21 r21).
    assert (E22 : y22 = s6) by (sv Dsv 22 608 g22 r22).
    assert (E23 : y23 = s7) by (sv Dsv 23 600 g23 r23).
    assert (E24 : y24 = s8) by (sv Dsv 24 592 g24 r24).
    assert (E25 : y25 = s9) by (sv Dsv 25 584 g25 r25).
    assert (E26 : y26 = s10) by (sv Dsv 26 576 g26 r26).
    assert (E27 : y27 = s11) by (sv Dsv 27 568 g27 r27).
    assert (E2 : y2 = sp)
      by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp v)) with (Z_to_bv 64 (bv_unsigned sp));
          apply Z_to_bv_bv_unsigned).
    assert (E3 : y3 = gp) by (rewrite <- g3, <- r3; exact D3).
    assert (E4 : y4 = wz RATP_A) by (rewrite <- g4, <- r4; exact D4).
    assert (ERC : zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)))
                  = Z_STREAM_ERROR)
      by (rewrite <- FR2; reflexivity).
    assert (E10 : y10 = wz (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                                flush)))))
      by (rewrite <- g10, D10, ERC; apply SymEx2Expr.zw_mod).
    match type of r1 with ?gg _ ?k = _ => assert (KK1 : Z_to_bv 5 1 = k) by (apply bv_eq; reflexivity) end.
    rewrite KK1, r1 in RUN.
    pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
    pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
    (* zlib 1.4 (the 1.4 header call, as A_infwJSp): the walk returns to ra & -2; ra is even *)
    rewrite ?(InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE) in RUN.
    clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
          Dsv D2 D3 D4 D10.
    subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
    exists (@PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkFP FR fc)
              (mkR ra sp gp (wz RATP_A) y5 y6 y7 s0 s1
                   (wz (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z)
                                           flush)))))
                   y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
              (SymEx2Expr.zw (bv_unsigned ra))
              (InflA_Lv7a.lv_memEF M' (InflCtx6a.ca_NF v) (shadow_of (InflCtx6a.ca_NF v)) flagp) Segs6a.s6a_rom).
    split; [exact RUN|].
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR, fc,
      (InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp), (w_s w').
    split.
    { rewrite ERP. change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)).
      rewrite Z_to_bv_bv_unsigned. reflexivity. }
    split; [exact FRM0|].
    split; [exact HEAP2|]. split; [exact AEF2|]. split; [exact MI2|]. split; [exact RT2|]. split; [exact STK2|].
    split; [exact STZ2|]. split; [exact FRAME2|].
    (* the machine's exit state against inflate_p's, and the header run's length *)
    split.
    { pose proof BRL as (B1 & B2 & B3 & B4).
      split; [exact B1|]. split; [exact B2|]. split; [exact B3 | reflexivity]. }
    split; [exact LEN|].
    split; [exact SRJ|]. split; [exact CURJ|]. split; [exact OUTJ|]. split; [exact CONS|]. split; [exact OLEN|].
    split; [rewrite ERC; exact RCR|]. split; [exact BYT|].
    split; [exact HRA | exact (ZiHdKept.hrel_refl hd)].
  Qed.
End HJSp.
