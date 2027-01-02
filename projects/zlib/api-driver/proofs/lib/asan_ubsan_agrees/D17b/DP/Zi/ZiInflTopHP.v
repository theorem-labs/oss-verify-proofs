(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflTopHU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): THE R AND D CASES at hp <> 0 from
   inflate_stmtP's own premises, as ZiInflRP.infl_R_hp0 / ZiInflDP.infl_D_hp0 do at hp = 0. The twin, its witnesses and
   the head witness hp come from srep_inf and head_at; the header rows (INFL_HP_FITS, H1-H3) give infl_L1h's header
   premises; J6U's runs over the frame narrowed to the exit record (F3) give ZiInflRHU's infl_JRhN / infl_JWhN.
   Still named: J6U's model statements, F1 (hlenq through SEQ, IDISP_HL), LXS4 of ist unless SYNC, the case. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateCarDef InflateInvCall InflateIeqApi InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflHdLoopp Callee6cp CalleeAdlerAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.   (*        's kits: memcpy, adler32, ROM6p *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflMsgP ZiInflRP HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq16 InflateResultOk InflateIeqH InflateIeqHW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflProofHP ZiInflRHP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6Bhp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the statement's H3 (ranges_apart, by index) as J6U's all_apart (by list position) *)
Lemma ranges_apart_tail : forall x t, ZtRepP.ranges_apart (x :: t) -> ZtRepP.ranges_apart t.
Proof. intros x t H i j a b Hij Ha Hb. exact (H (S i) (S j) a b ltac:(congruence) Ha Hb). Qed.

Lemma apart_from_all_of : forall a na t,
  (forall j b, nth_error t j = Some b -> ExSmallIface.apart a na (fst b) (snd b)) -> ExSmallIface.apart_from_all a na t.
Proof.
  intros a na t. induction t as [|[b nb] t IH]; intros H; cbn [ExSmallIface.apart_from_all]; [exact I|].
  split; [exact (H 0%nat (b, nb) eq_refl)|]. apply IH. intros j c Hc. exact (H (S j) c Hc).
Qed.

Lemma all_apart_of_ranges : forall l, ZtRepP.ranges_apart l -> ExSmallIface.all_apart l.
Proof.
  induction l as [|[a na] t IH]; intros H; cbn [ExSmallIface.all_apart]; [exact I|]. split.
  - apply apart_from_all_of. intros j b Hb. exact (H 0%nat (S j) (a, na) b ltac:(discriminate) eq_refl Hb).
  - apply IH. exact (ranges_apart_tail _ _ H).
Qed.

(** the head-erased twin asks what the twin asks *)
Lemma ask_head : forall ans s zc flush h,
  snd (HarnessFacts.inflate_p ivar_16 ans (iset_head s h) zc flush) = snd (HarnessFacts.inflate_p ivar_16 ans s zc flush).
Proof.
  intros ans s zc flush h. rewrite InflatePHead.inflate_p_head.
  destruct (HarnessFacts.inflate_p ivar_16 ans s zc flush) as [[s' z'] a]. reflexivity.
Qed.

Section ZiInflTopH.
  Context {rc : runConstT}.

  (** the twin's head witness at hp <> 0: head_at gives HA's record, srep's gzh_addr the witness *)
  Lemma head_witness_h : forall (HA : Z -> option Z) ist sT hp h,
    hp <> 0 -> head_at HA ist hp -> is_head sT = is_head ist -> ZRepP.gzh_addr HA (is_head sT) h ->
    is_head ist <> 0 /\ HA (is_head ist) = Some hp /\ h = hp.
  Proof.
    intros HA ist sT hp h HP0 HAT EH GA. unfold head_at in HAT. unfold ZRepP.gzh_addr in GA. rewrite EH in GA.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|E0]; [exfalso; exact (HP0 HAT)|].
    destruct GA as (_ & GA1 & _). rewrite HAT in GA1. injection GA1 as E1.
    split; [exact E0|]. split; [exact HAT| exact (eq_sym E1)].
  Qed.

  (** THE R CASE at hp <> 0: inflate_stmtP's premises at hp, and the named rest *)
  Lemma infl_R_hp :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp : Z),
      (* the call layer's statements, as ICall6hp takes them (P: the header loop and crc32 for J6U's six model
         statements) *)
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      (* F1 (SEQ_HLEN road (a), pc-inflate): the length clause through SEQ and through one dispatch step *)
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      (* inflate_stmtP's premises at hp <> 0 *)
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepP.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepP.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepP.hfp HA (is_head ist) hd a) /\ ~ HookP.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      (* named: LXS4 of ist unless SYNC (InflateCarrier.car_lxs under CAR v4); the case (no ask) *)
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = None ->
      ZiInflRHP.infl_goal_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp
           HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC HLQ IDH HP0
           PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses; the head witness is hp *)
    unfold ZiRepP.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgP.zmsgP_msg6p (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
    (* the call's ranges; the twin and the head-erased twin ask nothing either *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = None)
      by (rewrite ask_head, EASK; exact ASKi).
    (* the model result's facts (infl_result_ok; its msg is kept or a literal, both in the table) *)
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok None ist (mkZCall inb out_cap z) flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgP.zmsgP_msg6p. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRP.zmsgP_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5 | exact FB]. }
    (* the header rows at hp <> 0, in infl_L1h's form *)
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
    (* J6U's run of the head-erased twin at hp (L1h, over the frame narrowed to the exit record) *)
    destruct (ZiInflProofHP.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (LR & _ & _).
    pose proof (LR None HASK) as JR. unfold ZiInflProofHP.infl_JRh in JR. cbv zeta in JR.
    destruct JR as (hb & PX & PN & PC & regs' & m' & nout & sh & J).
    assert (JRN : ZiInflRHP.infl_JRhN m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    FR fc pv flush inp outp out_cap inb z hd hp sT S W hb None).
    { unfold ZiInflRHP.infl_JRhN. cbv zeta. exists regs', m', nout, sh.
      exact J. }   (* F1: infl_JRhN carries F2, as infl_JRh does *)
    exact (ZiInflRHP.infl_R_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE SQ RQ HP0 SAt CUR OUT
             HRh HAH PX PN PC HH2 None IDH CARi (HLQ sT SQ) HI0 HASK JRN MR INBB N4 PVI PV0 PVR PVAB OPL OUTR OCAP
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB OHF).
  Qed.

  (** THE D CASE at hp <> 0: inflate_stmtP's premises at hp, and the named rest (askwb for the run to the zalloc call,
      the hook's denial) *)
  Lemma infl_D_hp :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp sz : Z),
      (* the call layer's statements, as ICall6hp takes them (P: the header loop and crc32 for J6U's six model
         statements; askwb for the run to the zalloc call), and the hook's denial *)
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookRawP.zalloc_hook_denied ->
      (* F1 (SEQ_HLEN road (a), pc-inflate): the length clause through SEQ and through one dispatch step *)
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      (* inflate_stmtP's premises at hp <> 0 *)
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepP.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepP.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepP.hfp HA (is_head ist) hd a) /\ ~ HookP.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      (* named: LXS4 of ist unless SYNC (car_lxs, CAR v4); the case: the call asks, the schedule denies *)
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflRHP.infl_goal_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
           HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD HLQ IDH HP0
           PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi AEB.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses; the head witness is hp *)
    unfold ZiRepP.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgP.zmsgP_msg6p (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
    (* the call's ranges; the head-erased twin asks the same *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite ask_head, EASK; exact ASKi).
    (* the model result's facts at the hooks' would-be grant (infl_result_ok): the denied result has the same z_stream *)
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgP.zmsgP_msg6p. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRP.zmsgP_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
    (* the header rows at hp <> 0, in infl_L1h's form *)
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
    (* J6U's run of the head-erased twin to the zalloc call at hp (L1h, over the frame narrowed to the exit record) *)
    destruct (ZiInflProofHP.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (_ & LW & _).
    pose proof (LW ASKWB None sz HASK) as JW. unfold ZiInflProofHP.infl_JWh in JW.
    destruct JW as (hb & PX & PN & PC & JWN).
    exact (ZiInflRHP.infl_D_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE SQ RQ HP0 SAt OUT
             HRh HAH PX PN PC HH2 None sz ZAD IDH CARi (HLQ sT SQ) HI0 ZC N4G ASKi AEB JWN URO PVI PV0 PVR PVAB OPL OUTR OCAP
             INI INR (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.

  (** F3 for the resume after the grant:        's inbh_narrow_stmt is ICall6Bhp.inflate_fl_inbh as F3 / F2 laid it *)
  Lemma inbh_narrow_ok : ZiInflRHP.inbh_narrow_stmt.
  Proof.
    intro fx. intros.
    eapply (@ICall6Bhp.inflate_fl_inbh fx); first [eassumption | exact CalleeKits6p.memcpy_run6p_ok].
  Qed.

  (** THE G CASE at hp <> 0 (       's infl_G_core_h): inflate_stmtP's premises at hp, and the named rest (askwb for
      the run to the zalloc call, the hook's grant); the resume after the grant is ICall6Bh's (inbh_narrow_ok) *)
  Lemma infl_G_hp :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (hp sz : Z),
      (* the call layer's statements, as ICall6hp takes them (P: the header loop and crc32 for J6U's six model
         statements; askwb for the run to the zalloc call), and the hook's grant *)
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @InflHdLoopp.hloop_stmt fx') ->
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookRawP.zalloc_hook_granted ->
      (* F1 (SEQ_HLEN road (a), pc-inflate): the length clause through SEQ and through one dispatch step *)
      (forall s', InflateIeq.SEQ ist s' -> InflateIeqH.hlenq ist s') -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      (* inflate_stmtP's premises at hp <> 0 *)
      hp <> 0 ->
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> ZtHrepP.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, ZtHrepP.hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ ZtHrepP.hfp HA (is_head ist) hd a) /\ ~ HookP.hook_X a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      (* named: LXS4 of ist unless SYNC (car_lxs, CAR v4); the case: the call asks, the schedule grants *)
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      ZiInflRHP.infl_goal_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd hp.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk hp sz
           HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAG HLQ IDH HP0
           PRE SR HAT HR HF1 HF2 HF3 HF4 CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR
           OAB FLR ODJ E0 LXi ASKi AEB.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses; the head witness is hp *)
    unfold ZiRepP.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    destruct (head_witness_h HA ist sT hp h HP0 HAT EHD (proj1 (proj2 SAt))) as (HI0 & HAH & Eh).
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgP.zmsgP_msg6p (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
    (* the call's ranges; the head-erased twin asks the same *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite ask_head, EASK; exact ASKi).
    (* the model result's facts at the hooks' grant (infl_result_ok) *)
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgP.zmsgP_msg6p. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRP.zmsgP_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5 | exact FB]. }
    (* the header rows at hp <> 0, in infl_L1h's form *)
    pose proof (HR HP0) as HRh. pose proof (HF1 HI0) as HF. pose proof (HF2 HI0) as HH2.
    pose proof (all_apart_of_ranges _ (HF3 HI0)) as AA. pose proof (HF4 HI0) as HH3.
    assert (OHF : forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a)
      by (intros a Ha; exact (proj1 (proj2 (proj2 (proj2 (ODJ a Ha)))) HP0)).
    assert (ODJ3 : forall a, outp <= a < outp + out_cap ->
              ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)).
    { intros a Ha. destruct (ODJ a Ha) as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact X3]]. }
    (* J6U's run of the head-erased twin to the zalloc call at hp (L1h, over the frame narrowed to the exit record) *)
    destruct (ZiInflProofHP.infl_L1h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ hp HP0 SAt
                CUR OUT HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ3 OAB LXi MSGC E0 BI
                HRh HAH HF HH2 AA HH3 OHF) as (_ & LW & APX).
    pose proof (LW ASKWB None sz HASK) as JW. unfold ZiInflProofHP.infl_JWh in JW.
    destruct JW as (hb & PX & PN & PC & JWN).
    exact (ZiInflRHP.infl_G_core_h d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd hp sT S W junk hb PRE SQ RQ HP0 SAt OUT
             HRh HAH PX PN PC HH2 None sz inbh_narrow_ok POSTC ZAG IDH CARi (HLQ sT SQ) HI0 ZC N4G ASKi AEB JWN APX URO PVI PV0 PVR PVAB OPL
             OUTR OCAP
             INI INR (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflTopH.
