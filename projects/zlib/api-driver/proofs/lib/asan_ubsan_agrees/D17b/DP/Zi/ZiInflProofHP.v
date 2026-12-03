(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflProofHU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): infl_L1h, ZiInflProofP.infl_L1 at a header
   pointer hp <> 0. J6U's runs of the head-erased twin are ICall6h's (frames narrowed to the exit record, F3), or at a
   SYNC entry ICallS6h's, which asks nothing and leaves the header alone. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* implM_getD' / _prefix' / _ret_then / _modify_ret' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import BridgeKit RegsFull.   (* evt_of_msteps_mkR, rfull_mkR *)
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflCarP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require InflHdLoopp Callee6cp CalleeAdlerAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.   (*        's kits: memcpy, adler32, ROM6p *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6p InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePHead InflateInvC InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6hp InflHdSp InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflHdP ZiInflProofP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICallS6p ICallS6hp.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(*               speed:      step 1, and lia_nd: lia over the context without its disjunctions / negations first; when
   that fails, plain lia (so it proves whatever lia proved) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end); lia | lia ].
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.

(** a hypothesis lia must not split on (ZiSetdictUProof's hide / hidec) *)
Definition hideP (P : Prop) : Prop := P.
Local Ltac hidec H := let T := type of H in change (hideP T) in H.

(** the header loop at a SYNC entry: its first dispatch is SYNC's (Z_STREAM_ERROR), the record and header untouched *)
Lemma inf_loop_h_sync : forall iv fl w hd, is_mode (w_s w) = SYNC ->
  0 <= ic_avail_in (w_c w) -> 0 <= ic_avail_out (w_c w) ->
  snd (InflateHead.inf_loop_h iv fl (w, hd)) = (w, hd).
Proof.
  intros iv fl w hd HS H1 H2.
  assert (E : exists rc, InflateHead.dispatch_h iv fl (w, hd) = InflateHead.HRet rc (w, hd)).
  { eexists. unfold InflateHead.dispatch_h, InflateHead.hbind, InflateHead.hgs, InflateHead.hlift. cbv beta iota zeta.
    cbn [fst]. rewrite HS. cbv [SYNC HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC Z.eqb Pos.eqb].
    rewrite (ICallS6p.dispatch_sync iv fl w HS). reflexivity. }
  destruct E as (rc & E).
  unfold InflateHead.inf_loop_h. rewrite iterZ_step by (cbn [fst]; lia). cbv beta. rewrite E. reflexivity.
Qed.

Section ZiInflH.
  Context {rc : runConstT}.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

  Section RPostH.
    Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).   (* sT: the twin's state (srep_inf's SEQ witness) *)
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Variables (hp : Z).   (* the header record's address, HA (is_head ist) *)
    Hypothesis HP0 : hp <> 0.
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W hp.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    #[local] Abbreviation R0 := (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    #[local] Abbreviation sJ0 := (iset_head sT 0).   (* J6U's state: the twin, head-erased *)
    #[local] Abbreviation zcI := (mkZCall inb out_cap z).

    (** the header loop's output record (ICall6h's hd') *)
    Definition hdout : GzHeader.gz_header :=
      snd (snd (InflateHead.inf_loop_h ivar_16 flush
                  (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd))).

    (** J6U's run of the twin at hp <> 0: ICall6hp.inflate_fl_Rh's conclusion at s := the head-erased twin, the header's
        buffer pointers hb (the ones HA files) *)
    Definition infl_JRh (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      let r := snd (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush)) in
      exists hb : InflHdSp.hbufs,
        ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdSp.hb_x hb)
        /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 2) (GzHeader.gzh_name hd) (InflHdSp.hb_n hb)
        /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdSp.hb_c hb)
        /\ exists (regs' : bvmap 5 word) (m' : mem) (nout : Z) (sh : inflate_state),
           InflateHmBridge.brel (sh, r) (fst (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush)), r)
           /\ 0 <= nout <= out_cap
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
                (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                    :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sJ0))) ++ ICall6hp.hregs6 hp hb hdout)   (* F3: the output record *)
           /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) R0 (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                              (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
           /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
           /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
           /\ FlGen6p.rkeep R0 regs' FlGen6p.FL_KEEP
           /\ (nout = zlength (zr_output r) /\ -4 <= zr_consumed r <= zlength inb
               /\ FL_IREP m' (FlGen6p.IP pv S W) (iset_head sh hp)
               /\ izs_cells FL_MSGA m' pv (inp + zr_consumed r) (zlength inb - zr_consumed r) (outp + nout) (out_cap - nout)
                    (zr_strm r) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook
               /\ ExSmallIface.holds DPImg.psegs m' outp (zr_output r)
               /\ (W = 0 <-> is_window_blk sh = None)
               /\ MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm r)))
           /\ InflHdSp.hrep6 m' hp hb hdout /\ ZiHdKept.hrel hd hdout
           (* F2 (          , landed       ): the machine's exit length is the header run's *)
           /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
                (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd))))).

    (** J6U's run of the twin to the zalloc call at hp <> 0: ICall6hp.inflate_fl_Wh's conclusion *)
    Definition infl_JWh (sz : Z) : Prop :=
      exists hb : InflHdSp.hbufs,
        ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdSp.hb_x hb)
        /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 2) (GzHeader.gzh_name hd) (InflHdSp.hb_n hb)
        /\ ZtRepP.obuf_ptr HA (ZtRepP.hkey(is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdSp.hb_c hb)
        /\ exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
           0 <= nout <= out_cap
           /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
                (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                    :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sJ0))) ++ ICall6hp.hregs6 hp hb hdout)   (* F3: the output record *)
           /\ (W = 0
               /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) R0 (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                                  (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrP.f_updatewindow + 0x4c))) m1 (seg_rom psegs))
               /\ getr regs' 13 = Z_to_bv 64 AddrP.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
               /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 272)
               /\ getr regs' 3 = gp /\ getr regs' 4 = tp
               /\ ICall6hp.TWFH R0 regs' (FlGen6p.IP pv S W) inp outp sJ0 zcI flush
                    AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1 hp hb hd).

    Lemma infl_L1h :
      (forall fx' : OP.FPState, @InflHdLoopp.hloop_stmt fx') ->
      (forall fx' : OP.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      (* named: LXS4 of ist unless the mode is SYNC (a SYNC entry: ICallS6h's call, which asks nothing) *)
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (* the header at hp (inflate_stmtP's hrep and             's H1-H3 at hp <> 0; the output's hfp clause) *)
      ZtHrepP.hrep m HA (is_head ist) hd -> HA (is_head ist) = Some hp -> ZiHdKept.hfit hd ->
      (forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
         rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
         /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      ExSmallIface.all_apart (ZtRepP.head_ranges HA (is_head ist, hd)) ->
      (forall a, ZtHrepP.hfp HA (is_head ist) hd a ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a) ->
      (forall ans : option (Prog.blk * (Z -> Z)),
         snd (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush) = None -> infl_JRh ans)
      /\ (InflWb0.askwb_stmt -> forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
            snd (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush) = Some sz -> infl_JWh sz)
      /\ ZiInflProofP.infl_APX sp pv inp outp out_cap inb sT S W.
    Proof.
      intros HLOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HR HAH HF HH2 AA HH3 OHF.
      open_pre. unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as ATLO. try unfold ATOP_MIN in ATLO.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVAB.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & BK & WR & AP & IVT).
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      pose proof ZS as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13 & Z14 & Z15 & Z16 & Z17).
      assert (HLB : forall b, In b (LB ++ LBL) -> blk_addr b + blk_size b <= ATOP).
      { intros b Hb. destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (_ & _ & _ & B4 & _). exact B4. }
      assert (HLB0 : forall b, In b LB -> blk_addr b + blk_size b <= ATOP) by (intros b Hb; apply HLB, in_or_app; left; exact Hb).
      assert (HL : forall b blk, bmap (d_blocks d) LBL b = Some blk -> RMalloc_iface.rblock_range (blk_addr blk) (blk_size blk)).
      { intros b blk Hb. exact (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ Hb)))). }
      (* the twin's blocks *)
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      pose proof IVT as (S8 & (S0 & SI) & S47 & WIF & WP & _). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct BK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (HL _ _ LBS) as (RS1 & _ & RS3 & RS4 & _).
      assert (FBS : forall x, S <= x < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x).
      { intros x Hx. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB0; exact LBS| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia_nd]. }                              
      assert (WIN : W <> 0 -> (forall x, W <= x < W + arr_len (is_window sT) -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) x)
                       /\ W + arr_len (is_window sT) <= ATOP /\ arr_len (is_window sT) = 2 ^ is_wbits sT /\ 0 < W).
      { intros W0. destruct (WP W0) as (Wb & WL & (Wp & WOI) & W47).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; apply W0; apply (proj2 WIF); first [reflexivity | exact EBW]].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (HL _ _ LBW) as (_ & _ & _ & RW4 & _).
        split; [| unfold ZRepP.HOOK_HDR in *; split; [lia_nd| split; [exact WL| exact Wp]]].                             
        intros x Hx. exists bw, blkW. split; [unfold inf_blks; rewrite <- EWB0; try rewrite EBW; cbn; right; left; reflexivity|].
        split; [exact LBW| unfold ZRepP.HOOK_HDR in *; lia_nd]. }                              
      (* the facts that read the placement disjunctions; then those are hidden from lia, which would split on each *)
      assert (IMG : forall a k, In (a, k) [(bv_unsigned sp - FlGen6p.FL_FRA, FlGen6p.FL_FRA); (pv, 112); (outp, out_cap);
                                           (inp - 4, zlength inb + 4)] ->
                                a + k <= FlGen6p.FL_RO_LO \/ FlGen6p.FL_IMG_TOP <= a).
      { intros a k Hin. unfold FlGen6p.FL_RO_LO, FlGen6p.FL_IMG_TOP, FlGen6p.FL_FRA in *. cbn [In] in Hin.
        (*               speed: lia over the frame / image facts first (plain lia otherwise; was 4.1 s) *)
        destruct Hin as [Hk|[Hk|[Hk|[Hk|[]]]]]; injection Hk as <- <-;
          first [ (clear - PVI OUI INI LOSP ATL ATLO INB N4 OP0 PV0; lia) | lia ]. }
      assert (INI' : inp - 4 + (zlength inb + 4) <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) by lia.
      pose proof AP as (AP1 & AP2). unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE in AP1, AP2.
      assert (AZS : ExSmallIface.apart pv 112 S 7176) by (unfold ExSmallIface.apart; lia).
      hidec PVI. hidec INI. hidec INI'. hidec OPL. hidec OUI. hidec SI. hidec AP1. hidec WIF. hidec WP. hidec E0.
      (* the per-address premises as interval facts *)
      assert (NB : 0 <= zlength inb) by (unfold zlength; lia).
      assert (AZI : ExSmallIface.apart pv 112 (inp - 4) (zlength inb + 4)).
      { apply ZiInflLiftP.apart_of_pt; [lia| lia|]. intros x Hx Hy. apply (proj1 (INDJ x ltac:(lia))). unfold fp_strm.
        change (Z.of_N SIZEOF_z_stream) with 112. lia. }
      assert (AIS : ExSmallIface.apart (inp - 4) (zlength inb + 4) S 7176).
      { apply ZiInflLiftP.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj2 (INDJ x ltac:(lia)) (FBS x Hy)). }
      assert (AIW : W <> 0 -> ExSmallIface.apart (inp - 4) (zlength inb + 4) W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (FW & _ & WL & _). rewrite <- WL.
        apply ZiInflLiftP.apart_of_pt; [lia| destruct (WP W0) as (Wb & _); pose proof (Z.pow_pos_nonneg 2 (is_wbits sT) ltac:(lia) ltac:(lia)); lia|].
        intros x Hx Hy. exact (proj2 (INDJ x ltac:(lia)) (FW x Hy)). }
      assert (AZO : ExSmallIface.apart pv 112 outp out_cap).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (X1 & _). unfold ZSTRM_SIZE' in X1. unfold ExSmallIface.apart. lia.
        - apply ZiInflLiftP.apart_of_pt; [lia| lia|]. intros x Hx Hy. apply (proj1 (ODJ x Hy)). unfold fp_strm.
          change (Z.of_N SIZEOF_z_stream) with 112. lia. }
      assert (AOI : ExSmallIface.apart outp out_cap (inp - 4) (zlength inb + 4)).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & X2 & _). unfold ExSmallIface.apart. lia.
        - apply ZiInflLiftP.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj2 (proj2 (ODJ x Hx)) ltac:(lia)). }
      assert (AOS : ExSmallIface.apart outp out_cap S 7176).
      { destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & _ & X3). unfold ExSmallIface.apart.
          destruct (Z_le_gt_dec outp S) as [L|L]; [left; lia|]. destruct (Z_le_gt_dec (S + 7176) outp) as [R|R]; [right; lia|].
          exfalso. apply X3. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia].
        - apply ZiInflLiftP.apart_of_pt; [lia| lia|]. intros x Hx Hy. exact (proj1 (proj2 (ODJ x Hx)) (FBS x Hy)). }
      assert (AOW : W <> 0 -> ExSmallIface.apart outp out_cap W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (FW & WT & WL & WP0). rewrite <- WL.
        destruct (Z.eq_dec out_cap 0) as [O0|O0].
        - destruct (E0 O0) as (_ & _ & X3). unfold ExSmallIface.apart.
          destruct (Z_le_gt_dec outp W) as [L|L]; [left; lia|].
          destruct (Z_le_gt_dec (W + arr_len (is_window sT)) outp) as [R|R]; [right; lia|].
          exfalso. destruct (is_window_blk sT) as [bw|] eqn:EBW;
            [| apply W0; apply (proj2 WIF); first [reflexivity | exact EBW]].
          destruct WBK as (blkW & LBW & EW & ENW). apply X3. exists bw, blkW.
          split; [unfold inf_blks; rewrite <- EWB0; try rewrite EBW; cbn; right; left; reflexivity|].
          split; [exact LBW| unfold ZRepP.HOOK_HDR in *; lia].
        - apply ZiInflLiftP.apart_of_pt; [lia| destruct (WP W0) as (Wb & _); pose proof (Z.pow_pos_nonneg 2 (is_wbits sT) ltac:(lia) ltac:(lia)); lia|].
          intros x Hx Hy. exact (proj1 (proj2 (ODJ x Hx)) (FW x Hy)). }
      (* the frame against everything; the stream's own three (srep's isk_apart) *)
      assert (AFZ : ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA pv 112)
        by exact (ZiInflLiftP.dp_rclient_frame LB lo (bv_unsigned sp) pv 112 HLB0 ATL ltac:(lia) ltac:(lia) PVR PVI).
      assert (AFO : ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA outp out_cap)
        by exact (ZiInflLiftP.dp_rclient_frame (LB ++ LBL) lo (bv_unsigned sp) outp out_cap HLB ATL ltac:(lia) ltac:(lia)
                    OUTR OUI).
      assert (AFI : ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA (inp - 4) (zlength inb + 4))
        by exact (ZiInflLiftP.dp_rclient_frame LB lo (bv_unsigned sp) (inp - 4) (zlength inb + 4) HLB0 ATL ltac:(lia)
                    ltac:(lia) INR INI').
      assert (AFS : ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA S 7176)
        by (unfold ExSmallIface.apart, FlGen6p.FL_FRA; unfold ZiRepP.IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia).
      assert (AFW : W <> 0 -> ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & WT & WL & _). rewrite <- WL. unfold ExSmallIface.apart, FlGen6p.FL_FRA. lia. }
      assert (AZW : W <> 0 -> ExSmallIface.apart pv 112 W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & _ & WL & _). rewrite <- WL. destruct (AP2 W0) as (X & _). exact X. }
      assert (ASW : W <> 0 -> ExSmallIface.apart S 7176 W (2 ^ is_wbits sT)).
      { intros W0. destruct (WIN W0) as (_ & _ & WL & _). rewrite <- WL. destruct (AP2 W0) as (_ & X). exact X. }
      assert (APX : ExSmallIface.all_apart ((bv_unsigned sp - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                       :: (inp - 4, zlength inb + 4) :: FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))).
      { unfold FlGen6p.iblocks, FlGen6p.FL_ISTATE_N. cbn [FlGen6p.ip_p FlGen6p.ip_w].
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [ExSmallIface.all_apart ExSmallIface.apart_from_all app].
        - repeat split; assumption.
        - pose proof (AFW W0). pose proof (AZW W0). pose proof (AOW W0). pose proof (AIW W0). pose proof (ASW W0).
          repeat split; assumption. }
      (* the rest of J6U's premises *)
      set (R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
      assert (G10 : getr R0 10 = Z_to_bv 64 (FlGen6p.ip_strm (FlGen6p.IP pv S W))) by reflexivity.
      assert (G11 : getr R0 11 = Z_to_bv 64 flush) by reflexivity.
      assert (G2 : getr R0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr R0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr R0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr R0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (RAk : FlGen6p.ra_ok (bv_unsigned ra)).
      { split; [pose proof (bv_unsigned_in_range 64 ra) as RR; change (bv_modulus 64) with (2 ^ 64) in RR; lia| exact RAE]. }
      assert (HZC : ATOP + FlGen6p.FL_FRA <= bv_unsigned sp) by (unfold FlGen6p.FL_FRA; lia).
      assert (HTOP : FlGen6p.FL_IMG_TOP <= ATOP) by (unfold FlGen6p.FL_IMG_TOP; lia).
      assert (BOK : FlGen6p.blocks_ok m ATOP (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))).
      { exact (ZiInflLiftP.dp_blocks_ok ZRepP.HOOK_HDR _ sT m pv S W HL ltac:(unfold ZRepP.HOOK_HDR; reflexivity)
                 ltac:(unfold ZRepP.HOOK_HDR; lia) (conj (ex_intro _ blkS (conj LBS (conj ES ENS))) WBK) WR IVT). }
      assert (IC : InflRod6p.rod6p_clear m) by exact (ZiInflLiftP.dp_rod6 m MI URO).
      assert (STRM47 : FlGen6p.ip_strm (FlGen6p.IP pv S W) + 112 <= 2 ^ 47) by (cbn [FlGen6p.ip_strm]; lia).
      assert (INP0 : 4 < inp).
      { destruct INR as [H|[(H & _)|(b & Hb & H1 & H2)]]; [lia| lia|].
        destruct (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (in_or_app _ _ _ (or_introl Hb))) as (B0 & _). lia. }
      assert (SOKf := ZiInflLiftP.dp_sok_frame m lo (bv_unsigned sp) ST ltac:(lia)).
      assert (SOKz : store_ok DPImg.psegs m (Z_to_bv 64 pv) (Z.to_nat 112) = true).
      { destruct WR as (_ & _ & WRZ). exact (ZiInflLiftP.dp_store_ok m pv 112 WRZ ltac:(lia)). }
      assert (SOKo := ZiInflLiftP.dp_sok_out m outp out_cap junk OUT ltac:(lia)).
      assert (IR : FL_IREP m (FlGen6p.IP pv S W) (iset_head sJ0 hp))
        by exact (ZiInflHdP.dp_fl_irep_h _ _ _ m _ HA pv z sT S W hp SAt).
      assert (HLD := ZiInflLiftP.dp_holds m inp inb INB).
      assert (HPAD := ZiInflLiftP.dp_holds m (inp - 4) [0; 0; 0; 0] PAD).
      assert (ZSC := ZiInflLiftP.dp_izs _ _ m pv S z inp (zlength inb) outp out_cap ZS CUR MSGC).
      assert (ZDT := ZiInflLiftP.zil_rw4 m _ _ Z7).
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INBB; lia. }
      assert (MR : -1 <= zs_msg z <= 27).
      { destruct Z9 as (ma & ZM & _). revert ZM. unfold ZRepP.zmsgP.
        repeat (match goal with
                | |- (if (zs_msg z =? ?k) then _ else _) = _ -> _ =>
                    let Ek := fresh "Ek" in
                    destruct (Z.eqb_spec (zs_msg z) k) as [Ek|Ek]; [intros _; rewrite Ek; split; vm_compute; discriminate|];
                    cbv beta iota
                end).
        (* FP1's literal rows (codes 10 .. 27), when the table has them *)
        try (destruct ((10 <=? zs_msg z) && (zs_msg z <=? 27)) eqn:EL;
             [intros _; apply andb_prop in EL; destruct EL as [L1 L2]; apply Z.leb_le in L1, L2; clear - L1 L2; lia| cbv beta iota]).
        intros ZM; discriminate ZM. }
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & _).
      pose proof SQ as SQ1. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQ1. destruct SQ1 as (EC1 & _).
      assert (WN0 : W = 0 -> arr_len (is_window sT) = 0).
      { intros W0. pose proof UT as ((_ & _ & WS) & _). unfold hideP in WIF.
        assert (WB0 : is_window_blk sJ0 = None) by exact (proj1 WIF W0). rewrite WB0 in WS. exact (proj1 WS). }
      (* the header at hp: J6U's hrep6 (dp_hrep6), its context (dp_hctx6), its fit (HF) *)
      assert (H2' : forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
                wr_at psegs m (fst r) (snd r) /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab)
        by (intros r Hr; destruct (HH2 r Hr) as (_ & X1 & X2 & X3); exact (conj X1 (conj X2 X3))).
      destruct (ZiInflHdP.dp_hrep6 m HA (is_head ist) hp hd ab HR HAH H2' AB) as (hb & HREP & FPI & PX & PN & PC).
      assert (HCTX : InflHdSp.hctx6 (ICall6hp.cvFh R0 (FlGen6p.IP pv S W) sJ0 zcI flush (bv_unsigned sp) inp outp
                                      AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook hp) hb hd).
      { apply (ZiInflHdP.dp_hctx6 _ HA (is_head ist) hp hd hb);
          [reflexivity| exact HAH| exact PX| exact PN| exact PC| exact AA| exact HF|].
        intros x Hx. pose proof (FPI x Hx) as Hf. destruct (HH3 x Hf) as (HNS & HNB & HNI).
        pose proof Hf as (r & Hr & Hxr). destruct (HH2 r Hr) as (RC & _ & RO & _).
        assert (AFr : ExSmallIface.apart (bv_unsigned sp - FlGen6p.FL_FRA) FlGen6p.FL_FRA (fst r) (snd r))
          by exact (ZiInflLiftP.dp_rclient_frame LB lo (bv_unsigned sp) (fst r) (snd r) HLB0 ATL ltac:(lia) ltac:(lia) RC RO).
        unfold ExSmallIface.apart, FlGen6p.FL_FRA in AFr.
        unfold ICall6hp.cvFh.
        cbn [InflCtx6p.cv_sp InflCtx6p.cv_S InflCtx6p.cv_ZP InflCtx6p.cv_I0 InflCtx6p.cv_NI InflCtx6p.cv_P0 InflCtx6p.cv_NO
             InflCtx6p.cv_WB InflCtx6p.cv_WN FlGen6p.ip_p FlGen6p.ip_strm FlGen6p.ip_w zc_input zc_avail_out].
        change (is_window (iset_head sT 0)) with (is_window sT).
        unfold InflCtx6p.INF_FRAME, InflCtx6p.INF_SCRATCH.
        split; [first [ (clear - AFr Hxr Hx; lia) | lia ]|].   (*            the frame's apartness facts first (was 3.1 s) *)
        split; [intros Hs; exact (HNB (FBS x Hs))|].
        split; [intros Hz; apply HNS; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        split; [try unfold ZIface.zlength in HNI |- *; try unfold Prelim.zlength in HNI |- *; lia|].
        split; [intros Ho; exact (OHF x Ho Hf)|].
        intros Hw. destruct (Z.eq_dec W 0) as [W0|W0].
        - rewrite (WN0 W0) in Hw. lia.
        - destruct (WIN W0) as (FW & _ & _ & _). exact (HNB (FW x Hw)). }
      (* a SYNC entry: ICallS6h's SYNC call, which asks nothing and writes only its frame; the header loop stops at once
         there, so the exit record hd' is hd *)
      destruct LXi as [SYi|LXi].
      { assert (SYT : is_mode sJ0 = SYNC).
        { change (is_mode sJ0) with (is_mode sT). pose proof EC1 as EC2. unfold InflateIeq.icoreq in EC2.
          injection EC2 as EMD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _. rewrite EMD. exact SYi. }
        assert (SAFES : InflateInvC.UIc sJ0 /\ InflateInvCall.zcall_ok zcI /\ is_mode sJ0 = SYNC
                        /\ - 1 <= zs_msg (zc_strm zcI) <= 27 /\ 0 <= flush <= 6).
        { split; [exact UT|]. split; [exact ZC|]. split; [exact SYT|].
          split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
        assert (ESY : InflateInvApi.s_entryM sJ0 = sJ0) by (unfold InflateInvApi.s_entryM; rewrite SYT; reflexivity).
        assert (EH : hdout = hd /\ fst (snd (InflateHead.inf_loop_h ivar_16 flush
                       (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp, hd)))
                     = InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M sJ0 (icall_of_zcall zcI))) hp).
        { unfold hdout. rewrite inf_loop_h_sync; [split; reflexivity| | |];
            unfold InflatePHead.whd, InflateInvC.wpad, InflateInvApi.W1M;
            cbn [w_s w_c ic_avail_in ic_avail_out icset_next_in icset_input icall_of_zcall zc_input zc_avail_out];
            [rewrite ESY; exact SYT| try unfold ZIface.zlength; try unfold Prelim.zlength; lia| lia]. }
        destruct EH as (EH1 & EH2).
        split; [| split; [| exact APX]].
        - intros ans HASK. unfold infl_JRh. cbv zeta. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
          pose proof (@ICallS6hp.inflate_fl_R_synch (OP.mkFP FR fc) R0 m (FlGen6p.IP pv S W) sJ0 zcI flush (bv_unsigned sp)
                        (bv_unsigned ra) inp outp ATOP AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook hp
                        G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                        BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT))))
                        HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFES ans HASK) as X.
          cbv zeta in X. destruct X as (regs' & m' & nout & NO' & FM & MS & X10 & X2 & X1 & XK & XP & XH).
          exists regs', m', nout, (fst (fst (HarnessFacts.inflate_p ivar_16 ans sJ0 zcI flush))).
          rewrite EH1, EH2.
          split; [apply InflateHmBridge.brel_refl|]. split; [exact NO'|].
          split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod_weaken; [| exact FM];
                  intros a Ha; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.outside_app in Ha; exact (proj1 Ha)|].
          split; [exact MS|]. split; [exact X10|]. split; [exact X2|]. split; [exact X1|]. split; [exact XK|].
          split; [exact XP|].
          split; [exact (XH hb hd HCTX HREP)|]. split; [apply ZiHdKept.hrel_refl|].
          (* F2: the call keeps the entry state, and the header loop's record has the entry's length *)
          rewrite (ICallS6p.inflate_p_sync ivar_16 ans sJ0 zcI flush SYT ltac:(cbn [zc_avail_out]; lia)).
          unfold InflatePHead.whd, InflateInvC.wpad, InflateInvApi.W1M. cbn [fst w_s]. rewrite ESY. reflexivity.
        - intros _ ans sz HASK. exfalso.
          rewrite (ICallS6p.inflate_p_sync ivar_16 ans sJ0 zcI flush SYT ltac:(cbn [zc_avail_out]; lia)) in HASK.
          cbn [snd] in HASK. discriminate HASK. }
      (* off SYNC: J6U's state is the head-erased twin sJ0, its fields other than the head are sT's (conversion) *)
      assert (SAFE : FL_ISAFE sJ0 zcI flush).
      { split; [exact UT|]. split; [exact ZC|]. split; [exact (ZiInflLiftP.LXS4_SEQ ist sT LXi EC1)|].
        split; [exact MR|]. unfold Z_NO_FLUSH, Z_TREES in FLR. lia. }
      split; [| split; [| exact APX]].
      - intros ans HASK. unfold infl_JRh. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
        exact (ICall6hp.inflate_fl_Rh (HLOOP6 _) CalleeKits6p.memcpy_run6p_ok CalleeAdlerAny6p.adler32_any_run6p_ok (CRC6 _)
                 DISPATCH ENTRYC PADC POSTC
                 R0 m (FlGen6p.IP pv S W) sJ0 zcI flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook hp hb hd
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFE
                 HP0 HCTX HF HREP (proj1 (proj2 CART)) ans HASK).
      - intros ASKWB ans sz HASK. unfold infl_JWh. exists hb. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
        exact (ICall6hp.inflate_fl_Wh (HLOOP6 _) CalleeAdlerAny6p.adler32_any_run6p_ok (CRC6 _)
                 DISPATCH ENTRYC PADC ASKWB
                 R0 m (FlGen6p.IP pv S W) sJ0 zcI flush (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP
                 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook hp hb hd
                 G10 G11 G2 G1 RAk SP16 HZC ltac:(lia) HTOP BOK IC PV0 STRM47 Z16 INP0 OP0 SOKf SOKz SOKo APX IMG
                 BI ltac:(cbn [zc_avail_out]; lia) ltac:(cbn [zc_avail_out]; lia) N4 IR (proj1 (proj2 (proj2 (proj2 IVT)))) HLD HPAD ZSC ZDT ltac:(lia) ltac:(lia) SAFE
                 HP0 HCTX HF HREP (proj1 (proj2 CART)) ans sz HASK).
    Qed.
  End RPostH.
  End Case.
End ZiInflH.
