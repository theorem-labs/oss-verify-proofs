(*              (Part D E15 M5, E7g P side,           ): the P twin of                    (                    
   the U -> P renames of ZdDeflCallU -> ZdDeflCallP, P's ROM variables, a nonzero pending buffer in the HDR).
   U text: ZdDeflCallU.deflate_call_ok at ANY gzhead (E7 at gzhead <> 0).
   The run is        's Defl6xApi.deflate_run6ug (ZdDeflRepGU.deflate_evt_g); its model is deflate_core_g gzh on the
   run state, whose gzhead is the record's ADDRESS gh (srep_at's gzh_addr), while the twin's holds the header ID.
   GZH_BLIND (                                       ) swaps them: the run's result is the twin's with gh in gzhead.
   The record's cells and apartness at gh come from E7.0f r12 / r12b's premises at the concrete trep
   (ZdGzxP.gzx_cells_of_trep, ZdGzxP.gzx_apart6p_frame); the result's keep facts from ZdDeflPostGU / ZtMsgKeepG.
   r2 (w-r2, the twin of ZdDeflCallGU r3): the result's twin is ZdNormW.normw X; the premise "dsk_bytes of the twin's
   result" is replaced by the MODEL result's bytes in the regions DREL relates (DEQs_normw). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst Exec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflBlkApi6p Defl6Apip Defl6x_1p Defl6xApip DeflEarly6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdTwinU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DP.Zd *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflPostP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdGzxP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflRepGP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflPostGP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdNormW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtMsgKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.   (* r17, image free *)
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.

#[local] Abbreviation mem := (word -> option byte).

(* speed (     /     ;                     , FOR G08              ; proofs only, statements unchanged): normw keeps
   gzhead, stated over a VARIABLE state, so deflate_call_okg's EX step rewrites instead of converting through the run's
   result X (         's folded-definition method,           ; the old `change` was 6.0 s u at zr13) *)
Lemma normw_gz_setP : forall (s : deflate_state) g h,
  set_gzhead (ZdNormW.normw (set_gzhead s g)) h = set_gzhead (ZdNormW.normw s) h.
Proof. intros [] g h. reflexivity. Qed.
Lemma normw_gzheadP : forall (s : deflate_state), ds_gzhead (ZdNormW.normw s) = ds_gzhead s.
Proof. intros []. reflexivity. Qed.

Section CallG.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
(* D6P's ROM is a parameter of its contract, as in ZdDeflRepP / ZdDeflCallP *)
Variable ROM : mem -> Prop.
Hypothesis ROMC : forall m : mem, RomRead.rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> ROM m.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6p.deflate_run6pge fx ROM SAFEG.

Lemma deflate_call_okg : forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt)
    (gzh : gz_header) (m : mem) (F : bvmap 5 word)
    (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte)
    (ds' : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) (gh : Z),
  ZdDeqU.DEQs ds ds' -> ZdRepP.srep_at m L HA pv z ds' S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 416 <= bv_unsigned sp -> bv_unsigned ra mod 2 = 0 ->
  frm0 fc -> ZdStmt2DP.stk_apart L pv ds lo sp ->
  ArmStmtP.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  ZdStmt2DP.zs_cursors m pv inp (zlength inb) outp out_cap ->
  bytes_at psegs m inp (Stdio.to_bytes inb) ->
  rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap ->
  (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
  0 <= inp -> (0 < inp \/ zlength inb = 0) -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  (forall a, outp - 1 <= a < outp + out_cap ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
  bv_unsigned sp <= 2^63 -> pv + ZdStmtDP.ZSTRM_SIZE <= 2^63 -> inp + zlength inb < 2^63 -> outp + out_cap <= 2^63 ->
  (* the header record the call reads (E7.0f r12 / r12b, at the concrete trep) *)
  gzh = DslZlib.hd_lookup (DslZlib.zt_heads t) (ds_gzhead ds) ->
  trep m t LA HA ->
  (forall m' : mem, munch (ZdStmt2DP.strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
     trep m' t LA HA) ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
  (* the model facts of this call: the run state's SAFE, the twins across the call, the twin's result *)
  SAFEG gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call (mkZCall inb out_cap z))) flush ->
  snd (deflate_gm gzh ds (mkZCall inb out_cap z) flush) = snd (deflate_gm gzh ds' (mkZCall inb out_cap z) flush) ->
  ZdDeqU.DEQs (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) (fst (deflate_gm gzh ds' (mkZCall inb out_cap z) flush)) ->
  RefDeflatePost.zpost_ok (mkZCall inb out_cap z)
    (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)))
    (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) ->
  ZdRepP.dsk_ranges (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) ->
  (* r2: the MODEL result's cells are bytes where DREL relates the twin's (ZdNormW.DEQs_normw) *)
  (forall i, 0 <= i < ds_high_water (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
     0 <= arr_get (ds_window (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))) i < 256) ->
  (forall i, ds_pending_out (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) <= i <
             ds_pending_out (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
             + ds_pending (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
     0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))) i < 256) ->
  (forall i, ds_lit_bufsize (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) <= i <
             ds_lit_bufsize (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
             + ds_sym_next (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
     0 <= arr_get (ds_pending_buf (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))) i < 256) ->
  ZdDeflPostP.dinv_m (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call (mkZCall inb out_cap z))) flush)) ->
  ZdRepP.dsk_ranges4 (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  ZdRepP.dsk_legal (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  ZdRepP.dsk_sym (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush)) ->
  ZdRdiDefU.dsk_rdi (fst (deflate_gm gzh ds (mkZCall inb out_cap z) flush))
    (zr_strm (snd (deflate_gm gzh ds (mkZCall inb out_cap z) flush))) ->   (* r17 *)
  evt psegs
    (fun ms' => let '(ds1, zr) := deflate_gm gzh ds (mkZCall inb out_cap z) flush in
       ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
         (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m (zr_rc zr)
         (fun m' => ZdRepP.srep_def m' L HA pv (zr_strm zr) ds1
                    /\ ZdStmt2DP.zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                    /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                                              CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                    /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                    /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
         ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2DP.P_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros L HA LA t gzh m F fc ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         lo pv flush inp outp out_cap inb z ds junk ds' S p gh
         DQ SA MI ST SPL RA2 FRM SAP UR ATL PVI CUR BI OUT C0 OIMG O0 OSP I0 INZ ISP IAP OAP SP63 PV63 IN63 OUT63
         EGZ TR HF HNUL HS EQR EQD ZP RG BW BP BS IV R4 LG SY RD.
  set (zc := mkZCall inb out_cap z) in *.
  (* the twin's model at its own gzhead (the header ID) *)
  assert (MG' : deflate_gm gzh ds' zc flush =
                (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush),
                 zret_of_cs (ds_strm (fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)))
                            (snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)))).
  { unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush). reflexivity. }
  rewrite MG' in EQR, EQD. cbn [fst snd] in EQR, EQD.
  set (X := fst (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)) in *.
  set (rcv := snd (deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush)) in *.
  (* the result's msg is one of z_errmsg's (ZtMsgKeepG) *)
  assert (EMA0 : exists ma, zmsgP (cs_msg (ds_strm X)) = Some ma).
  { apply ZtMsgKeepG.msg_deflate_core_g; [| eexists; reflexivity | eexists; reflexivity].
    pose proof SA as SA1. destruct SA1 as (ZS1 & _).
    destruct ZS1 as (_ & _ & _ & _ & _ & _ & _ & _ & (ma0 & EM0 & _) & _). exists ma0. exact EM0. }
  destruct EMA0 as (ma & EMA).
  pose proof (ZdTwinU.DEQs_f ds ds' DQ) as F'.
  destruct F' as (ES & _ & _ & _ & _ & EG & _).
  pose proof (ZdTwinU.DEQs_def_blks ds ds' DQ) as EB.
  (* gh = the record's address (0 for a Z_NULL gzhead) *)
  pose proof SA as SA0. destruct SA0 as (_ & _ & _ & _ & _ & GZ & _). unfold gzh_addr in GZ.
  assert (GZ0 : gh = 0 <-> ds_gzhead ds' = 0).
  { revert GZ. destruct (ds_gzhead ds' =? 0) eqn:Z0; intros GZ.
    - apply Z.eqb_eq in Z0. split; intros; [exact Z0| exact GZ].
    - apply Z.eqb_neq in Z0. destruct GZ as (_ & _ & GR). split; intros H; [lia| exfalso; exact (Z0 H)]. }
  (* the premises on the model's blocks are the twin's *)
  assert (SAP' : ZdStmt2DP.stk_apart L pv ds' lo sp).
  { unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in SAP |- *. rewrite EB. exact SAP. }
  assert (IAP' : forall a, inp - 1 <= a < inp + zlength inb ->
                   ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds') a) by (rewrite EB; exact IAP).
  assert (OAP' : forall a, outp - 1 <= a < outp + out_cap ->
                   ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds') a /\ ~ (inp - 1 <= a < inp + zlength inb))
    by (rewrite EB; exact OAP).
  assert (HF' : forall m' : mem, munch (ZdStmt2DP.strm_ivls L pv ds' ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
                  trep m' t LA HA)
    by (unfold ZdStmt2DP.strm_ivls in HF |- *; rewrite EB; exact HF).
  (* the record at gh: W1's cells and W3's apartness (none needed at a Z_NULL gzhead) *)
  assert (HDRx : exists E N C, gh <> 0 -> Defl6x_1p.gzx_cells m gh E N C gzh
                   /\ (forall resv, Defl6xApip.gzx_apart6p S p (ZdDeflRepP.zp_of inp outp resv)
                                     (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) (bv_unsigned sp) gh E N C gzh)
                   /\ 0 < DSLayout.p_pending_buf p).
  { destruct (Z.eq_dec gh 0) as [G0|G0]; [exists 0, 0, 0; intros H; exfalso; exact (H G0)|].
    assert (Did : ds_gzhead ds' <> 0) by (intros H; apply G0; exact (proj2 GZ0 H)).
    revert GZ. destruct (ds_gzhead ds' =? 0) eqn:Z0; intros GZ; [exfalso; apply Did; apply Z.eqb_eq; exact Z0|].
    destruct GZ as (Pid & HG & _).
    rewrite <- EG in EGZ. subst gzh.
    destruct (HNUL ltac:(rewrite <- EG; exact Did)) as (NN & NC & XL).
    destruct (ZdGzxP.gzx_cells_of_trep m t LA HA (ds_gzhead ds') gh TR Pid HG NN NC XL) as (E & N & C & GC & PE & PN & PC).
    assert (PB0 : 0 < DSLayout.p_pending_buf p).
    { pose proof SA as SA3.
      destruct SA3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DI).
      destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BRg & _). lia. }
    exists E, N, C. intros _. split; [exact GC|]. split; [| exact PB0]. intros resv.
    exact (ZdGzxP.gzx_apart6p_frame m L HA pv z ds' S p gh inb inp outp out_cap lo sp resv t LA (ds_gzhead ds') gh E N C
             SA SPL TR HF' Pid HG XL NN NC PE PN PC). }
  destruct HDRx as (E & N & C & HDR).
  pose proof (ZdDeflRepGP.deflate_evt_g SAFEG ROM ROMC DRG F fc m L HA pv z ds' S p gh inb inp outp out_cap junk lo flush gzh E N C
                ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                SA MI ST SPL RA2 SAP' UR ATL PVI CUR BI OUT C0 OIMG O0 OSP I0 INZ ISP IAP' OAP' SP63 PV63 IN63 OUT63 HDR HS)
    as RUN.
  fold zc in RUN.
  (* GZH_BLIND: the run's model is the twin's, with the address in gzhead *)
  assert (SW : deflate_core_g gzh (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) flush = (set_gzhead X gh, rcv)).
  { change (set_strm (set_gzhead ds' gh) (cstrm_of_call zc)) with (set_gzhead (set_strm ds' (cstrm_of_call zc)) gh).
    rewrite (DeflateGzSw4.gzh_blind_core gzh (set_strm ds' (cstrm_of_call zc)) flush gh GZ0). reflexivity. }
  rewrite SW in RUN. cbn [fst snd] in RUN.
  eapply evt_mono; [exact RUN|].
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & resv
              & EMS & MU & WM & MI' & ST' & GR & ZR & LZ & ROD).
  revert EQR EQD R4 LG SY RD BW BP BS. destruct (deflate_gm gzh ds zc flush) as [ds1 zr]. cbn [fst snd].
  intros EQR EQD R4 LG SY RD BW BP BS. subst zr. cbv beta iota.
  pose proof ZR as ZR0. destruct ZR0 as (_ & _ & _ & _ & _ & _ & _ & ZL & _ & OA). rewrite (proj1 (proj2 SA)) in ZL.
  destruct (ZdDeflPostP.post_io m m' pv inp inb outp out_cap junk S resv z (ds_strm X) rcv CUR WM OUT
              ltac:(lia) OIMG ZL OA ZP) as (CUR' & OUT' & CONS & NOUT & BYT & RCR).
  pose proof (ZdDeflPostGP.srep_at_run_g m m' L HA pv z ds' S p gh inb out_cap flush inp outp resv ma gzh SA WM) as SR.
  cbv zeta in SR. fold zc in SR. rewrite SW in SR. cbn [fst] in SR.
  destruct ZP as (_ & _ & _ & (TIR & TOR & ADR & DTR) & _ & _).
  specialize (SR ZR LZ EMA TIR TOR ADR DTR RG IV).
  (* the twin's result: X keeps the header ID (ZtKeepD), so the address swap undoes *)
  assert (GX : ds_gzhead X = ds_gzhead ds').
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm ds' (cstrm_of_call zc)) flush) as GK.
    unfold ZtKeepD.gzk in GK. fold X in GK. rewrite GK. reflexivity. }
  assert (EX : set_gzhead (ZdNormW.normw (set_gzhead X gh)) (ds_gzhead ds') = ZdNormW.normw X).
  { rewrite normw_gz_setP, <- GX, <- (normw_gzheadP X). exact (DeflateGzSw4.gzsw_gz_same (ZdNormW.normw X)). }
  rewrite EX in SR.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact EMS|].
  split; [exact FRM|].
  split; [exact RCR|].
  split.
  { unfold ZdStmt2DP.strm_ivls in MU |- *. rewrite EB in MU. rewrite <- app_assoc. exact MU. }
  split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
  split.
  { exists (ZdNormW.normw X). split; [exact (ZdNormW.DEQs_normw _ _ EQD BW BP BS)|].
    split; [exists S, p, gh; exact SR|]. split; [exact R4|]. split; [exact LG| split; [exact SY | exact RD]]. }
  split; [exact CUR'|]. split; [exact OUT'|]. split; [exact CONS|]. split; [exact NOUT| exact BYT].
Qed.

End CallG.
