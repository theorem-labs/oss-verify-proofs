(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                    , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D E15 M5, E7g,           ): ZdDeflRepZcU.deflate_evt with the header record. The run is        's
   Defl6xApi.deflate_run6ug (                     M5 cites it as its DR hypothesis), whose model is
   DeflateGz.deflate_core_g gzh on the run state (set_strm (set_gzhead ds gh) ..), gh = the record's ADDRESS; when
   gh <> 0 the call also hands W1's record cells and W3's apartness at gh (the caller gets them from ZdGzxU's
   gzx_cells_of_trep / gzx_apart6u_of). Everything else is deflate_evt's, word for word.
   w-r4 (the early-return split,          ): the run is        's DeflEarly6u.deflate_run6uge form (deflate_run6ug's
   with the two message pointers ERR_RETURN stores), so one run hypothesis covers SAFEG6x's calls and the early returns
   (SAFEE); zp_of's message map gives the two pointers by computation. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6AdlerBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6 DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u Callee6u DeflBlkApi6u Defl6uApi Defl6x_1 Defl6xApi
  DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU ZdBrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdDeflRepZcU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatSim StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import RegsFull BridgeKit.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.
Module OH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.

#[local] Abbreviation mem := (word -> option byte).

Section RunG.
Context {rc : runConstT}.
Variable SAFEG : gz_header -> deflate_state -> Z -> Prop.
(*        's            fit 1: D6U's ROM is a parameter of its contract (the instance holds at ROM6u, which
   the crc tables need): here any ROM the pristine image below __init_ssp's slot implies, as on P *)
Variable ROM : mem -> Prop.
Hypothesis ROMC : forall m : mem, RomRead.rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> ROM m.
Hypothesis DRG : forall fx : OP.FPState, @DeflEarly6u.deflate_run6uge fx ROM SAFEG.

(** deflate(strm = pv, flush) on the DU image with the header record [gzh] at gh: deflate_evt over deflate_core_g *)
Lemma deflate_evt_g : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap
    (junk : list byte) lo flush (gzh : gz_header) (E N C : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  (ZdRepU.srep_at_hz AddrU.f_zcalloc AddrU.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 528 <= bv_unsigned sp -> bv_unsigned ra mod 2 = 0 ->
  ZdStmt2DU.stk_apart L pv ds lo sp -> ArmStmtP.prelro_cells0 m -> ATOP <= lo ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  ZdStmt2DU.zs_cursors m pv inp (zlength inb) outp cap ->
  bytes_at psegs m inp (Stdio.to_bytes inb) ->
  rw_cells psegs m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  (outp + cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  0 <= inp -> (0 < inp \/ zlength inb = 0) -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  (forall a, outp - 1 <= a < outp + cap ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> inp + zlength inb < 2^63 -> outp + cap <= 2^63 ->
  (* the record at gh (W1's cells, W3's apartness), when there is one *)
  (gh <> 0 -> Defl6x_1.gzx_cells m gh E N C gzh
              /\ forall resv, Defl6xApi.gzx_apart6u S p (zp_of inp outp resv)
                                (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) (bv_unsigned sp)
                                gh E N C gzh) ->
  SAFEG gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush ->
  evt psegs
    (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (resv : Z),
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1
                     (Z_to_bv 64 (snd (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)))
                     a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom psegs)
       /\ munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + cap)] ++ [(lo, bv_unsigned sp)]) m m'
       /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ OS.mem_grows m m'
       /\ DeflBlkApi6u.ZR6u m' S p (zp_of inp outp resv)
            (fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush))
       /\ DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))
            (fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush))
       /\ DeflBlkApi6u.rod6u m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2DU.U_DEFLATE) fc None m (seg_rom psegs)).
Proof.
  intros F fc m L HA pv z ds S p gh inb inp outp cap junk lo flush gzh E N C ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6
         a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SA MI ST SPL RA2 SAP UR ATL PVI CUR BI OUT C0 OIMG O0 OSP I0 INZ
         ISP IAP OAP SP47 PV47 IN47 OUT47 HDR HS.
  destruct (zr6u_of_srep_at m L HA pv z ds S p gh inb inp outp cap SA CUR BI) as (resv & ZR).
  assert (WO : wr_at psegs m outp cap).
  { eapply rw_cells_wr_at; [exact OUT|]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - C0; lia).
    apply Z.le_refl. }
  pose proof (zrh6u_of_srep_at m L HA pv z ds S p gh inb inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG
                O0 OSP I0 INZ ISP IAP OAP SP47 PV47 IN47 OUT47) as ZH.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & S0 & _).
  assert (PV0 : 0 < pv) by (destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _); exact P0).
  assert (DP : Defl6uApi.DPTRS6u S p (zp_of inp outp resv))
    by (apply dptrs_of; [exact S0| rewrite PS; exact PV0| clear - I0; lia]).
  assert (IN0 : 0 < zp_in (zp_of inp outp resv) \/ cs_avail_in (ds_strm (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))) = 0)
    by (destruct INZ as [H|H]; [left| right]; exact H).
  assert (IC := rom_clear_DU m MI UR). assert (RO := ROMC m IC).
  assert (RET : OH.ret_ok ra) by (apply OH.ret_ok_even; exact RA2).
  set (ds' := set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) in *.
  assert (HD' : ds_gzhead ds' <> 0 -> Defl6x_1.gzx_cells m (ds_gzhead ds') E N C gzh
                /\ Defl6xApi.gzx_apart6u S p (zp_of inp outp resv) ds' (bv_unsigned sp) (ds_gzhead ds') E N C gzh).
  { change (ds_gzhead ds') with gh. intros G0. destruct (HDR G0) as (GC & GA). exact (conj GC (GA resv)). }
  set (regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  destruct (DRG (OP.mkFP F fc) m S p (zp_of inp outp resv) ds' flush ra (bv_unsigned sp) regs gzh E N C ZH IC DP IN0
              eq_refl eq_refl RET ZR RO HD' HS
              ltac:(rewrite PS; reflexivity) eq_refl ltac:(unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity)
              eq_refl)
    as (R & m' & RUN & ZR' & R10 & R2 & KEEP & AG & ROD & ROM' & GR & LZK & R1).
  set (X := fst (deflate_core_g gzh ds' flush)) in *.
  assert (NOUT : Z.of_nat (length (cs_out_rev (ds_strm X))) <= cap).
  { pose proof LZK as LZ0. destruct LZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & K1 & K2 & _).
    assert (E0 : Z.of_nat (length (cs_out_rev (ds_strm ds'))) + cs_avail_out (ds_strm ds') = cap) by reflexivity.
    rewrite E0 in K1. clear - K1 K2. lia. }
  eapply (evt_of_msteps_mkR psegs _ regs F _ _ fc m m' (seg_rom psegs) R); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_lz_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = SymEx2Expr.zw (snd (deflate_core_g gzh ds' flush))) in R10. subst y1 y10.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', resv.
  split; [rewrite (ret_pc_w ra RA2); reflexivity|].
  split.
  { intros x Hx. apply AG. intros Hin.
    unfold DeflBlkApi6_free.ZRFo, Defl6uApi.DEFL_K6u, DS6.ds6_SIZE, zsl_SIZE, zp_of in Hin. unfold ds' in Hin.
    cbn [MemRel.in_franges zp_out ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in Hin. rewrite PS in Hin.
    unfold ZdStmt2DU.strm_ivls in Hx. apply outside_app_inv in Hx as [Hx1 Hx2].
    cbn [outside app] in Hx1, Hx2. destruct Hx1 as [HV HB]. destruct Hx2 as (HO & HL & _).
    unfold ZdStmtDU.ZSTRM_SIZE in HV.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
    - apply HL. destruct ST as (ST0 & _). clear - H SPL ST0. lia.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; right; right. exact H.
    - apply HV. exact H.
    - apply HO. clear - H NOUT. lia. }
  assert (WM : wmono psegs m m') by (exact (mem_grows_wmono psegs m m' GR)).
  split; [exact WM|].
  split.
  { apply (mem_inv_agree _ m m' MI AG). intros x Hin.
    assert (Hin' : MemRel.in_franges (DeflBlkApi6_free.ZRF Defl6uApi.DEFL_K6u S (bv_unsigned sp) p (zp_of inp outp resv) ds') x).
    { unfold DeflBlkApi6_free.ZRFo in Hin. unfold DeflBlkApi6_free.ZRF. cbn [MemRel.in_franges] in Hin |- *.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        [ left; exact H | do 1 right; left; exact H | do 2 right; left; exact H | do 3 right; left; exact H
        | do 4 right; left; exact H | do 5 right; left; exact H | do 6 right; left; exact H | do 7 right; left ].
      assert (E0 : Z.of_nat (length (cs_out_rev (ds_strm ds'))) + cs_avail_out (ds_strm ds') = cap) by reflexivity.
      rewrite E0. unfold zp_of in H |- *. cbn [zp_out] in H |- *. clear - H NOUT. lia. }
    destruct (Z_lt_le_dec x AddrU.img_lo) as [L1|L1]; [left; exact L1|]. right.
    destruct (Z_lt_le_dec x AddrU.img_hi) as [L2|L2]; [| lia].
    exfalso. apply (DeflBlkApi6u.zrh_img _ _ _ _ _ _ _ ZH x Hin'). unfold Callee6u.IMG6U_LO, Callee6u.IMG6U_HI. lia. }
  split; [exact (ZdBrU.stk_grows m m' lo (bv_unsigned sp) ST GR WM)|].
  split; [exact GR|].
  split; [exact ZR'|].
  split; [exact LZK| exact ROD].
Qed.

End RunG.
