(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require CatExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U6AdlerBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymAux FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DS6 DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u DS6u Callee6u TreesRod6u DeflBlkApi6u DeflBlkApi6uE Defl6uApi Defl6uApiE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdBrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate RefDeflatePost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull BridgeKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdDeflRepZcU.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
Module OS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.
Module OH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.

#[local] Abbreviation mem := (word -> option byte).

Section Env.
Context {rc : runConstT}.





Lemma zrh6u_of_srep_atE : forall (m : mem) L HA pv z ds S p gh inp outp cap lo (sp : word) resv,
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m ->
  stk psegsUS m lo (bv_unsigned sp) -> lo + 528 <= bv_unsigned sp -> ATOP <= lo ->
  ZdStmt2DU.stk_apart L pv ds lo sp ->
  (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
  wr_at psegsUS m outp cap -> 0 <= cap ->
  (outp + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  0 <= inp < 2^64 ->
  (forall a, outp - 1 <= a < outp + cap ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> outp + cap <= 2^63 ->
  DeflBlkApi6uE.ZRH6uE Defl6uApi.DEFL_K6u m S (bv_unsigned sp) p (zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))).
Proof.
  intros m L HA pv z ds S p gh inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG O0 OSP I64 OAP
         SP47 PV47 OUT47.
  pose proof ATOP_lo as AL.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  clear SC AR TL WA PA HD BA BY RG GZ.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SRg & S47 & WRg & W47 & PRg & P47 & HRg & H47 & BRg & B47 & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  destruct WR as (WRS & WRW & WRP & WRH & WRB & WS). rewrite PS in WS. unfold ZdRepU.dsk_apart in AP.
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB7 : 128 <= ds_lit_bufsize ds) by (rewrite ELB; change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia).
  rewrite LW in GW, WRW, W47, WRg, AP. rewrite LP in GP, WRP, P47, PRg, AP. rewrite LH in GH, WRH, H47, HRg, AP.
  rewrite LB in GB, WRB, B47, BRg, AP.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in GB, WRB, B47, BRg, AP by lia.
  unfold DS6u.ds6u_SIZE in GS, WRS, SRg, S47, AP.
  clear EWS EWM EHS EHM EHSH ELB EWIN LW LP LH LB EPBS WB HB.
  pose proof (def_blks_in ds bw bp bh bb EBW EBP EBH EBB) as EDB.
  unfold ZdStmt2DU.stk_apart, ZdStmt2DU.strm_ivls in SAP. rewrite EDB in SAP, OAP.
  apply Forall_cons_iff in SAP as [SV SAPb]. cbn [fst snd] in SV. unfold ZdStmtDU.ZSTRM_SIZE in SV.
  rewrite Forall_forall in SAPb.
  set (s := bv_unsigned sp) in *.
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]) in *.
   
  destruct (grant_in_blk L ids (ds_self_blk ds) S 5968 (in_eq _ _) GS) as (lS & hS & IS & LS & HS & FS).
  destruct (grant_in_blk L ids bw (DSLayout.p_window p) (2 * ds_w_size ds) (in_cons _ _ _ (in_eq _ _)) GW)
    as (lW & hW & IW & LW' & HW' & FW).
  destruct (grant_in_blk L ids bp (DSLayout.p_prev p) (2 * ds_w_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP)
    as (lP & hP & IP & LP' & HP' & FP).
  destruct (grant_in_blk L ids bh (DSLayout.p_head p) (2 * ds_hash_size ds) (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH)
    as (lH & hH & IH & LH' & HH' & FH).
  destruct (grant_in_blk L ids bb (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4) (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) GB)
    as (lB & hB & IB & LB' & HB' & FB).
  pose proof (SAPb _ IS) as SS. pose proof (SAPb _ IW) as SW. pose proof (SAPb _ IP) as SP'. pose proof (SAPb _ IH) as SH'.
  pose proof (SAPb _ IB) as SB. cbn [fst snd] in SS, SW, SP', SH', SB.
  clear SAPb IS IW IP IH IB GS GW GP GH GB.
   
  assert (RF : 528 <= s <= 2^63) by (clear - SPL SP47 ST; destruct ST as (? & ? & _); lia).
  assert (RS : 0 < S /\ S + 5968 <= 2^47) by (clear - S0 S47; lia).
  assert (RW : 0 < DSLayout.p_window p /\ DSLayout.p_window p + 2 * ds_w_size ds <= 2^47) by (clear - WRg W47; lia).
  assert (RP : 0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * ds_w_size ds <= 2^47) by (clear - PRg P47; lia).
  assert (RH : 0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * ds_hash_size ds <= 2^47) by (clear - HRg H47; lia).
  assert (RB : 0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= 2^47)
    by (clear - BRg B47; lia).
  assert (LOs : lo + 528 <= s /\ ATOP <= lo) by (clear - SPL ATL; lia).
   
  assert (OS : S + 5968 <= AddrUS.img_lo \/ AddrUS.img_hi <= S) by (clear - SRg; lia).
  assert (OW : DSLayout.p_window p + 2 * ds_w_size ds <= AddrUS.img_lo \/ AddrUS.img_hi <= DSLayout.p_window p) by (clear - WRg; lia).
  assert (OP : DSLayout.p_prev p + 2 * ds_w_size ds <= AddrUS.img_lo \/ AddrUS.img_hi <= DSLayout.p_prev p) by (clear - PRg; lia).
  assert (OH : DSLayout.p_head p + 2 * ds_hash_size ds <= AddrUS.img_lo \/ AddrUS.img_hi <= DSLayout.p_head p) by (clear - HRg; lia).
  assert (OB : DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= AddrUS.img_lo \/ AddrUS.img_hi <= DSLayout.p_pending_buf p)
    by (clear - BRg; lia).
  clear SRg WRg PRg HRg BRg S47 W47 P47 H47 B47.
   
  assert (A0S : s - 528 + 528 <= S \/ S + 5968 <= s - 528) by (clear - SS LS HS LOs AL; lia).
  assert (A0W : s - 528 + 528 <= DSLayout.p_window p \/ DSLayout.p_window p + 2 * ds_w_size ds <= s - 528)
    by (clear - SW LW' HW' LOs AL; lia).
  assert (A0P : s - 528 + 528 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size ds <= s - 528)
    by (clear - SP' LP' HP' LOs AL; lia).
  assert (A0H : s - 528 + 528 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size ds <= s - 528)
    by (clear - SH' LH' HH' LOs AL; lia).
  assert (A0B : s - 528 + 528 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= s - 528)
    by (clear - SB LB' HB' LOs AL; lia).
  assert (A0V : s - 528 + 528 <= pv \/ pv + 112 <= s - 528) by (clear - SV LOs AL; lia).
  assert (A0O : s - 528 + 528 <= outp \/ outp + cap <= s - 528) by (clear - OSP LOs AL; lia).
   
  assert (FV : forall a, pv <= a < pv + 112 -> LibRepP.fp_strm pv a) by (intros a Ha; unfold LibRepP.fp_strm; cbn; clear - Ha; lia).
  assert (AXO : forall X n, 0 < n -> (forall a, X <= a < X + n -> LibRepP.fp_blks L ids a) -> FillWinMem.apart (X, n) (outp, cap)).
  { intros X n Hn HX. apply apart_below; [exact Hn| exact C0|]. intros x Hx Hy.
    apply (proj2 (OAP x Hy)). exact (HX x Hx). }
  assert (NW : 0 < 2 * ds_w_size ds) by (clear - WS9; lia).
  assert (NH : 0 < 2 * ds_hash_size ds) by (clear - HS8; lia).
  assert (NB : 0 < ds_lit_bufsize ds * 4) by (clear - LB7; lia).
  assert (ASO := AXO S 5968 eq_refl FS). assert (AWO := AXO _ _ NW FW). assert (APO := AXO _ _ NW FP).
  assert (AHO := AXO _ _ NH FH). assert (ABO := AXO _ _ NB FB).
  assert (AVO : FillWinMem.apart (pv, 112) (outp, cap)).
  { apply apart_below; [exact eq_refl| exact C0|]. intros x Hx Hy. apply (proj1 (OAP x Hy)). exact (FV x Hx). }
  clear AXO.
   
  assert (MF : MemRel.mapped m (s - 528) 528)
    by (apply (mapped_of_stk m lo s); [exact ST| clear - LOs AL; lia| clear - LOs AL; lia| clear - LOs AL; lia]).
  assert (MS : MemRel.mapped m S 5968) by (exact (mapped_of_wr_at m S 5968 WRS OS)).
  assert (MW : MemRel.mapped m (DSLayout.p_window p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRW OW)).
  assert (MP : MemRel.mapped m (DSLayout.p_prev p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRP OP)).
  assert (MH : MemRel.mapped m (DSLayout.p_head p) (2 * ds_hash_size ds)) by (exact (mapped_of_wr_at m _ _ WRH OH)).
  assert (MB : MemRel.mapped m (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4)) by (exact (mapped_of_wr_at m _ _ WRB OB)).
  assert (MV : MemRel.mapped m pv 112) by (exact (mapped_of_wr_at m pv 112 WS PVI)).
  assert (MO : MemRel.mapped m outp cap) by (exact (mapped_of_wr_at m outp cap WO OIMG)).
  clear WRS WRW WRP WRH WRB WS WO.
  assert (IC := rom_clear_DU m MI UR).
   
  constructor.
  all: try unfold DeflBlkApi6_free.ZRF. all: try unfold DeflBlkApi6_free.ZRF. all: try unfold Defl6uApi.DEFL_K6u.
  all: try unfold DS6.ds6_SIZE. all: try unfold zsl_SIZE. all: try unfold zp_of.
  all: cbn [zp_in zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call cs_out_rev
            cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  all: try rewrite arr_len_of_list. all: try rewrite PS.
  -   clear - RF. lia.
  -   repeat constructor; cbn [fst snd]; clear - RF RS RW RP RH RB PV0 PV47 O0 OUT47 C0; lia.
  -   exact I64.
  -   reflexivity.
  -   clear - RW. lia.
  -   clear - RH H2. apply Z.mod_divide in H2; [|lia]. destruct H2 as [k Hk]. lia.
  -   clear - RP P2. apply Z.mod_divide in P2; [|lia]. destruct P2 as [k Hk]. lia.
  -  
    apply Forall_cons; [exact MF|]. apply Forall_cons; [exact MS|]. apply Forall_cons; [exact MW|].
    apply Forall_cons; [exact MP|]. apply Forall_cons; [exact MH|]. apply Forall_cons; [exact MB|].
    apply Forall_cons; [exact MV|]. apply Forall_cons; [exact MO|]. apply Forall_nil.
  -  
    cbn [FillWinMem.apart_all FillWinMem.apart_from].
    cbn [ZdRepU.all_apart] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *.
    repeat split; unfold FillWinMem.apart; cbn [fst snd]; first [assumption | apply or_comm; assumption].
  -   exact (rod6u_of_clear m IC).
  -  
    intros x Hx Hi. unfold Callee6u.IMG6U_LO, Callee6u.IMG6U_HI in Hi. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [ clear - Hx Hi LOs AL | clear - Hx Hi OS | clear - Hx Hi OW | clear - Hx Hi OP | clear - Hx Hi OH | clear - Hx Hi OB
      | clear - Hx Hi PVI | clear - Hx Hi OIMG ]; lia.
  -   exact O0.
  -   exact S8.
  -   exact S0.
  -   exact PV0.
  -   exact PV8.
  -   exact H2.
  -   exact P2.
  -   clear - RB. lia.
Qed.

End Env.

Section Run.
Context {rc : runConstT}.
Variable SAFE : deflate_state -> Z -> Prop.
Hypothesis DR : forall fx : OP.FPState, @Defl6uApiE.deflate_run6uE fx U6AdlerBase.img_ok SAFE.



Lemma deflate_evtE : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) L HA pv z ds S p gh inp outp cap
    (junk : list byte) lo flush
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  (ZdRepU.srep_at_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 528 <= bv_unsigned sp -> bv_unsigned ra mod 2 = 0 ->
  ZdStmt2DU.stk_apart L pv ds lo sp -> ArmStmtSU.prelro_cells0 m -> ATOP <= lo ->
  (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
  ZdStmt2DU.zs_cursors m pv inp 0 outp cap ->
  rw_cells psegsUS m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  (outp + cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  0 <= inp < 2^64 ->
  (forall a, outp - 1 <= a < outp + cap ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> outp + cap <= 2^63 ->
  SAFE (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))) flush ->
  evt psegsUS
    (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (resv : Z),
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1
                     (Z_to_bv 64 (snd (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))) flush)))
                     a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom psegsUS)
       /\ munch (ZdStmt2DU.strm_ivls L pv ds ++ [(outp, outp + cap)] ++ [(lo, bv_unsigned sp)]) m m'
       /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ OS.mem_grows m m'
       /\ DeflBlkApi6u.ZR6u m' S p (zp_of inp outp resv)
            (fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))) flush))
       /\ DeflBlkApi6_free.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z)))
            (fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))) flush))
       /\ DeflBlkApi6u.rod6u m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2DU.U_DEFLATE) fc None m (seg_rom psegsUS)).
Proof.
  intros F fc m L HA pv z ds S p gh inp outp cap junk lo flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SA MI ST SPL RA2 SAP UR ATL PVI CUR OUT C0 OIMG O0 OSP I64 OAP
         SP47 PV47 OUT47 HS.
   
  assert (BI : bytes_at psegsUS m inp (Stdio.to_bytes [])).
  { cbn [Stdio.to_bytes map]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at_nil. clear - I64. lia. }
  destruct (zr6u_of_srep_at m L HA pv z ds S p gh [] inp outp cap SA CUR BI) as (resv & ZR).
  assert (WO : wr_at psegsUS m outp cap).
  { eapply rw_cells_wr_at; [exact OUT|]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - C0; lia).
    apply Z.le_refl. }
  pose proof (zrh6u_of_srep_atE m L HA pv z ds S p gh inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG
                O0 OSP I64 OAP SP47 PV47 OUT47) as ZH.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & S0 & _).
  assert (PV0 : 0 < pv) by (destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _); exact P0).
  assert (DP : Defl6uApi.DPTRS6u S p (zp_of inp outp resv))
    by (apply dptrs_of; [exact S0| rewrite PS; exact PV0| clear - I64; lia]).
  assert (IN0 : cs_avail_in (ds_strm (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z)))) = 0)
    by reflexivity.
  assert (IC := rom_clear_DU m MI UR). assert (RO := rom6u_of_clear m IC).
  assert (RET : OH.ret_ok ra) by (apply OH.ret_ok_even; exact RA2).
  set (ds' := set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall [] cap z))) in *.
  set (regs := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
  destruct (DR (OP.mkFP F fc) m S p (zp_of inp outp resv) ds' flush ra (bv_unsigned sp) regs ZH IC DP IN0 RET ZR RO HS
              ltac:(rewrite PS; reflexivity) eq_refl ltac:(unfold SymEx2Expr.zw; rewrite Z_to_bv_bv_unsigned; reflexivity)
              eq_refl)
    as (R & m' & RUN & ZR' & R10 & R2 & KEEP & AG & ROD & ROM' & GR & LZK & R1).
  set (X := fst (Deflate.deflate_core ds' flush)) in *.
  assert (NOUT : Z.of_nat (length (cs_out_rev (ds_strm X))) <= cap).
  { pose proof LZK as LZ0. destruct LZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & K1 & K2 & _).
    assert (E : Z.of_nat (length (cs_out_rev (ds_strm ds'))) + cs_avail_out (ds_strm ds') = cap) by reflexivity.
    rewrite E in K1. clear - K1 K2. lia. }
  eapply (evt_of_msteps_mkR psegsUS _ regs F _ _ fc m m' (seg_rom psegsUS) R); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_lz_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = SymEx2Expr.zw (snd (Deflate.deflate_core ds' flush))) in R10. subst y1 y10.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', resv.
  split; [rewrite (ret_pc_w ra RA2); reflexivity|].
  split.
  {  
    intros x Hx. apply AG. intros Hin.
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
  assert (WM : wmono psegsUS m m') by (exact (mem_grows_wmono psegsUS m m' GR)).
  split; [exact WM|].
  split.
  {  
    apply (mem_inv_agree _ m m' MI AG). intros x Hin.
    assert (Hin' : MemRel.in_franges (DeflBlkApi6_free.ZRF Defl6uApi.DEFL_K6u S (bv_unsigned sp) p (zp_of inp outp resv) ds') x).
    { unfold DeflBlkApi6_free.ZRFo in Hin. unfold DeflBlkApi6_free.ZRF. cbn [MemRel.in_franges] in Hin |- *.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        [ left; exact H | do 1 right; left; exact H | do 2 right; left; exact H | do 3 right; left; exact H
        | do 4 right; left; exact H | do 5 right; left; exact H | do 6 right; left; exact H | do 7 right; left ].
      assert (E : Z.of_nat (length (cs_out_rev (ds_strm ds'))) + cs_avail_out (ds_strm ds') = cap) by reflexivity.
      rewrite E. unfold zp_of in H |- *. cbn [zp_out] in H |- *. clear - H NOUT. lia. }
    destruct (Z_lt_le_dec x AddrUS.img_lo) as [L1|L1]; [left; exact L1|]. right.
    destruct (Z_lt_le_dec x AddrUS.img_hi) as [L2|L2]; [| lia].
    exfalso. apply (DeflBlkApi6uE.zrh_imgE _ _ _ _ _ _ _ ZH x Hin'). unfold Callee6u.IMG6U_LO, Callee6u.IMG6U_HI. lia. }
  split; [exact (ZdBrU.stk_grows m m' lo (bv_unsigned sp) ST GR WM)|].
  split; [exact GR|].
  split; [exact ZR'|].
  split; [exact LZK| exact ROD].
Qed.

End Run.
