(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate ZdDeflRepZcPE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/TFlDfl.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require U2Kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymAux FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Segs6p Callee6p TreesRod6p DeflBlkApi6p Defl6ApipE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.   From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.  
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate RefDeflatePost.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec CatSim StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import RegsFull BridgeKit.
Import ListNotations.
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
Module OS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StoreOk.
Module OH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Hoare.
Module RDP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RDriver_iface.

#[local] Abbreviation mem := (word -> option byte).

 
Definition zmsg_addr (c : Z) : Z := match zmsgP c with Some a => a | None => 0 end.

 
Definition zp_of (inp outp resv : Z) : zs_ptrs :=
  ZSP inp outp AddrPS.f_zcalloc AddrPS.f_zcfree 0 resv zmsg_addr.

 
Lemma rw8_cell : forall (m : mem) a v, rw_cells psegsS m a [C8 (Z_to_bv 64 v)] -> MemRel.cell DPSImg.psegsS m a 8 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C8_cell in H. unfold DPSImg.psegsS.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma rw4_cell : forall (m : mem) a v, rw_cells psegsS m a [C4 (Z_to_bv 64 v)] -> MemRel.cell DPSImg.psegsS m a 4 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C4_cell in H. unfold DPSImg.psegsS.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod_divide; [reflexivity| exists (2 ^ 32); reflexivity].
Qed.

Lemma rw8_cell_w : forall (m : mem) a (x : word), rw_cells psegsS m a [C8 x] -> MemRel.cell DPSImg.psegsS m a 8 (bv_unsigned x).
Proof. intros m a x H. apply CellBridge.rw_cells_C8_cell in H. exact H. Qed.

 
Lemma zsl_of_zsrep : forall (m : mem) pv S z (inb : list Z) inp outp cap,
  (zsrep_hz AddrPS.f_zcalloc AddrPS.f_zcfree) m pv S z -> ZdStmt2DP.zs_cursors m pv inp (zlength inb) outp cap ->
  exists resv, MemRel.fields DPSImg.psegsS m pv zsl_layout
                 (zsl_vals (zp_of inp outp resv) S (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros m pv S z inb inp outp cap ZS (CNI & CAI & CNO & CAO).
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma & EMA & CMS) & (ni & ai & no & ao & rs & _ & _ & _ & _ & CRS)
                  & TIR & TOR & ADR & DTR & PV0 & PV8 & PVH).
  exists (bv_unsigned rs).
  unfold zsl_vals, zsl_layout, zp_of. cbn [MemRel.fields cstrm_of_call zc_input zc_avail_out zc_strm
    cs_next_in cs_avail_in cs_total_in cs_out_rev cs_avail_out cs_total_out cs_msg cs_data_type cs_adler
    zp_in zp_out zp_msg zp_zalloc zp_zfree zp_opaque zp_reserved length Z.of_nat].
  rewrite !Z.add_0_r. rewrite ?Z.add_0_r in CNI. unfold zmsg_addr. rewrite EMA.
  repeat split.
  - exact (rw8_cell m _ _ CNI).
  - exact (rw4_cell m _ _ CAI).
  - exact (rw8_cell m _ _ CTI).
  - exact (rw8_cell m _ _ CNO).
  - exact (rw4_cell m _ _ CAO).
  - exact (rw8_cell m _ _ CTO).
  - exact (rw8_cell m _ _ CMS).
  - exact (rw8_cell m _ _ CST).
  - exact (rw8_cell m _ _ CZA).
  - exact (rw8_cell m _ _ CZF).
  - exact (rw8_cell m _ _ COP).
  - exact (rw4_cell m _ _ CDT).
  - exact (rw8_cell m _ _ CAD).
  - exact (rw8_cell_w m _ _ CRS).
Qed.

 
Lemma bytes_at_cells : forall (m : mem) a (l : list Z),
  bytes_at psegsS m a (Stdio.to_bytes l) ->
  MemRel.cells DPSImg.psegsS m a 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0).
Proof.
  intros m a l H i Hi. apply CellBridge.cell_ov. unfold DPSImg.psegsS. unfold zlength in Hi.
  assert (Hk : (Z.to_nat i + 1 <= length (Stdio.to_bytes l))%nat) by (unfold Stdio.to_bytes; rewrite length_map; lia).
  pose proof (bytes_at_ov_read psegsS m a (Stdio.to_bytes l) (Z.to_nat i) 1 H Hk) as R.
  replace (Z_to_bv 64 (a + 1 * i)) with (wa (a + Z.of_nat (Z.to_nat i))) by (unfold wa; f_equal; lia).
  rewrite R. f_equal. unfold Stdio.to_bytes. rewrite skipn_map, firstn_map.
  rewrite (CatExec.skipn_nth l (Z.to_nat i) 0) by lia. reflexivity.
Qed.

Lemma arr_get_of_list : forall l i, 0 <= i < zlength l -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make.
  replace (0 <=? i) with true by (symmetry; apply Z.leb_le; lia).
  replace (i <? 0 + zlength l) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (i <? zlength l) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite Z.sub_0_r. reflexivity.
Qed.

Lemma zsl_input_call : forall (m : mem) (inb : list Z) cap z inp outp resv,
  bytes_at psegsS m inp (Stdio.to_bytes inb) ->
  zsl_input DPSImg.psegsS m (zp_of inp outp resv) (cstrm_of_call (mkZCall inb cap z)).
Proof.
  intros m inb cap z inp outp resv H. unfold zsl_input, zp_of. cbn [zp_in cstrm_of_call cs_input zc_input].
  rewrite arr_len_of_list. intros i Hi. rewrite arr_get_of_list by exact Hi.
  exact (bytes_at_cells m inp inb H i Hi).
Qed.

 
Lemma zsl_outA_call : forall (m : mem) zp zc, DeflBlkApi6p.zsl_outA m zp (cstrm_of_call zc).
Proof. intros m zp zc. unfold DeflBlkApi6p.zsl_outA. cbn [cstrm_of_call cs_out_rev length Z.of_nat]. intros j Hj. lia. Qed.



Lemma zr6p_of_srep_at : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap,
  (ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds S p gh ->
  ZdStmt2DP.zs_cursors m pv inp (zlength inb) outp cap ->
  bytes_at psegsS m inp (Stdio.to_bytes inb) ->
  exists resv, DeflBlkApi6p.ZR6p m S p (zp_of inp outp resv)
                 (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap SA CUR BI.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & _).
  destruct (zsl_of_zsrep m pv S z inb inp outp cap ZS CUR) as (resv & ZF).
  exists resv. unfold DeflBlkApi6p.ZR6p.
  split; [exact SC|]. split; [exact AR|]. split; [exact TL|].
  split; [exact WA|]. split; [exact PA|]. split; [exact HD|]. split; [exact BA|].
  split; [| split; [apply zsl_input_call; exact BI | apply zsl_outA_call]].
  unfold zsl_scalars. rewrite DeflateSetters.strm_set_strm, PS. exact ZF.
Qed.

 
Lemma mapped_of_wr_at : forall (m : mem) a n, wr_at psegsS m a n -> (a + n <= AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
  MemRel.mapped m a n.
Proof.
  intros m a n (Ha & Hn & H) Hout x Hx.
  pose proof (H (bv_unsigned x - a) ltac:(lia)) as W.
  replace (a + (bv_unsigned x - a)) with (bv_unsigned x) in W by lia.
  unfold wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.

Lemma mapped_of_stk : forall (m : mem) lo hi a n, stk psegsS m lo hi -> lo <= a -> a + n <= hi -> AddrPS.img_hi <= lo ->
  MemRel.mapped m a n.
Proof.
  intros m lo hi a n (H0 & H1 & H) Ha Hn Hlo x Hx.
  destruct (H (bv_unsigned x) ltac:(lia)) as [W _].
  unfold wa in W. rewrite Z_to_bv_bv_unsigned in W. rewrite ref_wview_overlay in W by lia. exact W.
Qed.



Lemma rom_clear_DP : forall (m : mem), mem_inv psegsS m -> ArmStmtS.prelro_cells0 m ->
  RomRead.rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1.
Proof.
  intros m MI UR x Hx. rewrite <- (Z_to_bv_bv_unsigned x).
  destruct (Z_lt_le_dec (bv_unsigned x) AddrPS.seg2_lo) as [E|E].
  - apply (U2Kit.pristine_of_mem_inv m MI). lia.
  - unfold ArmStmtS.prelro_cells0, RDP.PRELRO_LO, RDP.PRELRO_HI in UR. apply UR. lia.
Qed.

Lemma rod6p_of_clear : forall (m : mem), RomRead.rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1 -> DeflBlkApi6p.rod6p m.
Proof.
  intros m IC. unfold DeflBlkApi6p.rod6p, TreesRod6p.trees_rod_clear6p, TreesRod.trees_rod_clear, DeflBlkApi6p.got6p_clear.
  cbn [TreesRod.tr_lo TreesRod.tr_hi TreesRod.tr_sdesc TreesRod6p.R6p].
  unfold RomRead.rom_clear in *. repeat split; intros x Hx; apply IC; lia.
Qed.

 
Lemma grant_in_blk : forall L ids b ptr n, In b ids -> (grant_at_hz 0) L b ptr n ->
  exists lo' hi', In (lo', hi') (ZdStmt2DP.blk_ivls L ids) /\ lo' <= ptr /\ ptr + n <= hi'
    /\ (forall a, ptr <= a < ptr + n -> LibRepP.fp_blks L ids a).
Proof.
  intros L ids b ptr n Hb (blk & Eb & Ep & En). idtac.
  exists (blk_addr blk), (blk_addr blk + blk_size blk). split; [| split; [lia| split; [exact En|]]].
  - unfold ZdStmt2DP.blk_ivls. apply in_flat_map. exists b. split; [exact Hb|]. rewrite Eb. left. reflexivity.
  - intros a Ha. exists b, blk. split; [exact Hb|]. split; [exact Eb|]. lia.
Qed.

Lemma def_blks_in : forall ds bw bp bh bb, ds_window_blk ds = Some bw -> ds_prev_blk ds = Some bp ->
  ds_head_blk ds = Some bh -> ds_pending_buf_blk ds = Some bb ->
  LibInvD.def_blks ds = [ds_self_blk ds; bw; bp; bh; bb].
Proof. intros ds bw bp bh bb E1 E2 E3 E4. unfold LibInvD.def_blks. rewrite E1, E2, E3, E4. reflexivity. Qed.

 
Lemma apart_pw1 : forall a n b k, 0 < n -> 0 <= k ->
  (forall x, a <= x < a + n -> b <= x < b + Z.max 1 k -> False) -> FillWinMem.apart (a, n) (b, k).
Proof.
  intros a n b k Hn Hk H. unfold FillWinMem.apart. cbn [fst snd].
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.



Lemma apart_below : forall a n b k, 0 < n -> 0 <= k ->
  (forall x, a <= x < a + n -> b - 1 <= x < b + k -> False) -> FillWinMem.apart (a, n) (b, k).
Proof.
  intros a n b k Hn Hk H. unfold FillWinMem.apart. cbn [fst snd].
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a (b - 1))); lia.
Qed.



Lemma apart_below2 : forall a n b k, 0 <= n -> 0 <= k ->
  (forall x, a - 1 <= x < a + n -> b - 1 <= x < b + k -> False) -> FillWinMem.apart (a, n) (b, k).
Proof.
  intros a n b k Hn Hk H. unfold FillWinMem.apart. cbn [fst snd].
  destruct (Z_le_gt_dec (a + n) b) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec (b + k) a) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max a b - 1)); lia.
Qed.

Section Env.
Context {rc : runConstT}.



Lemma zrh6p_of_srep_at : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv,
  (ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegsS m -> ArmStmtS.prelro_cells0 m ->
  stk psegsS m lo (bv_unsigned sp) -> lo + 416 <= bv_unsigned sp -> ATOP <= lo ->
  ZdStmt2DP.stk_apart L pv ds lo sp ->
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
  wr_at psegsS m outp cap -> 0 <= cap ->
  (outp + cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  0 <= inp -> (0 < inp \/ zlength inb = 0) -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
  (forall a, inp - 1 <= a < inp + zlength inb -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  (forall a, outp - 1 <= a < outp + cap ->
     ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> inp + zlength inb < 2^63 -> outp + cap <= 2^63 ->
  DeflBlkApi6p.ZRH6p Defl6ApipE.DEFL_K6p m S (bv_unsigned sp) p (zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG O0 OSP I0 INZ ISP IAP OAP
         SP47 PV47 IN47 OUT47.
  pose proof ATOP_lo as AL.
  pose proof (zlength_nonneg inb) as LEN0.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  clear SC AR TL WA PA HD BA BY RG GZ.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SRg & S47 & WRg & W47 & PRg & P47 & HRg & H47 & BRg & B47 & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  destruct WR as (WRS & WRW & WRP & WRH & WRB & WS). rewrite PS in WS. unfold ZdRepP.dsk_apart in AP.
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB7 : 128 <= ds_lit_bufsize ds) by (rewrite ELB; change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia).
  rewrite LW in GW, WRW, W47, WRg, AP. rewrite LP in GP, WRP, P47, PRg, AP. rewrite LH in GH, WRH, H47, HRg, AP.
  rewrite LB in GB, WRB, B47, BRg, AP.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in GB, WRB, B47, BRg, AP by lia.
  unfold DS6p.ds6p_SIZE in GS, WRS, SRg, S47, AP.
  clear EWS EWM EHS EHM EHSH ELB EWIN LW LP LH LB EPBS WB HB.
  pose proof (def_blks_in ds bw bp bh bb EBW EBP EBH EBB) as EDB.
  unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in SAP. rewrite EDB in SAP, IAP, OAP.
  apply Forall_cons_iff in SAP as [SV SAPb]. cbn [fst snd] in SV. unfold ZdStmtDP.ZSTRM_SIZE in SV.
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
   
  assert (RF : 416 <= s <= 2^63) by (clear - SPL SP47 ST; destruct ST as (? & ? & _); lia).
  assert (RS : 0 < S /\ S + 5968 <= 2^47) by (clear - S0 S47; lia).
  assert (RW : 0 < DSLayout.p_window p /\ DSLayout.p_window p + 2 * ds_w_size ds <= 2^47) by (clear - WRg W47; lia).
  assert (RP : 0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * ds_w_size ds <= 2^47) by (clear - PRg P47; lia).
  assert (RH : 0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * ds_hash_size ds <= 2^47) by (clear - HRg H47; lia).
  assert (RB : 0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= 2^47)
    by (clear - BRg B47; lia).
  assert (RI : inp + zlength inb < 2^63) by (clear - IN47 LEN0; lia).
  assert (LOs : lo + 416 <= s /\ 0x7fff7f800000 <= lo) by (clear - SPL ATL AL; lia).
   
  assert (OS : S + 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= S) by (clear - SRg; lia).
  assert (OW : DSLayout.p_window p + 2 * ds_w_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_window p) by (clear - WRg; lia).
  assert (OP : DSLayout.p_prev p + 2 * ds_w_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_prev p) by (clear - PRg; lia).
  assert (OH : DSLayout.p_head p + 2 * ds_hash_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_head p) by (clear - HRg; lia).
  assert (OB : DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_pending_buf p)
    by (clear - BRg; lia).
  clear SRg WRg PRg HRg BRg S47 W47 P47 H47 B47.
   
  assert (A0S : s - 416 + 416 <= S \/ S + 5968 <= s - 416) by (clear - SS LS HS LOs; lia).
  assert (A0W : s - 416 + 416 <= DSLayout.p_window p \/ DSLayout.p_window p + 2 * ds_w_size ds <= s - 416)
    by (clear - SW LW' HW' LOs; lia).
  assert (A0P : s - 416 + 416 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size ds <= s - 416)
    by (clear - SP' LP' HP' LOs; lia).
  assert (A0H : s - 416 + 416 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size ds <= s - 416)
    by (clear - SH' LH' HH' LOs; lia).
  assert (A0B : s - 416 + 416 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= s - 416)
    by (clear - SB LB' HB' LOs; lia).
  assert (A0V : s - 416 + 416 <= pv \/ pv + 112 <= s - 416) by (clear - SV LOs; lia).
  assert (A0O : s - 416 + 416 <= outp \/ outp + cap <= s - 416) by (clear - OSP LOs; lia).
  assert (A0I : s - 416 + 416 <= inp \/ inp + zlength inb <= s - 416) by (clear - ISP LOs; lia).
   
  assert (FV : forall a, pv <= a < pv + 112 -> LibRepP.fp_strm pv a) by (intros a Ha; unfold LibRepP.fp_strm; cbn; clear - Ha; lia).
  assert (AXO : forall X n, 0 < n -> (forall a, X <= a < X + n -> LibRepP.fp_blks L ids a) -> FillWinMem.apart (X, n) (outp, cap)).
  { intros X n Hn HX. apply apart_below; [exact Hn| exact C0|]. intros x Hx Hy.
    apply (proj1 (proj2 (OAP x Hy))). exact (HX x Hx). }
  assert (AXI : forall X n, 0 < n -> (forall a, X <= a < X + n -> LibRepP.fp_blks L ids a) -> FillWinMem.apart (X, n) (inp, zlength inb)).
  { intros X n Hn HX. apply apart_below; [exact Hn| exact LEN0|]. intros x Hx Hy.
    apply (proj2 (IAP x Hy)). exact (HX x Hx). }
  assert (NW : 0 < 2 * ds_w_size ds) by (clear - WS9; lia).
  assert (NH : 0 < 2 * ds_hash_size ds) by (clear - HS8; lia).
  assert (NB : 0 < ds_lit_bufsize ds * 4) by (clear - LB7; lia).
  assert (ASO := AXO S 5968 eq_refl FS). assert (AWO := AXO _ _ NW FW). assert (APO := AXO _ _ NW FP).
  assert (AHO := AXO _ _ NH FH). assert (ABO := AXO _ _ NB FB).
  assert (ASI := AXI S 5968 eq_refl FS). assert (AWI := AXI _ _ NW FW). assert (API := AXI _ _ NW FP).
  assert (AHI := AXI _ _ NH FH). assert (ABI := AXI _ _ NB FB).
  assert (AVO : FillWinMem.apart (pv, 112) (outp, cap)).
  { apply apart_below; [exact eq_refl| exact C0|]. intros x Hx Hy. apply (proj1 (OAP x Hy)). exact (FV x Hx). }
  assert (AVI : FillWinMem.apart (pv, 112) (inp, zlength inb)).
  { apply apart_below; [exact eq_refl| exact LEN0|]. intros x Hx Hy. apply (proj1 (IAP x Hy)). exact (FV x Hx). }
  assert (AOI : FillWinMem.apart (outp, cap) (inp, zlength inb)).
  { apply apart_below2; [exact C0| exact LEN0|]. intros x Hx Hy. apply (proj2 (proj2 (OAP x Hx))). exact Hy. }
  clear AXO AXI.
   
  assert (MF : MemRel.mapped m (s - 416) 416)
    by (apply (mapped_of_stk m lo s); [exact ST| clear - LOs; lia| clear - LOs; lia| clear - LOs; lia]).
  assert (MS : MemRel.mapped m S 5968) by (exact (mapped_of_wr_at m S 5968 WRS OS)).
  assert (MW : MemRel.mapped m (DSLayout.p_window p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRW OW)).
  assert (MP : MemRel.mapped m (DSLayout.p_prev p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRP OP)).
  assert (MH : MemRel.mapped m (DSLayout.p_head p) (2 * ds_hash_size ds)) by (exact (mapped_of_wr_at m _ _ WRH OH)).
  assert (MB : MemRel.mapped m (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4)) by (exact (mapped_of_wr_at m _ _ WRB OB)).
  assert (MV : MemRel.mapped m pv 112) by (exact (mapped_of_wr_at m pv 112 WS PVI)).
  assert (MO : MemRel.mapped m outp cap) by (exact (mapped_of_wr_at m outp cap WO OIMG)).
  clear WRS WRW WRP WRH WRB WS WO.
  assert (IC := rom_clear_DP m MI UR).
   
  constructor.
  all: try unfold DeflBlkApi6p.zr_regions. all: try unfold DeflBlkApi6p.ZRF. all: try unfold Defl6ApipE.DEFL_K6p.
  all: try unfold DS6p.ds6p_SIZE. all: try unfold zsl_SIZE. all: try unfold zp_of.
  all: cbn [zp_in zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call cs_out_rev
            cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  all: try rewrite arr_len_of_list. all: try rewrite PS.
  -   clear - RF. lia.
  -   repeat constructor; cbn [fst snd]; clear - RF RS RW RP RH RB PV0 PV47 O0 OUT47 I0 RI LEN0 C0; lia.
  -   clear - RI. lia.
  -   clear - RW. lia.
  -   clear - RH H2. apply Z.mod_divide in H2; [|lia]. destruct H2 as [k Hk]. lia.
  -   clear - RP P2. apply Z.mod_divide in P2; [|lia]. destruct P2 as [k Hk]. lia.
  -  
    apply Forall_cons; [exact MF|]. apply Forall_cons; [exact MS|]. apply Forall_cons; [exact MW|].
    apply Forall_cons; [exact MP|]. apply Forall_cons; [exact MH|]. apply Forall_cons; [exact MB|].
    apply Forall_cons; [exact MV|]. apply Forall_cons; [exact MO|]. apply Forall_nil.
  -  
    cbn [FillWinMem.apart_all FillWinMem.apart_from].
    cbn [ZdRepP.all_apart] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *.
    repeat split; unfold FillWinMem.apart; cbn [fst snd]; first [assumption | apply or_comm; assumption].
  -   exact (rod6p_of_clear m IC).
  -  
    intros x Hx Hi. unfold Callee6p.IMG6P_LO, Callee6p.IMG6P_HI in Hi. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [ clear - Hx Hi LOs | clear - Hx Hi OS | clear - Hx Hi OW | clear - Hx Hi OP | clear - Hx Hi OH | clear - Hx Hi OB
      | clear - Hx Hi PVI | clear - Hx Hi OIMG ]; lia.
  -   exact O0.
Qed.



Lemma zrh6pE_of_srep_at : forall (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap lo (sp : word) resv,
  (ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegsS m -> ArmStmtS.prelro_cells0 m ->
  stk psegsS m lo (bv_unsigned sp) -> lo + 416 <= bv_unsigned sp -> ATOP <= lo ->
  ZdStmt2DP.stk_apart L pv ds lo sp ->
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
  wr_at psegsS m outp cap -> 0 <= cap ->
  (outp + cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  zlength inb = 0 -> 0 <= inp < 2 ^ 64 ->
  (forall a, outp - 1 <= a < outp + cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> outp + cap <= 2^63 ->
  DeflBlkApi6pE.ZRH6pE Defl6ApipE.DEFL_K6p m S (bv_unsigned sp) p (zp_of inp outp resv)
    (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros m L HA pv z ds S p gh inb inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG O0 OSP INB0 INR OAP
         SP47 PV47 OUT47.
  split; [| split].
  2: { cbn [ds_strm set_strm set_gzhead cstrm_of_call cs_input zc_input]. rewrite arr_len_of_list. exact INB0. }
  2: { unfold zp_of. cbn [zp_in]. exact INR. }
  change (DeflBlkApi6pE.zin0 (zp_of inp outp resv)) with (zp_of 0 outp resv).
  pose proof ATOP_lo as AL.
  pose proof (zlength_nonneg inb) as LEN0.
  destruct SA as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & BA & BL & WR & AP & DI).
  clear SC AR TL WA PA HD BA BY RG GZ.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & _).
  destruct DZ as (WB & HB & EWS & EWM & EHS & EHM & EHSH & ELB & EWIN & LW & LP & LH & LB & EPBS).
  destruct DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P2 & H2 & SRg & S47 & WRg & W47 & PRg & P47 & HRg & H47 & BRg & B47 & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  destruct WR as (WRS & WRW & WRP & WRH & WRB & WS). rewrite PS in WS. unfold ZdRepP.dsk_apart in AP.
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB7 : 128 <= ds_lit_bufsize ds) by (rewrite ELB; change 128 with (2 ^ 7); apply Z.pow_le_mono_r; lia).
  rewrite LW in GW, WRW, W47, WRg, AP. rewrite LP in GP, WRP, P47, PRg, AP. rewrite LH in GH, WRH, H47, HRg, AP.
  rewrite LB in GB, WRB, B47, BRg, AP.
  replace (4 * ds_lit_bufsize ds) with (ds_lit_bufsize ds * 4) in GB, WRB, B47, BRg, AP by lia.
  unfold DS6p.ds6p_SIZE in GS, WRS, SRg, S47, AP.
  clear EWS EWM EHS EHM EHSH ELB EWIN LW LP LH LB EPBS WB HB.
  pose proof (def_blks_in ds bw bp bh bb EBW EBP EBH EBB) as EDB.
  unfold ZdStmt2DP.stk_apart, ZdStmt2DP.strm_ivls in SAP. rewrite EDB in SAP, OAP.
  apply Forall_cons_iff in SAP as [SV SAPb]. cbn [fst snd] in SV. unfold ZdStmtDP.ZSTRM_SIZE in SV.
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
   
  assert (RF : 416 <= s <= 2^63) by (clear - SPL SP47 ST; destruct ST as (? & ? & _); lia).
  assert (RS : 0 < S /\ S + 5968 <= 2^47) by (clear - S0 S47; lia).
  assert (RW : 0 < DSLayout.p_window p /\ DSLayout.p_window p + 2 * ds_w_size ds <= 2^47) by (clear - WRg W47; lia).
  assert (RP : 0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * ds_w_size ds <= 2^47) by (clear - PRg P47; lia).
  assert (RH : 0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * ds_hash_size ds <= 2^47) by (clear - HRg H47; lia).
  assert (RB : 0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= 2^47)
    by (clear - BRg B47; lia).
  assert (RI : 0 + zlength inb < 2^63) by (clear - INB0; lia).
  assert (LOs : lo + 416 <= s /\ 0x7fff7f800000 <= lo) by (clear - SPL ATL AL; lia).
   
  assert (OS : S + 5968 <= AddrPS.img_lo \/ AddrPS.img_hi <= S) by (clear - SRg; lia).
  assert (OW : DSLayout.p_window p + 2 * ds_w_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_window p) by (clear - WRg; lia).
  assert (OP : DSLayout.p_prev p + 2 * ds_w_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_prev p) by (clear - PRg; lia).
  assert (OH : DSLayout.p_head p + 2 * ds_hash_size ds <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_head p) by (clear - HRg; lia).
  assert (OB : DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= AddrPS.img_lo \/ AddrPS.img_hi <= DSLayout.p_pending_buf p)
    by (clear - BRg; lia).
  clear SRg WRg PRg HRg BRg S47 W47 P47 H47 B47.
   
  assert (A0S : s - 416 + 416 <= S \/ S + 5968 <= s - 416) by (clear - SS LS HS LOs; lia).
  assert (A0W : s - 416 + 416 <= DSLayout.p_window p \/ DSLayout.p_window p + 2 * ds_w_size ds <= s - 416)
    by (clear - SW LW' HW' LOs; lia).
  assert (A0P : s - 416 + 416 <= DSLayout.p_prev p \/ DSLayout.p_prev p + 2 * ds_w_size ds <= s - 416)
    by (clear - SP' LP' HP' LOs; lia).
  assert (A0H : s - 416 + 416 <= DSLayout.p_head p \/ DSLayout.p_head p + 2 * ds_hash_size ds <= s - 416)
    by (clear - SH' LH' HH' LOs; lia).
  assert (A0B : s - 416 + 416 <= DSLayout.p_pending_buf p \/ DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4 <= s - 416)
    by (clear - SB LB' HB' LOs; lia).
  assert (A0V : s - 416 + 416 <= pv \/ pv + 112 <= s - 416) by (clear - SV LOs; lia).
  assert (A0O : s - 416 + 416 <= outp \/ outp + cap <= s - 416) by (clear - OSP LOs; lia).
  assert (A0I : s - 416 + 416 <= 0 \/ 0 + zlength inb <= s - 416) by (clear - INB0 LOs; lia).
   
  assert (FV : forall a, pv <= a < pv + 112 -> LibRepP.fp_strm pv a) by (intros a Ha; unfold LibRepP.fp_strm; cbn; clear - Ha; lia).
  assert (AXO : forall X n, 0 < n -> (forall a, X <= a < X + n -> LibRepP.fp_blks L ids a) -> FillWinMem.apart (X, n) (outp, cap)).
  { intros X n Hn HX. apply apart_below; [exact Hn| exact C0|]. intros x Hx Hy.
    apply (proj2 (OAP x Hy)). exact (HX x Hx). }
   
  assert (AXI : forall X n, 0 <= X -> FillWinMem.apart (X, n) (0, zlength inb)).
  { intros X n H0. unfold FillWinMem.apart. cbn [fst snd]. right. clear - H0 INB0. lia. }
  assert (NW : 0 < 2 * ds_w_size ds) by (clear - WS9; lia).
  assert (NH : 0 < 2 * ds_hash_size ds) by (clear - HS8; lia).
  assert (NB : 0 < ds_lit_bufsize ds * 4) by (clear - LB7; lia).
  assert (ASO := AXO S 5968 eq_refl FS). assert (AWO := AXO _ _ NW FW). assert (APO := AXO _ _ NW FP).
  assert (AHO := AXO _ _ NH FH). assert (ABO := AXO _ _ NB FB).
  assert (ASI := AXI S 5968 ltac:(clear - RS; lia)). assert (AWI := AXI (DSLayout.p_window p) (2 * ds_w_size ds) ltac:(clear - RW; lia)).
  assert (API := AXI (DSLayout.p_prev p) (2 * ds_w_size ds) ltac:(clear - RP; lia)).
  assert (AHI := AXI (DSLayout.p_head p) (2 * ds_hash_size ds) ltac:(clear - RH; lia)).
  assert (ABI := AXI (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4) ltac:(clear - RB; lia)).
  assert (AVO : FillWinMem.apart (pv, 112) (outp, cap)).
  { apply apart_below; [exact eq_refl| exact C0|]. intros x Hx Hy. apply (proj1 (OAP x Hy)). exact (FV x Hx). }
  assert (AVI : FillWinMem.apart (pv, 112) (0, zlength inb)) by (unfold FillWinMem.apart; cbn [fst snd]; right; clear - PV0 INB0; lia).
  assert (AOI : FillWinMem.apart (outp, cap) (0, zlength inb)) by (unfold FillWinMem.apart; cbn [fst snd]; right; clear - O0 INB0; lia).
  clear AXO AXI.
   
  assert (MF : MemRel.mapped m (s - 416) 416)
    by (apply (mapped_of_stk m lo s); [exact ST| clear - LOs; lia| clear - LOs; lia| clear - LOs; lia]).
  assert (MS : MemRel.mapped m S 5968) by (exact (mapped_of_wr_at m S 5968 WRS OS)).
  assert (MW : MemRel.mapped m (DSLayout.p_window p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRW OW)).
  assert (MP : MemRel.mapped m (DSLayout.p_prev p) (2 * ds_w_size ds)) by (exact (mapped_of_wr_at m _ _ WRP OP)).
  assert (MH : MemRel.mapped m (DSLayout.p_head p) (2 * ds_hash_size ds)) by (exact (mapped_of_wr_at m _ _ WRH OH)).
  assert (MB : MemRel.mapped m (DSLayout.p_pending_buf p) (ds_lit_bufsize ds * 4)) by (exact (mapped_of_wr_at m _ _ WRB OB)).
  assert (MV : MemRel.mapped m pv 112) by (exact (mapped_of_wr_at m pv 112 WS PVI)).
  assert (MO : MemRel.mapped m outp cap) by (exact (mapped_of_wr_at m outp cap WO OIMG)).
  clear WRS WRW WRP WRH WRB WS WO.
  assert (IC := rom_clear_DP m MI UR).
   
  constructor.
  all: try unfold DeflBlkApi6p.zr_regions. all: try unfold DeflBlkApi6p.ZRF. all: try unfold Defl6ApipE.DEFL_K6p.
  all: try unfold DS6p.ds6p_SIZE. all: try unfold zsl_SIZE. all: try unfold zp_of.
  all: cbn [zp_in zp_out ds_w_size ds_hash_size ds_lit_bufsize ds_strm set_strm set_gzhead cstrm_of_call cs_out_rev
            cs_avail_out cs_input zc_avail_out zc_input length Z.of_nat Z.add].
  all: try rewrite arr_len_of_list. all: try rewrite PS.
  -   clear - RF. lia.
  -   repeat constructor; cbn [fst snd]; clear - RF RS RW RP RH RB PV0 PV47 O0 OUT47 RI LEN0 INB0 C0; lia.
  -   clear - RI. lia.
  -   clear - RW. lia.
  -   clear - RH H2. apply Z.mod_divide in H2; [|lia]. destruct H2 as [k Hk]. lia.
  -   clear - RP P2. apply Z.mod_divide in P2; [|lia]. destruct P2 as [k Hk]. lia.
  -  
    apply Forall_cons; [exact MF|]. apply Forall_cons; [exact MS|]. apply Forall_cons; [exact MW|].
    apply Forall_cons; [exact MP|]. apply Forall_cons; [exact MH|]. apply Forall_cons; [exact MB|].
    apply Forall_cons; [exact MV|]. apply Forall_cons; [exact MO|]. apply Forall_nil.
  -  
    cbn [FillWinMem.apart_all FillWinMem.apart_from].
    cbn [ZdRepP.all_apart] in AP. destruct AP as (AV & AS & AW & AP' & AH & _).
    repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
    cbn [fst snd] in *.
    repeat split; unfold FillWinMem.apart; cbn [fst snd]; first [assumption | apply or_comm; assumption].
  -   exact (rod6p_of_clear m IC).
  -  
    intros x Hx Hi. unfold Callee6p.IMG6P_LO, Callee6p.IMG6P_HI in Hi. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
      [ clear - Hx Hi LOs | clear - Hx Hi OS | clear - Hx Hi OW | clear - Hx Hi OP | clear - Hx Hi OH | clear - Hx Hi OB
      | clear - Hx Hi PVI | clear - Hx Hi OIMG ]; lia.
  -   exact O0.
Qed.

End Env.



Lemma dptrs_of : forall S p inp outp resv, 0 < S -> 0 < DSLayout.p_strm p -> 0 <= inp ->
  Defl6ApipE.DPTRS S p (zp_of inp outp resv).
Proof. intros S p inp outp resv HS HP HI. unfold zp_of. constructor; cbn [zp_in zp_zalloc zp_zfree]; lia. Qed.




Lemma outside_In : forall W x l h, outside W x -> In (l, h) W -> ~ (l <= x < h).
Proof.
  induction W as [|[l0 h0] W IH]; intros x l h HO HI; [destruct HI|].
  destruct HO as [H0 HO]. destruct HI as [E|HI]; [injection E as <- <-; exact H0| exact (IH x l h HO HI)].
Qed.

Lemma outside_app_inv : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; [split; [exact I| exact H]|].
  destruct H as [H0 H]. destruct (IH W2 x H) as [A B]. split; [split; [exact H0| exact A]| exact B].
Qed.

Lemma outside_fp_blks : forall L ids x, outside (ZdStmt2DP.blk_ivls L ids) x -> ~ LibRepP.fp_blks L ids x.
Proof.
  intros L ids x HO (b & blk & Hb & Eb & Hx). apply (outside_In _ x (blk_addr blk) (blk_addr blk + blk_size blk) HO); [| exact Hx].
  unfold ZdStmt2DP.blk_ivls. apply in_flat_map. exists b. split; [exact Hb|]. rewrite Eb. left. reflexivity.
Qed.

 
Lemma srep_at_fp : forall (m : mem) L HA pv z ds S p gh a, (ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds S p gh ->
  (S <= a < S + 5968) \/ (DSLayout.p_window p <= a < DSLayout.p_window p + 2 * ds_w_size ds)
  \/ (DSLayout.p_prev p <= a < DSLayout.p_prev p + 2 * ds_w_size ds)
  \/ (DSLayout.p_head p <= a < DSLayout.p_head p + 2 * ds_hash_size ds)
  \/ (DSLayout.p_pending_buf p <= a < DSLayout.p_pending_buf p + ds_lit_bufsize ds * 4) ->
  LibRepP.fp_blks L (LibInvD.def_blks ds) a.
Proof.
  intros m L HA pv z ds S p gh a SA Ha.
  destruct SA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _ & _ & _ & _ & _ & BL & _).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH. rewrite LB in GB. unfold DS6p.ds6p_SIZE in GS.
  rewrite (def_blks_in ds bw bp bh bb EBW EBP EBH EBB).
  set (ids := [ds_self_blk ds; bw; bp; bh; bb]).
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - destruct (grant_in_blk L ids _ _ _ (in_eq _ _) GS) as (_ & _ & _ & _ & _ & FB). apply FB. clear - Ha. lia.
  - destruct (grant_in_blk L ids _ _ _ (in_cons _ _ _ (in_eq _ _)) GW) as (_ & _ & _ & _ & _ & FB). apply FB. clear - Ha. lia.
  - destruct (grant_in_blk L ids _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))) GP) as (_ & _ & _ & _ & _ & FB).
    apply FB. clear - Ha. lia.
  - destruct (grant_in_blk L ids _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _)))) GH)
      as (_ & _ & _ & _ & _ & FB). apply FB. clear - Ha. lia.
  - destruct (grant_in_blk L ids _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_cons _ _ _ (in_eq _ _))))) GB)
      as (_ & _ & _ & _ & _ & FB). apply FB. clear - Ha. lia.
Qed.

 
Lemma keep_lz_mkR : forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                           y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word,
  (forall r : reg, SymEx2Tac.reg_in r DeflBlkApi6p.LZ_CLOB = false ->
     OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) r
     = OP.getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) r) ->
  y2 = x2 /\ y3 = x3 /\ y4 = x4 /\ y8 = x8 /\ y9 = x9
  /\ y18 = x18 /\ y19 = x19 /\ y20 = x20 /\ y21 = x21 /\ y22 = x22 /\ y23 = x23 /\ y24 = x24 /\ y25 = x25 /\ y26 = x26 /\ y27 = x27.
Proof.
  intros. repeat split;
  [ exact (H (Z_to_bv 5 2) eq_refl) | exact (H (Z_to_bv 5 3) eq_refl) | exact (H (Z_to_bv 5 4) eq_refl)
  | exact (H (Z_to_bv 5 8) eq_refl) | exact (H (Z_to_bv 5 9) eq_refl)
  | exact (H (Z_to_bv 5 18) eq_refl) | exact (H (Z_to_bv 5 19) eq_refl) | exact (H (Z_to_bv 5 20) eq_refl)
  | exact (H (Z_to_bv 5 21) eq_refl) | exact (H (Z_to_bv 5 22) eq_refl) | exact (H (Z_to_bv 5 23) eq_refl)
  | exact (H (Z_to_bv 5 24) eq_refl) | exact (H (Z_to_bv 5 25) eq_refl) | exact (H (Z_to_bv 5 26) eq_refl)
  | exact (H (Z_to_bv 5 27) eq_refl) ].
Qed.

Lemma ret_pc_w : forall ra : word, bv_unsigned ra mod 2 = 0 -> ret_pc ra = ra.
Proof.
  intros ra H. pose proof (bv_unsigned_in_range _ ra) as RR. unfold bv_modulus in RR. change (Z.of_N 64) with 64 in RR.
  rewrite <- (Z_to_bv_bv_unsigned ra). apply ret_pc_even; [exact RR| exact H].
Qed.

 
Lemma mem_inv_agree : forall F (m m' : mem), mem_inv psegsS m -> MemRel.agree_out F m m' ->
  (forall x, MemRel.in_franges F x -> x < AddrPS.img_lo \/ AddrPS.seg2_lo <= x) -> mem_inv psegsS m'.
Proof.
  intros F m m' MI AG HF a b Hab. rewrite p_ro_addr.
  destruct ((AddrPS.img_lo <=? bv_unsigned a) && (bv_unsigned a <? AddrPS.seg2_lo))%bool eqn:E; [|reflexivity].
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  assert (NF : ~ MemRel.in_franges F (bv_unsigned a)) by (intros H; destruct (HF _ H); lia).
  rewrite (AG a NF) in Hab. pose proof (MI a b Hab) as X. rewrite p_ro_addr in X.
  rewrite <- X. symmetry. apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

 
Lemma stk_grows : forall (m m' : mem) lo hi, stk psegsS m lo hi -> OS.mem_grows m m' -> wmono psegsS m m' -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) G WM. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [W (b & Hb)]. split; [exact (WM _ W)|].
  unfold mrd in *. destruct (m' (wa a)) as [b'|] eqn:E'; [exists b'; reflexivity|].
  destruct (m (wa a)) as [b0|] eqn:E; [exfalso; apply (G (wa a)); [rewrite E; discriminate | exact E'] | exists b; exact Hb].
Qed.

Section Run.
Context {rc : runConstT}.
Variable SAFE : deflate_state -> Z -> Prop.
 
Variable ROM : mem -> Prop.
Hypothesis ROMC : forall m : mem, RomRead.rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1 -> ROM m.
Hypothesis DR : forall fx : OP.FPState, @Defl6ApipE.deflate_run6p fx ROM SAFE.



Lemma deflate_evt : forall (F : bvmap 5 word) (fc : bv 32) (m : mem) L HA pv z ds S p gh (inb : list Z) inp outp cap
    (junk : list byte) lo flush
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  (ZdRepP.srep_at_hz AddrPS.f_zcalloc AddrPS.f_zcfree 0) m L HA pv z ds S p gh ->
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 416 <= bv_unsigned sp -> bv_unsigned ra mod 2 = 0 ->
  ZdStmt2DP.stk_apart L pv ds lo sp -> ArmStmtS.prelro_cells0 m -> ATOP <= lo ->
  (pv + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
  ZdStmt2DP.zs_cursors m pv inp (zlength inb) outp cap ->
  bytes_at psegsS m inp (Stdio.to_bytes inb) ->
  rw_cells psegsS m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  (outp + cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + cap <= lo) ->
  zlength inb = 0 -> 0 <= inp < 2 ^ 64 ->
  (forall a, outp - 1 <= a < outp + cap -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks ds) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 -> outp + cap <= 2^63 ->
  SAFE (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush ->
  evt psegsS
    (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (resv : Z),
       ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1
                     (Z_to_bv 64 (snd (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)))
                     a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                F (ret_pc ra) fc None m' (seg_rom psegsS)
       /\ munch (ZdStmt2DP.strm_ivls L pv ds ++ [(outp, outp + cap)] ++ [(lo, bv_unsigned sp)]) m m'
       /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ OS.mem_grows m m'
       /\ DeflBlkApi6p.ZR6p m' S p (zp_of inp outp resv)
            (fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush))
       /\ DeflBlkApi6p.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))
            (fst (Deflate.deflate_core (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush))
       /\ DeflBlkApi6p.rod6p m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ZdStmt2DP.P_DEFLATE) fc None m (seg_rom psegsS)).
Proof.
  intros F fc m L HA pv z ds S p gh inb inp outp cap junk lo flush ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 SA MI ST SPL RA2 SAP UR ATL PVI CUR BI OUT C0 OIMG O0 OSP INB0 INR OAP
         SP47 PV47 OUT47 HS.
  destruct (zr6p_of_srep_at m L HA pv z ds S p gh inb inp outp cap SA CUR BI) as (resv & ZR).
  assert (WO : wr_at psegsS m outp cap).
  { eapply rw_cells_wr_at; [exact OUT|]. cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by (clear - C0; lia).
    apply Z.le_refl. }
  pose proof (zrh6pE_of_srep_at m L HA pv z ds S p gh inb inp outp cap lo sp resv SA MI UR ST SPL ATL SAP PVI WO C0 OIMG
                O0 OSP INB0 INR OAP SP47 PV47 OUT47) as ZH.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & S0 & _).
  assert (PV0 : 0 < pv) by (destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & _); exact P0).
  assert (DP : Defl6ApipE.DPTRS S p (DeflBlkApi6pE.zin0 (zp_of inp outp resv))).
  { change (DeflBlkApi6pE.zin0 (zp_of inp outp resv)) with (zp_of 0 outp resv).
    apply dptrs_of; [exact S0| rewrite PS; exact PV0| clear; lia]. }
  assert (IN0 : 0 < zp_in (zp_of inp outp resv) \/ cs_avail_in (ds_strm (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z)))) = 0)
    by (right; exact INB0).
  assert (IC := rom_clear_DP m MI UR). assert (RO := ROMC m IC).
  assert (RET : OH.ret_ok ra) by (apply OH.ret_ok_even; exact RA2).
  set (ds' := set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) in *.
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
  eapply (evt_of_msteps_mkR psegsS _ regs F _ _ fc m m' (seg_rom psegsS) R); [apply rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 ER.
  subst R. unfold regs in KEEP. apply keep_lz_mkR in KEEP.
  destruct KEEP as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
  change (y1 = ra) in R1. change (y10 = SymEx2Expr.zw (snd (Deflate.deflate_core ds' flush))) in R10. subst y1 y10.
  exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, m', resv.
  split; [rewrite (ret_pc_w ra RA2); reflexivity|].
  split.
  {  
    intros x Hx. apply AG. intros Hin.
    unfold DeflBlkApi6p.ZRFo, Defl6ApipE.DEFL_K6p, DS6p.ds6p_SIZE, zsl_SIZE, zp_of in Hin. unfold ds' in Hin.
    cbn [MemRel.in_franges zp_out ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in Hin. rewrite PS in Hin.
    unfold ZdStmt2DP.strm_ivls in Hx. apply outside_app_inv in Hx as [Hx1 Hx2].
    cbn [outside app] in Hx1, Hx2. destruct Hx1 as [HV HB]. destruct Hx2 as (HO & HL & _).
    unfold ZdStmtDP.ZSTRM_SIZE in HV.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
    - apply HL. destruct ST as (ST0 & _). clear - H SPL ST0. lia.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; right; left. exact H.
    - apply (outside_fp_blks _ _ _ HB). apply (srep_at_fp m L HA pv z ds S p gh _ SA). right; right; right; right. exact H.
    - apply HV. exact H.
    - apply HO. clear - H NOUT. lia. }
  assert (WM : wmono psegsS m m') by (exact (mem_grows_wmono psegsS m m' GR)).
  split; [exact WM|].
  split.
  {  
    apply (mem_inv_agree _ m m' MI AG). intros x Hin.
    assert (Hin' : MemRel.in_franges (DeflBlkApi6p.ZRF Defl6ApipE.DEFL_K6p S (bv_unsigned sp) p (zp_of inp outp resv) ds') x).
    { unfold DeflBlkApi6p.ZRFo in Hin. unfold DeflBlkApi6p.ZRF. cbn [MemRel.in_franges] in Hin |- *.
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
        [ left; exact H | do 1 right; left; exact H | do 2 right; left; exact H | do 3 right; left; exact H
        | do 4 right; left; exact H | do 5 right; left; exact H | do 6 right; left; exact H | do 7 right; left ].
      assert (E : Z.of_nat (length (cs_out_rev (ds_strm ds'))) + cs_avail_out (ds_strm ds') = cap) by reflexivity.
      rewrite E. unfold zp_of in H |- *. cbn [zp_out] in H |- *. clear - H NOUT. lia. }
    destruct (Z_lt_le_dec x AddrPS.img_lo) as [L1|L1]; [left; exact L1|]. right.
    destruct (Z_lt_le_dec x AddrPS.img_hi) as [L2|L2]; [| lia].
    exfalso. apply (DeflBlkApi6p.zrh_img _ _ _ _ _ _ _ (DeflBlkApi6pE.ZRH6pE_L _ _ _ _ _ _ _ ZH) x);
      [rewrite DeflBlkApi6pE.ZRF_zin0; exact Hin'|]. unfold Callee6p.IMG6P_LO, Callee6p.IMG6P_HI. lia. }
  split; [exact (stk_grows m m' lo (bv_unsigned sp) ST GR WM)|].
  split; [exact GR|].
  split; [exact ZR'|].
  split; [exact LZK| exact ROD].
Qed.

End Run.



Lemma rw8_of_cell : forall (m m' : mem) a v (x : word), rw_cells psegsS m a [C8 x] -> wmono psegsS m m' ->
  MemRel.cell DPSImg.psegsS m' a 8 v -> rw_cells psegsS m' a [C8 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegsS m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

Lemma rw4_of_cell : forall (m m' : mem) a v (x : word), rw_cells psegsS m a [C4 x] -> wmono psegsS m m' ->
  MemRel.cell DPSImg.psegsS m' a 4 v -> rw_cells psegsS m' a [C4 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegsS m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.

Lemma cursors_after : forall (m m' : mem) pv inp n outp cap S resv st,
  ZdStmt2DP.zs_cursors m pv inp n outp cap -> wmono psegsS m m' ->
  zsl_scalars DPSImg.psegsS m' pv (zp_of inp outp resv) S st ->
  ZdStmt2DP.zs_cursors m' pv (inp + cs_next_in st) (cs_avail_in st)
                       (outp + Z.of_nat (length (cs_out_rev st))) (cs_avail_out st).
Proof.
  intros m m' pv inp n outp cap S resv st (C1 & C2 & C3 & C4) WM ZS.
  pose proof (zsl_next_in _ m' pv _ S st ZS) as F1. pose proof (zsl_avail_in _ m' pv _ S st ZS) as F2.
  pose proof (zsl_next_out _ m' pv _ S st ZS) as F3. pose proof (zsl_avail_out _ m' pv _ S st ZS) as F4.
  unfold zp_of in F1, F3. cbn [zp_in zp_out] in F1, F3.
  split; [exact (rw8_of_cell m m' _ _ _ C1 WM F1)|].
  split; [exact (rw4_of_cell m m' _ _ _ C2 WM F2)|].
  split; [exact (rw8_of_cell m m' _ _ _ C3 WM F3)| exact (rw4_of_cell m m' _ _ _ C4 WM F4)].
Qed.

 
Lemma bytes_at_of_cells1 : forall (m : mem) a (l : list Z), 0 <= a -> a + zlength l <= 2^64 ->
  MemRel.cells DPSImg.psegsS m a 1 1 (zlength l) (fun i => nth (Z.to_nat i) l 0) ->
  bytes_at psegsS m a (Stdio.to_bytes l).
Proof.
  intros m a l Ha Hl H. unfold zlength in Hl. split; [exact Ha|].
  split; [unfold Stdio.to_bytes; rewrite length_map; exact Hl|].
  intros i Hi. unfold Stdio.to_bytes in *. rewrite length_map in Hi.
  specialize (H (Z.of_nat i) ltac:(unfold zlength; lia)). cbv beta in H. rewrite Nat2Z.id in H.
  apply CellBridge.cell_ov in H.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.ov_rdn, rdn_unfold in H.
  replace (Z_to_bv 64 (a + 1 * Z.of_nat i)) with (wa (a + Z.of_nat i)) in H by (unfold wa; f_equal; lia).
  rewrite nth_error_map, (nth_error_nth' l 0) by lia. cbn [option_map].
  destruct (mrd psegsS m (wa (a + Z.of_nat i))) as [b|]; [| discriminate H].
  cbn in H. injection H as E. rewrite E. reflexivity.
Qed.

 
Lemma bytes_at_mapped : forall (n : nat) (m : mem) a, 0 <= a -> a + Z.of_nat n <= 2^64 -> MemRel.mapped m a (Z.of_nat n) ->
  exists bs, length bs = n /\ bytes_at psegsS m a bs.
Proof.
  induction n as [|n IH]; intros m a Ha Hn Hm.
  - exists []. split; [reflexivity|]. split; [exact Ha|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (m (wa a)) as [b|] eqn:Eb.
    2:{ exfalso. apply (Hm (wa a)); [rewrite wa_unsigned by lia; lia | exact Eb]. }
    destruct (IH m (a + 1) ltac:(lia) ltac:(lia) ltac:(intros x Hx; apply Hm; lia)) as (bs & L & (_ & _ & B)).
    exists (b :: bs). split; [cbn; rewrite L; reflexivity|].
    split; [exact Ha|]. split; [cbn [length]; lia|].
    intros [|i] Hi.
    + cbn [nth_error]. rewrite Z.add_0_r. unfold mrd. rewrite Eb. reflexivity.
    + cbn [nth_error]. cbn [length] in Hi. rewrite <- (B i) by lia. f_equal. f_equal. lia.
Qed.

 
Lemma out_after : forall (m m' : mem) outp cap junk inp resv st,
  rw_cells psegsS m outp [CB (Z.to_nat cap) junk] -> wmono psegsS m m' -> 0 <= cap ->
  (outp + cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) ->
  DeflBlkApi6p.zsl_outA m' (zp_of inp outp resv) st -> Z.of_nat (length (cs_out_rev st)) <= cap ->
  exists junk', rw_cells psegsS m' outp [CB (length (cs_output st)) (Stdio.to_bytes (cs_output st));
                                        CB (Z.to_nat (cap - zlength (cs_output st))) junk'].
Proof.
  intros m m' outp cap junk inp resv st [_ W] WM C0 OI OA NO.
  cbn [cells_size csize] in W. rewrite Nat.add_0_r, Z2Nat.id in W by lia.
  pose proof (wr_at_transport psegsS m m' outp cap W WM) as W'.
  pose proof (mapped_of_wr_at m' outp cap W' OI) as MP.
  pose proof W' as (Wa & Wb & _).
  pose proof (RefDeflatePost.zlength_cs_output st) as LO. unfold zlength at 2 in LO.
  set (out := cs_output st) in *.
  assert (BO : bytes_at psegsS m' outp (Stdio.to_bytes out)).
  { apply bytes_at_of_cells1; [exact Wa| clear - LO NO Wb; lia|].
    unfold DeflBlkApi6p.zsl_outA in OA. unfold zp_of in OA. cbn [zp_out] in OA. rewrite LO. exact OA. }
  destruct (bytes_at_mapped (Z.to_nat (cap - zlength out)) m' (outp + zlength out))
    as (bs & L & BJ).
  { pose proof (zlength_nonneg out). clear - LO NO Wa. lia. }
  { rewrite Z2Nat.id by (clear - LO NO; lia). clear - Wb. lia. }
  { rewrite Z2Nat.id by (clear - LO NO; lia). apply (MemRel.mapped_sub m' outp cap); [exact MP| | ]; clear - LO NO Wa; lia. }
  exists bs. split.
  - split; [cbn [cells_wf cell_wf]; split; [unfold Stdio.to_bytes; apply length_map| split; [exact L| exact I]]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. apply bytes_at_app. split; [exact BO|].
    unfold Stdio.to_bytes. rewrite length_map. fold (zlength out). exact BJ.
  - cbn [cells_size csize]. rewrite Nat.add_0_r.
    replace (Z.of_nat (length out + Z.to_nat (cap - zlength out))) with cap by (unfold zlength in *; clear - LO NO; lia).
    exact W'.
Qed.
