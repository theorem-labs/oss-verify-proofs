(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_iface.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateIeq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import IS6 IRep6 FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS U2Kit RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require ExSmallIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflRod6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Image Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require StoreOk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInitCellU.    
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma zil_rw8 : forall (m : word -> option byte) a v, rw_cells psegsUS m a [C8 (Z_to_bv 64 v)] -> MemRel.cell Segs6u.s6u_segs m a 8 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C8_cell in H. unfold Segs6u.s6u_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma zil_rw4 : forall (m : word -> option byte) a v, rw_cells psegsUS m a [C4 (Z_to_bv 64 v)] -> MemRel.cell Segs6u.s6u_segs m a 4 v.
Proof.
  intros m a v H. apply CellBridge.rw_cells_C4_cell in H. unfold Segs6u.s6u_segs.
  eapply SymAux.cell_mod; [exact H|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod_divide; [reflexivity| exists (2 ^ 32); reflexivity].
Qed.



Lemma du_izs : forall za zf m pv S z inp ai outp ao,
  ZRepU.zsrep_hz za zf m pv S z -> ZiStmt2DU.zi_cursors m pv inp ai outp ao ->
  rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
  izs_cells FL_MSGA m pv inp ai outp ao z S za zf.
Proof.
  intros za zf m pv S z inp ai outp ao ZS (CNI & CAI & CNO & CAO) CMS.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & _ & _).
  unfold izs_cells, ExSmallIface.cell8, ExSmallIface.cell4.
  rewrite Z.add_0_r in CNI.    
  repeat split.
  - exact (zil_rw8 m _ _ CNI).
  - exact (zil_rw4 m _ _ CAI).
  - exact (zil_rw8 m _ _ CTI).
  - exact (zil_rw8 m _ _ CNO).
  - exact (zil_rw4 m _ _ CAO).
  - exact (zil_rw8 m _ _ CTO).
  - exact (zil_rw8 m _ _ CMS).
  - exact (zil_rw8 m _ _ CST).
  - exact (zil_rw8 m _ _ CZA).
  - exact (zil_rw8 m _ _ CZF).
  - exact (zil_rw8 m _ _ COP).
  - exact (zil_rw8 m _ _ CAD).
Qed.

 
Lemma du_fl_irep : forall hk m L HA pv z s,
  ZiRepU.srep_inf_x_h hk m L HA pv z s -> is_head s = 0 ->
  exists S W, FL_IREP m (IP pv S W) s /\ 0 < S /\ S mod 8 = 0.
Proof.
  intros hk m L HA pv z s (S & W & h & ZS & GA & SC & AR & WC & RG & BK & WR & AP & IV) H0.
  unfold ZRepU.gzh_addr in GA. rewrite H0 in GA. cbn in GA. subst h.
  assert (E : iset_head s 0 = s) by (destruct s; cbn in H0 |- *; subst; reflexivity).
  rewrite E in SC.
  destruct AR as (AL & AW & AC). unfold is6_lensA, is6_workA, is6_codesA in AL, AW, AC.
  unfold ZiRepU.isk_inv in IV. destruct IV as (S8 & (S0 & SI) & S47 & WB & WI & _).
  unfold ZiRepU.isk_ranges in RG. destruct RG as (Mr & _).
  exists S, W. split; [| split; [exact S0 | exact S8]].
  unfold FL_IREP, ISREP6, IRANGES. cbn [ip_p ip_strm ip_w].
  split; [| split; [exact Mr |]].
  - split; [exact SC|]. split; [exact AL|]. split; [exact AW|]. split; [exact AC|].
    split; [exact WC|]. split; [exact WB|]. intros HW. exact (proj1 (proj2 (WI HW))).
  - unfold FL_ISTATE_N, FL_WIN_N. unfold ZiRepU.IS_SIZE in *. change ISLayout.isl_SIZE with 7176 in *.
    destruct (Z.eq_dec W 0) as [W0|W0]; [subst W; repeat split; lia|].
    destruct (WI W0) as (_ & _ & (Wp & _) & W47). repeat split; lia.
Qed.
 
Lemma du_store_ok : forall m a n, wr_at psegsUS m a n -> 0 <= n -> store_ok Segs6u.s6u_segs m (Z_to_bv 64 a) (Z.to_nat n) = true.
Proof.
  intros m a n H Hn. unfold Segs6u.s6u_segs.
  pose proof (Mem.wr_at_store_ok psegsUS m a n 0 (Z.to_nat n) H ltac:(lia) ltac:(lia)) as R.
  rewrite Z.add_0_r in R. exact R.
Qed.

 
Lemma du_sok_out : forall m outp cap (junk : list byte), rw_cells psegsUS m outp [CB (Z.to_nat cap) junk] -> 0 <= cap ->
  store_ok Segs6u.s6u_segs m (Z_to_bv 64 outp) (Z.to_nat cap) = true.
Proof.
  intros m outp cap junk H Hc. apply du_store_ok; [| exact Hc].
  apply (SysStep.rw_cells_wr_at psegsUS m outp _ cap H). cbn [cells_size]. rewrite ?Nat.add_0_r, Z2Nat.id by exact Hc. lia.
Qed.
Lemma du_sok_frame : forall m lo sp, stk psegsUS m lo sp -> lo + 1024 <= sp ->
  store_ok Segs6u.s6u_segs m (Z_to_bv 64 (sp - FL_FRA)) (Z.to_nat FL_FRA) = true.
Proof.
  intros m lo sp H L. unfold Segs6u.s6u_segs, FL_FRA.
  apply (U2Kit.store_ok_of_stk m lo sp (sp - 1024) (Z.to_nat 1024) H).
  - clear - L. lia.
  - change (Z.of_nat (Z.to_nat 1024)) with 1024. clear - L. lia.
Qed.

Section RC. Context {rc : runConstT}.


Lemma du_blk_okz : forall hdr L b m a n,
  (forall b blk, L b = Some blk -> RMalloc_iface.rblock_range (blk_addr blk) (blk_size blk)) -> hdr mod 16 = 0 -> 0 <= hdr ->
  ZRepU.grant_at_hz hdr L b a n -> 0 <= n -> wr_at psegsUS m a n -> (a + n <= AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
  blk_okz Segs6u.s6u_segs m FL_IMG_TOP ATOP a n.
Proof.
  intros hdr L b m a n HL H16 H0 (blk & LB & EA & AS) N0 WR OI.
  destruct (HL _ _ LB) as (A0 & A16 & S0 & AT & AI).
  unfold blk_okz. split; [subst a; rewrite Z.add_mod by lia; rewrite A16, H16; reflexivity|]. split; [lia|]. split; [lia|].
  split; [unfold FL_IMG_TOP in *; lia | exact (du_store_ok m a n WR N0)].
Qed.

Lemma du_blocks_ok : forall hdr L s m pv S W,
  (forall b blk, L b = Some blk -> RMalloc_iface.rblock_range (blk_addr blk) (blk_size blk)) -> hdr mod 16 = 0 -> 0 <= hdr ->
  ZiRepU.isk_blocks_hz hdr L s S W -> ZiRepU.isk_wr m s S W pv -> ZiRepU.isk_inv s S W ->
  blocks_ok m ATOP (iblocks (IP pv S W) (2 ^ is_wbits s)).
Proof.
  intros hdr L s m pv S W HL H16 H0 (GS & GW) (WS & WW & _) IV.
  unfold ZiRepU.isk_inv, ZiRepU.IS_SIZE in IV. change ISLayout.isl_SIZE with 7176 in *.
  destruct IV as (S8 & (S0 & SI) & S47 & WB & WI & _).
  unfold blocks_ok, iblocks. cbn [ip_p ip_w]. constructor.
  - cbn [fst snd]. unfold FL_ISTATE_N. eapply du_blk_okz; [exact HL | exact H16 | exact H0 | exact GS | lia | exact WS | exact SI].
  - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|]. constructor; [| constructor].
    cbn [fst snd]. destruct (WI W0) as (Wb & WL & (Wp & WOI) & W47). rewrite <- WL.
    destruct (is_window_blk s) as [bw|] eqn:EB; [| exfalso; apply W0; apply WB; reflexivity].
    cbn in GW. eapply du_blk_okz; [exact HL | exact H16 | exact H0 | exact GW | lia | exact (WW W0) | exact WOI].
Qed.


Lemma du_rclient_frame : forall L lo sp a n,
  (forall b, In b L -> blk_addr b + blk_size b <= ATOP) -> ATOP <= lo -> lo + 1024 <= sp -> 0 <= n ->
  RMalloc_iface.rclient_range L sp a n -> (a + n <= AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
  ExSmallIface.apart (sp - FL_FRA) FL_FRA a n.
Proof.
  intros L lo sp a n HL AL LS N0 RC OI. unfold ExSmallIface.apart, FL_FRA.
  destruct RC as [R|[(R1 & R2 & _)|(b & Bin & B0 & B1)]].
  - left. lia.
  - pose proof (@ATOP_lo rc) as AT. unfold ATOP_MIN in AT. right. lia.
  - right. pose proof (HL b Bin). lia.
Qed.
End RC.



Lemma du_rod6 : forall m, mem_inv psegsUS m -> ArmStmtSU.prelro_cells0 m -> InflRod6.rod6_clear m.
Proof.
  intros m MI UR x Hx. unfold InflRod6.ROD6_LO, InflRod6.ROD6_HI in Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x).
  destruct (Z_lt_le_dec (bv_unsigned x) AddrUS.seg2_lo) as [E|E].
  - apply (U2Kit.pristine_of_mem_inv m MI). lia.
  - unfold ArmStmtSU.prelro_cells0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_iface.PRELRO_HI in UR. apply UR. lia.
Qed.

 
Lemma du_holds : forall m a (l : list Z), bytes_at psegsUS m a (Stdio.to_bytes l) -> ExSmallIface.holds Segs6u.s6u_segs m a l.
Proof.
  intros m a l H. unfold ExSmallIface.holds, Segs6u.s6u_segs.
  pose proof (Mem.bytes_at_rdn psegsUS m a (Stdio.to_bytes l) 0 (length (Stdio.to_bytes l)) H ltac:(lia)) as R.
  rewrite Z.add_0_r, skipn_O, firstn_all in R. unfold Stdio.to_bytes in R. rewrite length_map in R. exact R.
Qed.



Lemma zil_of8 : forall (m m' : word -> option byte) a v (x : word), rw_cells psegsUS m a [C8 x] -> wmono psegsUS m m' ->
  MemRel.cell Segs6u.s6u_segs m' a 8 v -> rw_cells psegsUS m' a [C8 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegsUS m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C8; [exact C | exact W0 | lia].
Qed.

Lemma zil_of4 : forall (m m' : word -> option byte) a v (x : word), rw_cells psegsUS m a [C4 x] -> wmono psegsUS m m' ->
  MemRel.cell Segs6u.s6u_segs m' a 4 v -> rw_cells psegsUS m' a [C4 (Z_to_bv 64 v)].
Proof.
  intros m m' a v x [_ W] WM C. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  split; [| exact (wr_at_transport psegsUS m m' a _ W WM)].
  apply CellBridge.cell_ro_cells_C4; [exact C | exact W0 | lia].
Qed.



Lemma zil_any8 : forall (m m' : word -> option byte) a (x : word), rw_cells psegsUS m a [C8 x] ->
  StoreOk.mem_grows m m' -> wmono psegsUS m m' -> exists x' : word, rw_cells psegsUS m' a [C8 x'].
Proof.
  intros m m' a x H MG WM. pose proof H as [_ W]. pose proof W as (W0 & W1 & _). cbn [cells_size csize Nat.add] in W1.
  pose proof (wr_at_transport psegsUS m m' a _ W WM) as W'. cbn [cells_size csize Nat.add] in W'.
  pose proof (rw_cells_read psegsUS m a [C8 x] 0 (C8 x) H eq_refl) as R. rewrite Z.add_0_r in R.
  pose proof (CellBridge.ov_bytes_at psegsUS m (cbytes (C8 x)) a W0 ltac:(cbn [cbytes]; rewrite length_le8; lia) R) as (_ & _ & BY).
  assert (SK : stk psegsUS m' a (a + 8)).
  { split; [exact W0|]. split; [lia|]. intros y Hy.
    split; [destruct W' as (_ & _ & W'i); replace y with (a + (y - a)) by lia; apply W'i; lia|].
    pose proof (BY (Z.to_nat (y - a)) ltac:(cbn [cbytes]; rewrite length_le8; lia)) as By.
    replace (a + Z.of_nat (Z.to_nat (y - a))) with y in By by lia.
    unfold mrd in *. destruct (m (wa y)) as [b|] eqn:Em.
    - destruct (m' (wa y)) as [b'|] eqn:Em'; [exists b'; reflexivity|].
      exfalso. apply (MG (wa y)); [rewrite Em; discriminate| exact Em'].
    - destruct (m' (wa y)) as [b'|]; [exists b'; reflexivity|].
      destruct (nth_error (cbytes (C8 x)) (Z.to_nat (y - a))) as [b0|] eqn:Eb; [exists b0; exact By|].
      exfalso. apply nth_error_None in Eb. cbn [cbytes] in Eb. rewrite length_le8 in Eb. lia. }
  destruct (stk_carve psegsUS m' a (a + 8) 8 SK ltac:(lia)) as (_ & junk & JK).
  replace (a + 8 - Z.of_nat 8) with a in JK by lia.
  pose proof JK as [[WF _] _]. cbn in WF. destruct WF as [LJ _].
  pose proof (rw_cells_read psegsUS m' a [CB 8 junk] 0 (CB 8 junk) JK eq_refl) as RJ. rewrite Z.add_0_r in RJ.
  cbn [cbytes csize] in RJ.
  exists (Z_to_bv 64 (bytes_le_to_Z junk)). split; [| exact W'].
  apply CellBridge.cell_ro_cells_C8; [| exact W0 | lia]. apply CellBridge.cell_ov.
  rewrite <- LJ, ZiInitCellU.le_roundtrip. rewrite LJ. exact RJ.
Qed.



Lemma du_zsrep_exit : forall za zf (m m' : word -> option byte) pv S z z' inp0 ai0 outp0 ao0 inp ai outp ao,
  ZRepU.zsrep_hz za zf m pv S z -> ZiStmt2DU.zi_cursors m pv inp0 ai0 outp0 ao0 ->
  StoreOk.mem_grows m m' -> wmono psegsUS m m' ->
  izs_cells FL_MSGA m' pv inp ai outp ao z' S za zf ->
  MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type z') ->
  ZRepU.zmsgU (zs_msg z') = Some (FL_MSGA (zs_msg z')) ->
  0 <= zs_total_in z' < 2^64 -> 0 <= zs_total_out z' < 2^64 -> 0 <= zs_adler z' < 2^64 -> -2^31 <= zs_data_type z' < 2^31 ->
  ZRepU.zsrep_hz za zf m' pv S z' /\ ZiStmt2DU.zi_cursors m' pv inp ai outp ao.
Proof.
  intros za zf m m' pv S z z' inp0 ai0 outp0 ao0 inp ai outp ao ZS CU MG WM IZ DT MSG R1 R2 R3 R4.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & MA0 & CMS)
                  & (ni0 & ai1 & no0 & ao1 & rs0 & CNI & CAI & CNO & CAO & CRS) & _ & _ & _ & _ & P0 & P8 & PB).
  destruct CU as (UNI & UAI & UNO & UAO).
  unfold izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96).
  rewrite <- (Z.add_0_r pv) in Z0.    
  destruct (zil_any8 m m' _ rs0 CRS MG WM) as (rs & CRS').
  split; [| split; [| split; [| split]]].
  - unfold ZRepU.zsrep_hz.
    split; [exact (zil_of8 m m' _ _ _ CST WM Z56)|]. split; [exact (zil_of8 m m' _ _ _ CZA WM Z64)|].
    split; [exact (zil_of8 m m' _ _ _ CZF WM Z72)|]. split; [exact (zil_of8 m m' _ _ _ COP WM Z80)|].
    split; [exact (zil_of8 m m' _ _ _ CTI WM Z16)|]. split; [exact (zil_of8 m m' _ _ _ CTO WM Z40)|].
    split; [exact (zil_of4 m m' _ _ _ CDT WM DT)|]. split; [exact (zil_of8 m m' _ _ _ CAD WM Z96)|].
    split; [exists (FL_MSGA (zs_msg z')); split; [exact MSG| exact (zil_of8 m m' _ _ _ CMS WM Z48)]|].
    split.
    { exists (Z_to_bv 64 inp), (Z_to_bv 64 ai), (Z_to_bv 64 outp), (Z_to_bv 64 ao), rs.
      split; [exact (zil_of8 m m' _ _ _ CNI WM Z0)|]. split; [exact (zil_of4 m m' _ _ _ CAI WM Z8)|].
      split; [exact (zil_of8 m m' _ _ _ CNO WM Z24)|]. split; [exact (zil_of4 m m' _ _ _ CAO WM Z32)| exact CRS']. }
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact P0|]. split; [exact P8| exact PB].
  - exact (zil_of8 m m' _ _ _ UNI WM Z0).
  - exact (zil_of4 m m' _ _ _ UAI WM Z8).
  - exact (zil_of8 m m' _ _ _ UNO WM Z24).
  - exact (zil_of4 m m' _ _ _ UAO WM Z32).
Qed.



Lemma du_srep_exit : forall za zf hdr (m m' : word -> option byte) L HA pv z z' s s' S W inp0 ai0 outp0 ao0 inp ai outp ao,
  ZiRepU.srep_inf_at_hz za zf hdr m L HA pv z s S W 0 -> ZiStmt2DU.zi_cursors m pv inp0 ai0 outp0 ao0 ->
  StoreOk.mem_grows m m' -> wmono psegsUS m m' ->
  FL_IREP m' (IP pv S W) s' -> is_head s' = 0 ->
  izs_cells FL_MSGA m' pv inp ai outp ao z' S za zf ->
  MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type z') ->
  ZRepU.zmsgU (zs_msg z') = Some (FL_MSGA (zs_msg z')) ->
  0 <= zs_total_in z' < 2^64 -> 0 <= zs_total_out z' < 2^64 -> 0 <= zs_adler z' < 2^64 -> -2^31 <= zs_data_type z' < 2^31 ->
  ZiRepU.isk_ranges s' -> ZiRepU.isk_inv s' S W ->
  is_self_blk s' = is_self_blk s -> is_window_blk s' = is_window_blk s -> arr_len (is_window s') = arr_len (is_window s) ->
  ZiRepU.srep_inf_at_hz za zf hdr m' L HA pv z' s' S W 0 /\ ZiStmt2DU.zi_cursors m' pv inp ai outp ao.
Proof.
  intros za zf hdr m m' L HA pv z z' s s' S W inp0 ai0 outp0 ao0 inp ai outp ao SR CU MG WM IR H0 IZ DT MSG R1 R2 R3 R4
         RG IV ESB EWB EWL.
  destruct SR as (ZS & _ & _ & _ & _ & _ & BK & WR & AP & _).
  destruct (du_zsrep_exit za zf m m' pv S z z' inp0 ai0 outp0 ao0 inp ai outp ao ZS CU MG WM IZ DT MSG R1 R2 R3 R4)
    as [ZS' CU'].
  split; [| exact CU'].
  assert (E : iset_head s' 0 = s') by (destruct s'; cbn in H0 |- *; subst; reflexivity).
  destruct IR as ((SC' & L1 & L2 & L3 & WC' & _ & _) & _ & _). cbn [ip_p ip_strm ip_w] in SC', WC'.
  unfold ZiRepU.srep_inf_at_hz.
  split; [exact ZS'|].
  split; [unfold ZRepU.gzh_addr; rewrite H0; reflexivity|].
  split; [rewrite E; exact SC'|].
  split; [split; [exact L1| split; [exact L2| exact L3]]|].
  split; [exact WC'|].
  split; [exact RG|].
  split; [unfold ZiRepU.isk_blocks_hz in *; rewrite ESB, EWB, EWL; exact BK|].
  split.
  { unfold ZiRepU.isk_wr in *. rewrite EWL. destruct WR as (WR1 & WR2 & WR3).
    split; [exact (wr_at_transport psegsUS m m' S _ WR1 WM)|].
    split; [intros HW; exact (wr_at_transport psegsUS m m' W _ (WR2 HW) WM)| exact (wr_at_transport psegsUS m m' pv _ WR3 WM)]. }
  split; [unfold ZiRepU.isk_apart in *; rewrite EWL; exact AP| exact IV].
Qed.

 
Lemma du_fl_irep_at : forall za zf hdr m L HA pv z s S W,
  ZiRepU.srep_inf_at_hz za zf hdr m L HA pv z s S W 0 -> is_head s = 0 -> FL_IREP m (IP pv S W) s.
Proof.
  intros za zf hdr m L HA pv z s S W (ZS & GA & SC & AR & WC & RG & BK & WR & AP & IV) H0.
  assert (E : iset_head s 0 = s) by (destruct s; cbn in H0 |- *; subst; reflexivity).
  rewrite E in SC.
  destruct AR as (AL & AW & AC). unfold is6_lensA, is6_workA, is6_codesA in AL, AW, AC.
  unfold ZiRepU.isk_inv in IV. destruct IV as (S8 & (S0 & SI) & S47 & WB & WI & _).
  unfold ZiRepU.isk_ranges in RG. destruct RG as (Mr & _).
  unfold FL_IREP, ISREP6, IRANGES. cbn [ip_p ip_strm ip_w].
  split; [| split; [exact Mr |]].
  - split; [exact SC|]. split; [exact AL|]. split; [exact AW|]. split; [exact AC|].
    split; [exact WC|]. split; [exact WB|]. intros HW. exact (proj1 (proj2 (WI HW))).
  - unfold FL_ISTATE_N, FL_WIN_N. unfold ZiRepU.IS_SIZE in *. change ISLayout.isl_SIZE with 7176 in *.
    destruct (Z.eq_dec W 0) as [W0|W0]; [subst W; repeat split; lia|].
    destruct (WI W0) as (_ & _ & (Wp & _) & W47). repeat split; lia.
Qed.

 
Lemma apart_of_pt : forall a na b nb, 0 < na -> 0 < nb -> (forall x, a <= x < a + na -> ~ (b <= x < b + nb)) ->
  ExSmallIface.apart a na b nb.
Proof.
  intros a na b nb Ha Hb H. unfold ExSmallIface.apart.
  destruct (Z_le_gt_dec (a + na) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + nb) a) as [R|R]; [right; exact R|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

 
Lemma LXS4_SEQ : forall s1 s2, LXS4 s1 -> icoreq s2 = icoreq s1 -> LXS4 s2.
Proof.
  intros s1 s2 L EC. unfold icoreq in EC.
  injection EC as Emode Elast Ewrap Ehd Eflags Edmax Etotal Ehead Ewbits Ewsize Ewhave Ewnext Ewblk Ehold Ebits
                  Elc Edc Enext Esane Eback Eself.
  unfold LXS4 in *. rewrite Emode, Ewrap, Ewbits, Eflags, Ehd, Eback. exact L.
Qed.
End FXG.
