                                                                                                                   
                                                                                                                                                                                                                     
                                                                                                                   
                        
                                                                                                                                                                                                                    
                                                                                                                     
                                                                                                               
                                                                                                          
                                                                                           
                                                                                                                
                                                                                                                  
                                                                                                                    
                                                                                          
                                                                                                
                                                                                                                  
                                                            
          
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.                     
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcIInitKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation bor := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor.

Local Ltac at_addr X := match type of X with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?a _ => match goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

                                                  
Definition zjA (jz0 jz1 : list byte) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz0 16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz0 40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wKitA.bv8 jz1 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc.ZcU2DtU.dt_of jz1) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL.

                                                                          
Lemma rk_mid_zirr : forall X z z', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid X z'.
Proof. intros X z z'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_mid, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_cs. reflexivity. Qed.

                                                              
Lemma init_zsrepZ : forall (m : mem) za zf pv S (jz0 jz1 : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 S za zf 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.zmsg_defA za zf m pv S (zjA jz0 jz1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112.
Proof.
  intros m za zf pv S jz0 jz1 H0 H48 H88 P0 P8 PH.
  pose proof H0 as [[[L0 _] _] _]. pose proof H88 as [[[L1 _] _] _].
  assert (J0 : rw_cells psegs m pv [CB (length jz0) jz0]) by (rewrite L0; exact H0).
  assert (J1 : rw_cells psegs m (pv + 88) [CB (length jz1) jz1]) by (rewrite L1; exact H88).
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 0 8 J0 ltac:(rewrite L0; lia))) as X0.
  pose proof (A_i2wKitA.cb4_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 8 4 J0 ltac:(rewrite L0; lia))) as X8.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 16 8 J0 ltac:(rewrite L0; lia))) as X16.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 24 8 J0 ltac:(rewrite L0; lia))) as X24.
  pose proof (A_i2wKitA.cb4_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 32 4 J0 ltac:(rewrite L0; lia))) as X32.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m pv jz0 40 8 J0 ltac:(rewrite L0; lia))) as X40.
  pose proof (ZcIInitKitA.dt_cellA m _ jz1 (A_i2wKitA.piece_cbA m (pv + 88) jz1 0 4 J1 ltac:(rewrite L1; lia))) as X88.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m (pv + 88) jz1 8 8 J1 ltac:(rewrite L1; lia))) as X96.
  pose proof (A_i2wKitA.cb8_cellA m _ _ (A_i2wKitA.piece_cbA m (pv + 88) jz1 16 8 J1 ltac:(rewrite L1; lia))) as X104.
  pose proof H0 as (_ & W0). pose proof H48 as (_ & W48). pose proof H88 as (_ & W88).
  cbn [cells_size csize A_diStmt.adi_strm Nat.add] in W0, W48, W88.
  unfold A_diStmt.adi_strm in H48.
  apply A_i2wKitA.unglueA in H48. destruct H48 as [X48 H48]. apply A_i2wKitA.unglueA in H48. destruct H48 as [X56 H48].
  apply A_i2wKitA.unglueA in H48. destruct H48 as [X64 H48]. apply A_i2wKitA.unglueA in H48. destruct H48 as [X72 X80].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split.
  - unfold ZRepA.zsrepA, zjA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
    split; [at_addr X56|]. split; [at_addr X64|]. split; [at_addr X72|]. split; [at_addr X80|].
    split; [at_addr X16|]. split; [at_addr X40|]. split; [at_addr X88|]. split; [at_addr X96|].
    split; [exists 0; split; [left; split; reflexivity | at_addr X48]|].
    split; [eexists _, _, _, _, _;
            split; [at_addr X0|]; split; [at_addr X8|]; split; [at_addr X24|]; split; [at_addr X32| at_addr X104]|].
    split; [apply ZcIInitKitA.bv8_range; rewrite L0; lia|].
    split; [apply ZcIInitKitA.bv8_range; rewrite L0; lia|].
    split; [apply ZcIInitKitA.bv8_range; rewrite L1; lia|].
    split; [apply ZcU2DtU.dt_of_range|].
    repeat split; lia.
  - change 112 with (48 + (40 + 24)).
    apply (proj2 (Stdio_pure.wr_at_app psegs m pv 48 (40 + 24) ltac:(lia) ltac:(lia))). split; [exact W0|].
    apply (proj2 (Stdio_pure.wr_at_app psegs m (pv + 48) 40 24 ltac:(lia) ltac:(lia))). split; [exact W48|].
    replace (pv + 48 + 40) with (pv + 88) by lia. exact W88.
Qed.

Lemma init_srepI0Z {jz0 jz1 : list byte} : forall (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) za zf hdr S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 S za zf 0) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m H [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m B [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  let D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitRstA.dsk_placeA D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_blocksA hdr L D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_apartA pv S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) D ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.dsk_shA m D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv (zjA jz0 jz1) D S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA za zf hdr S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ0 HZ48 HZ88
    HC HL HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 D PL BLK APt SH.
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  destruct (init_zsrepZ m za zf pv S jz0 jz1 HZ0 HZ48 HZ88 P0 P8 PH) as (ZS & WZ).
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)) in W47.
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)) in P47.
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))) in H47.
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)) in B47.
  unfold blk_bytes, blk_ush in W47, P47, H47, B47. rewrite !arr_len_init in W47, P47, H47, B47.
  cbn [p_window p_prev p_head p_pending_buf] in WIH, W47, PIH, P47, HIH, H47, BIH, B47.
  unfold ZdInitRstA.srep_defA_atI0, ZdRepA.dsk_wrA, ZdInitRstA.dsk_invAI, ZdRepA.dsk_bytesA, ZdInitRstA.dsizesAI,
    DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  change Segs6a.s6a_segs with psegs.
  split; [exact ZS|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold ZRepA.gzh_addrA; reflexivity|].
  split; [exact (ZdInitRepA.init_scalarsIA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [exact (ZdInitRepA.init_arraysA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold ZdInitRstA.dsk_rangesAI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split; [cbn [p_window]; eapply ZdInitRepA.blk_bytes_cellsA; [exact HW | exact LW | exact EW | lia | lia]|].
  split; [cbn [p_prev]; eapply ZdInitRepA.blk_ush_cellsA; [exact HP | exact LP | exact EP | lia | lia]|].
  split; [cbn [p_head]; eapply ZdInitRepA.blk_ush_cellsA; [exact HH | exact LH | exact EH | lia | lia]|].
  split; [cbn [p_pending_buf]; eapply ZdInitRepA.blk_bytes_cellsA; [exact HB | exact LB | exact EB | lia | lia]|].
  split; [exact BLK|].
  split.
  { cbn [p_window p_prev p_head p_pending_buf p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  split.
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    split; [lia|]. split; [lia|]. split; [exact PL | reflexivity]. }
  exact SH.
Qed.
