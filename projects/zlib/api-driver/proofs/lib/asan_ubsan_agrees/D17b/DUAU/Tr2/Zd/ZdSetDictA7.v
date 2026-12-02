From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel InflAdlerExact ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sd2F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sd3F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU5.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Lemma wsr_nshzA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> 0 < n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n H P0 N0. unfold CalleeF6a.win_shad_rng in H.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in H.
  unfold shadow_of, nshz, SHB.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
    change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

Lemma adler_specA : forall a P (d : list Z), P <> 0 -> AdlerModel.adler_canon a -> Forall (fun x => 0 <= x < 256) d ->
  AdlerModel.adler32_z_spec a P (Stdio.to_bytes d) = adler32_upd a d.
Proof.
  intros a P d HP C B. rewrite <- (InflAdlerExact.iadler32_upd_spec a P _ HP). unfold ZChkAdl.bZ.
  rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU5.unsigned_to_bytes d B). unfold adler32_upd. exact (InflAdlerExact.iadler32_upd_canon a d C B).
Qed.

Lemma sh_apartA : forall a n P len, HIGHMEM_LO <= a -> a + n <= 2 ^ 47 -> 0 < n -> 0 <= len -> amem_rng P len ->
  disjoint_from [ZdSetDictA6.sh_ivl a n] P len.
Proof.
  intros a n P len A0 A1 N0 L0 AM. unfold ZdSetDictA6.sh_ivl. cbn [disjoint_from]. split; [| exact I].
  unfold amem_rng, shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma blk_sideA : forall L pv ds lo sp b blk,
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  In b (LibRepA.def_blksA ds) -> L b = Some blk -> snd (fst blk) >= sp \/ snd (fst blk) + snd blk <= lo.
Proof.
  intros L pv ds lo sp b blk SAP Hb Hl. unfold ZdStmtA.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [_ SAP].
  rewrite Forall_forall in SAP. specialize (SAP (snd (fst blk), snd (fst blk) + snd blk)). cbn [fst snd] in SAP.
  apply SAP. unfold ZdDeflRepA.blk_ivlsA. apply in_flat_map. exists b. split; [exact Hb|]. rewrite Hl. left. reflexivity.
Qed.

Section Path1.
Context {rc : runConstT}.

Lemma sd_path1A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
    (d : list Z) dp lo sp (Q : machine_state -> Prop)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh -> 0 <= hdr -> 0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> lo + 4752 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> sp <= 2 ^ 47 -> sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp 4752 ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA L pv X) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMG6A_RLEN -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmtF.IMGSH6A_RLEN ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 4752) 4752 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m pv 112 ->
  (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA X) -> L b = Some blk -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m dp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d < 2 ^ 31 -> 0 < dp ->
  (dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d <= lo \/ sp <= dp) ->
  (forall a, dp - 1 <= a < dp + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA L (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA X) a) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG m dp (Z.max 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X = 42 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.AdlerModel.adler_canon (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev X) i < 65536) ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head X) i < 65536) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= 2 ^ 61 ->
  let z1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_set_adler (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.adler32_upd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z) d) z in
  let Fx := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdSetDictA4.sd_FxA X z1 1 d in
  (forall (m' : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm Fx)) Fx S p gh ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) x13 x14
             x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_sdStmt.A_SD) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof using .
  intros RNG F fc za zf hdr m L HA pv z X S p gh d dp lo sp Q x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20
         x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
         SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD EST EW1 L0 ADC
         PB HB BSS BSR z1 Fx K.
  destruct (ZdSetDictA4.sd_entryA RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 ltac:(clear - SPL; lia) LIH LHM SP47
              SP16 SAP RI ltac:(apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia]) RV RB)
    as (GEO & FP & C56 & CS0 & C48 & C80 & C180 & SZP & SZS & (nxt & avl & outp & cap & NXR & AVR & CPV & CNO & CAO)).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & CAD & _ & _ & _ & _ & ADR & _ & _ & _ & _).
  pose proof RG as (_ & _ & _ & WRR & SSR & _ & _ & _).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELBS & EWIN & LW & LP & LH & LB & _).
  assert (HS0 : 0 < ds_hash_size X) by (rewrite EHS; apply Z.pow_pos_nonneg; lia).
  assert (PB0 : 0 < arr_len (ds_pending_buf X))
    by (rewrite LB, ELBS; assert (0 < 2 ^ (ds_hash_bits X - 1)) by (apply Z.pow_pos_nonneg; lia); lia).
  pose proof DI as (WR2 & _ & _ & _ & _ & _ & SS0 & _ & SSW & _ & _ & _ & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _
                    & _ & HIH & H47 & _ & _ & BIH & B47 & _ & STI & STA & _ & _).
  rewrite PS in STI, STA.
  assert (WS9 : 512 <= ds_w_size X <= 32768).
  { rewrite EWS. split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  pose proof (zlength_nonneg d) as DL0.
  destruct (ZdSetDictBrA.slice_atA RNG m dp _ RD ltac:(clear; lia)) as (_ & (DAM & _) & _).
  assert (DPB : dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47) by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in AP, W47. rewrite LP in AP, P47. rewrite LH in AP, H47.
  change ZdRepA.DS_SIZE_A with 5968 in AP.
  cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & _).
  apply Forall_cons_iff in AV as [_ AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  cbn [fst snd] in AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB.
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S _ H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  change ZdRepA.DS_SIZE_A with 5968 in LS2.
  rewrite L0 in C180. rewrite EW1 in C48. rewrite EST in CS0.
  assert (EAD : AdlerModel.adler32_z_spec (zs_adler z) dp (Stdio.to_bytes d) = adler32_upd (zs_adler z) d)
    by (apply adler_specA; [clear - DP0; lia | exact ADC | exact DB]).
  assert (ADR1 : 0 <= adler32_upd (zs_adler z) d < 2 ^ 64).
  { pose proof (AdlerModel.adler32_model_canon (zs_adler z) d) as (AC0 & _). unfold adler32_upd. clear - AC0. lia. }
  assert (ELB : Z.of_nat (length (Stdio.to_bytes d)) = zlength d) by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
  apply (A_sd2F.asdA_enter1_ok RNG F fc sp lo pv S Q m za zf dp (zlength d) (zs_adler z)
           x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP ST MI RTC C56 CAD CS0 C48 C180 SZP SZS ZA ZF ltac:(clear - DP0 DPB; lia) ltac:(clear - DL DL0; lia) ADR).
  intros m1 jA t0 t1e a3 a4 a5 a6 a7 MU1 WM1 MI1 RT1 ST1 FR1 _ CAD1 _ C481 _ SZP1 SZS1.
  set (W1 := [(sp - 288, sp)]) in *.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
  { intros x Hx. unfold W1. cbn [outside]. clear - Hx G4. repeat split; try exact I; lia. }
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU1 |]. rewrite ELB. unfold W1. cbn [disjoint_from].
    clear - DIL SPL. split; [lia | exact I]. }
  assert (RD1 : ZdStmtA.slice_okA RNG m1 dp (Z.max 1 (zlength d)))
    by exact (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ RD MU1 WM1 BAND1).
  assert (SSH1 : shz0 psegs m1 (sp - 4752) 4752).
  { unfold stk_shz0 in SSH.
    apply (A_u32.shz0_munch psegs W1 m m1); [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia
                                            | clear; lia | exact BAND1 | exact SSH | exact MU1]. }
  assert (CKT1 : Ck6aStmt.ck_tabs_shz0 m1).
  { destruct CKT as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
    split; [apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K1 | exact MU1]|].
    split; [apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K2 | exact MU1]|].
    apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K3 | exact MU1]. }
  assert (SA1 : ZdRepA.srep_defA_at_hz za zf hdr m1 L HA pv z X S p gh).
  { apply (ZdSetDictA6.srep_keepA za zf hdr m m1 L HA pv z X S p gh W1 SA MU1 WM1).
    - unfold W1. cbn [disjoint_from]. clear - G8 SPL. split; [lia | exact I].
    - unfold W1. cbn [disjoint_from]. clear - G12 SPL. split; [lia | exact I].
    - rewrite LW. unfold W1. cbn [disjoint_from]. clear - KW SPL. split; [lia | exact I].
    - rewrite LP. unfold W1. cbn [disjoint_from]. clear - KP SPL. split; [lia | exact I].
    - rewrite LH. unfold W1. cbn [disjoint_from]. clear - KH SPL. split; [lia | exact I].
    - unfold W1. cbn [disjoint_from]. clear - KB SPL. split; [lia | exact I].
    - exact (ZdSetDictA2.dsk_shA_munchA m m1 W1 X X S p SH MU1 BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl). }
  rewrite <- ELB.
  apply (ZdSetDictA6.adler_siteA RNG Q m1 F fc (Z_to_bv 64 A_SD_RA_ADL) (sp - 288) (zs_adler z) dp (Stdio.to_bytes d)
           x3 x4 t0 t1e x7 (Z_to_bv 64 (shadow_of (pv + 96))) x9 a3 a4 a5 a6 a7 (Z_to_bv 64 dp)
           (Z_to_bv 64 (pv + 96)) (Z_to_bv 64 (Z.of_nat (length (Stdio.to_bytes d)))) (Z_to_bv 64 (S + 48))
           (Z_to_bv 64 SHB) (Z_to_bv 64 1) (Z_to_bv 64 (shadow_of (S + 48))) (Z_to_bv 64 (S + 180))
           (Z_to_bv 64 (shadow_of (S + 180))) (Z_to_bv 64 (S + 152)) x28 x29 x30 x31 BI1 ADR ADC ltac:(clear - DP0; lia) ltac:(rewrite ELB; clear - DL DL0; lia)
           ltac:(clear - LHM SPL; lia) ltac:(clear - SP47; lia)).
  - apply (ZdDeflRepA.mapped_of_stkA m1 lo (sp - 288)); [exact ST1 | clear - SPL; lia | clear; lia | exact LIH].
  - rewrite ELB. destruct (ZdSetDictBrA.slice_atA RNG m1 dp _ RD1 ltac:(clear; lia)) as (_ & (AM1 & _) & _).
    clear - AM1 DL0. unfold amem_rng in *. lia.
  - rewrite ELB. clear - DIL SPL. lia.
  - exact MI1.
  - exact RT1.
  - unfold stk_shz0. apply (ShadowKitA.shz0_sub psegs m1 (sp - 4752) 4752);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia | exact SSH1].
  - rewrite ELB. intros H1. exact (proj1 (RD1 dp (zlength d) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - H1; lia))).
  - vm_compute. reflexivity.
  - exact RI.
  - apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia].
  - rewrite ELB. destruct (Z_lt_le_dec 0 (zlength d)) as [Hl|Hl].
    + exact (proj1 (proj2 (proj2 (RD dp (zlength d) ltac:(clear; lia) ltac:(clear; lia) Hl)))).
    + apply (rng_sub RNG dp 1); [exact (proj1 (proj2 (proj2 (RD dp 1 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia)))))
                                | clear; lia | clear - Hl DL0; lia].
  - rewrite ELB. intros H1.
    apply wsr_nshzA; [exact (proj2 (proj2 (proj2 (RD dp (zlength d) ltac:(clear; lia) ltac:(clear; lia) ltac:(clear - H1; lia)))))
                     | clear - DP0; lia | clear - H1; lia].
  - intros m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 MU2 GR2 MI2 SZ2.
    rewrite ELB, EAD.
    set (WA2 := [(sp - 288 - 176, sp - 288)]) in *.
    change [(sp - 288 - 176, sp - 288); ZdSetDictA6.sh_ivl (sp - 288 - 176) 176] with (WA2 ++ [ZdSetDictA6.sh_ivl (sp - 288 - 176) 176]) in MU2.
    assert (WM2 : wmono psegs m1 m2) by exact (ShadowKitA.wmono_grow psegs m1 m2 GR2).
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO -> outside WA2 x).
    { intros x Hx. unfold WA2. cbn [outside]. clear - Hx LHM SPL. repeat split; try exact I; lia. }
    assert (AL : (sp - 288 - 176) mod 8 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (WSL : HIGHMEM_LO <= sp - 288 - 176 /\ sp - 288 - 176 + 176 <= 2 ^ 47) by (clear - LHM SPL SP47; lia).
    assert (DX : forall P len, 0 <= len -> amem_rng P len -> (P + len <= sp - 288 - 176 \/ sp - 288 <= P) ->
                   disjoint_from (WA2 ++ [ZdSetDictA6.sh_ivl (sp - 288 - 176) 176]) P len).
    { intros P len L0' AM SD. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.disj_app.
      - unfold WA2. cbn [disjoint_from]. split; [clear - SD; lia | exact I].
      - apply sh_apartA; [exact (proj1 WSL) | exact (proj2 WSL) | clear; lia | exact L0' | exact AM]. }
    pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SAM & _ & _ & _ & WAM & _ & _ & _ & PAM
                      & _ & _ & _ & HAM & _ & _ & _ & BAM & _ & _ & _ & _).
    rewrite LW in WAM. rewrite LP in PAM. rewrite LH in HAM.
    change ZdRepA.DS_SIZE_A with 5968 in SAM.
    assert (SA2 : ZdRepA.srep_defA_at_hz za zf hdr m2 L HA pv z X S p gh).
    { pose proof SA1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH1).
      apply (ZdSetDictA6.srep_keepA za zf hdr m1 m2 L HA pv z X S p gh _ SA1 MU2 WM2).
      - apply DX; [clear; lia | exact STA | clear - G8 SPL; lia].
      - apply DX; [clear; lia | exact SAM | clear - G12 SPL; lia].
      - rewrite LW. apply DX; [clear - WS9; lia | exact WAM | clear - KW SPL; lia].
      - rewrite LP. apply DX; [clear - WS9; lia | exact PAM | clear - KP SPL; lia].
      - rewrite LH. apply DX; [clear - HS0; lia | exact HAM | clear - KH SPL; lia].
      - apply DX; [clear - PB0; lia | exact BAM | clear - KB SPL; lia].
      - apply (ZdSetDictA6.dsk_shA_callA m1 m2 WA2 (sp - 288 - 176) 176 X X S p SH1 MU2 BAND2
                 ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl); try exact DI; try exact DZ; try reflexivity.
        + rewrite PS. clear - G8 SPL; lia.
        + clear - G12 SPL; lia.
        + rewrite LW. clear - KW SPL; lia.
        + rewrite LP. clear - KP SPL; lia.
        + rewrite LH. clear - KH SPL; lia.
        + clear - KB SPL; lia. }
    assert (RT2 : rt_cellsA m2).
    { apply (A_hclearA.rt_cellsA_munch _ m1 m2 RT1 MU2 WM2). intros x Hx.
      apply ZdSetDictA2.outside_app_introA.
      - unfold WA2. cbn [outside]. clear - Hx LHM SPL. unfold HIGHMEM_LO in *. split; [lia | exact I].
      - unfold ZdSetDictA6.sh_ivl. cbn [outside]. split; [| exact I]. clear - Hx LHM SPL.
        unfold shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia.
        assert (0 <= (sp - 288 - 176) / 2 ^ 3) by (apply Z.div_pos; lia). lia. }
    assert (ST2 : stk psegs m2 lo (sp - 288)) by exact (A_dkitF.stk_wmonoA m1 m2 lo (sp - 288) ST1 LIH WM2).
    assert (FR2 : asdA_frame sp m2 jA pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold asdA_frame in *. eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |]. cbn [cells_size csize].
      apply DX; [clear; lia | unfold amem_rng; right; clear - G4 G3; cbn; lia | clear; cbn; lia]. }
    assert (CPV1 : rw_cells psegs m1 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)]).
    { eapply rw_cells_transport; [exact CPV | exact MU1 | exact WM1 |]. unfold W1. cbn [disjoint_from cells_size csize].
      clear - G8 SPL. split; [lia | exact I]. }
    assert (CPV2 : rw_cells psegs m2 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)]).
    { eapply rw_cells_transport; [exact CPV1 | exact MU2 | exact WM2 |]. cbn [cells_size csize].
      apply DX; [clear; lia | unfold amem_rng in *; clear - STA; lia | clear - G8 SPL; lia]. }
    assert (CAD2 : rw_cells psegs m2 (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))]).
    { eapply rw_cells_transport; [exact CAD1 | exact MU2 | exact WM2 |]. cbn [cells_size csize].
      apply DX; [clear; lia | unfold amem_rng in *; clear - STA; lia | clear - G8 SPL; lia]. }
    assert (C482 : rw_cells psegs m2 (S + 48) [C4 (Z_to_bv 64 1)]).
    { eapply rw_cells_transport; [exact C481 | exact MU2 | exact WM2 |]. cbn [cells_size csize].
      apply DX; [clear; lia | unfold amem_rng in *; clear - SAM; lia | clear - G12 SPL; lia]. }
    assert (C802 : rw_cells psegs m2 (S + 80) [C4 (Z_to_bv 64 (ds_w_size X))]).
    { eapply rw_cells_transport; [| exact MU2 | exact WM2 |].
      - eapply rw_cells_transport; [exact C80 | exact MU1 | exact WM1 |]. unfold W1. cbn [disjoint_from cells_size csize].
        clear - G12 SPL. split; [lia | exact I].
      - cbn [cells_size csize]. apply DX; [clear; lia | unfold amem_rng in *; clear - SAM; lia | clear - G12 SPL; lia]. }
    assert (SZP2 : shz0 psegs m2 pv 112).
    { apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [exact SZP1 | exact MU2 | exact BAND2
        | clear - G5; lia | unfold amem_rng, SHB in G7; clear - G7; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia
        | clear; lia | exact AL | reflexivity | clear - G8 SPL; lia]. }
    assert (SZS2 : shz0 psegs m2 S 5968).
    { apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [exact SZS1 | exact MU2 | exact BAND2
        | clear - G9; lia | unfold amem_rng, SHB in G11; clear - G11; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia
        | clear; lia | exact AL | reflexivity | clear - G12 SPL; lia]. }
    assert (BI2 : bytes_at psegs m2 dp (Stdio.to_bytes d)).
    { eapply bytes_at_transport; [exact BI1 | exact MU2 |]. rewrite ELB.
      apply DX; [exact DL0 | unfold amem_rng in *; clear - DAM DL0; lia | clear - DIL SPL; lia]. }
    assert (RD2 : ZdStmtA.slice_okA RNG m2 dp (Z.max 1 (zlength d))).
    { apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 176) 176 dp _ RD1 MU2 WM2 BAND2
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
      clear - DIL SPL DL0. lia. }
    assert (SSH2 : shz0 psegs m2 (sp - 4752) 4464).
    { replace 4464 with (4288 + 176) by reflexivity.
      apply (ShadowKitA.shz0_app psegs m2 (sp - 4752) 4288 176);
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear - SP16; Z.div_mod_to_equations; lia
        | clear - SP16; Z.div_mod_to_equations; lia | clear - SP47; lia | |].
      - apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [| exact MU2 | exact BAND2
          | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia
          | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL | reflexivity | clear; lia].
        apply (ShadowKitA.shz0_sub psegs m1 (sp - 4752) 4752);
          [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia | exact SSH1].
      - unfold stk_shz0 in SZ2. replace (sp - 4752 + 4288) with (sp - 288 - 176) by lia. exact SZ2. }
    assert (CKT2 : Ck6aStmt.ck_tabs_shz0 m2).
    { destruct CKT1 as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
      split; [apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [exact K1 | exact MU2 | exact BAND2
              | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
              | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]|].
      split; [apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [exact K2 | exact MU2 | exact BAND2
              | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
              | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]|].
      apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 176) 176); [exact K3 | exact MU2 | exact BAND2
        | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
        | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]. }
    assert (RV2 : ZdStmtA.slice_okA RNG m2 pv 112).
    { apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 176) 176 pv 112
               (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ RV MU1 WM1 BAND1) MU2 WM2 BAND2
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
      clear - G8 SPL. lia. }
    assert (RB2 : forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk ->
                    ZdStmtA.slice_okA RNG m2 (snd (fst blk)) (snd blk)).
    { intros b blk Hb Hl.
      apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 176) 176 _ _
               (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ (RB b blk Hb Hl) MU1 WM1 BAND1) MU2 WM2 BAND2
               ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
      pose proof (blk_sideA L pv X lo sp b blk SAP Hb Hl) as BS. clear - BS SPL. lia. }
    apply (A_sd3F.asdA_adl_ok RNG F fc sp lo pv S Q m2 dp (zlength d) (adler32_upd (zs_adler z) d) (ds_w_size X)
             nxt avl (zs_adler z) jA x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             (Z_to_bv 64 A_SD_RA_ADL) x3 x4 u0 u1 u2 x9 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6
             GEO FP ST2 MI2 RT2 FR2 CPV2 CAD2 C482 C802 SZP2 SZS2 ltac:(clear - DP0 DPB; lia) ltac:(clear - DL DL0; lia)
             ADR1 ltac:(clear - WS9; lia) NXR AVR ltac:(clear - DP0 DPB DL0; lia)).
    intros m3 jA3 j403 j643 jB3 t03 t13 a23 a43 a73 MU3 WM3 MI3 RT3 ST3 FR3 CPV3 CAD3 C483 C803 SZP3 SZS3.
    set (WH3 := [(sp - 288, sp); (pv, pv + 12); (pv + 96, pv + 104); (S + 48, S + 52)]) in *.
    assert (BAND3 : forall x, SHB <= x < HIGHMEM_LO -> outside WH3 x).
    { intros x Hx. unfold WH3. cbn [outside]. clear - Hx G4 G7 G11. unfold amem_rng in G7, G11.
      repeat split; try exact I; lia. }
    assert (DJD : disjoint_from WH3 dp (zlength d)).
    { unfold WH3. cbn [disjoint_from].
      split; [clear - DIL SPL; lia|].
      split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_strmA pv) pv (pv + 12) dp (zlength d) DL0);
              [intros x Hx; exact (proj1 (IAP x Hx)) | intros x Hx; unfold LibRepA.fp_strmA; clear - Hx; lia | clear; lia]|].
      split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_strmA pv) (pv + 96) (pv + 104) dp (zlength d) DL0);
              [intros x Hx; exact (proj1 (IAP x Hx)) | intros x Hx; unfold LibRepA.fp_strmA; clear - Hx; lia | clear; lia]|].
      split; [apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_blksA L (LibRepA.def_blksA X)) (S + 48) (S + 52) dp (zlength d) DL0);
              [intros x Hx; exact (proj2 (IAP x Hx))
              | intros x Hx; apply (ZdSetDictBrA.grant_fpA hdr L _ _ S ZdRepA.DS_SIZE_A x H0 IS GS);
                unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE; clear - Hx; lia
              | clear; lia]|].
      exact I. }
    destruct (ZdSetDictA5.dict_tailA RNG m2 m3 WH3 L pv X lo sp dp d (ds_w_size X) BI2 DB DL DP0 DIL IAP RD2
                ltac:(clear - WS9; lia) MU3 WM3 DJD BAND3)
      as (ELN & BI3 & DB3 & DL3 & I03 & IL3 & IAP3 & RD3 & LEd & DPI & EIE).
    pose proof (ZdSetDictA4.cut_keepA X z1 1 d ltac:(right; clear; lia)) as EC.
    set (inb := if ds_w_size X <=? zlength d then zskipn (zlength d - ds_w_size X) d else d) in *.
    set (inp := asd_dp dp (zlength d) (ds_w_size X)) in *.
    set (X0 := set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) in *.
    apply A_ckitF.rw_split1 in CPV3 as [CNI3 CAI3].
    assert (ZS2 : ZRepA.zsrepA ZdRepA.zmsg_defA za zf m2 pv S z) by exact (proj1 SA2).
    assert (CNO2 : rw_cells psegs m2 (pv + 24) [C8 (Z_to_bv 64 outp)]).
    { eapply rw_cells_transport; [| exact MU2 | exact WM2 |].
      - eapply rw_cells_transport; [exact CNO | exact MU1 | exact WM1 |]. unfold W1. cbn [disjoint_from cells_size csize].
        clear - G8 SPL. split; [lia | exact I].
      - cbn [cells_size csize]. apply DX; [clear; lia | unfold amem_rng in *; clear - STA; lia | clear - G8 SPL; lia]. }
    assert (CAO2 : rw_cells psegs m2 (pv + 32) [C4 (Z_to_bv 64 cap)]).
    { eapply rw_cells_transport; [| exact MU2 | exact WM2 |].
      - eapply rw_cells_transport; [exact CAO | exact MU1 | exact WM1 |]. unfold W1. cbn [disjoint_from cells_size csize].
        clear - G8 SPL. split; [lia | exact I].
      - cbn [cells_size csize]. apply DX; [clear; lia | unfold amem_rng in *; clear - STA; lia | clear - G8 SPL; lia]. }
    assert (CNO3 : rw_cells psegs m3 (pv + 24) [C8 (Z_to_bv 64 outp)]).
    { eapply rw_cells_transport; [exact CNO2 | exact MU3 | exact WM3 |]. unfold WH3. cbn [disjoint_from cells_size csize].
      clear - G8 SPL G13. repeat split; try exact I; lia. }
    assert (CAO3 : rw_cells psegs m3 (pv + 32) [C4 (Z_to_bv 64 cap)]).
    { eapply rw_cells_transport; [exact CAO2 | exact MU3 | exact WM3 |]. unfold WH3. cbn [disjoint_from cells_size csize].
      clear - G8 SPL G13. repeat split; try exact I; lia. }
    assert (ZS3 : ZRepA.zsrepA ZdRepA.zmsg_defA za zf m3 pv S z1).
    { apply (ZdSetDictA3.zsrep_storeA _ za zf m2 m3 pv S z WH3 (Z_to_bv 64 inp)
               (Z_to_bv 64 (asd_dl (zlength d) (ds_w_size X))) (adler32_upd (zs_adler z) d) ZS2 MU3 WM3);
        [| | apply A_ckitF.rw_cons; [exact CNI3 | exact CAI3] | exact CAD3 | exact ADR1].
      - unfold WH3. cbn [disjoint_from]. clear - G8 SPL G13. repeat split; try exact I; lia.
      - unfold WH3. cbn [disjoint_from]. clear - G8 SPL G13. repeat split; try exact I; lia. }
    assert (SA3 : ZdRepA.srep_defA_at_hz za zf hdr m3 L HA pv z1 X0 S p gh).
    { apply (ZdSetDictA3.srep_w0A za zf hdr m2 m3 L HA pv z z1 (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) S p gh WH3
               (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SA2) MU3 WM3); [| | | | | | | exact ZS3 | exact C483].
      - unfold WH3. cbn [disjoint_from]. clear - G12 SPL G13. repeat split; try exact I; lia.
      - unfold WH3. cbn [disjoint_from]. clear - G12 SPL G13. repeat split; try exact I; lia.
      - change (disjoint_from WH3 (p_window p) (arr_len (ds_window X))). rewrite LW.
        unfold WH3. cbn [disjoint_from]. clear - KW SPL AVW ASW. repeat split; try exact I; lia.
      - change (disjoint_from WH3 (p_prev p) (2 * arr_len (ds_prev X))). rewrite LP.
        unfold WH3. cbn [disjoint_from]. clear - KP SPL AVP ASP. repeat split; try exact I; lia.
      - change (disjoint_from WH3 (p_head p) (2 * arr_len (ds_head X))). rewrite LH.
        unfold WH3. cbn [disjoint_from]. clear - KH SPL AVH ASH. repeat split; try exact I; lia.
      - change (disjoint_from WH3 (p_pending_buf p) (arr_len (ds_pending_buf X))).
        unfold WH3. cbn [disjoint_from]. clear - KB SPL AVB ASB. repeat split; try exact I; lia.
      - exact BAND3. }
    assert (SSH3 : stk_shz0 psegs m3 (sp - 288) 4464).
    { unfold stk_shz0.
      apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia
                                              | clear; lia | exact BAND3 | | exact MU3].
      replace (sp - 288 - 4464) with (sp - 4752) by lia. exact SSH2. }
    assert (CKT3 : Ck6aStmt.ck_tabs_shz0 m3).
    { destruct CKT2 as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
      split; [apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K1
                                                       | exact MU3]|].
      split; [apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K2
                                                       | exact MU3]|].
      apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K3 | exact MU3]. }
    assert (RV3 : ZdStmtA.slice_okA RNG m3 pv 112) by exact (ZdSetDictA2.slice_munchA RNG m2 m3 WH3 _ _ RV2 MU3 WM3 BAND3).
    assert (RB3 : forall b blk, In b (LibRepA.def_blksA X0) -> L b = Some blk ->
                    ZdStmtA.slice_okA RNG m3 (snd (fst blk)) (snd blk))
      by (intros b blk Hb Hl; exact (ZdSetDictA2.slice_munchA RNG m2 m3 WH3 _ _ (RB2 b blk Hb Hl) MU3 WM3 BAND3)).
    apply (ZdSetDictA2.sd_body_evtA RNG F fc za zf hdr m3 L HA pv z1 X0 S p gh inb inp lo sp cap outp Q nxt avl
             1 jA3 j403 j643 jB3 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             x3 x4 t03 t13 u2 x9 (Z_to_bv 64 inp) a23 (Z_to_bv 64 (asd_dl (zlength d) (ds_w_size X))) a43 b5 b6 a73
             (Z_to_bv 64 (zlength d)) (Z_to_bv 64 (S + 48)) (Z_to_bv 64 (shadow_of (S + 48))) u3 u4 u5 u6
             GEO FP ST3 MI3 RT3 FR3 NXR AVR ltac:(clear; lia) SA3 H0).
    + unfold ZdDeflRepA.zs_cursorsA. rewrite ELN.
      split; [rewrite Z.add_0_r; exact CNI3|]. split; [eapply A_ckitF.rw_at_eq; [| exact CAI3]; cbn; clear; lia|].
      split; [exact CNO3 | exact CAO3].
    + exact BI3.
    + exact CKT3.
    + clear - SPL; lia.
    + exact LHM.
    + exact SSH3.
    + exact SAP.
    + exact RI.
    + exact RS.
    + apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia].
    + exact RV3.
    + exact RB3.
    + exact I03.
    + exact IL3.
    + exact IAP3.
    + exact RD3.
    + exact DB3.
    + exact DL3.
    + reflexivity.
    + exact L0.
    + exact PB.
    + exact HB.
    + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI. change (ds_strstart X - 2 ^ 62 <= ds_block_start X < 2 ^ 62). clear - BSS BSR SSR. lia.
    + change (ds_strstart X - ds_block_start X + zlength inb <= 2 ^ 62). clear - BSR DL3. lia.
    + intros m' t0' t1 t2 b1' b2' b3' b4' b5' b6' b7' t3 t4 t5 t6 MUb WMb MIb RTb STb SRb.
      apply (K m' t0' t1 t2 b1' b2' b3' b4' b5' b6' b7' t3 t4 t5 t6);
        [| exact (wmono_trans psegs m m3 m' (wmono_trans psegs m m2 m3 (wmono_trans psegs m m1 m2 WM1 WM2) WM3) WMb)
         | exact MIb | exact RTb | exact STb |].
      * assert (MU2' : munch WA2 m1 m2).
        { apply (ZdSetDictA6.munch_drop_shA WA2 m1 m2 (sp - 288 - 176) 176 MU2);
            [| unfold stk_shz0 in SZ2; exact SZ2 | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia
            | clear; lia].
          apply (ShadowKitA.shz0_sub psegs m1 (sp - 4752) 4752);
            [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia
            | exact SSH1]. }
        assert (SUBW : forall Wx, (forall x, outside (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) x -> outside Wx x) ->
                         sub_fp Wx (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)])) by (intros Wx H; exact H).
        assert (OUTS : forall x, outside (ZdStmtA.strm_ivlsA L pv X ++ [(lo, sp)]) x ->
                         ~ (pv <= x < pv + 112) /\ ~ (lS <= x < hS) /\ ~ (lo <= x < sp)).
        { intros x Hx. apply ZdSetDictA2.outside_appA in Hx as [Hx1 Hx2].
          unfold ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
          exact (conj Hpv (conj (ZdSetDictA2.outside_inA _ _ _ _ Hbl IBS) Hst)). }
        apply (munch_trans _ m m3 m'); [| exact MUb].
        apply (munch_trans _ m m2 m3); [| eapply munch_weaken; [| exact MU3]; apply SUBW; intros x Hx;
                                         destruct (OUTS x Hx) as (O1 & O2 & O3); unfold WH3; cbn [outside];
                                         clear - O1 O2 O3 SPL LS1 LS2; repeat split; try exact I; lia].
        apply (munch_trans _ m m1 m2); [| eapply munch_weaken; [| exact MU2']; apply SUBW; intros x Hx;
                                         destruct (OUTS x Hx) as (O1 & O2 & O3); unfold WA2; cbn [outside];
                                         clear - O1 O2 O3 SPL; repeat split; try exact I; lia].
        eapply munch_weaken; [| exact MU1]. apply SUBW. intros x Hx. destruct (OUTS x Hx) as (O1 & O2 & O3).
        unfold W1. cbn [outside]. clear - O3 SPL. repeat split; try exact I; lia.
      * unfold Fx, ZdSetDictA4.sd_FxA. rewrite EC. cbn [fst snd]. rewrite ZdSetDictA4.load_callA.
        apply (ZdSetDictA4.fin_srepA za zf hdr m' L HA pv S p gh _ X0 1 (ds_strm X0)); [| exact SRb].
        rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.

End Path1.
