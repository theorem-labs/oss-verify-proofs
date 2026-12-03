From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictBrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdSetDictA8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_ckitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_sdcF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_sdcStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Lemma load_genA : forall Y z1 (inb : list Z), ds_strm Y = cstrm_of_call (mkZCall [] 0 z1) ->
  ZdDeqDictU4.sd_load Y inb = set_strm Y (cstrm_of_call (mkZCall inb 0 z1)).
Proof. intros Y z1 inb E. unfold ZdDeqDictU4.sd_load. rewrite E. reflexivity. Qed.

Lemma strm_clrA : forall Y, ds_strm (ZdSetDictA8.clrX Y) = ds_strm Y.
Proof. intros Y. unfold ZdSetDictA8.clrX, clear_hash. cbn [ds_strm set_insert set_block_start set_strstart set_slid set_head set_wrap].
  reflexivity. Qed.

Lemma load_clrA : forall X z1 (inb : list Z),
  ZdDeqDictU4.sd_load (ZdSetDictA8.clrX (set_strm X (cstrm_of_call (mkZCall [] 0 z1)))) inb
  = set_strm (ZdSetDictA8.clrX (set_strm X (cstrm_of_call (mkZCall [] 0 z1)))) (cstrm_of_call (mkZCall inb 0 z1)).
Proof. intros X z1 inb. apply load_genA. rewrite strm_clrA. reflexivity. Qed.

Lemma clr_projA : forall X c,
  let Y := ZdSetDictA8.clrX (set_strm X c) in
  ds_w_size Y = ds_w_size X /\ ds_prev Y = ds_prev X /\ ds_hash_size Y = ds_hash_size X
  /\ ds_lookahead Y = ds_lookahead X /\ ds_wrap Y = 0 /\ ds_strstart Y = 0 /\ ds_block_start Y = 0
  /\ ds_window Y = ds_window X /\ ds_pending_buf Y = ds_pending_buf X /\ LibRepA.def_blksA Y = LibRepA.def_blksA X
  /\ ds_head Y = arr_fill (arr_set (ds_head X) (ds_hash_size X - 1) NIL) 0 (ds_hash_size X - 1) 0.
Proof.
  intros X c Y. unfold Y, ZdSetDictA8.clrX, clear_hash, LibRepA.def_blksA.
  cbn [ds_w_size ds_prev ds_hash_size ds_lookahead ds_wrap ds_strstart ds_block_start ds_window ds_pending_buf ds_head
       ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk
       set_insert set_block_start set_strstart set_slid set_head set_wrap set_strm].
  repeat split.
Qed.

Section Path0c.
Context {rc : runConstT}.

Lemma sd_path0cA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) za zf hdr (m : mem) L HA pv z X S p gh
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
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status X) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_wrap X = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d ->
  (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size X -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev X) i < 65536) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X <= 2 ^ 61 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X ->
  let Fx := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdSetDictA4.sd_FxA X z 0 d in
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
         SA H0 ZA ZF MI RTC CKT ST SPL LIH LHM SP47 SP16 SSH SAP RI RS RF RV RB BI DB DL DP0 DIL IAP RD SOK EW0 L0 WSD
         PB BSS BSR BSE Fx K.
  destruct (ZdSetDictA4.sd_entryA RNG za zf hdr m L HA pv z X S p gh lo sp SA H0 ltac:(clear - SPL; lia) LIH LHM SP47
              SP16 SAP RI ltac:(apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia]) RV RB)
    as (GEO & FP & C56 & CS0 & C48 & C80 & C180 & SZP & SZS & (nxt & avl & outp & cap & NXR & AVR & CPV & CNO & CAO)).
  pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PBf & BL & WR & AP & DI & SH).
  pose proof ZS as ZS0. destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & CAD & _ & _ & _ & _ & ADR & _ & _ & _ & _).
  pose proof RG as (_ & _ & _ & WRR & SSR & _ & _ & _).
  pose proof DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELBS & EWIN & LW & LP & LH & LB & _).
  assert (HS8 : 256 <= ds_hash_size X <= 65536).
  { rewrite EHS. split; [change 256 with (2 ^ 8) | change 65536 with (2 ^ 16)]; apply Z.pow_le_mono_r; lia. }
  assert (PB0 : 0 < arr_len (ds_pending_buf X))
    by (rewrite LB, ELBS; assert (0 < 2 ^ (ds_hash_bits X - 1)) by (apply Z.pow_pos_nonneg; lia); lia).
  pose proof DI as (WR2 & _ & _ & _ & _ & _ & SS0 & _ & SSW & _ & SIH & S47 & SAM & _ & WIH & W47 & WAM & _ & PIH & P47 & PAM
                    & H16 & HIH & H47 & HAM & _ & BIH & B47 & BAM & STI & STA & _ & _).
  rewrite PS in STI, STA. change ZdRepA.DS_SIZE_A with 5968 in SAM.
  rewrite LW in WAM, W47. rewrite LP in PAM, P47. rewrite LH in HAM, H47.
  assert (WS9 : 512 <= ds_w_size X <= 32768).
  { rewrite EWS. split; [change 512 with (2 ^ 9) | change 32768 with (2 ^ 15)]; apply Z.pow_le_mono_r; lia. }
  pose proof (zlength_nonneg d) as DL0.
  destruct (ZdSetDictBrA.slice_atA RNG m dp _ RD ltac:(clear; lia)) as (_ & (DAM & _) & _).
  assert (DPB : dp + Z.max 1 (zlength d) + 8 <= 2 ^ 47) by (clear - DAM; unfold amem_rng, SHB, HIGHMEM_LO in DAM; lia).
  unfold ZdRepA.dsk_apartA in AP.
  rewrite LW in AP. rewrite LP in AP. rewrite LH in AP.
  change ZdRepA.DS_SIZE_A with 5968 in AP.
  cbn [ZdRepA.all_apartA] in AP. destruct AP as (AV & AS & AWr & APr & AHr & _).
  apply Forall_cons_iff in AV as [_ AV]. apply Forall_cons_iff in AV as [AVW AV].
  apply Forall_cons_iff in AV as [AVP AV]. apply Forall_cons_iff in AV as [AVH AV].
  apply Forall_cons_iff in AV as [AVB _].
  apply Forall_cons_iff in AS as [ASW AS]. apply Forall_cons_iff in AS as [ASP AS].
  apply Forall_cons_iff in AS as [ASH AS]. apply Forall_cons_iff in AS as [ASB _].
  apply Forall_cons_iff in AWr as [_ AWr]. apply Forall_cons_iff in AWr as [AWH _].
  apply Forall_cons_iff in APr as [APH _]. apply Forall_cons_iff in AHr as [AHB _].
  cbn [fst snd] in AVW, AVP, AVH, AVB, ASW, ASP, ASH, ASB, AWH, APH, AHB.
  destruct BL as (GS & (bw & EBW & GW) & (bp & EBP & GP) & (bh & EBH & GH) & (bb & EBB & GB) & _).
  pose proof (ZdRepLawsA.in_def_blks X) as (IS & IW & IP & IH & IB).
  specialize (IW bw EBW). specialize (IP bp EBP). specialize (IH bh EBH). specialize (IB bb EBB).
  rewrite LW in GW. rewrite LP in GP. rewrite LH in GH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IW GW) as KW.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IP GP) as KP.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IH GH) as KH.
  pose proof (ZdSetDictBrA.grant_stkA hdr L pv X lo sp _ _ _ H0 SAP IB GB) as KB.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ S _ H0 IS GS) as (lS & hS & IBS & LS1 & LS2 & _).
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ _ _ _ H0 IH GH) as (lH & hH & IBH & LH1 & LH2 & _).
  change ZdRepA.DS_SIZE_A with 5968 in LS2.
  pose proof (ZdSetDictBrA.grant_sliceA RNG m hdr L _ _ _ _ H0 GH IH RB) as SLH.
  rewrite L0 in C180. rewrite EW0 in C48.
  destruct WR as (WRS & WRW & WRP & WRH & WRB & WRZ). rewrite LH in WRH. change ZdRepA.DS_SIZE_A with 5968 in WRS.
  change ZdRepA.DS_SIZE_A with 5968 in S47.
  assert (MSS : MemRel.mapped m S 5968) by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRS | right; exact SIH]).
  assert (MH : MemRel.mapped m (p_head p) (2 * ds_hash_size X))
    by (apply ZdDeflRepA.mapped_of_wr_atA; [exact WRH | right; exact HIH]).
  assert (SB0 : 0 <= S /\ S + 5968 <= 2 ^ 47) by (clear - SAM; unfold amem_rng, SHB, HIGHMEM_LO in SAM; lia).
  assert (HB0 : 0 <= p_head p /\ p_head p + 2 * ds_hash_size X <= 2 ^ 47)
    by (clear - HAM; unfold amem_rng, SHB, HIGHMEM_LO in HAM; lia).
  pose proof (DS6a.ds6a_head _ _ _ _ SC) as C120. pose proof (DS6a.ds6a_ins_h _ _ _ _ SC) as C128.
  pose proof (DS6a.ds6a_hash_size _ _ _ _ SC) as C132.
  assert (C120R : rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 (p_head p)); C4 (Z_to_bv 64 (ds_ins_h X mod 2 ^ 32));
                                              C4 (Z_to_bv 64 (ds_hash_size X))]).
  { apply A_ckitF.rw_cons; [apply A_ckitF.rw_of_cell8; [exact C120 | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia]
                                                   | clear - SB0; lia | clear - SB0; lia]|].
    cbn [csize]. apply A_ckitF.rw_cons.
    - eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [ apply (ZdSetDictA1.cell_eqmodA _ _ _ (ds_ins_h X) _ C128); change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32);
          rewrite Z.mod_mod by (clear; lia); reflexivity
        | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]]; clear; lia.
    - cbn [csize]. eapply A_ckitF.rw_at_eq; [| apply A_ckitF.rw_of_cell4;
        [exact C132 | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]];
        clear; lia. }
  assert (CHL : rw_cells psegs m (p_head p + 2 * (ds_hash_size X - 1))
                  [C2 (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1)))]).
  { pose proof HD as HD'. unfold DS6a.ds6a_headA, MemRel.cells in HD'. rewrite LH in HD'.
    apply ZdSetDictA8.rw_of_cell2A; [exact (HD' (ds_hash_size X - 1) ltac:(clear - HS8; lia))
      | eapply A_ckitF.mapped_sub'; [exact MH | clear - HS8; lia | clear; lia] | clear - HB0 HS8; lia
      | clear - HB0 HS8; lia]. }
  pose proof SH as (SHZ & SHS & SHWn & SHP & SHH & SHPB). rewrite LH in SHH.
  assert (HGEO : asdA_hgeo sp lo pv S (p_head p) (ds_hash_size X)).
  { unfold asdA_hgeo. split; [clear - HIH; lia|]. split; [clear - H16; Z.div_mod_to_equations; lia|].
    split; [exact HAM|]. split; [clear - KH; lia|]. split; [clear - ASH; lia|]. split; [clear - AVH; lia|].
    split; [exact HIH | exact HS8]. }
  destruct (ZdSetDictBrA.slice_atA RNG m _ _ SLH ltac:(clear - HS8; lia)) as (_ & _ & RgH & WsH).
  assert (HFP : asdA_hfp RNG (p_head p) (ds_hash_size X)).
  { split; [exact RgH | apply ZdSetDictA7.wsr_nshzA; [exact WsH | clear - HB0; lia | clear - HS8; lia]]. }
  assert (C152e : rw_cells psegs m (S + 152) [C8 (Z_to_bv 64 (ds_strstart X))]).
  { rewrite <- BSE.
    apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_block_start _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  assert (C172e : rw_cells psegs m (S + 172) [C4 (Z_to_bv 64 (ds_strstart X))]).
  { apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_strstart _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  apply (A_sdcF.asdA_enter0c_ok RNG F fc sp lo pv S Q m za zf (ds_status X) dp (zlength d) (ds_w_size X) (p_head p)
           (ds_hash_size X) (ds_ins_h X mod 2 ^ 32) (ds_strstart X)
           (Z_to_bv 64 (arr_get (ds_head X) (ds_hash_size X - 1)))
           x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           GEO FP HGEO HFP ST MI RTC C56 CS0 C48 C80 C120R C152e C172e C180 CHL SZP SZS SHH ZA ZF SOK
           ltac:(clear - DP0 DPB; lia) ltac:(clear - DL DL0; lia) ltac:(clear - WS9 WSD; lia)
           ltac:(apply Z.mod_pos_bound; clear; lia) ltac:(clear - SSR; lia)).
  intros m1 jA jB t0 t1e a3 a4 a5 a6 a7 MU1 WM1 MI1 RT1 ST1 FR1 C561 CS01 C481 C801 C1201 C1521 C1721 C1801
         CHL1 SZP1 SZS1 SZH1.
  pose proof HGEO as (HG1 & HG2 & HG3 & HG4 & HG5 & HG6 & HG7 & HG8).
  pose proof FP as (FP1 & FP2 & FP3 & FP4 & FP5 & FP6).
  pose (W1 := [(sp - 288, sp); (S + 48, S + 52); (p_head p + 2 * (ds_hash_size X - 1), p_head p + 2 * ds_hash_size X)]).
  assert (MU1w : munch W1 m m1) by exact MU1.
  assert (BAND1 : forall x, SHB <= x < HIGHMEM_LO -> outside W1 x).
  { intros x Hx. unfold W1. cbn [outside]. clear - Hx G4 G11 HG3 HS8. unfold amem_rng in G11, HG3.
    repeat split; try exact I; lia. }
  assert (DJS : forall u v, S <= u -> v <= S + 5968 -> u < v -> dp + zlength d <= u \/ v <= dp).
  { intros u v A1 A2 A3. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_blksA L (LibRepA.def_blksA X)) u v dp (zlength d) DL0);
      [intros x Hx; exact (proj2 (IAP x Hx)) | | exact A3].
    intros x Hx. apply (ZdSetDictBrA.grant_fpA hdr L _ _ S ZdRepA.DS_SIZE_A x H0 IS GS).
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. clear - Hx A1 A2. lia. }
  assert (DJH : forall u v, p_head p <= u -> v <= p_head p + 2 * ds_hash_size X -> u < v -> dp + zlength d <= u \/ v <= dp).
  { intros u v A1 A2 A3. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_blksA L (LibRepA.def_blksA X)) u v dp (zlength d) DL0);
      [intros x Hx; exact (proj2 (IAP x Hx)) | | exact A3].
    intros x Hx. apply (ZdSetDictBrA.grant_fpA hdr L _ _ (p_head p) (2 * ds_hash_size X) x H0 IH GH). clear - Hx A1 A2. lia. }
  assert (DJP : forall u v, pv <= u -> v <= pv + 112 -> u < v -> dp + zlength d <= u \/ v <= dp).
  { intros u v A1 A2 A3. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.fp_disj (LibRepA.fp_strmA pv) u v dp (zlength d) DL0);
      [intros x Hx; exact (proj1 (IAP x Hx)) | | exact A3].
    intros x Hx. unfold LibRepA.fp_strmA. clear - Hx A1 A2. lia. }
  assert (ELB : Z.of_nat (length (Stdio.to_bytes d)) = zlength d) by (unfold Stdio.to_bytes; rewrite length_map; reflexivity).
  assert (SSH1 : shz0 psegs m1 (sp - 4752) 4752).
  { unfold stk_shz0 in SSH.
    apply (A_u32.shz0_munch psegs W1 m m1); [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia
                                            | clear; lia | exact BAND1 | exact SSH | exact MU1w]. }
  assert (CKT1 : Ck6aStmt.ck_tabs_shz0 m1).
  { destruct CKT as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
    split; [apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K1 | exact MU1w]|].
    split; [apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K2 | exact MU1w]|].
    apply (A_u32.shz0_munch psegs W1 m m1); [clear; lia | clear; lia | clear; lia | exact BAND1 | exact K3 | exact MU1w]. }
  assert (RV1 : ZdStmtA.slice_okA RNG m1 pv 112) by exact (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ RV MU1w WM1 BAND1).
  assert (RB1 : forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk ->
                  ZdStmtA.slice_okA RNG m1 (snd (fst blk)) (snd blk))
    by (intros b blk Hb Hl; exact (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ (RB b blk Hb Hl) MU1w WM1 BAND1)).
  assert (RD1 : ZdStmtA.slice_okA RNG m1 dp (Z.max 1 (zlength d)))
    by exact (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ RD MU1w WM1 BAND1).
  assert (SLH1 : ZdStmtA.slice_okA RNG m1 (p_head p) (2 * ds_hash_size X))
    by exact (ZdSetDictA2.slice_munchA RNG m m1 W1 _ _ SLH MU1w WM1 BAND1).
  assert (BI1 : bytes_at psegs m1 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI | exact MU1w |]. rewrite ELB. unfold W1. cbn [disjoint_from].
    split; [clear - DIL SPL; lia|]. split; [apply DJS; clear; lia|]. split; [apply DJH; clear - HS8; lia | exact I]. }
  assert (SH1 : ZdRepA.dsk_shA m1 X S p)
    by exact (ZdSetDictA2.dsk_shA_munchA m m1 W1 X X S p SH MU1w BAND1 DI DZ eq_refl eq_refl eq_refl eq_refl).
  destruct (ZdSetDictBrA.slice_atA RNG m1 (p_head p) (2 * (ds_hash_size X - 1))
              (ZdSetDictBrA.slice_subA RNG m1 (p_head p) (2 * ds_hash_size X) (p_head p) (2 * (ds_hash_size X - 1)) SLH1
                 ltac:(clear; lia) ltac:(clear - HS8; lia)) ltac:(clear - HS8; lia))
    as (SZh & AWh & RGh & WSh).
  assert (MH1 : MemRel.mapped m1 (p_head p) (2 * (ds_hash_size X - 1))).
  { assert (MH1' : MemRel.mapped m1 (p_head p) (2 * ds_hash_size X))
      by (apply ZdDeflRepA.mapped_of_wr_atA; [exact (wr_at_transport psegs m m1 _ _ WRH WM1) | right; exact HIH]).
    eapply A_ckitF.mapped_sub'; [exact MH1' | clear; lia | clear - HS8; lia]. }
  destruct (AsanMemset6a.am_rwc_of_mapped m1 (p_head p) (2 * (ds_hash_size X - 1)) MH1 ltac:(clear - HB0; lia)
              ltac:(clear - HS8; lia) ltac:(clear - HB0; lia)) as (jh & JH).
  assert (SST1 : shz0 psegs m1 (sp - 288 - 4096) 4096).
  { apply (ShadowKitA.shz0_sub psegs m1 (sp - 4752) 4752);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia | exact SSH1]. }
  assert (MAPW : MemRel.mapped m1 (sp - 288 - 4096) 4096)
    by (apply (A_dkitF.stk_mappedA m1 lo (sp - 288)); [exact ST1 | exact LIH | clear - SPL; lia | clear; lia]).
  assert (RSTKW : rng RNG (sp - 288 - 4096) 4096)
    by (apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia]).
  eapply (A_dkitF.amsR AsanCalleeR6a.asan_memset_run6aR_ok RNG Q _ F fc)
    with (spc := sp - 288) (D := p_head p) (c := 0) (n := 2 * (ds_hash_size X - 1)) (junk := jh);
    [ reflexivity | clear - G3 G4; unfold HIGHMEM_LO in G4; lia | clear - HB0; lia | clear - HB0; lia
    | clear - HS8; lia | clear; lia | exact JH | intros _; exact (conj SZh AWh) | exact RT1 | exact MI1
    | unfold Callee6a.AM_STK; clear - LHM SPL; lia | clear - G3; lia | exact SST1 | exact MAPW
    | unfold Callee6a.AM_STK; clear - KH SPL HS8; lia | exact FP1 | exact RSTKW | exact RGh | intros _; exact WSh | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 DC MU2 WM2 SZ2 MI2.
  rewrite MState.ret_pc_even by (unfold A_SD_RA_MS; clear; lia).
  pose (WA2 := [(p_head p, p_head p + 2 * (ds_hash_size X - 1)); (sp - 288 - 4096, sp - 288)]).
  assert (MU2s : munch (WA2 ++ [ZdSetDictA6.sh_ivl (sp - 288 - 4096) 4096]) m1 m2) by exact MU2.
  assert (SZ2' : shz0 psegs m2 (sp - 288 - 4096) 4096) by exact SZ2.
  assert (AL : (sp - 288 - 4096) mod 8 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
  assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO -> outside WA2 x).
  { intros x Hx. unfold WA2. cbn [outside]. clear - Hx HG3 HS8 LHM SPL. unfold amem_rng in HG3.
    repeat split; try exact I; lia. }
  assert (MU2' : munch WA2 m1 m2)
    by exact (ZdSetDictA6.munch_drop_shA WA2 m1 m2 (sp - 288 - 4096) 4096 MU2s SST1 SZ2'
                ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear - SP47; lia) ltac:(clear; lia)).
  assert (DX : forall P len, 0 <= len -> amem_rng P len ->
                 (P + len <= p_head p \/ p_head p + 2 * (ds_hash_size X - 1) <= P) ->
                 (P + len <= sp - 288 - 4096 \/ sp - 288 <= P) ->
                 disjoint_from (WA2 ++ [ZdSetDictA6.sh_ivl (sp - 288 - 4096) 4096]) P len).
  { intros P len LN0 AM SD1 SD2. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdSetDictU3.disj_app.
    - unfold WA2. cbn [disjoint_from]. split; [exact SD1 | split; [exact SD2 | exact I]].
    - apply ZdSetDictA7.sh_apartA; [clear - LHM SPL; lia | clear - SP47; lia | clear; lia | exact LN0 | exact AM]. }
  assert (ST2 : stk psegs m2 lo (sp - 288)) by exact (A_dkitF.stk_wmonoA m1 m2 lo (sp - 288) ST1 LIH WM2).
  assert (RT2 : rt_cellsA m2).
  { apply (A_hclearA.rt_cellsA_munch _ m1 m2 RT1 MU2s WM2). intros x Hx.
    apply ZdSetDictA2.outside_app_introA.
    - unfold WA2. cbn [outside]. clear - Hx HG7 LHM SPL. unfold HIGHMEM_LO in *. repeat split; try exact I; lia.
    - unfold ZdSetDictA6.sh_ivl. cbn [outside]. split; [| exact I]. clear - Hx LHM SPL.
      unfold shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia.
      assert (0 <= (sp - 288 - 4096) / 2 ^ 3) by (apply Z.div_pos; lia). lia. }
  assert (FR2 : asdA_cframe sp m2 jA jB pv S x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
  { unfold asdA_cframe in *. eapply rw_cells_transport; [exact FR1 | exact MU2s | exact WM2 |]. cbn [cells_size csize].
    apply DX; [clear; lia | unfold amem_rng; right; clear - G4 G3; cbn; lia | clear - KH SPL; cbn; lia | clear; lia]. }
  assert (CPV2 : rw_cells psegs m2 pv [C8 (Z_to_bv 64 nxt); C4 (Z_to_bv 64 avl)]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact CPV | exact MU1w | exact WM1 |] | exact MU2s | exact WM2 |].
    - unfold W1. cbn [disjoint_from cells_size csize]. clear - G8 SPL G13 HG6 HS8. repeat split; try exact I; lia.
    - cbn [cells_size csize].
      apply DX; [clear; lia | unfold amem_rng in *; clear - G7; lia | clear - HG6 HS8; lia | clear - G8 SPL; lia]. }
  assert (C802 : rw_cells psegs m2 (S + 80) [C4 (Z_to_bv 64 (ds_w_size X))]).
  { eapply rw_cells_transport; [exact C801 | exact MU2s | exact WM2 |]. cbn [cells_size csize].
    apply DX; [clear; lia | unfold amem_rng in *; clear - G11; lia | clear - HG5 HS8; lia | clear - G12 SPL; lia]. }
  assert (C482 : rw_cells psegs m2 (S + 48) [C4 (Z_to_bv 64 0)]).
  { eapply rw_cells_transport; [exact C481 | exact MU2s | exact WM2 |]. cbn [cells_size csize].
    apply DX; [clear; lia | unfold amem_rng in *; clear - G11; lia | clear - HG5 HS8; lia | clear - G12 SPL; lia]. }
  assert (CHL2 : rw_cells psegs m2 (p_head p + 2 * (ds_hash_size X - 1)) [C2 (Z_to_bv 64 0)]).
  { eapply rw_cells_transport; [exact CHL1 | exact MU2s | exact WM2 |]. cbn [cells_size csize].
    apply DX; [clear; lia | unfold amem_rng in *; clear - HG3 HS8; lia | clear; lia | clear - KH SPL HS8; lia]. }
  assert (TS2 : forall off cs, rw_cells psegs m (S + off) cs -> 52 <= off -> off + Z.of_nat (cells_size cs) <= 5968 ->
                  rw_cells psegs m2 (S + off) cs).
  { intros off cs H O1 O2.
    eapply rw_cells_transport; [eapply rw_cells_transport; [exact H | exact MU1w | exact WM1 |] | exact MU2s | exact WM2 |].
    - unfold W1. cbn [disjoint_from]. clear - O1 O2 G12 SPL HG5 HS8. repeat split; try exact I; lia.
    - apply DX; [clear; lia | unfold amem_rng in *; clear - G11 O1 O2; lia | clear - HG5 HS8 O1 O2; lia
                | clear - G12 SPL O1 O2; lia]. }
  assert (C1522 : rw_cells psegs m2 (S + 152) [C8 (Z_to_bv 64 (ds_block_start X))]).
  { apply TS2; [| clear; lia | cbn [cells_size csize]; clear; lia].
    apply A_ckitF.rw_of_cell8; [exact (DS6a.ds6a_block_start _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  assert (C1722 : rw_cells psegs m2 (S + 172) [C4 (Z_to_bv 64 (ds_strstart X))]).
  { apply TS2; [| clear; lia | cbn [cells_size csize]; clear; lia].
    apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_strstart _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  assert (C59322 : rw_cells psegs m2 (S + 5932) [C4 (Z_to_bv 64 (ds_insert X))]).
  { apply TS2; [| clear; lia | cbn [cells_size csize]; clear; lia].
    apply A_ckitF.rw_of_cell4; [exact (DS6a.ds6a_insert _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  assert (C59602 : rw_cells psegs m2 (S + 5960) [C4 (Z_to_bv 64 (ds_slid X))]).
  { apply TS2; [| clear; lia | cbn [cells_size csize]; clear; lia].
    apply A_ckitF.rw_of_cell4; [exact (dsl_slid Segs6a.s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc
                                         AddrAU.d_static_bl_desc _ _ _ _ SC)
      | eapply A_ckitF.mapped_sub'; [exact MSS | clear; lia | clear; lia] | clear - SB0; lia | clear - SB0; lia]. }
  assert (SZP2 : shz0 psegs m2 pv 112).
  { apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [exact SZP1 | exact MU2s | exact BAND2
      | clear - G5; lia | unfold amem_rng, SHB in G7; clear - G7; lia | clear; lia
      | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL | reflexivity | clear - G8 SPL; lia]. }
  assert (SZS2 : shz0 psegs m2 S 5968).
  { apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [exact SZS1 | exact MU2s | exact BAND2
      | clear - G9; lia | unfold amem_rng, SHB in G11; clear - G11; lia | clear; lia
      | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL | reflexivity | clear - G12 SPL; lia]. }
  assert (SH2 : ZdRepA.dsk_shA m2 X S p).
  { apply (ZdSetDictA6.dsk_shA_callA m1 m2 WA2 (sp - 288 - 4096) 4096 X X S p SH1 MU2s BAND2
             ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl);
      try exact DI; try exact DZ; try reflexivity.
    + rewrite PS. clear - G8 SPL; lia.
    + clear - G12 SPL; lia.
    + rewrite LW. clear - KW SPL; lia.
    + rewrite LP. clear - KP SPL; lia.
    + rewrite LH. clear - KH SPL; lia.
    + clear - KB SPL; lia. }
  assert (CKT2 : Ck6aStmt.ck_tabs_shz0 m2).
  { destruct CKT1 as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
    split; [apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [exact K1 | exact MU2s | exact BAND2
            | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
            | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]|].
    split; [apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [exact K2 | exact MU2s | exact BAND2
            | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
            | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]|].
    apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [exact K3 | exact MU2s | exact BAND2
      | clear; lia | clear; lia | clear; lia | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL
      | reflexivity | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia]. }
  assert (BI2 : bytes_at psegs m2 dp (Stdio.to_bytes d)).
  { eapply bytes_at_transport; [exact BI1 | exact MU2s |]. rewrite ELB.
    apply DX; [exact DL0 | unfold amem_rng in *; clear - DAM DL0; lia | apply DJH; clear - HS8; lia
              | clear - DIL SPL; lia]. }
  assert (RD2 : ZdStmtA.slice_okA RNG m2 dp (Z.max 1 (zlength d))).
  { apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 4096) 4096 dp _ RD1 MU2s WM2 BAND2
             ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
    clear - DIL SPL DL0. lia. }
  assert (RV2 : ZdStmtA.slice_okA RNG m2 pv 112).
  { apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 4096) 4096 pv 112 RV1 MU2s WM2 BAND2
             ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
    clear - G8 SPL. lia. }
  assert (RB2 : forall b blk, In b (LibRepA.def_blksA X) -> L b = Some blk ->
                  ZdStmtA.slice_okA RNG m2 (snd (fst blk)) (snd blk)).
  { intros b blk Hb Hl.
    apply (ZdSetDictA6.slice_callA RNG m1 m2 WA2 (sp - 288 - 4096) 4096 _ _ (RB1 b blk Hb Hl) MU2s WM2 BAND2
             ltac:(clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia) ltac:(clear; lia) AL eq_refl).
    pose proof (ZdSetDictA7.blk_sideA L pv X lo sp b blk SAP Hb Hl) as BS. clear - BS SPL. lia. }
  assert (SSH2 : shz0 psegs m2 (sp - 4752) 4464).
  { replace 4464 with (368 + 4096) by reflexivity.
    apply (ShadowKitA.shz0_app psegs m2 (sp - 4752) 368 4096);
      [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear - SP16; Z.div_mod_to_equations; lia
      | clear - SP16; Z.div_mod_to_equations; lia | clear - SP47; lia | |].
    - apply (ZdSetDictA6.shz0_callA m1 m2 WA2 (sp - 288 - 4096) 4096); [| exact MU2s | exact BAND2
        | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia | clear; lia
        | clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | exact AL | reflexivity | clear; lia].
      apply (ShadowKitA.shz0_sub psegs m1 (sp - 4752) 4752);
        [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear; lia | clear; lia | clear; lia | clear - SP47; lia | exact SSH1].
    - replace (sp - 4752 + 368) with (sp - 288 - 4096) by (clear; lia). exact SZ2'. }
  apply (A_sdcF.asdA_clr_ok RNG F fc sp lo pv S Q m2 dp (zlength d) (ds_w_size X) nxt avl (ds_block_start X)
           (ds_strstart X) (ds_insert X) (ds_slid X) jA jB
           x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
           GEO FP ST2 MI2 RT2 FR2 CPV2 C802 C1522 C1722 C59322 C59602 SZP2 SZS2 ltac:(clear - DP0 DPB; lia)
           ltac:(clear - DL DL0; lia) ltac:(clear - WS9 WSD; lia) NXR AVR ltac:(clear - DP0 DPB DL0; lia)).
  intros m3 jA3 j403 j643 jB3 t13 a23 a43 a53 MU3 WM3 MI3 RT3 ST3 FR3 CPV3 C803 C1523 C1723 C59323 C59603 SZP3 SZS3.
  pose (WH3 := [(sp - 288, sp); (pv, pv + 12); (S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936);
                (S + 5960, S + 5964)]).
  assert (MU3w : munch WH3 m2 m3) by exact MU3.
  assert (BAND3 : forall x, SHB <= x < HIGHMEM_LO -> outside WH3 x).
  { intros x Hx. unfold WH3. cbn [outside]. clear - Hx G4 G7 G11. unfold amem_rng in G7, G11.
    repeat split; try exact I; lia. }
  assert (DJD : disjoint_from WH3 dp (zlength d)).
  { unfold WH3. cbn [disjoint_from].
    split; [clear - DIL SPL; lia|]. split; [apply DJP; clear; lia|].
    split; [apply DJS; clear; lia|]. split; [apply DJS; clear; lia|]. split; [apply DJS; clear; lia|].
    split; [apply DJS; clear; lia | exact I]. }
  pose proof (ZdSetDictA5.dict_tailA RNG m2 m3 WH3 L pv X lo sp dp d (ds_w_size X) BI2 DB DL DP0 DIL IAP RD2
                ltac:(clear - WS9; lia) MU3w WM3 DJD BAND3) as DT.
  assert (EB : (ds_w_size X <=? zlength d) = true) by (apply Z.leb_le; exact WSD).
  assert (EIB : (if ds_w_size X <=? zlength d then zskipn (zlength d - ds_w_size X) d else d)
                = zskipn (zlength d - ds_w_size X) d) by (rewrite EB; reflexivity).
  assert (EDP : asd_dp dp (zlength d) (ds_w_size X) = dp + (zlength d - ds_w_size X))
    by (unfold asd_dp; rewrite EB; reflexivity).
  assert (EDL : asd_dl (zlength d) (ds_w_size X) = ds_w_size X) by (unfold asd_dl; rewrite EB; reflexivity).
  cbv zeta in DT. rewrite EIB, EDP, EDL in DT.
  destruct DT as (ELN & BI3 & DB3 & DL3 & I03 & IL3 & IAP3 & RD3 & LEd & DPI & EIE).
  set (inb := zskipn (zlength d - ds_w_size X) d) in *.
  set (inp := dp + (zlength d - ds_w_size X)) in *.
  destruct (clr_projA X (cstrm_of_call (mkZCall [] 0 z))) as (QWS & QPV & QHS & QLA & QWR & QSS & QBS & QWN & QPB & QDB & QHD).
  set (X0 := ZdSetDictA8.clrX (set_strm X (cstrm_of_call (mkZCall [] 0 z)))) in *.
  assert (SIV0 : ZdStmtA.strm_ivlsA L pv X0 = ZdStmtA.strm_ivlsA L pv X)
    by (unfold ZdStmtA.strm_ivlsA; rewrite QDB; reflexivity).
  pose (Wapp := [(sp - 288 - 4096, sp); (pv, pv + 12); (S + 48, S + 52); (S + 152, S + 160); (S + 172, S + 176);
                 (S + 5932, S + 5936); (S + 5960, S + 5964); (p_head p, p_head p + 2 * ds_hash_size X)]).
  assert (MU : munch Wapp m m3).
  { apply (munch_trans _ m m2 m3); [apply (munch_trans _ m m1 m2) |].
    - eapply munch_weaken; [| exact MU1w]. intros x Hx. unfold Wapp in Hx. unfold W1.
      cbn [outside] in Hx |- *. clear - Hx HS8. intuition lia.
    - eapply munch_weaken; [| exact MU2']. intros x Hx. unfold Wapp in Hx. unfold WA2.
      cbn [outside] in Hx |- *. clear - Hx HS8. intuition lia.
    - eapply munch_weaken; [| exact MU3w]. intros x Hx. unfold Wapp in Hx. unfold WH3.
      cbn [outside] in Hx |- *. clear - Hx. intuition lia. }
  pose proof (wmono_trans psegs m m2 m3 (wmono_trans psegs m m1 m2 WM1 WM2) WM3) as WM.
  assert (CAD3 : rw_cells psegs m3 (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))]).
  { eapply rw_cells_transport; [exact CAD | exact MU | exact WM |]. unfold Wapp. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13 HG6. repeat split; try exact I; lia. }
  assert (CNO3 : rw_cells psegs m3 (pv + 24) [C8 (Z_to_bv 64 outp)]).
  { eapply rw_cells_transport; [exact CNO | exact MU | exact WM |]. unfold Wapp. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13 HG6. repeat split; try exact I; lia. }
  assert (CAO3 : rw_cells psegs m3 (pv + 32) [C4 (Z_to_bv 64 cap)]).
  { eapply rw_cells_transport; [exact CAO | exact MU | exact WM |]. unfold Wapp. cbn [disjoint_from cells_size csize].
    clear - G8 SPL G13 HG6. repeat split; try exact I; lia. }
  assert (ZS3 : ZRepA.zsrepA ZdRepA.zmsg_defA za zf m3 pv S z).
  { rewrite <- (ZdSetDictA3.zs_set_adler_idA z).
    apply (ZdSetDictA3.zsrep_storeA _ za zf m m3 pv S z Wapp (Z_to_bv 64 inp) (Z_to_bv 64 (ds_w_size X)) (zs_adler z)
             ZS MU WM); [| | exact CPV3 | exact CAD3 | exact ADR].
    - unfold Wapp. cbn [disjoint_from]. clear - G8 SPL G13 HG6. repeat split; try exact I; lia.
    - unfold Wapp. cbn [disjoint_from]. clear - G8 SPL G13 HG6. repeat split; try exact I; lia. }
  assert (C483 : rw_cells psegs m3 (S + 48) [C4 (Z_to_bv 64 0)]).
  { eapply rw_cells_transport; [exact C482 | exact MU3w | exact WM3 |]. unfold WH3. cbn [disjoint_from cells_size csize].
    clear - G12 SPL G13. repeat split; try exact I; lia. }
  assert (CL3 : MemRel.cell Segs6a.s6a_segs m3 (p_head p + 2 * (ds_hash_size X - 1)) 2 0).
  { apply ZdSetDictA8.cell_of_rw2A.
    eapply rw_cells_transport; [exact CHL2 | exact MU3w | exact WM3 |]. unfold WH3. cbn [disjoint_from cells_size csize].
    clear - KH SPL HG5 HG6 HS8. repeat split; try exact I; lia. }
  assert (CR3 : MemRel.cells Segs6a.s6a_segs m3 (p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0)).
  { apply ZdSetDictA8.cells_zeroA; [clear - HS8; lia | clear - HB0; lia | clear - HB0; lia |].
    eapply rw_cells_transport; [exact DC | exact MU3w | exact WM3 |]. unfold WH3. cbn [disjoint_from cells_size csize].
    clear - KH SPL HG5 HG6 HS8. repeat split; try exact I; lia. }
  assert (ELH : arr_len (ds_head X0) = arr_len (ds_head X)) by (rewrite QHD, arr_len_fill, arr_len_set; reflexivity).
  assert (SH3 : ZdRepA.dsk_shA m3 X0 S p)
    by exact (ZdSetDictA2.dsk_shA_munchA m2 m3 WH3 X X0 S p SH2 MU3w BAND3 DI DZ (f_equal arr_len QWN)
                (f_equal arr_len QPV) ELH (f_equal arr_len QPB)).
  assert (SA3 : ZdRepA.srep_defA_at_hz za zf hdr m3 L HA pv z X0 S p gh).
  { apply (ZdSetDictA8.srep_clrA za zf hdr m m3 L HA pv z (set_strm X (cstrm_of_call (mkZCall [] 0 z))) S p gh Wapp
             (ZdSetDictA3.srep_set_strmA _ _ _ _ _ _ _ _ _ _ _ _ _ SA) MU WM);
      [| | | | | | | | exact SH3 | exact ZS3 | exact C483 | exact C1523 | exact C1723 | exact C59323 | exact C59603 | exact CL3
      | exact CR3].
    - unfold Wapp. cbn [disjoint_from]. clear - G12 G13 SPL HG5 HS8. repeat split; try exact I; lia.
    - unfold Wapp. cbn [disjoint_from]. clear - G12 G13 SPL HG5 HS8. repeat split; try exact I; lia.
    - unfold Wapp. cbn [disjoint_from]. clear - G12 G13 SPL HG5 HS8. repeat split; try exact I; lia.
    - unfold Wapp. cbn [disjoint_from]. clear - G12 G13 SPL HG5 HS8. repeat split; try exact I; lia.
    - unfold Wapp. cbn [disjoint_from]. clear - G12 G13 SPL HG5 HS8. repeat split; try exact I; lia.
    - change (disjoint_from Wapp (p_window p) (arr_len (ds_window X))). rewrite LW.
      unfold Wapp. cbn [disjoint_from]. clear - KW SPL AVW ASW AWH. repeat split; try exact I; lia.
    - change (disjoint_from Wapp (p_prev p) (2 * arr_len (ds_prev X))). rewrite LP.
      unfold Wapp. cbn [disjoint_from]. clear - KP SPL AVP ASP APH. repeat split; try exact I; lia.
    - change (disjoint_from Wapp (p_pending_buf p) (arr_len (ds_pending_buf X))).
      unfold Wapp. cbn [disjoint_from]. clear - KB SPL AVB ASB AHB. repeat split; try exact I; lia. }
  assert (SSH3 : stk_shz0 psegs m3 (sp - 288) 4464).
  { unfold stk_shz0.
    apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear - LHM SPL; unfold HIGHMEM_LO in LHM; lia | clear - SP47; lia
                                              | clear; lia | exact BAND3 | | exact MU3w].
    replace (sp - 288 - 4464) with (sp - 4752) by (clear; lia). exact SSH2. }
  assert (CKT3 : Ck6aStmt.ck_tabs_shz0 m3).
  { destruct CKT2 as (K1 & K2 & K3). unfold Ck6aStmt.ck_tabs_shz0.
    split; [apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K1
                                                     | exact MU3w]|].
    split; [apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K2
                                                     | exact MU3w]|].
    apply (A_u32.shz0_munch psegs WH3 m2 m3); [clear; lia | clear; lia | clear; lia | exact BAND3 | exact K3 | exact MU3w]. }
  assert (RV3 : ZdStmtA.slice_okA RNG m3 pv 112) by exact (ZdSetDictA2.slice_munchA RNG m2 m3 WH3 _ _ RV2 MU3w WM3 BAND3).
  assert (RB3 : forall b blk, In b (LibRepA.def_blksA X0) -> L b = Some blk ->
                  ZdStmtA.slice_okA RNG m3 (snd (fst blk)) (snd blk))
    by (intros b blk Hb Hl; rewrite QDB in Hb; exact (ZdSetDictA2.slice_munchA RNG m2 m3 WH3 _ _ (RB2 b blk Hb Hl) MU3w WM3 BAND3)).
  apply (ZdSetDictA2.sd_body_evtA RNG F fc za zf hdr m3 L HA pv z X0 S p gh inb inp lo sp cap outp Q nxt avl
           0 jA3 j403 j643 jB3 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x3 x4 t0' t13 t2' x9 (Z_to_bv 64 inp) a23 (Z_to_bv 64 (ds_w_size X)) a43 a53 a6' a7'
           (Z_to_bv 64 (zlength d)) x21 x24 t3' t4' t5' t6'
           GEO FP ST3 MI3 RT3 FR3 NXR AVR ltac:(clear; lia) SA3 H0).
  - unfold ZdDeflRepA.zs_cursorsA. rewrite ELN. apply A_ckitF.rw_split1 in CPV3 as [CNI3 CAI3].
    split; [rewrite Z.add_0_r; exact CNI3|]. split; [eapply A_ckitF.rw_at_eq; [| exact CAI3]; cbn; clear; lia|].
    split; [exact CNO3 | exact CAO3].
  - exact BI3.
  - exact CKT3.
  - clear - SPL; lia.
  - exact LHM.
  - exact SSH3.
  - rewrite SIV0. exact SAP.
  - exact RI.
  - exact RS.
  - apply (rng_sub RNG (sp - 4752) 4752); [exact RF | clear; lia | clear; lia].
  - exact RV3.
  - exact RB3.
  - exact I03.
  - exact IL3.
  - rewrite QDB. exact IAP3.
  - exact RD3.
  - exact DB3.
  - exact DL3.
  - exact QWR.
  - rewrite QLA. exact L0.
  - intros i Hi. rewrite QWS in Hi. rewrite QPV. exact (PB i Hi).
  - intros i Hi. rewrite QHS in Hi. rewrite QHD.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - LH HS8 Hi; lia). clear; lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI. rewrite QSS, QBS. clear; lia.
  - rewrite QSS, QBS. clear - DL3. lia.
  - intros m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 MUb WMb MIb RTb STb SRb.
    rewrite SIV0 in MUb.
    apply (K m' u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6); [| exact (wmono_trans psegs m m3 m' WM WMb) | exact MIb
                                                     | exact RTb | exact STb |].
    + apply (munch_trans _ m m3 m'); [| exact MUb].
      eapply munch_weaken; [| exact MU]. intros x Hx.
      apply ZdSetDictA2.outside_appA in Hx as [Hx1 Hx2].
      unfold ZdStmtA.strm_ivlsA in Hx1. cbn [outside] in Hx1, Hx2. destruct Hx1 as [Hpv Hbl]. destruct Hx2 as [Hst _].
      pose proof (ZdSetDictA2.outside_inA _ _ _ _ Hbl IBS) as NS.
      pose proof (ZdSetDictA2.outside_inA _ _ _ _ Hbl IBH) as NH.
      unfold Wapp. cbn [outside]. clear - Hpv Hst NS NH SPL LS1 LS2 LH1 LH2 HS8. repeat split; try exact I; lia.
    + unfold Fx, ZdSetDictA4.sd_FxA. rewrite (ZdSetDictA8.cut_clrA X z d WSD). cbn [fst snd]. rewrite load_clrA.
      apply (ZdSetDictA4.fin_srepA za zf hdr m' L HA pv S p gh _ X0 0 (ds_strm X0)); [| exact SRb].
      rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.

End Path0c.
