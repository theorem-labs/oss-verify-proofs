(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameA FrameOccA CalleeR6a DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdEndWalk1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtA ZcHkStmtA ZcDeflStmtA ZcLiftA ZcC2TopA1 ZcC2TopA5 ZcC2LoopA1 ZcC2LoopA2 ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EntA3 ZcC2EntA4 ZcC2KeepA CompressClientWrapAU ZcMainKitA ZcHkStmtAE CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogC2D. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac disj_any H := first [ exact H | (left; disj_any H) | (right; disj_any H) ].
Local Ltac disj_pick H := first [ disj_any H | (destruct H as [H|H]; [disj_pick H | disj_pick H]) | tauto ].

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcC2CurA ZcC2LoopA3 ZcDeflA1K CompressEndStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZLogCompress.
Lemma nl_boundsA : forall {rc : runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem)
    (NL : list ablk3) x,
  AM.AHEAP AI L RNG st LBk m -> (forall blk, In blk NL -> In (to_ablock blk) LBk) ->
  in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x ->
  AB.AIMG_HI <= x < ATOP /\ (x < AB.KLS \/ 17594333495296 <= x).    
Proof.
  intros rc AI L RNG st LBk m NL x HA HNL. induction NL as [|blk NL' IH]; cbn [map in_franges]; [intros []|].
  intros [H|H]; [| exact (IH (fun b Hb => HNL b (or_intror Hb)) H)].
  pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HA (HNL blk (or_introl eq_refl))) as (B1 & _ & B3).
  destruct blk as [[pb Ab] kb].
  pose proof (AM.AI_block AI _ _ _ _ _ pb Ab kb HA (HNL _ (or_introl eq_refl))) as (_ & (BK & _) & _).
  unfold AB.ablk in BK. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in B1, B3, H. lia.
Qed.

 
Lemma nl_apartA : forall {rc : runConstT} (AI : AM.AMallocIface) L RNG st (LBk : list AB.ablock) (m : mem)
    (NL : list ablk3) (B : AB.ablock) x,
  AM.AHEAP AI L RNG st LBk m -> In B LBk ->
  (forall blk, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> B) ->
  AB.ab_addr B <= x < AB.ab_addr B + AB.ab_size B ->
  ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x.
Proof.
  intros rc AI L RNG st LBk m NL B x HA IN HNL Hx. induction NL as [|blk NL' IH]; cbn [map in_franges]; [intros []|].
  intros [H|H]; [| exact (IH (fun b Hb => HNL b (or_intror Hb)) H)].
  destruct (HNL blk (or_introl eq_refl)) as (INb & NEb).
  pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA INb IN NEb) as D.
  destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in D, H. lia.
Qed.

Section MainA.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Variable marked : mem -> AM.AMallocIface.
  Hypothesis marked_ci : forall entry, AM.aci (marked entry) = AM.aci AI.
  Hypothesis marked_heap : forall entry L R st bs m,
    AM.AHEAP (marked entry) L R st bs m <-> AHEAPa L R st bs m /\ CompressClientShadowAU.keep entry m.
  Hypothesis DEND : forall entry, CompressEndStmtA.deflateEnd_hkA (marked entry) RESV ZcHkStmtA.HKA_ZC req_zc.
  Hypothesis DEF : ZdDeflW4A.deflate_hkA1 AI ZcHkStmtA.HKA_ZC.
  Hypothesis HHB : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (AB.mkABlock (AB.ABHeap p) A n) LB ->
    A + n <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= A.
  Lemma c2m_exitA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem) (ev : word)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (fc : bv 32)
      (lo dst dlc src dlen level : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m)
      (HCI : A_hookStmt.hook_ciA (CompressClientWrapAU.AM.aci AI)),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegsAUS m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegsAUS m SP 65472)
      (SW : ShadowWrA.stk_shw psegsAUS m SP 65472)
      (TP : tp = Z_to_bv 64 RATP_A)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (FRM : frm0 fc)
      (FRE : Forall (fun r : Z => In [ABase.AFREE_PC; r] (ABase.al_U L)) A_d2wStmt.D2W_FREE_RAS)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (RIM : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo))
      (RIS : rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo))
      (INB : bytes_at psegsAUS m src (Stdio.to_bytes inb))
      (INBB : Forall (fun b : Z => 0 <= b < 256) inb)
      (INL : zlength inb < 2 ^ 31)
      (SRC0 : 0 < src)
      (DSTC : rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DST0 : 0 < dst)
      (DLC : rw_cells psegsAUS m dlc [C8 (Z_to_bv 64 dlen)])
      (D8 : dlc mod 8 = 0)
      (CSRC : CompressClientStmtAU.zc_clientA AI LB FK SP (src - 1) (zlength inb + 1))
      (CDST : CompressClientStmtAU.zc_clientA AI LB FK SP (dst - 1) (dlen + 1))
      (CDLC : CompressClientStmtAU.zc_clientA AI LB FK SP dlc 8)
      (AP1 : src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (AP3 : dlc + 8 <= src \/ src + zlength inb <= dlc)
      (SRCI : AddrAUS.img_hi <= src - 1)
      (DSTI : AddrAUS.img_hi <= dst - 1)
      (DLCI : AddrAUS.img_hi <= dlc)
      (SRC47 : src + zlength inb <= 2 ^ 47)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (DSZ0 : shz0 psegsAUS m dlc 8)
      (DAM : amem_rng dlc 8)
      (DRNG : rng RNG dlc 8)
      (DRDS : rng RNG (dlc / 2 ^ 3 + 2147450880) 1)
      (ps : aptrA)
      (As ks : Z)
      (INs : In (ps, As, ks) LB)
      (Hs1 : As <= src - 1)
      (Hs2 : src + zlength inb <= As + ks)
      (pd : aptrA)
      (Ad kd : Z)
      (INd : In (pd, Ad, kd) LB)
      (Hd1 : Ad <= dst - 1)
      (Hd2 : dst + dlen <= Ad + kd)
      (EDLC : dlc = SP)
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (DAK : AB.ablk (AB.al_fake L) (AB.al_fake L + AF.FAKESZ))
      (DLC0 : 0 <= dlc)
      (F : Z)
      (M : mem),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcC2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcC2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcC2TopA1.AB.al_fake L + ZcC2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (C24 : cell Segs6a.s6a_segs M (FA + 24) 8 dst)
      (SZS : shz0 Segs6a.s6a_segs M (F + 32) 112)
      (FLW : rw_cells psegsAUS M (F + 248) [C8 (Z_to_bv 64 (ZcC2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 0)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (AF1 : AddrAUS.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (HHI' : 17594333495296 <= lo)
      (LOSP' : lo + 65472 <= SP)
      (UFA : bv_unsigned (zw FA) = FA)
      (SB1 : d_blocks (sd_blocks d []) = [])
      (SB2 : d_sched32 (sd_blocks d []) = d_sched32 d)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (SB4 : d_cfg (sd_blocks d []) = d_cfg d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ))
      (RF3 : rng RNG (ALayout.al_dtls L) 4096),
    let QT : Z * list Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen') := r.1 in CompressClientWrapAU.zc_postK AI CompressClientWrapAU.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m ev lo dst dlen dlc 0 rcv out dlen' 0 (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    let SOK : deflate_state := ZLogCompress.sOK (d_alloc_n d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input := []; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out := 0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm := zstrm0 |} level in
    let x0 : c2st := {| c2_s := SOK; c2_z := zr_strm (zret_of_cs (ds_strm SOK) Z_OK); c2_left := dlen; c2_sourceLen := zlength inb; c2_in_pos := 0; c2_avail_in := 0; c2_avail_out := 0; c2_out_rev := []; c2_err := Z_OK |} in
    let X : c2st := compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0 in
    forall (C0 : ZLogCompress.CI (LibInvD.def_blks (ZLogCompress.sOK (d_alloc_n d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input := []; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out := 0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm := zstrm0 |} level)) dlen {| c2_s := ZLogCompress.sOK (d_alloc_n d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input := []; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out := 0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm := zstrm0 |} level; c2_z := zr_strm (zret_of_cs (ds_strm (ZLogCompress.sOK (d_alloc_n d) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input := []; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out := 0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm := zstrm0 |} level)) Z_OK); c2_left := dlen; c2_sourceLen := zlength inb; c2_in_pos := 0; c2_avail_in := 0; c2_avail_out := 0; c2_out_rev := []; c2_err := Z_OK |})
      (CX : ZLogCompress.CI (LibInvD.def_blks SOK) dlen X)
      (CHK : deflateStateCheck (c2_s X) = false),
    let RES : Z * list Z * Z := (if c2_err X =? Z_STREAM_END then Z_OK else c2_err X, rev_append (c2_out_rev X) [], zs_total_out (c2_z X)) in
    forall (d1 : DS)
      (sS : PStateA)
      (RNGS : footprint)
      (FPL : AFpZone.fpk L RNG RNGS)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
      (FR' : bvmap 5 word)
      (fc' : bv 32)
      (m' : mem)
      (nb : list (N * (aptrA * Z)))
      (NL : list ablk3)
      (FRM' : frm0 fc')
      (ED1 : d1 = sd_alloc_n (sd_blocks (sd_blocks d []) (nb ++ d_blocks (sd_blocks d []))) (d_alloc_n d1))
      (TK1 : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + A_d2wStmt.D2W_TICKS)
      (IDB : forall b : N, In b (map fst nb) -> d_alloc_n (sd_blocks d []) <= Z.of_N b < d_alloc_n d1)
      (NDB : List.NoDup (map fst nb))
      (LBR1 : LibRepA.lbl_relA nb NL),
    let LBk : list ABase.ablock := map to_ablock ((LB ++ LBL) ++ NL ++ []) ++ FKBo 2 F :: FK in
    forall (HP2 : AHEAPa L RNGS (psa_m sS) LBk m')
      (SO2 : psa_so sS = psa_so s)
      (AEF2 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d1)
      (MI2 : mem_inv psegsAUS m')
      (RT2 : RtCellsA.rt_cellsA m')
      (ERR2 : rw_cells psegsAUS m' RERRNO_A [C4 ev]) (SH : CompressClientShadowAU.keep m m')
      (ST2 : stk psegsAUS m' lo FA)
      (SZ2 : stk_shz0 psegsAUS m' FA A_d2wStmt.D2W_STACK_A)
      (KP2 : forall a : Z, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a -> ~ ZcHkStmtA.d2zX (F + 32) a -> m' (wa a) = M (wa a) /\ (wview psegsAUS M (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
      (WR2 : wr_at psegsAUS m' (F + 32) A_i2wStmt.ZSTRM_SIZE_A)
      (TT2 : TreesApiF6a.trees_tab_shz m')
      (DC2 : DeflPremA.dcfg_okA m')
      (CK2 : Ck6aStmt.ck_tabs_shz0 m')
      (RCB : - 2 ^ 31 <= zr_rc (zret_of_cs (ds_strm SOK) Z_OK) < 2 ^ 31)
      (RC0 : zr_rc (zret_of_cs (ds_strm SOK) Z_OK) = Z_OK)
      (PERM : Permutation (map fst nb) (LibRepA.def_blksA SOK))
      (SREP : forall HA : Z -> option Z, ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' (LibRepA.bmapA nb NL) HA (F + 32) (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK)
      (GZ0 : ds_gzhead SOK = 0),
    let IMP : machine_state -> Prop := fun ms' : machine_state => implMDA RNGS (zliftD (amallocD RESV) afreeD req_zc G0 (fun hk : zhooks zghost => sbind (deflateEnd_m hk (c2_s X) {| OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_input := []; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_avail_out := 0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zc_strm := c2_z X |}) (fun _ : ZRet => sret RES)) d1) sS QT ms' in
    forall (EPB2 : PAEF_BLOCK + 12 <= AddrAUS.img_hi /\ RERRNO_A + 4 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK /\ 0 <= RERRNO_A)
      (FB : AddrAUS.img_hi <= F /\ F + 256 <= ATOP)
      (FRAMEK : forall x : word, FA <= bv_unsigned x < SP -> m' x = M x)
      (FM' : forall x : word, F <= bv_unsigned x < F + 256 -> m' x <> None)
      (C24' : cell Segs6a.s6a_segs m' (FA + 24) 8 dst)
      (RS40 : rng RNGS (F + 32) 40)
      (R24 : rng RNGS (FA + 24) 8)
      (ZIN : 0 <= zlength inb)
      (R1 : bvmap 5 word)
      (M1 : mem)
      (MS1 : mstepsF Segs6a.s6a_segs RNGS (MS (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6') FR' (zw ZcC2LoopA1.pcz_c2di_r) fc' None m' Segs6a.s6a_rom) (MS R1 FR' (zw ZcC2LoopA1.pcz_c2out) fc' None M1 Segs6a.s6a_rom))
      (G22 : PropExec.getr R1 22 = zw ZcC2LoopA1.C2MAXZ)
      (KEEP1 : forall q : reg, SymEx2Tac.reg_in q [11%bv; 22%bv] = false -> PropExec.getr R1 q = PropExec.getr (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6') q)
      (CNI : cell Segs6a.s6a_segs M1 (F + 32) 8 src)
      (CAI : cell Segs6a.s6a_segs M1 (F + 32 + 8) 4 0)
      (CNO : cell Segs6a.s6a_segs M1 (F + 32 + 24) 8 dst)
      (CAO : cell Segs6a.s6a_segs M1 (F + 32 + 32) 4 0)
      (AG1 : agree_out [(F + 32, 12); (F + 32 + 24, 12)] m' M1)
      (GR1 : forall x : word, m' x <> None -> M1 x <> None)
      (RFR1 : RF.rfull R1)
      (NLD : forall q : ablk3, In q (LB ++ LBL) -> forall blk : ablk3, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> to_ablock q)
      (INs' : In {| AB.ab_kind := AB.ABHeap ps; AB.ab_addr := As; AB.ab_size := ks |} LBk)
      (INd' : In {| AB.ab_kind := AB.ABHeap pd; AB.ab_addr := Ad; AB.ab_size := kd |} LBk)
      (Bs1 : ABase.AIMG_HI <= As)
      (Bs3 : As + ks <= ATOP)
      (Bd1 : ABase.AIMG_HI <= Ad)
      (Bd3 : Ad + kd <= ATOP)
      (LOD : lo + ZcDeflStmtA.DEFL_STACK_A <= FA)
      (SRCW : forall y : Z, src - 1 <= y < src + zlength inb -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y)
      (DSTW : forall y : Z, dst - 1 <= y < dst + dlen -> ~ in_franges ((F + 32, 112) :: map (fun blk : ablk3 => (blk.1.2, blk.2)) NL) y /\ ~ in_franges (FrameA.fake_out L) y /\ ~ src - 1 <= y < src + zlength inb)
      (SLS1 : forall mc : mem, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < zlength inb -> ZdStmtA.slice_okA RNGS mc src (zlength inb))
      (SLD1 : forall mc : mem, AHEAPa L RNGS (psa_m sS) LBk mc -> 0 < dlen -> ZdStmtA.slice_okA RNGS mc dst dlen)
      (FAKE1 : AF.afake_rng L RNGS /\ amem_rng (AB.al_fake L) AF.FAKESZ /\ AB.al_fake L mod 8 = 0)
      (RNG1 : rng RNGS lo (AB.al_top L - lo) /\ rng RNGS (shadow_of lo) (shadow_of (AB.al_top L) - shadow_of lo) /\ rng RNGS AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNGS (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo))
      (HHs : As + ks <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= As)
      (HHd : Ad + kd <= AB.al_fake L \/ AB.al_fake L + AF.FAKESZ <= Ad)
      (KM1 : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) -> ~ dlc <= bv_unsigned x < dlc + 8 -> ~ ZcHkStmtA.d2zX (F + 32) (bv_unsigned x) -> ~ in_franges [(F + 32, 12); (F + 32 + 24, 12)] (bv_unsigned x) -> M1 x = m x)
      (INB1 : bytes_at psegsAUS M1 src (Stdio.to_bytes inb))
      (FM1 : forall x : word, F <= bv_unsigned x < F + 256 -> M1 x <> None)
      (STW1 : ShadowWrA.stk_shw psegsAUS M1 FA ZcDeflStmtA.DEFL_STACK_A)
      (IH0 : AddrAUS.img_hi < 2147450880)
      (WM1 : wmono psegsAUS m' M1)
      (MU1 : munch (A_zallocA.fr_ivs [(F + 32, 12); (F + 32 + 24, 12)]) m' M1)
      (ni0 ai0 no0 ao0 : word)
      (O1 : rw_cells psegsAUS m' (F + 32 + 0) [C8 ni0])
      (O2 : rw_cells psegsAUS m' (F + 32 + 8) [C4 ai0])
      (O3 : rw_cells psegsAUS m' (F + 32 + 24) [C8 no0])
      (O4 : rw_cells psegsAUS m' (F + 32 + 32) [C4 ao0])
      (CUR1 : ZdDeflRepA.zs_cursorsA M1 (F + 32) src 0 dst 0)
      (SR1 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M1 (LibRepA.bmapA nb NL) (fun _ : Z => None) (F + 32) (zr_strm (zret_of_cs (ds_strm SOK) Z_OK)) SOK)
      (DST1 : rw_cells psegsAUS M1 dst [CB (Z.to_nat dlen) junk])
      (DS0 : rw_cells psegsAUS M1 dst [CB 0 []])
      (DS1 : rw_cells psegsAUS M1 (dst + Z.of_nat (cells_size [CB 0 []])) [CB (Z.to_nat dlen) junk])
      (MI1' : mem_inv psegsAUS M1)
      (RT1' : RtCellsA.rt_cellsA M1)
      (ST1 : stk psegsAUS M1 lo FA)
      (SZ1' : stk_shz0 psegsAUS M1 FA ZcDeflStmtA.DEFL_STACK_A)
      (HP1 : AHEAPa L RNGS (psa_m sS) LBk M1)
      (ISO1 : ZcC2KeepA.img_sh_out [(F + 32, 12); (F + 32 + 24, 12)])
      (DC1' : DeflPremA.dcfg_okA M1)
      (MM0 : ZcC2LoopA3.c2_memA AI src dst dlen L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA lo M1 x0 0 0 M1)
      (LBA1 : forall b : ABase.ablock, In b LBk -> AB.ablk (AB.ab_addr b) (AB.ab_addr b + AB.ab_size b))
      (SBk : exists (p : aptrA) (A n : Z), In {| AB.ab_kind := AB.ABHeap p; AB.ab_addr := A; AB.ab_size := n |} LBk /\ A <= src - 1 /\ src + zlength inb <= A + n)
      (DBk : exists (p : aptrA) (A n : Z), In {| AB.ab_kind := AB.ABHeap p; AB.ab_addr := A; AB.ab_size := n |} LBk /\ A <= dst - 1 /\ dst + dlen <= A + n)
      (SLZ1 : ZdStmtA.slice_okA RNGS M1 (F + 32) 112),
    ZcC2LoopA3.c2_XA AI inb src dst dlen dlc L RNGS (psa_m sS) LBk NL (LibRepA.bmapA nb NL) F FA SP lo level gp tp M1 IMP (compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0).
  Proof.
    intros L RNG d s LB LBL FK m ev ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fc lo dst dlc src dlen level inb junk AH HCI SP STK ATL SPT SP16 SZ SW TP RA2 FRM FRE RLO RLS RIM RIS INB INBB INL SRC0 DSTC DL DST0 DLC D8 CSRC CDST CDLC AP1 AP2 AP3 SRCI DSTI DLCI SRC47 DST47 DLC47 DSZ0 DAM DRNG DRDS ps As ks INs Hs1 Hs2 pd Ad kd INd Hd1 Hd2 EDLC DAF DA8 DAK DLC0 F M FA HA1 F0 F64 ABK FIN1 FIN2 SV C24 SZS FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB1 SB2 SB3 SB4 RF1 RF2 RF3 QT SOK x0 X C0 CX CHK RES d1 sS RNGS FPL t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m' nb NL FRM' ED1 TK1 IDB NDB LBR1 LBk HP2 SO2 AEF2 MI2 RT2 ERR2 SH ST2 SZ2 KP2 WR2 TT2 DC2 CK2 RCB RC0 PERM SREP GZ0 IMP EPB2 FB FRAMEK FM' C24' RS40 R24 ZIN R1 M1 MS1 G22 KEEP1 CNI CAI CNO CAO AG1 GR1 RFR1 NLD INs' INd' Bs1 Bs3 Bd1 Bd3 LOD SRCW DSTW SLS1 SLD1 FAKE1 RNG1 HHs HHd KM1 INB1 FM1 STW1 IH0 WM1 MU1 ni0 ai0 no0 ao0 O1 O2 O3 O4 CUR1 SR1 DST1 DS0 DS1 MI1' RT1' ST1 SZ1' HP1 ISO1 DC1' MM0 LBA1 SBk DBk SLZ1.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
          change (compress2_loop (Z.to_nat (dlen + zlength inb + 2)) inb x0) with X.
          intros mc FRx fcx rax t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x BKX MMX FRMX ERRX ENOK.
          destruct MMX as (SRX & GZX & CURX & OUTX & (junkX & ROOMX) & MIX & RTX & STX & SZX & HPX & TTX & DCX & CKX & AWX
                           & FKX & GRX).
           
          pose proof CURX as (_ & _ & CNOX & _).
          change (F + 32 + AddrAUS.o_z_stream__next_out) with (F + 32 + 24) in CNOX.
          pose proof BKX as (_ & _ & _ & _ & BK5 & BK6 & BK7 & _).
          assert (ZOX : 0 <= zlength (ZcC2LoopA3.LU.c2_out X))
            by (cbv beta delta [ZIface.zlength Prelim.zlength]; lia).
          

          assert (DD : 0 <= dlc / 2 ^ 3 /\ dlc / 2 ^ 3 + 1 <= 2 ^ 44)
            by (clear - DLCI DLC47 IH0; Z.div_mod_to_equations; lia).
          assert (FSB : F + 256 <= SHB \/ HIGHMEM_LO <= F) by (clear - DAF FIN1 FIN2; unfold amem_rng in DAF; lia).
          assert (SHd : dlc / 2 ^ 3 + 2147450880 = shadow_of dlc) by (symmetry; apply ShadowSym.shadow_of_div).
          pose proof (ShadowA.shz0_shz psegsAUS m dlc 8 DLC0 ltac:(clear; lia) DSZ0) as SZd.
          assert (SD0 : m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
          { destruct SZd as (r & Hr & U). unfold shz_bytes in U.
            replace (nshz dlc 8) with 1%nat in U
              by (unfold nshz; rewrite !Z.shiftr_div_pow2 by (clear - D8; lia); change (2 ^ 3) with 8;
                  clear - D8 DLCI IH0; Z.div_mod_to_equations; lia).
            cbn [Nat.pred repeat app] in U.
            assert (R0 : r = 0) by (unfold shz_last_ok in Hr; clear - Hr D8 DLCI IH0; Z.div_mod_to_equations; lia).
            subst r.
            destruct U as (_ & _ & U). specialize (U 0%nat ltac:(cbn; lia)). cbn [nth_error] in U.
            rewrite Z.add_0_r, <- SHd in U.
            rewrite ref_mrd_overlay in U by (rewrite Mem.wa_unsigned by (clear - DD; lia); clear - DD; lia).
            exact U. }
          assert (SDX : mc (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = Some (Z_to_bv 8 0)).
          { assert (E3 : mc (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) = M1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))).
            { apply AWX. change (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880)) with (zw (dlc / 2 ^ 3 + 2147450880)).
              rewrite u_zw_small by (clear - DD; lia).
              unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N1 : ~ (F + 32 <= dlc / 2 ^ 3 + 2147450880 < F + 32 + 112))
                by (unfold SHB, HIGHMEM_LO in FSB; clear - FSB DD; lia).
              assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL)
                               (dlc / 2 ^ 3 + 2147450880)).
              { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                                        (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
                unfold AB.KLS in B. clear - B DD. lia. }
              assert (N3 : ~ (dst <= dlc / 2 ^ 3 + 2147450880 < dst + dlen)).
              { pose proof (AM.AI_block AI _ _ _ _ _ pd Ad kd HPX INd') as (_ & (BKd0 & _) & _).
                unfold AB.ablk, AB.AIMG_HI, AB.KLS in BKd0. clear - BKd0 Hd1 Hd2 DD. lia. }
              assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= dlc / 2 ^ 3 + 2147450880
                              < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
                by (clear - DD LOD HHI'; lia).
              assert (N5 : ~ in_franges (FrameA.fake_out L) (dlc / 2 ^ 3 + 2147450880)).
              { pose proof DAF as DAFx. unfold amem_rng, SHB, HIGHMEM_LO, AF.FAKESZ in DAFx.
                clear - DD DAFx AF2 DA8 EDLC LOSP' ATL.
                unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ.
                rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8 in *.
                intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
              clear - Hin N1 N2 N3 N4 N5. tauto. }
            assert (E2 : M1 (zw (dlc / 2 ^ 3 + 2147450880)) = m (zw (dlc / 2 ^ 3 + 2147450880))).
            { pose proof (KM1 (zw (dlc / 2 ^ 3 + 2147450880))) as K.
              rewrite u_zw_small in K by (clear - DD; lia). apply K.
              - right. right. right. exists dlc. split.
                + left. clear - EDLC LOSP' ATL DLC47. lia.
                + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
                  rewrite Z.shiftr_div_pow2 by (clear - D8; lia). clear - D8. lia.
              - unfold amem_rng, SHB, HIGHMEM_LO in DAM. clear - DAM DD. lia.
              - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. unfold SHB, HIGHMEM_LO in FSB. clear - FSB DD EPB2 IH0. lia.
              - cbn [in_franges]. unfold SHB, HIGHMEM_LO in FSB. clear - FSB DD. lia. }
            transitivity (M1 (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact E3|].
            transitivity (m (Z_to_bv 64 (dlc / 2 ^ 3 + 2147450880))); [exact E2| exact SD0]. }
          assert (WRc : Mem.wr_at psegsAUS mc dlc 8).
          { assert (W0 : Mem.wr_at psegsAUS m dlc 8) by exact (proj2 DLC).
            pose proof (wr_at_transport psegsAUS m M _ _ W0 (ShadowKitA.wmono_grow psegsAUS m M G1)) as W1.
            assert (W2 : Mem.wr_at psegsAUS m' dlc 8).
            { destruct W1 as (Wa & Wb & Wc). split; [exact Wa|]. split; [exact Wb|]. intros i Hi.
              refine (proj2 (KP2 (dlc + i) ltac:(clear - Hi DLCI DLC47 IH0; lia) _ _) (Wc i Hi)).
              - left. clear - Hi EDLC Fa1 DLC47. lia.
              - unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hi EDLC LOSP' ATL FB EPB2 DLCI. lia. }
            pose proof (wr_at_transport psegsAUS m' M1 _ _ W2 (ShadowKitA.wmono_grow psegsAUS m' M1 GR1)) as W3.
            exact (wr_at_transport psegsAUS M1 mc _ _ W3 (ShadowKitA.wmono_grow psegsAUS M1 mc GRX)). }
          assert (MDX : forall x : word, dlc <= bv_unsigned x < dlc + 8 -> mc x <> None).
          { intros x Hx. apply (ZdDeflRepA.mapped_of_wr_atA mc dlc 8 WRc ltac:(right; exact DLCI)).
            clear - Hx. lia. }
           
          assert (FAK : forall x : word, FA <= bv_unsigned x < SP -> mc x = m' x).
          { intros x Hx.
            assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Hx FB ATL LOSP' Fa1; lia).
            assert (E3 : mc x = M1 x).
            { apply AWX. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N1 : ~ (F + 32 <= bv_unsigned x < F + 32 + 112)) by (clear - Hx FB ATL LOSP' Fa1; lia).
              assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) (bv_unsigned x)).
              { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                                        (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
                clear - B Hx ATL LOSP' Fa1. lia. }
              assert (N3 : ~ (dst <= bv_unsigned x < dst + dlen)) by (clear - Hx Hd2 Bd3 ATL LOSP' Fa1; lia).
              assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned x
                              < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - Hx; lia).
              assert (N5 : ~ in_franges (FrameA.fake_out L) (bv_unsigned x)).
              { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ in *.
                rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - Hx AF2 ATL LOSP' Fa1 HHI' Ly3 SPT AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
              clear - Hin N1 N2 N3 N4 N5. tauto. }
            rewrite E3. exact E2. }
          assert (CDX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell Segs6a.s6a_segs mc (FA + 24) 8 dst).
          { apply (ZcC2TopA1.cell_keep_pw m' mc); [clear - Fa1 LOSP' HHI'; lia| clear - Fa1 SPT Ly3; cbn; lia| | exact C24'].
            intros x Hx. cbn in Hx. apply FAK. clear - Hx Fa1. lia. }
           
          assert (RS24 : rng RNGS (F + 32 + 24) 8).
          { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
          assert (RDL : rng RNGS dlc 8)
            by (apply (ZcC2KeepA.rng_fpk_atop L RNG RNGS _ _ FPL); [clear - EDLC LOSP' ATL; lia| exact DRNG]).
          assert (RDLS : rng RNGS (dlc / 2 ^ 3 + 2147450880) 1).
          { apply (ZcC2KeepA.rng_fpk_hi L RNG RNGS _ _ FPL); [| exact DRDS].
            clear - EDLC LOSP' ATL ALo.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
            rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
          destruct (@ZcC2LoopA2.c2_exit (OP.mkFP FRx fcx) RNGS mc
                      (ZcC2LoopA3.c2R dlc F FA SP level gp tp rax (c2_sourceLen X) (c2_left X) t0x t1x t2x
                         (zw (c2_err X)) a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x)
                      (F + 32) dlc (c2_err X mod 2 ^ 64) FA (dst + zlength (ZcC2LoopA3.LU.c2_out X)) dst
                      ltac:(unfold ZcC2LoopA3.c2R; rewrite zw_mod; reflexivity) eq_refl eq_refl eq_refl eq_refl
                      ltac:(clear - FB; lia) ltac:(clear - FB AHi; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                      DLCI DLC47 D8 ltac:(clear - Fa1 LOSP' HHI'; lia) ltac:(clear - Fa1 SPT Ly3; lia)
                      ltac:(apply Z.mod_pos_bound; lia)
                      ltac:(clear - DST0 ZOX; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                      ltac:(clear - BK5 BK6 BK7 DST47 DL; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia)
                      ltac:(left; clear - FB EDLC LOSP' ATL; lia) ltac:(left; clear - Fa1 EDLC; lia)
                      (ZcC2TopA0.cell1_0_of_byte mc (dlc / 2 ^ 3 + 2147450880)
                         ltac:(clear - IH0 D8 DLCI DLC47; Z.div_mod_to_equations; lia) SDX)
                      (ZdDeflRepA.rw8_cellA mc _ _ CNOX) CDX MDX RS24 R24 RDL RDLS)
            as (R4 & M4 & MS4 & G41 & G410 & G420 & KEEP4 & CT4 & AG4 & GR4).
           
          assert (TOTE : dst + zlength (ZcC2LoopA3.LU.c2_out X) - dst = zs_total_out (c2_z X)).
          { rewrite (ZLogCompress.ci_tot _ _ _ CX ltac:(clear - DL; lia)).
            unfold ZcC2LoopA3.LU.c2_out. rewrite ZLogCompress.zlength_rev_append.
            replace (zlength (@nil Z)) with 0 by reflexivity.
            first [ring | cbv beta delta [ZIface.zlength Prelim.zlength]; ring]. }
          rewrite TOTE in CT4.
          rewrite !BK.mkst_MS in MS4. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS4).
          apply evtF_done. unfold IMP.
          pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGS _ _ MS4)
                        ltac:(cbn [ms_regs MS]; unfold ZcC2LoopA3.c2R; apply RF.rfull_mkR)) as RFR4.
          cbn [ms_regs MS] in RFR4.
          rewrite (ZcC2LoopA3.rfull_getr_eq R4 (zw ZcC2LoopA2.pcz_c2der) (zw FA) gp tp t0x t1x t2x (zw SP) (zw FA)
                     (zw (F + 32)) (OP.getr R4 11) a2x a3x a4x a5x a6x a7x (zw F) (zw dlc) (zw (c2_err X mod 2 ^ 64))
                     (zw (c2_left X)) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                     (zw (dlc / 2 ^ 3 + 2147450880)) t3x t4x t5x t6x RFR4
                     G41 (KEEP4 2%bv eq_refl) (KEEP4 3%bv eq_refl) (KEEP4 4%bv eq_refl) (KEEP4 5%bv eq_refl)
                     (KEEP4 6%bv eq_refl) (KEEP4 7%bv eq_refl) (KEEP4 8%bv eq_refl) (KEEP4 9%bv eq_refl) G410
                     eq_refl (KEEP4 12%bv eq_refl) (KEEP4 13%bv eq_refl) (KEEP4 14%bv eq_refl)
                     (KEEP4 15%bv eq_refl) (KEEP4 16%bv eq_refl) (KEEP4 17%bv eq_refl) (KEEP4 18%bv eq_refl)
                     (KEEP4 19%bv eq_refl) G420 (KEEP4 21%bv eq_refl) (KEEP4 22%bv eq_refl) (KEEP4 23%bv eq_refl)
                     (KEEP4 24%bv eq_refl) (KEEP4 25%bv eq_refl) (KEEP4 26%bv eq_refl) (KEEP4 27%bv eq_refl)
                     (KEEP4 28%bv eq_refl) (KEEP4 29%bv eq_refl) (KEEP4 30%bv eq_refl) (KEEP4 31%bv eq_refl)).
           
          assert (DB1 : d_blocks d1 = nb) by (rewrite ED1; destruct d; cbn; apply app_nil_r).
          pose proof (A_zallocA.agree_out_munch _ _ _ AG4) as MU4.
          assert (WM4 : wmono psegsAUS mc M4) by exact (ShadowKitA.wmono_grow psegsAUS mc M4 GR4).
          assert (SR4 : ZdRepA.srep_defA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
                          (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) M4 (LibRepA.bmapA (d_blocks d1) NL) (fun _ => None) (F + 32)
                          (c2_z X) (c2_s X)).
          { rewrite DB1. apply (ZcC2CurA.srep_keepBL _ _ _ mc M4 _ _ _ _ _ _ SRX ltac:(cbn; lia) MU4 WM4).
            - apply Forall_cons; [| apply Forall_nil]. unfold ZcC2CurA.iv_apart. cbn [fst snd].
              clear - FB EDLC LOSP' ATL. lia.
            - intros b blk Hb. pose proof (LibRepAP.bmapA_In _ _ _ _ Hb) as INb.
              pose proof (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk INb)) as INb'.
              pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX INb') as (Bb1 & _ & Bb3).
              destruct blk as [[pb Ab] kb]. cbn [to_ablock fst snd AB.ab_addr AB.ab_size] in Bb1, Bb3 |- *.
              apply Forall_cons; [| apply Forall_nil]. unfold ZcC2CurA.iv_apart. cbn [fst snd].
              clear - Bb3 EDLC LOSP' ATL. lia.
            - intros x Hx. cbn [outside]. split; [| exact I]. unfold amem_rng, SHB, HIGHMEM_LO in DAM, Hx.
              clear - Hx DAM. lia. }
          assert (HP4 : AHEAPa L RNGS (psa_m sS) (map to_ablock ((LB ++ LBL) ++ NL) ++ FKBo 2 F :: FK) M4).
          { rewrite <- (app_nil_r NL). apply (AM.AI_frame AI L RNGS (psa_m sS) LBk mc M4 _ HPX MU4 WM4).
            apply Forall_cons; [| apply Forall_nil]; cbn [fst snd]; left; left; clear - EDLC LOSP' ATL DLC47; lia. }
          assert (MI4 : Mem.mem_inv psegsAUS M4).
          { apply (IbRt6a.mem_inv_agree _ mc M4 AG4); [| exact MIX].
            intros y Hy. apply MDX. cbn [in_franges] in Hy. clear - Hy. lia. }
          assert (RT4 : RtCellsA.rt_cellsA M4).
          { apply (IbRt6a.rt_cellsA_agree _ mc M4 AG4); [| exact RTX].
            intros z Hz Hin. cbn [in_franges] in Hin. clear - Hz Hin DLCI. lia. }
          assert (ST4 : stk psegsAUS M4 lo FA).
          { apply (ZcC2KeepA.stk_keep_pw mc M4 lo FA STX); [clear - HHI' IH0; lia|].
            intros y Hy. apply AG4. cbn [in_franges]. clear - Hy EDLC Fa1. lia. }
          assert (SZ4 : stk_shz0 psegsAUS M4 FA A_d2wStmt.D2W_STACK_A).
          { unfold stk_shz0, A_d2wStmt.D2W_STACK_A. unfold stk_shz0, ZcDeflStmtA.DEFL_STACK_A in SZX.
            assert (S8 : shz0 Segs6a.s6a_segs mc (FA - 8192) 8192).
            { eapply (ZcC2EntA4.zc_shz0_mid mc (FA - 45056) 45056); [exact SZX | | | | | | reflexivity | |];
                clear - Fa1 Fa2 LOSP' HHI'; Z.div_mod_to_equations; lia. }
            eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mc M4); [exact AG4| | exact S8].
            intros x Hx Hin. cbn [in_franges] in Hin.
            unfold nshz, shadow_of, SHB in Hx. rewrite !Z.shiftr_div_pow2 in Hx by (clear - Fa1 LOSP' HHI'; lia).
            change (2 ^ 3) with 8 in Hx. unfold amem_rng, SHB, HIGHMEM_LO in DAM.
            clear - Hx Hin DAM Fa1 Fa2 LOSP' HHI' SPT Ly3. Z.div_mod_to_equations. lia. }
           
          assert (RS112 : rng RNGS (F + 32) A_i2wStmt.ZSTRM_SIZE_A).
          { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGS _ _ FPL);
              [eapply AB.ablk_sub; [exact ABK| clear; lia| clear; unfold A_i2wStmt.ZSTRM_SIZE_A; lia]|].
            apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2;
              unfold A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *; lia. }
          assert (RSV' : rng RNGS (shadow_of (F + 32)) (Z.of_nat (nshz (F + 32) A_i2wStmt.ZSTRM_SIZE_A))).
          { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGS _ _ FPL);
              [clear - FIN1 FIN2 F64 DA8; unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *;
               rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia
              |clear - FIN1 FIN2 F64 DA8; unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
               rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *;
               rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia|].
            apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8;
              unfold nshz, shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, SHB, A_i2wStmt.ZSTRM_SIZE_A, AF.FAKESZ in *;
              rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
           
          assert (IMGWL : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi ->
                            disj_franges (ZcC2LoopA3.WL dst dlen L NL F FA) A n).
          { intros A n HA0 HAn x Hx Hin. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
            repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
            assert (N1 : ~ (F + 32 <= x < F + 32 + 112)) by (clear - Hx HAn FB; lia).
            assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) x).
            { intros H.
              pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX
                            (fun blk Hb => proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk Hb)) H) as B.
              unfold AB.AIMG_HI in B. clear - B Hx HAn. lia. }
            assert (N3 : ~ (dst <= x < dst + dlen)) by (clear - Hx HAn DSTI; lia).
            assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= x < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A))
              by (clear - Hx HAn LOD HHI' IH0; lia).
            assert (N5 : ~ in_franges (FrameA.fake_out L) x).
            { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB in *.
              rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
              clear - Hx HAn AF1 IH0. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
            clear - Hin N1 N2 N3 N4 N5. tauto. }
          assert (IMG1 : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges [(F + 32, 12); (F + 32 + 24, 12)] A n).
          { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin HAn FB. lia. }
          assert (IMG4 : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi -> disj_franges [(dlc, 8)] A n).
          { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. clear - Hx Hin HAn DLCI. lia. }
          assert (EPB3 : RERRNO_A + 4 <= AddrAUS.img_hi /\ 0 <= RERRNO_A) by (clear - EPB2; lia).
          assert (ERRM4 : rw_cells psegsAUS M4 RERRNO_A [C4 ev]).
          { pose proof ERR2 as HE.
            assert (E1 : rw_cells psegsAUS M1 RERRNO_A [C4 ev])
              by (apply (ZcMainKitA.img_cells_agreeA m' M1 _ _ _ HE AG1 IMG1); [clear - EPB3; lia| cbn; clear - EPB3; lia]).
            assert (E2 : rw_cells psegsAUS mc RERRNO_A [C4 ev])
              by (apply (ZcMainKitA.img_cells_agreeA M1 mc _ _ _ E1 AWX IMGWL); [clear - EPB3; lia| cbn; clear - EPB3; lia]).
            apply (ZcMainKitA.img_cells_agreeA mc M4 _ _ _ E2 AG4 IMG4); [clear - EPB3; lia| cbn; clear - EPB3; lia]. }
          assert (SH4 : CompressClientShadowAU.keep m M4).
          { eapply CompressClientShadowAU.keep_trans; [exact SH|].
            intros A n W _. eapply wr_at_transport; [exact W|]. apply ShadowKitA.wmono_grow.
            intros x present. apply GR4, GRX, GR1. exact present. }
          pose proof (DEND m L RNGS d1 sS (LB ++ LBL) NL (FKBo 2 F :: FK) M4 (zw ZcC2LoopA2.pcz_c2der) (zw FA) gp tp t0x t1x
                        t2x (zw SP) (zw FA) (OP.getr R4 11) a2x a3x a4x a5x a6x a7x (zw F) (zw dlc)
                        (zw (c2_err X mod 2 ^ 64))
                        (zw (c2_left X)) (zw ZcC2LoopA1.C2MAXZ) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F)
                        (zw (dlc / 2 ^ 3 + 2147450880)) t3x t4x t5x t6x FRx fcx lo (fun _ => None) (c2_s X) (c2_z X)
                        (F + 32) ev) as H1E.
          rewrite UFA, marked_ci in H1E.
          specialize (H1E SR4 (proj2 (marked_heap _ _ _ _ _ _) (conj HP4 SH4)) ltac:(rewrite DB1; exact LBR1) ltac:(rewrite DB1; exact NDB) MI4 RT4 ERRM4 ST4 ATL
                          ltac:(unfold HIGHMEM_LO; exact HHI')
                          ltac:(unfold A_d2wStmt.D2W_LO_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK;
                                unfold ZcDeflStmtA.DEFL_STACK_A in LOD; clear - LOD; lia)
                          ltac:(clear - Fa1 SPT; lia) ltac:(clear - Fa2; Z.div_mod_to_equations; lia) SZ4 TP
                          ltac:(vm_compute; reflexivity) FRMX FRE ltac:(clear - F64; Z.div_mod_to_equations; lia)
                          ltac:(clear - FB; lia) ltac:(unfold A_i2wStmt.ZSTRM_SIZE_A; clear - FB ATL; lia)
                          ltac:(exists (FKBo 2 F); split; [apply in_or_app; right; left; reflexivity|];
                                cbn [AB.ab_addr AB.ab_size]; rewrite ZcC2TopA1.fk_fsize2; unfold A_i2wStmt.ZSTRM_SIZE_A;
                                clear - F0; lia)
                          (proj1 RNG1) (proj1 (proj2 RNG1)) (proj1 (proj2 (proj2 RNG1))) (proj2 (proj2 (proj2 RNG1)))
                          RS112 RSV').
          eapply (ZcLiftA.zliftD_seqA (amallocD RESV) afreeD req_zc G0
                    (fun hk => deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X)))
                    (fun _ _ => ZIface.sret RES)
                    (fun hk => ZIface.sbind (deflateEnd_m hk (c2_s X) (mkZCall [] 0 (c2_z X))) (fun _ => ZIface.sret RES))
                    d1 _ _ RES (d_alloc_n d1) []);
            [exact (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)| | reflexivity
            | exact H1E| ].
          * rewrite (ZLogFacts.sbind_run _ _ _ _ _
                       (ZdEndWalk1U.deflateEnd_run req_zc G0 (c2_s X) (mkZCall [] 0 (c2_z X)) _ CHK)).
            reflexivity.
          * intros dE sE RNGE msE POSTE. cbv beta iota in POSTE.
            destruct POSTE as (FPE & t0E & t1E & t2E & a1E & a2E & a3E & a4E & a5E & a6E & a7E & t3E & t4E & t5E & t6E & FRe
                               & fcE & mE & -> & FRME & EZR & EDE & HPE & SOE & MIE & RTE & ERRE & STE & SZE & SCE & KPE).
            apply marked_heap in HPE as [HPE SHE].
            apply ZcLiftA.zliftD_retA.
            replace (ret_pc (zw ZcC2LoopA2.pcz_c2der)) with (zw ZcC2LoopA2.pcz_c2der)
              by (apply bv_eq; vm_compute; reflexivity).
             
            assert (PERMF : Permutation (ZcHkStmtA.zc_de_freesA (c2_s X)) (map fst nb)).
            { assert (EZ : ZcHkStmtA.zc_de_freesA (c2_s X) = rev (LibRepA.def_blksA (c2_s X))).
              { unfold ZcHkStmtA.zc_de_freesA, LibRepA.def_blksA, LibRepA.oblkA.
                destruct (ds_window_blk (c2_s X)), (ds_prev_blk (c2_s X)), (ds_head_blk (c2_s X)),
                  (ds_pending_buf_blk (c2_s X)); reflexivity. }
              assert (EB : LibRepA.def_blksA (c2_s X) = LibRepA.def_blksA SOK) by exact (ZLogCompress.ci_blks _ _ _ CX).
              rewrite EZ, EB. etransitivity; [apply Permutation_sym, Permutation_rev| apply Permutation_sym; exact PERM]. }
            destruct (ZcLiftA.rems_allA _ _ _ LBR1 PERMF) as [LR0 BR0].
            rewrite DB1, LR0, app_nil_r in HPE, KPE. rewrite DB1, BR0 in EDE.
             
            match goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) =>
              destruct (@ZcC2LoopA2.c2_rc (OP.mkFP FRe fcE) RNGE mE R (c2_err X mod 2 ^ 64) eq_refl
                          ltac:(apply Z.mod_pos_bound; lia)) as (R5 & MS5 & G510 & KEEP5) end.
            rewrite !BK.mkst_MS in MS5. apply (ZcC2LoopA3.evtF_pre _ _ _ _ MS5).
            pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGE _ _ MS5)
                          ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR5.
            cbn [ms_regs MS] in RFR5.
             
            assert (HP5 : AHEAPa L RNGE (psa_m sE) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) mE).
            { eapply (AM.AI_perm AI); [| exact HPE]. first [apply Permutation_middle| apply Permutation_sym, Permutation_middle]. }
            assert (NLF : forall blk, In blk NL -> In (to_ablock blk) LBk /\ to_ablock blk <> FKBo 2 F).
            { intros blk H. split; [exact (proj1 (NLD _ (in_or_app _ _ _ (or_introl INs)) blk H))|].
              unfold to_ablock. discriminate. }
            assert (INF : In (FKBo 2 F) LBk) by (unfold LBk; apply in_or_app; right; left; reflexivity).
            assert (FKF : forall x : word, F <= bv_unsigned x < F + 256 -> ~ (F + 32 <= bv_unsigned x < F + 144) ->
                            mE x = M x).
            { intros x Hx Nx.
              assert (HCx : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                              (bv_unsigned x)).
              { right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
                cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia. }
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HCx _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx Nx FB EPB2. lia. }
              assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Nx; lia).
              assert (E3 : mc x = M1 x).
              { rewrite <- (zw_u x). refine (FKX (bv_unsigned x) (OP.u64_range x) _ _).
                - unfold ZcC2LoopA3.WLk. intros Hin. cbn [in_franges] in Hin.
                  rewrite ZcC2TopA0.in_franges_appZ in Hin. cbn [in_franges] in Hin.
                  destruct Hin as [Hin|[Hin|[Hin|[]]]].
                  + clear - Hin Nx. lia.
                  + refine (nl_apartA AI _ _ _ _ _ NL (FKBo 2 F) _ HPX INF NLF _ Hin).
                    cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia.
                  + clear - Hin Hx HHd Hd1 Hd2 FIN1 FIN2. lia.
                - left. exists (FKBo 2 F). split; [exact INF|]. cbn [AB.ab_addr AB.ab_size].
                  rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia. }
              assert (E4 : M4 x = mc x) by (apply AG4; cbn [in_franges]; clear - Hx FB EDLC LOSP' ATL; lia).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
                  cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. clear - Hx. lia.
                - clear - Nx. lia. }
              rewrite E5, E4, E3, E2, E1. reflexivity. }
            assert (SVC : forall x : word, FA <= bv_unsigned x < SP -> mE x = M x).
            { intros x Hx.
              assert (HCx : AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA
                              (bv_unsigned x)) by (left; clear - Hx SPT Ly3; lia).
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x). refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) HCx _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. clear - Hx FB ATL LOSP' Fa1 EPB2 IH0 HHI'. lia. }
              assert (E2 : M1 x = m' x) by (apply AG1; cbn [in_franges]; clear - Hx FB ATL LOSP' Fa1; lia).
              assert (E3 : mc x = M1 x).
              { apply AWX. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk. intros Hin.
                repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
                assert (N1 : ~ (F + 32 <= bv_unsigned x < F + 32 + 112)) by (clear - Hx FB ATL LOSP' Fa1; lia).
                assert (N2 : ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) (bv_unsigned x)).
                { intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                  clear - B Hx ATL LOSP' Fa1. lia. }
                assert (N3 : ~ (dst <= bv_unsigned x < dst + dlen)) by (clear - Hx Hd2 Bd3 ATL LOSP' Fa1; lia).
                assert (N4 : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned x
                                < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - Hx; lia).
                assert (N5 : ~ in_franges (FrameA.fake_out L) (bv_unsigned x)).
                { unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ in *.
                  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Hx AF2 ATL LOSP' Fa1 HHI' Ly3 SPT AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia. }
                clear - Hin N1 N2 N3 N4 N5. tauto. }
              assert (E4 : M4 x = mc x) by (apply AG4; cbn [in_franges]; clear - Hx EDLC; lia).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x). refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - left. clear - Hx SPT Ly3. lia.
                - clear - Hx FB ATL LOSP' Fa1. lia. }
              rewrite E5, E4, E3, E2, E1. reflexivity. }
            assert (SV5 : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell Segs6a.s6a_segs mE (bv_unsigned sp - ZcKitA.ZC_SAVE + o) 8
                        (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                               s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
            { intros r o Hro. pose proof (ZcC2EntA4.c2_saved_off r o Hro) as Ho.
              rewrite <- (ZcMainKitA.c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level)
                            a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r o Hro).
              apply (ZcC2TopA1.cell_keep_pw M mE);
                [clear - Ho LOSP' HHI'; unfold ZcKitA.ZC_SAVE; lia| clear - Ho SPT Ly3; unfold ZcKitA.ZC_SAVE; lia
                | | exact (SV r o Hro)].
              intros x Hx. unfold ZcKitA.ZC_SAVE in Hx. apply SVC. clear - Hx Fa1 Ho. lia. }
            assert (FLW5 : rw_cells psegsAUS mE (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
            { apply (ZcC2KeepA.rw_cells_keep_pw M mE); [clear - F0; lia| cbn; clear - FB AHi; lia| | exact FLW].
              intros x Hx. cbn in Hx. apply FKF; clear - Hx; lia. }
            assert (WF5 : forall x : word, F <= bv_unsigned x < F + 8 -> mE x <> None).
            { intros x Hx. rewrite (FKF x ltac:(clear - Hx; lia) ltac:(clear - Hx; lia)). apply FMP. clear - Hx. lia. }
            assert (WS5 : forall x : word, ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> mE x <> None).
            { intros x Hx.
              assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
              assert (NZ : Z.of_nat (nshz F 256) = 32).
              { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - F64 F0.
                Z.div_mod_to_equations. lia. }
              assert (MX : M x <> None).
              { unfold ShadowWrA.shw in SWF. rewrite NZ in SWF.
                exact (ZdDeflRepA.mapped_of_wr_atA M _ 32 SWF ltac:(right; rewrite <- EZ; unfold ZcC2EntA2.zfsh;
                         change (2 ^ 3) with 8; clear - F0 IH0; Z.div_mod_to_equations; lia) x
                         ltac:(rewrite <- EZ; exact Hx)). }
              assert (HCs : forall SPx (LBx : list AB.ablock), In (FKBo 2 F) LBx ->
                              AM.aclient_addr (AM.aci AI) LBx SPx (bv_unsigned x)).
              { intros SPx LBx HIn. right. right. right.
                exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
                split; [| symmetry; apply AM.shad_unshad].
                right. right. exists 2, F, (AF.fk_fsize 2). split; [exact HIn|].
                rewrite ZcC2TopA1.fk_fsize2.
                unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *.
                change (2 ^ 3) with 8 in Hx. clear - Hx F64. Z.div_mod_to_equations. lia. }
              assert (E1 : m' x = M x).
              { rewrite <- (zw_u x).
                refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x)
                                (HCs FA (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK)
                                     ltac:(apply in_or_app; right; left; reflexivity)) _)).
                unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA. unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
                pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
                clear - Hx DAF' FIN1 FIN2 EPB2 IH0. Z.div_mod_to_equations. lia. }
              assert (MC : mc x <> None) by (apply GRX; apply GR1; rewrite E1; exact MX).
              assert (E5 : mE x = M4 x).
              { rewrite <- (zw_u x).
                refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x)
                                (HCs FA (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK)
                                     ltac:(apply in_or_app; right; left; reflexivity)) _)).
                unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
                pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
                clear - Hx DAF' FIN1 FIN2. Z.div_mod_to_equations. lia. }
              rewrite E5. apply GR4. exact MC. }
            

            assert (FPT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk L RNG RNGE)
              by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FPL FPE).
            assert (RSP : rng RNGE (SP - 160) 160).
            { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGE _ _ FPT); [clear - LOSP' SPT ATL; lia|].
              apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia. }
            assert (RFF : rng RNGE F 256).
            { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGE _ _ FPT); [exact ABK|].
              apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
            assert (RFS : rng RNGE (ZcC2EntA2.zfsh F) 32).
            { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGE _ _ FPT);
                [clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                 rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
                |clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                 rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
              apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
                unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
                rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
             
            pose proof (ZcC2TopA5.c2_release AI FREL FFA L RNGE (psa_m sE) (map to_ablock (LB ++ LBL) ++ FK) mE R5 FRe fcE
                          ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                          (if c2_err X mod 2 ^ 64 =? 1 then 0 else c2_err X mod 2 ^ 64) RFR5
                          (eq_trans (KEEP5 8%bv eq_refl) (zw_u sp)) G510
                          (KEEP5 25%bv eq_refl) (KEEP5 26%bv eq_refl) (KEEP5 18%bv eq_refl)
                          (KEEP5 3%bv eq_refl) (KEEP5 4%bv eq_refl)
                          ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2
                          ltac:(destruct (c2_err X mod 2 ^ 64 =? 1); [lia| apply Z.mod_pos_bound; lia])
                          HP5 F0 F64 ABK ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                          ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                          FLW5 SV5 MIE RTE WF5 WS5 RSP RFF RFS) as REL.
            eapply evtF_mono; [exact REL|]. intros ms2 Q2.
            destruct Q2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                            & m'' & -> & HP6 & AG6 & G6 & MI6 & RT6).
            destruct (FFA L RNGE (psa_m sE) _ mE 2 F (AF.fk_fsize 2) HP5 (or_introl eq_refl))
              as (_ & _ & _ & FLtop & FLdis & _ & FLbnd & _ & _).
            assert (IMGR : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi ->
                             disj_franges [(F, 8); (ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] A n).
            { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. unfold ZcC2EntA2.zfsh in Hin.
              change (2 ^ 3) with 8 in Hin. clear - Hx Hin FB FLbnd AF1 HA0 HAn F0. Z.div_mod_to_equations. lia. }
             
            assert (NDk : List.NoDup LBk) by exact (AM.AI_blocks_nodup AI _ _ _ _ _ HPX).
            assert (BLK : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> In b LBk).
            { intros b Hb. unfold LBk. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb].
              - left. rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])). apply in_or_app. left. exact Hb.
              - right. right. exact Hb. }
            assert (BNL : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> forall blk, In blk NL ->
                            In (to_ablock blk) LBk /\ to_ablock blk <> b).
            { intros b Hb blk Hblk. split; [exact (proj1 (NLF blk Hblk))|]. intros EQ. subst b.
              unfold LBk in NDk. rewrite (map_app to_ablock (LB ++ LBL) (NL ++ [])), <- app_assoc in NDk.
              apply in_app_or in Hb. destruct Hb as [Hb|Hb].
              - apply (ZcMainKitA.nodup_app_disj _ _ _ NDk Hb). apply in_or_app. left. apply in_map. apply in_or_app. left.
                exact Hblk.
              - pose proof (NoDup_app_remove_l _ _ NDk) as ND2. apply (ZcMainKitA.nodup_app_disj _ _ (to_ablock blk) ND2).
                + apply in_map. apply in_or_app. left. exact Hblk.
                + right. exact Hb. }
            assert (BFK : forall b, In b (map to_ablock (LB ++ LBL) ++ FK) -> b <> FKBo 2 F).
            { intros b Hb EQ. subst b. apply in_app_or in Hb. destruct Hb as [Hb|Hb].
              - apply in_map_iff in Hb. destruct Hb as (y & Ey & _). unfold to_ablock in Ey. discriminate.
              - unfold LBk in NDk. pose proof (NoDup_app_remove_l _ _ NDk) as ND1.
                apply NoDup_cons_iff in ND1 as [NI _]. exact (NI Hb). }
            pose proof (AM.AI_block AI _ _ _ _ _ pd Ad kd HPX INd') as (_ & (BKd & _) & _).
            unfold AB.ablk, AB.AIMG_HI, AB.KLS in BKd.
            pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2, AF2, HHd.
             
            assert (SHO : forall y, 2147450880 <= y < 17594333495296 ->
                            ~ (F + 32 <= y < F + 32 + 112)
                            /\ ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y
                            /\ ~ (dst <= y < dst + dlen) /\ ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA)).
            { intros y Hy. split; [clear - Hy DAF' FIN1 FIN2; lia|]. split.
              - intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                unfold AB.KLS in B. clear - B Hy. lia.
              - split; [clear - Hy BKd Hd1 Hd2; lia| clear - Hy HHI' LOD; lia]. }
            assert (WLO : forall y, ~ (F + 32 <= y < F + 32 + 112) ->
                            ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y ->
                            ~ (dst <= y < dst + dlen) -> ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y < FA) ->
                            ~ in_franges (FrameA.fake_out L) y -> ~ in_franges (ZcC2LoopA3.WL dst dlen L NL F FA) y).
            { intros y N1 N2 N3 N4 N5 Hin. unfold ZcC2LoopA3.WL, ZcC2LoopA3.WLk in Hin.
              repeat (rewrite ZcC2TopA0.in_franges_appZ in Hin; cbn [in_franges] in Hin).
              assert (N4' : ~ (FA - ZcDeflStmtA.DEFL_STACK_A <= y
                               < FA - ZcDeflStmtA.DEFL_STACK_A + ZcDeflStmtA.DEFL_STACK_A)) by (clear - N4; lia).
              clear - Hin N1 N2 N3 N4' N5. tauto. }
            assert (WLKO : forall y, ~ (F + 32 <= y < F + 32 + 112) ->
                             ~ in_franges (map (fun blk : ablk3 => (snd (fst blk), snd blk)) NL) y ->
                             ~ (dst <= y < dst + dlen) -> ~ in_franges (ZcC2LoopA3.WLk dst dlen NL F) y).
            { intros y N1 N2 N3 Hin. unfold ZcC2LoopA3.WLk in Hin. cbn [in_franges] in Hin.
              rewrite ZcC2TopA0.in_franges_appZ in Hin. cbn [in_franges] in Hin. clear - Hin N1 N2 N3. tauto. }
            assert (KMC : forall x : word, AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP (bv_unsigned x) ->
                            ~ (dst <= bv_unsigned x < dst + dlen) -> mc x = M1 x).
            { intros x HC NDx. pose proof (OP.u64_range x) as XR.
              destruct HC as [HC|[HC|[HC|(a' & Ha' & EX)]]].
              - apply AWX. apply WLO.
                + clear - HC FB ATL LOSP' Fa1. lia.
                + intros H. pose proof (nl_boundsA AI _ _ _ _ _ NL _ HPX (fun blk Hb => proj1 (NLF blk Hb)) H) as B.
                  clear - B HC ATL LOSP' Fa1. lia.
                + exact NDx.
                + clear - HC Fa1. lia.
                + unfold FrameA.fake_out. cbn [in_franges]. unfold shadow_of, SHB, AF.FAKESZ. rewrite Z.shiftr_div_pow2 by lia.
                  change (2 ^ 3) with 8. clear - HC AF2 ATL LOSP' Fa1 HHI' AHi. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
              - destruct HC as (iv & Hiv & Hx). pose proof (AM.AI_aci_img AI iv Hiv) as I1. unfold AB.AIMG_HI in I1.
                apply AWX.    
                exact (IMGWL (bv_unsigned x) 1 ltac:(first [ (clear - Hx I1; lia) | idtac "FB24-L1745"; lia ])
                         ltac:(clear - Hx I1; lia) (bv_unsigned x) ltac:(first [ (clear; lia) | idtac "FB25-L1745"; lia ])).
              - destruct HC as (b & Hb & Hx). rewrite <- (zw_u x). refine (FKX (bv_unsigned x) XR _ _).
                + apply WLKO.
                  * intros H. pose proof (AM.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPX (BLK b Hb) INF (BFK b Hb)) as D.
                    cbn [AB.ab_addr AB.ab_size] in D. rewrite ZcC2TopA1.fk_fsize2 in D. clear - D Hx H. lia.
                  * exact (nl_apartA AI _ _ _ _ _ NL b _ HPX (BLK b Hb) (BNL b Hb) Hx).
                  * exact NDx.
                + left. exists b. split; [exact (BLK b Hb)| exact Hx].
              - assert (ESH : bv_unsigned x = shadow_of a').
                { rewrite EX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, shadow_of, SHB,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF. ring. }
                destruct Ha' as [Ha'|[Ha'|Ha']].
                + assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Ha' ALo. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & V4). apply AWX. apply (WLO _ V1 V2 V3 V4).
                  unfold FrameA.fake_out. cbn [in_franges]. rewrite ESH. unfold shadow_of, SHB, AF.FAKESZ.
                  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Ha' AF2 DAF' DA8. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
                + destruct Ha' as (iv & Hiv & Hx). pose proof (AM.AI_aci_img AI iv Hiv) as I1.
                  pose proof (AM.AI_aci_lo AI iv Hiv) as I0. unfold AB.AIMG_HI in I1.
                  assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Hx I0 I1 IH0. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & V4). apply AWX. apply (WLO _ V1 V2 V3 V4).
                  unfold FrameA.fake_out. cbn [in_franges]. rewrite ESH. unfold shadow_of, SHB, AF.FAKESZ.
                  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                  clear - Hx I0 I1 AF1 DAF' IH0. intros [H|[H|[]]]; Z.div_mod_to_equations; lia.
                + destruct Ha' as (cls & A & n & Hin & Ha').
                  pose proof (AM.AI_block_bounds AI _ _ _ _ _ _ HPX (BLK _ Hin)) as (Bf1 & _ & Bf3).
                  cbn [AB.ab_addr AB.ab_size] in Bf1, Bf3. unfold AB.AIMG_HI in Bf1.
                  assert (XB : 2147450880 <= bv_unsigned x < 17594333495296).
                  { rewrite ESH. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                    clear - Ha' Bf1 Bf3 AHi IH0. Z.div_mod_to_equations. lia. }
                  destruct (SHO _ XB) as (V1 & V2 & V3 & _). rewrite <- (zw_u x). refine (FKX (bv_unsigned x) XR _ _).
                  * exact (WLKO _ V1 V2 V3).
                  * right. exists a'. split; [| exact ESH]. exists cls, A, n. split; [exact (BLK _ Hin)| exact Ha']. }
            assert (DFN : AddrAUS.d_fa_n + 4 <= AddrAUS.img_hi) by (vm_compute; discriminate).
            assert (KALLS : forall a, 0 <= a < 2 ^ 64 ->
                              AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                              ~ CompressClientStmtAU.zcXA dst dlen dlc 0 a -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
            { intros a Ha HC HX.
              assert (NX : ~ (dst <= a < dst + dlen) /\ ~ (dlc <= a < dlc + 8) /\ ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12)
                           /\ ~ (RERRNO_A <= a < RERRNO_A + 4)).
              { unfold CompressClientStmtAU.zcXA, A_hookStmt.hook_XA in HX. clear - HX. tauto. }
              destruct NX as (N0 & N1 & N2 & N3).
              pose proof (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F a HA1 DAF FIN1 FIN2 F64
                            ltac:(clear - ATL LOSP'; lia) HC) as (NF1 & NF2).
              rewrite (ZcC2KeepA.c2_keep_rel AI FFA L RNGE (psa_m sE) _ mE m'' SP F a HP5 DAF FIN1 FIN2 F64
                         ltac:(clear - ATL LOSP'; lia) AG6 Ha HC).
              assert (HCF : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA a).
              { eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA a ltac:(clear - Fa1; lia) HC)].
                intros b Hb. apply in_app_or in Hb. apply in_or_app.
                destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb]. }
              transitivity (M4 (Z_to_bv 64 a)).
              { exact (proj1 (KPE a Ha HCF ltac:(clear - NF1; lia))). }
              assert (XU : bv_unsigned (Z_to_bv 64 a) = a)
                by (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
              rewrite (AG4 (Z_to_bv 64 a) ltac:(rewrite XU; cbn [in_franges]; clear - N1; lia)).
              rewrite (KMC (Z_to_bv 64 a) ltac:(rewrite XU; exact HC) ltac:(rewrite XU; exact N0)).
              apply KM1; rewrite XU; [exact HC| exact N1| unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA; clear - NF1 N2 N3; lia
                                     | cbn [in_franges]; clear - NF1; lia]. }
             
            assert (KSH : forall P n, ATOP <= P -> P mod 8 = 0 -> 0 < n -> P + n <= 2 ^ 47 ->
                            shz0 Segs6a.s6a_segs m P n -> shz0 Segs6a.s6a_segs m'' P n).
            { intros P n HPa HP8 Hn HPn S.
              apply (ZcC2KeepA.shz0_keep_pw m m'' P n); [| | | exact S].
              - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - HPa ALo. Z.div_mod_to_equations. lia.
              - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
                clear - HPa ALo Hn HPn. Z.div_mod_to_equations. lia.
              - intros x Hx. rewrite <- (zw_u x).
                assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) < 2 ^ 47
                             /\ 2147450880 <= bv_unsigned x < 17594333495296).
                { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *.
                  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
                  clear - Hx HPa HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
                apply KALLS; [apply OP.u64_range| |].
                + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
                  split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
                + unfold CompressClientStmtAU.zcXA, A_hookStmt.hook_XA. unfold amem_rng, SHB, HIGHMEM_LO in DAM.
                  clear - XB DAM BKd Hd1 Hd2 EPB2 DFN IH0. lia. }
             
            assert (EAE : d_alloc_n dE = d_alloc_n d1) by (rewrite EDE; destruct d1; reflexivity).
            assert (EDD : sd_blocks dE (d_blocks dE ++ d_blocks d) = sd_alloc_n d (d_alloc_n dE)).
            { rewrite EDE, ED1. destruct d. cbn. reflexivity. }
            assert (EA : forall k, d_alloc_n (sd_alloc_n d k) = k) by (intros k; destruct d; reflexivity).
            assert (SAN : forall k, d_sched32 (sd_alloc_n d k) = d_sched32 d /\ d_cfg (sd_alloc_n d k) = d_cfg d)
              by (intros k; destruct d; split; reflexivity).
            assert (SD1 : d_sched32 d1 = d_sched32 d /\ d_cfg d1 = d_cfg d)
              by (clear - ED1; rewrite ED1; destruct d; split; reflexivity).
            assert (ERC : zw (if c2_err X mod 2 ^ 64 =? 1 then 0 else c2_err X mod 2 ^ 64)
                          = Z_to_bv 64 (if c2_err X =? Z_STREAM_END then Z_OK else c2_err X)).
            { unfold Z_STREAM_END, Z_OK. pose proof ERRX as EB.
              destruct (Z.eqb_spec (c2_err X) 1) as [E1|E1].
              - rewrite E1. reflexivity.
              - replace (c2_err X mod 2 ^ 64 =? 1) with false.
                + rewrite zw_mod. reflexivity.
                + symmetry. apply Z.eqb_neq. intros E. apply E1. clear - E EB. Z.div_mod_to_equations. lia. }
            pose proof (ZLogCompress.ci_len _ _ _ CX) as CL. pose proof (ZLogCompress.ci_ao _ _ _ CX) as CAO'.
            pose proof (ZLogCompress.ci_left _ _ _ CX) as CLF.
            assert (ZO : zlength (ZcC2LoopA3.LU.c2_out X) = zlength (c2_out_rev X)).
            { unfold ZcC2LoopA3.LU.c2_out. rewrite ZLogCompress.zlength_rev_append.
              replace (zlength (@nil Z)) with 0 by reflexivity. apply Z.add_0_r. }
            unfold QT, RES. cbv beta iota. unfold CompressClientWrapAU.zc_postK.
            split; [exact FPT|].
            exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', FRe, fcE, m'', junkX.
            split; [rewrite ERC; reflexivity|].
            split; [exact FRME|].
            rewrite EDD, !EA.
            split; [reflexivity|].
            split; [rewrite EAE; clear - TK1; unfold A_d2wStmt.D2W_TICKS, CompressClientStmtAU.ZC_TICKS_A in *; lia|].
            split; [exact HP6|]. split; [rewrite SOE; exact SO2|].
            split.
            { assert (EPBX : PAEF_BLOCK + 24 <= AddrAUS.img_hi /\ PAEF_EXT + 4096 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK
                             /\ 0 <= PAEF_EXT) by (vm_compute; repeat split; discriminate).
              pose proof (ZcMainKitA.aef_cells_agreeA M1 mc d1 _ (ZcMainKitA.aef_cells_agreeA m' M1 d1 _ AEF2 AG1 IMG1) AWX IMGWL) as A3.
              pose proof (ZcMainKitA.aef_cells_agreeA mc M4 d1 _ A3 AG4 IMG4) as A4.
              destruct HCI as (_ & (iv2 & Hiv2 & I2a & I2b) & (iv3 & Hiv3 & I3a & I3b)).
              unfold PAEF_EXT_MAX in I3b.
              assert (KCI : forall A n iv, In iv (AM.aci AI) -> fst iv <= A -> A + n <= snd iv -> A + n <= AddrAUS.img_hi ->
                              forall x : word, A <= bv_unsigned x < A + n -> mE x = M4 x).
              { intros A n iv Hiv Ia Ib Ic x Hx. rewrite <- (zw_u x).
                refine (proj1 (KPE (bv_unsigned x) (OP.u64_range x) _ _)).
                - right. left. exists iv. split; [exact Hiv| clear - Ia Ib Hx; lia].
                - clear - Hx Ic FB. lia. }
              destruct A4 as (B1 & B2 & B3 & (rest & Hr & B4)).
              assert (A5 : aef_cells psegsAUS PAEF_BLOCK PAEF_EXT mE d1).
              { refine (conj _ (conj _ (conj _ (ex_intro _ rest (conj Hr _))))).
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B1].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B2].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                - apply (ZcC2KeepA.rw_cells_keep_pw M4 mE); [clear - EPBX; lia| cbn; clear - EPBX; lia| | exact B3].
                  intros x Hx. cbn in Hx. apply (KCI PAEF_BLOCK 24 iv2 Hiv2 I2a I2b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia.
                -  
                  apply (ZcC2KeepA.rw_cells_keep_pw M4 mE);
                    [clear - EPBX; lia
                    | first [ (clear - EPBX; change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z; lia)
                            | idtac "FB26-L1883"; (cbn; clear - EPBX; lia) ]
                    | | exact B4].
                  intros x Hx.
                  first [ change (Z.of_nat (Lib.Cells.cells_size [CB 4096%nat _])) with 4096%Z in Hx
                        | idtac "FB27-L1884"; cbn in Hx ].
                  apply (KCI PAEF_EXT 4096 iv3 Hiv3 I3a I3b ltac:(clear - EPBX; lia)).
                  clear - Hx. lia. }
              apply (ZcMainKitA.aef_cells_eqdA m'' d1); [exact (ZcMainKitA.aef_cells_agreeA mE m'' d1 _ A5 AG6 IMGR)| | |].
              - rewrite (proj1 (SAN _)). exact (eq_sym (proj1 SD1)).
              - rewrite EA. exact EAE.
              - rewrite (proj2 (SAN _)). exact (eq_sym (proj2 SD1)). }
            split; [exact MI6|]. split; [exact RT6|].
            split.
            { pose proof ERRE as HE.
              exact (ZcMainKitA.img_cells_agreeA mE m'' _ _ _ HE AG6 IMGR ltac:(clear - EPB3; lia) ltac:(cbn; clear - EPB3; lia)). }
            split.
            { eapply CompressClientShadowAU.keep_trans; [exact SHE|].
              intros A n W _. eapply wr_at_transport; [exact W|exact (ShadowKitA.wmono_grow psegsAUS mE m'' G6)]. }
            split.
            { assert (STKM : stk psegsAUS M FA SP).
              { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI' IH0; lia) (Z.le_refl _))
                  as (S0 & S1 & S2).
                split; [clear - S0 S1 Fa1 LOSP'; lia|]. split; [clear - S0 S1 Fa1 LOSP'; lia|].
                intros y Hy. apply S2. clear - Hy Fa1 LOSP'. lia. }
              assert (STKmE : stk psegsAUS mE FA SP).
              { apply (ZcC2KeepA.stk_keep_pw M mE FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI' IH0; lia)).
                intros x Hx. apply SVC. exact Hx. }
              apply (ZcC2TopA0.stk_growZ mE m'' lo SP SP); [| exact G6| clear - HHI' IH0; lia| apply Z.le_refl].
              exact (stk_merge psegsAUS mE lo FA SP STE STKmE ltac:(clear - Fa1 LOSP'; lia)). }
            split.
            { change CompressClientWrapAU.ZC_STACK_Z with 65472. unfold stk_shz0. unfold stk_shz0 in SZ.
              unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZE.
              assert (SA : shz0 Segs6a.s6a_segs m (SP - 65472) (FA - 8192 - (SP - 65472))).
              { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
                  clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
              assert (SC : shz0 Segs6a.s6a_segs m FA (SP - FA)).
              { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
                  clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
              assert (SB : shz0 Segs6a.s6a_segs m'' (FA - 8192) 8192).
              { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ mE m''); [exact AG6| | exact SZE].
                intros x Hx Hin. cbn [in_franges] in Hin.
                assert (EN : Z.of_nat (nshz (FA - 8192) 8192) = 1024).
                { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI' Fa1; lia). change (2 ^ 3) with 8.
                  clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
                rewrite EN in Hx. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - LOSP' HHI' Fa1; lia).
                change (2 ^ 3) with 8 in Hx. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
                clear - Hx Hin FB FLbnd DAF' FIN1 FIN2 Fa1 LOSP' ATL HHI' F0 SPT Ly3. Z.div_mod_to_equations. lia. }
              assert (E65 : 65472 = (FA - 8192 - (SP - 65472)) + 8192 + (SP - FA)) by lia.
              rewrite E65 at 2.
              apply (ShadowKitA.shz0_app psegsAUS m'' (SP - 65472) (FA - 8192 - (SP - 65472) + 8192) (SP - FA));
                [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear - Fa1; lia| clear - SP16; Z.div_mod_to_equations; lia
                | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3; lia| |].
              - apply (ShadowKitA.shz0_app psegsAUS m'' (SP - 65472) (FA - 8192 - (SP - 65472)) 8192);
                  [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| lia| clear - SP16; Z.div_mod_to_equations; lia
                  | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3 Fa1; lia| |].
                + apply KSH; [clear - LOSP' ATL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear - Fa1 LOSP'; lia
                             | clear - Fa1 SPT Ly3; lia| exact SA].
                + replace (SP - 65472 + (FA - 8192 - (SP - 65472))) with (FA - 8192) by lia. exact SB.
              - replace (SP - 65472 + (FA - 8192 - (SP - 65472) + 8192)) with FA by lia.
                apply KSH; [clear - LOSP' ATL Fa1; lia| clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1; lia
                           | clear - SPT Ly3; lia| exact SC]. }
            split.
            { intros a Ha HC HX. assert (E : m'' (Mem.wa a) = m (Mem.wa a)) by exact (KALLS a Ha HC HX).
              split; [exact E|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ E). exact W. }
            split.
            { rewrite ZLogCompress.zlength_rev_append. replace (zlength (@nil Z)) with 0 by reflexivity.
              clear - CL CAO' CLF. lia. }
            split.
            { apply ZLogCompress.bytes_rev_append; [exact (ZLogCompress.ci_out _ _ _ CX)| constructor]. }
            split.
            { assert (DSC : rw_cells psegsAUS mc dst ([CB (length (ZcC2LoopA3.LU.c2_out X))
                                                       (Stdio.to_bytes (ZcC2LoopA3.LU.c2_out X))]
                                                   ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopA3.LU.c2_out X))) junkX])).
              { apply (proj2 (Malloc_ifaceP.rw_cells_app psegsAUS mc dst _ _)). split; [exact OUTX|].
                cbn [Lib.Cells.cells_size Cells.csize].
                replace (dst + Z.of_nat (length (ZcC2LoopA3.LU.c2_out X) + 0)) with (dst + zlength (ZcC2LoopA3.LU.c2_out X))
                  by (unfold zlength; rewrite Nat.add_0_r; ring).
                exact ROOMX. }
              assert (CSZ : Z.of_nat (Lib.Cells.cells_size ([CB (length (ZcC2LoopA3.LU.c2_out X))
                                                                 (Stdio.to_bytes (ZcC2LoopA3.LU.c2_out X))]
                                                             ++ [CB (Z.to_nat (dlen - zlength (ZcC2LoopA3.LU.c2_out X))) junkX]))
                            = dlen).
              { cbn [Lib.Cells.cells_size Cells.csize app]. rewrite !Nat.add_0_r. clear - CL CAO' CLF ZO.
                unfold zlength in *. lia. }
              apply (ZcC2KeepA.rw_cells_keep_pw mc m''); [clear - DSTI IH0; lia| rewrite CSZ; clear - DST47; lia| | exact DSC].
              rewrite CSZ. intros x Hx.
              assert (HCd : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x)).
              { right. right. left. exists (AB.mkABlock (AB.ABHeap pd) Ad kd). split; [|cbn [AB.ab_addr AB.ab_size]; clear - Hx Hd1 Hd2; lia].
                apply in_or_app. left. apply (in_map to_ablock (LB ++ LBL) (pd, Ad, kd)). apply in_or_app. left. exact INd. }
              pose proof (FLdis (AB.mkABlock (AB.ABHeap pd) Ad kd)
                            ltac:(right; apply in_or_app; left; apply (in_map to_ablock (LB ++ LBL) (pd, Ad, kd));
                                  apply in_or_app; left; exact INd)) as FLd.
              cbn [AB.ab_addr AB.ab_size] in FLd.
              rewrite (AG6 x ltac:(cbn [in_franges]; unfold ZcC2EntA2.zfsh; change (2 ^ 3) with 8;
                                   clear - Hx HHd Hd1 Hd2 FIN1 FIN2 FLd BKd FB AHi; Z.div_mod_to_equations; lia)).
              transitivity (M4 x).
              - rewrite <- (zw_u x).
                exact (proj1 (KPE (bv_unsigned x) (OP.u64_range x) HCd ltac:(clear - Hx HHd Hd1 Hd2 FIN1 FIN2; lia))).
              - apply AG4. cbn [in_franges]. clear - Hx AP2. lia. }
            split.
            { assert (WRD : Mem.wr_at psegsAUS M4 dlc 8) by exact (wr_at_transport psegsAUS mc M4 _ _ WRc WM4).
              pose proof (ZcMainKitA.rw8_of_wrA M4 dlc (zs_total_out (c2_z X)) WRD CT4) as D4.
              apply (ZcC2KeepA.rw_cells_keep_pw M4 m''); [clear - DLCI IH0; lia| cbn; clear - DLC47; lia| | exact D4].
              intros x Hx. cbn in Hx.
              assert (HCc : AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FKBo 2 F :: FK) FA (bv_unsigned x))
                by (left; clear - Hx EDLC Fa1 DLC47; lia).
              rewrite (AG6 x ltac:(cbn [in_franges]; unfold ZcC2EntA2.zfsh; change (2 ^ 3) with 8;
                                   clear - Hx EDLC LOSP' ATL HHI' FB FLtop AHi; Z.div_mod_to_equations; lia)).
              rewrite <- (zw_u x).
              exact (proj1 (KPE (bv_unsigned x) (OP.u64_range x) HCc ltac:(clear - Hx EDLC LOSP' ATL FB; lia))). }
            split; [intros C; exfalso; exact (C eq_refl)|].
            split; [destruct (c2_err X =? Z_STREAM_END); [clear; unfold Z_OK; lia| exact ERRX]|].
            split.
            { rewrite ZLogCompress.zlength_rev_append. replace (zlength (@nil Z)) with 0 by reflexivity. rewrite Z.add_0_r.
              apply (ZLogCompress.ci_tot _ _ _ CX). clear - DL. lia. }
            split; [apply Z.le_refl| reflexivity].
  Qed.

End MainA.
