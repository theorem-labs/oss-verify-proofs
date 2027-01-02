(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(*                     the UBSan 1.4 port (DEV draft):        's UBSan 1.3.1 text (below) merged with plain's 1.3.1
   -> 1.4 delta (                    ,                       ); the 1.4 steps as in        's Zr_dinit_tailS draft:
   the tail starts at        ; frame 80 with s0 .. s7 and a junk slot (fj); at the tail s2 = As + 5888, s3 = st,
   s4 = lv, s5 = wrap, s6 = ml, s7 = wb; error path        ; 9 epilogue loads. *)
(** * W5V.U.Zr_dinit_tailSG - the U twin (UBSan round-trip image RtImageU) of plain live                         (md5 of record in the unit table),
    drafted by                           r2            (          s3   , step 2): imports to the U kits; the
    deflate() register file is the s3-free [deflR3] (W5V/U/Z_defl_kitG3; s2, s5 .. s8 fixed as in W5V);
    image proofs stubbed; addresses and U-only premises by hand from the GzUW donor (w5u/guw1, RT
    addresses).  NEW. *)

(** * W5V.U.Zr_dinit_tailSG - deflateInit2_'s tail (        at 1.4) at every deflateInit2 geometry (mmap-port,           ;
      geometry pin,                  (b); beside unit-d's Zr_dinit_tailS, which states it at windowBits 15 / memLevel 8)

    [dinitGAS_tailG]: Zr_dinitS's tail after the five rt_zalloc calls, with the four buffers at
    [Z.shiftl 1 wb * 2] / [Z.shiftl 1 wb * 2] / [Z.shiftl 1 (ml + 7) * 2] / [Z.shiftl 1 (ml + 6) * 4] bytes, the
    zlib wrap, 9 <= wb <= 15 and 1 <= ml <= 9.  The NULL arms are not walked: the RT harness's rt_zalloc never
    returns NULL (M1's Unr leaf), so the four blocks are given.  It stores the pending sizes, sym_buf / sym_end, level,
    strategy and method, and tail-calls deflateReset at every geometry (Zg_dresetGG.deflateResetG_specG).  The post
    [deflateInit_postGASG] is Zr_dinit_tailS's with [DREPqG] + [dszG] at (2^wb, 2^(ml + 7), 2^(ml + 6)) over the model
    state [dinitGSG_of] (Zr_dmodelSG), the blocks at their sizes ([blk5_blocksG]) and [dlay_ceilG].  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Private
  Contracts.Stream.Buffers Contracts.Stream.Segment.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.Target
  ubsan_halts.Spec.Driver ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_lib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Driver_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dreset.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dendk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dinit_pieces.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Zg_cfgtab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dinit_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dinit_tailS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dresetG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zg_dresetGG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Zr_dmodelSG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_dinit_piecesG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate ubsan_halts.Z.RefDeflateInitLib ubsan_halts.Z.RefDeflSafeI5b
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZApiOk ubsan_halts.Z.DeflateTaintRel
  ubsan_halts.Z.ZTaint ubsan_halts.Z.BoundPat ubsan_halts.Z.ZPat ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Notation MP := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.M PState).

Lemma pow_rngG : forall a lo hi, lo <= a <= hi -> 0 <= lo -> 2 ^ lo <= 2 ^ a <= 2 ^ hi.
Proof. intros a lo hi H H0. split; apply Z.pow_le_mono_r; lia. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** the five blocks at their sizes (Zlib_iface.blk5_blocks fixes the four buffers at the old sizes) *)
Definition blk5_blocksG (b : bptr * bptr * bptr * bptr * bptr) (As Aw Ap Ah Ab WS HS LB : Z) : list block :=
  let '(sp, wp, pp, hp, bp) := b in
  [(bp, Ab, LB * 4); (hp, Ah, HS * 2); (pp, Ap, WS * 2); (wp, Aw, WS * 2); (sp, As, 5968)].

(** Z_zrd.dlay_ceil at the buffers' sizes *)
Definition dlay_ceilG (L : dlay) (WS HS LB : Z) : Prop :=
  dl_As L + 5968 <= alloc_ceiling /\ dl_Aw L + WS * 2 <= alloc_ceiling /\ dl_Ap L + WS * 2 <= alloc_ceiling
  /\ dl_Ah L + HS * 2 <= alloc_ceiling /\ dl_Ab L + LB * 4 <= alloc_ceiling.

Section DINIT_TAILG.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmtG.
  Local Notation dinit_env_munchH := (dinit_env_munch HBR HFRAME).
  Local Notation dinit_pres_munchH := (dinit_pres_munch HND HBR HBD).

  Definition sx5G (jks : list byte) (wb ml : Z) : deflate_state := s_lbs (s_setup (orc jks) 0%N dinit_cs 1 wb ml) ml.

  Definition deflateInit_postGASG (lv st wb ml : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : PState) (LB : list block) (S ni ai no ao : Z) (p1 p2 : list byte) (lo B : Z) (canary : word) (m : mem)
      (As Aw Ap Ah Ab : Z) (r : option (bptr * bptr * bptr * bptr * bptr)) (s' : PState) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom usegs)
      /\ match r with
         | Some b => exists (G : N -> Z -> Z),
             lx_post_env m m' s s' (blk5_blocksG b As Aw Ap Ah Ab (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)))
               LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
             /\ a0 = wint Z_OK
             /\ rw_cells usegs m' S (zs_pub ni ai 0 no ao 0 p1 p2)
             /\ DREPqG m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G 1 wb ml lv st) zsG
             /\ dszG (dinitGSG_of G 1 wb ml lv st) (2 ^ wb) (2 ^ (ml + 7)) (2 ^ (ml + 6))
             /\ dlay_ceilG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6))
         | None =>
             lx_post_env m m' s s' [] LB sp tp B lo canary [(S, S + ZS_SIZEOF)] fc'
             /\ a0 = wint Z_MEM_ERROR
             /\ Buffers.released (rw_cells usegs m' S) CB
         end.

  Lemma dinitGAS_tailG : forall (lv st wb ml : Z), 0 <= lv <= 9 -> 0 <= st <= 4 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
    forall (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : mem) (s : PState) (LB : list block) (S ni ai ti no ao to : Z) (p1 p2 : list byte) (lo B : Z) (canary : word)
         (ps : bptr) (As : Z) (jks : list byte) (m1 : mem)
         (pw pp ph pb : bptr) (Aw Ap Ah Ab : Z) (jkw jkp jkh jkb : list byte) (mP2 mP3 mP4 mP5 : mem) (st5 : PState) (errv5 : word)
         (dt0 : word) (p30 : list byte) (adl0 resv0 : word) (fj : list byte)
         (ra0 v50 v51 v52 d51 d52 d53 d54 d55 d56 d57 v53 v54 v55 v56 : word),
    strm_in_frame sp S B -> lo <= bv_unsigned sp - Z_DEFLATEINIT_STACK -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
    lx_env mP5 st5 ((oblk (Some pb) Ab (Z.shiftl 1 (ml + 6) * 4) ++ oblk (Some ph) Ah (Z.shiftl 1 (ml + 7) * 2)
                     ++ oblk (Some pp) Ap (Z.shiftl 1 wb * 2) ++ oblk (Some pw) Aw (Z.shiftl 1 wb * 2)) ++ [(ps, As, 5968)]) LB
           (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary ->
    lx_pres LB (bv_unsigned sp) [(S, S + 112)] m mP5 -> ps_so st5 = ps_so s -> ps_fa st5 = ps_fa s ->
    rw_cells usegs m1 As [CB (Z.to_nat 5968) jks] ->
    (* 1.4: the state block is the memset's zeros from byte 8 on *)
    (forall k, 8 <= Z.of_nat k < 5968 -> nth k jks (Z_to_bv 8 0) = Z_to_bv 8 0) ->
    rblock_range As 5968 ->
    agree_on (As + 212) (As + 5881) m1 mP5 ->
    BKn (Some pw) Aw (Z.shiftl 1 wb * 2) mP2 mP5 -> BKn (Some pp) Ap (Z.shiftl 1 wb * 2) mP3 mP5
    -> BKn (Some ph) Ah (Z.shiftl 1 (ml + 7) * 2) mP4 mP5 ->
    (forall p, Some pw = Some p -> rblock_range Aw (Z.shiftl 1 wb * 2) /\ rw_cells usegs mP2 Aw [CB (Z.to_nat (Z.shiftl 1 wb * 2)) jkw]) ->
    (forall p, Some pp = Some p -> rblock_range Ap (Z.shiftl 1 wb * 2) /\ rw_cells usegs mP3 Ap [CB (Z.to_nat (Z.shiftl 1 wb * 2)) jkp]) ->
    (forall p, Some ph = Some p -> rblock_range Ah (Z.shiftl 1 (ml + 7) * 2) /\ rw_cells usegs mP4 Ah [CB (Z.to_nat (Z.shiftl 1 (ml + 7) * 2)) jkh]) ->
    (forall p, Some pb = Some p -> rblock_range Ab (Z.shiftl 1 (ml + 6) * 4) /\ rw_cells usegs mP5 Ab [CB (Z.to_nat (Z.shiftl 1 (ml + 6) * 4)) jkb]) ->
    rw_cells usegs mP5 As (dsA_raw (wz S) (jw jks 16) (jw jks 32) (wz 0) (wz Aw) (wz Ap) (wz Ah) (sx5G jks wb ml)
                                   (jp jks 12 4) (jp jks 52 4) (jp jks 73 3) (jp jks 92 4) (jp jks 148 4)) ->
    rw_cells usegs mP5 (As + 5881) (dsD_raw (jw jks 5888) (sx5G jks wb ml) (jp jks 5881 7) (jp jks 5908 4) (jp jks 5938 2) (jp jks 5944 4) (jp jks 5960 4)) ->
    rw_cells usegs mP5 S (zs_raw As ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0) ->
    rw_cells usegs mP5 (bv_unsigned sp + -80) [CB 8 fj; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM usegs (ret lops (Some (ps, pw, pp, ph, pb))) st5
      (deflateInit_postGASG lv st wb ml ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m As Aw Ap Ah Ab)
      (MS (mkR ra0 (wz (bv_unsigned sp + -80)) gp (wz RATP) v50 v51 v52 (wz S) (wz As) (wz Ab) d51 d52 d53 d54 d55 d56 d57
               (wz (As + 5888)) (wz st) (wz lv) (wz 1) (wz ml) (wz wb) s8 s9 s10 s11 v53 v54 v55 v56)
          F (wz (symaddr (Symbols.Ubsan.s_deflateInit2_ + 0x268)%Z)) fc None mP5 (seg_rom usegs)).
Proof using All.
    intros lv st wb ml Hlv Hst Hwb Hml. intros until v56. intros SIF LOSP SP16 FRM ENV5 PR5 ESO5 EFA5 CBs HZs BRs AGs5 BKw BKp BKh BUFw BUFp BUFh BUFb GA GD ZS FR.
    pose proof ENV5 as (HP5 & _ & ZLS & _ & _ & AUX & SPB & B63 & STK & CEIL & GLO & ERRC & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof SIF as SIF'. unfold strm_in_frame, ZS_SIZEOF in SIF'. pose proof LOSP as LOSP'. unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK in LOSP'.
    pose proof GLO as GLO'. unfold GLOBALS_TOP in GLO'.
    assert (E80 : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80) by (apply unsigned_lit; lia).
    rewrite E80 in STK, SPB.
    destruct BRs as (BRs1 & BRs2 & _ & BRs3 & BRs4).
    assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
    assert (EUs : bv_unsigned (wz As) = As) by (apply unsigned_lit; lia).
    unfold zs_raw, zs_pub in ZS. cbn [app] in ZS. unfold dsA_raw, sx5G in GA. unfold dsD_raw, sx5G in GD.
    cbn [s_lbs s_setup set_status set_wrap set_gzhead set_w_bits set_w_size set_w_mask set_hash_bits set_hash_size set_hash_mask set_hash_shift set_high_water set_lit_bufsize
         ds_of_oracle ds_status ds_pending_buf_size ds_pending ds_wrap ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask
         ds_window_size ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available
         ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match
         ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water] in GA, GD.
    unfold MallocRep.wz, Z_ZCALLOC, Z_ZCFREE in ZS.
    set (WSv := Z.shiftl 1 wb) in *. set (HSv := Z.shiftl 1 (ml + 7)) in *. set (LBv := Z.shiftl 1 (ml + 6)) in *.
    assert (RWS : 512 <= WSv <= 32768)
      by (unfold WSv; rewrite Z.shiftl_1_l; pose proof (pow_rngG wb 9 15 ltac:(lia) ltac:(lia)) as X;
          change (2 ^ 9) with 512 in X; change (2 ^ 15) with 32768 in X; exact X).
    assert (RHS : 256 <= HSv <= 65536)
      by (unfold HSv; rewrite Z.shiftl_1_l; pose proof (pow_rngG (ml + 7) 8 16 ltac:(lia) ltac:(lia)) as X;
          change (2 ^ 8) with 256 in X; change (2 ^ 16) with 65536 in X; exact X).
    assert (RLB : 128 <= LBv <= 32768)
      by (unfold LBv; rewrite Z.shiftl_1_l; pose proof (pow_rngG (ml + 6) 7 15 ltac:(lia) ltac:(lia)) as X;
          change (2 ^ 7) with 128 in X; change (2 ^ 15) with 32768 in X; exact X).
    assert (INs : In (ps, As, 5968) (((oblk (Some pb) Ab (LBv * 4) ++ oblk (Some ph) Ah (HSv * 2) ++ oblk (Some pp) Ap (WSv * 2) ++ oblk (Some pw) Aw (WSv * 2)) ++ [(ps, As, 5968)]) ++ LB))
      by (apply in_or_app; left; apply in_or_app; right; left; reflexivity).
    pose proof (munch_refl (WI S As) mP5) as MU5. pose proof (wmono_refl usegs mP5) as WM5. unfold WI in MU5.
    unfold implM. iprefix.
    zs. zs. zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mF end.
    assert (MIF : mem_inv usegs mF) by eassumption.

    zs.
    destruct (BUFw pw eq_refl) as ((BRw1 & BRw2 & _ & BRw3 & BRw4) & CBw). clear BUFw.
    assert (EUw : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
    if_false.

    zs. zs.
    destruct (BUFp pp eq_refl) as ((BRp1 & BRp2 & _ & BRp3 & BRp4) & CBp). clear BUFp.
    assert (EUp : bv_unsigned (wz Ap) = Ap) by (apply unsigned_lit; lia).
    if_false.

    zs. zs.
    destruct (BUFh ph eq_refl) as ((BRh1 & BRh2 & _ & BRh3 & BRh4) & CBh). clear BUFh.
    assert (EUh : bv_unsigned (wz Ah) = Ah) by (apply unsigned_lit; lia).
    if_false.

    zs.
    destruct (BUFb pb eq_refl) as ((BRb1 & BRb2 & _ & BRb3 & BRb4) & CBb). clear BUFb.
    assert (EUb : bv_unsigned (wz Ab) = Ab) by (apply unsigned_lit; lia).
    if_false.

    repeat zs.
    assert (HLT : bv_ltu (wz (Z.lxor Ab 18446744073709551615)) (wz LBv) = false).
    { assert (Hx : Z.lxor Ab 18446744073709551615 = 18446744073709551615 - Ab).
      { rewrite lnot_mod64 by lia. unfold Z.lnot, Z.pred. symmetry. apply Z.mod_unique_pos with (q := -1); change (2 ^ 64) with 18446744073709551616; lia. }
      rewrite Hx. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia. }
    rewrite HLT; cbv iota.
    do 9 zs.
    zstep. replace (le1 (wz 8)) with [Z_to_bv 8 8] by (vm_compute; reflexivity). mem_after_store.
    (* 1.4: mv a0,s0; ld ra, s0 .. s7 (9 loads); add sp,80; j deflateReset         *)
    zs. do 9 zs. zs. zs.
    release_frame FR STK (bv_unsigned sp).
    cbn [oblk app] in HP5.
    rewrite ?(Z.shiftl_mul_pow2 LBv 2), ?(Z.shiftl_mul_pow2 LBv 1) in * by lia.
    change (2 ^ 2) with 4 in *. change (2 ^ 1) with 2 in *.
    match goal with H : rw_cells _ _ (As + 5881) _ |- _ =>
      replace (LBv * 2 + LBv + -3) with ((LBv - 1) * 3) in H by lia end.

    assert (SEP : apart As 5968 Aw (WSv * 2) /\ apart As 5968 Ap (WSv * 2) /\ apart As 5968 Ah (HSv * 2) /\ apart As 5968 Ab (LBv * 4)
                  /\ apart Aw (WSv * 2) Ap (WSv * 2) /\ apart Aw (WSv * 2) Ah (HSv * 2) /\ apart Aw (WSv * 2) Ab (LBv * 4)
                  /\ apart Ap (WSv * 2) Ah (HSv * 2) /\ apart Ap (WSv * 2) Ab (LBv * 4) /\ apart Ah (HSv * 2) Ab (LBv * 4)).
    { unfold apart.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, LBv * 4)]) I2 => heap_sep st5 [(pb, Ab, LBv * 4)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X1.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2)]) I2 => heap_sep st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X2.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2)]) I2 =>
                    heap_sep st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X3.
      pose proof (fun b1 b2 (I1 : In b1 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2)]) I2 =>
                    heap_sep st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2)] _ mP5 b1 b2 HND HBD HP5 I1 I2) as X4.
      pose proof (X1 _ (ph, Ah, HSv * 2) (or_introl eq_refl) (or_introl eq_refl)) as Y1.
      pose proof (X1 _ (pp, Ap, WSv * 2) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as Y2.
      pose proof (X1 _ (pw, Aw, WSv * 2) (or_introl eq_refl) (or_intror (or_intror (or_introl eq_refl)))) as Y3.
      pose proof (X1 _ (ps, As, 5968) (or_introl eq_refl) (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Y4.
      pose proof (X2 (ph, Ah, HSv * 2) (pp, Ap, WSv * 2) (or_intror (or_introl eq_refl)) (or_introl eq_refl)) as Y5.
      pose proof (X2 (ph, Ah, HSv * 2) (pw, Aw, WSv * 2) (or_intror (or_introl eq_refl)) (or_intror (or_introl eq_refl))) as Y6.
      pose proof (X2 (ph, Ah, HSv * 2) (ps, As, 5968) (or_intror (or_introl eq_refl)) (or_intror (or_intror (or_introl eq_refl)))) as Y7.
      pose proof (X3 (pp, Ap, WSv * 2) (pw, Aw, WSv * 2) (or_intror (or_intror (or_introl eq_refl))) (or_introl eq_refl)) as Y8.
      pose proof (X3 (pp, Ap, WSv * 2) (ps, As, 5968) (or_intror (or_intror (or_introl eq_refl))) (or_intror (or_introl eq_refl))) as Y9.
      pose proof (X4 (pw, Aw, WSv * 2) (ps, As, 5968) (or_intror (or_intror (or_intror (or_introl eq_refl)))) (or_introl eq_refl)) as Y10.
      cbn [blk_addr blk_size fst snd] in Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8, Y9, Y10. clear - Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10. lia. }
    destruct SEP as (Qsw & Qsp & Qsh & Qsb & Qwp & Qwh & Qwb & Qph & Qpb & Qhb).

    assert (LAY : dlay_okG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) WSv HSv LBv).
    { constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab].
      - unfold blk_ok. clear - BRs1 BRs2 BRs3 BRs4. lia.
      - unfold blk_ok. clear - BRw1 BRw2 BRw3 BRw4. lia.
      - unfold blk_ok. clear - BRp1 BRp2 BRp3 BRp4. lia.
      - unfold blk_ok. clear - BRh1 BRh2 BRh3 BRh4. lia.
      - unfold blk_ok. clear - BRb1 BRb2 BRb3 BRb4. lia.
      - clear - SIF' B63 RSP LOSP' CEIL. lia.
      - unfold apart in *. clear - Qsw. lia.
      - unfold apart in *. clear - Qsp. lia.
      - unfold apart in *. clear - Qsh. lia.
      - unfold apart in *. clear - Qsb. lia.
      - unfold apart in *. clear - Qwp. lia.
      - unfold apart in *. clear - Qwh. lia.
      - unfold apart in *. clear - Qwb. lia.
      - unfold apart in *. clear - Qph. lia.
      - unfold apart in *. clear - Qpb. lia.
      - unfold apart in *. clear - Qhb. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRs3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRw3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRp3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRh3. lia.
      - unfold apart. clear - SIF' LOSP' CEIL BRb3. lia. }
    remember (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) as L eqn:EL.

    assert (ENVJ : lx_env m0 st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2); (ps, As, 5968)] LB
                          (wz (bv_unsigned sp + -80)) (wz RATP) B lo errv5 canary).
    { eapply (dinit_env_munchH mP5 m0); [exact ENV5| unfold WI; exact MU5| exact WM5| exact MIF| exact INs| rewrite E80; lia| lia| lia| lia]. }
    assert (PRJ : lx_pres LB (bv_unsigned sp) [(S, S + 112)] m m0).
    { eapply (dinit_pres_munchH LB _ m mP5 m0 st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2); (ps, As, 5968)]);
        [exact PR5| unfold WI; exact MU5| exact WM5| exact HP5| right; right; right; right; left; reflexivity| lia]. }
    pose proof ENVJ as (_ & _ & ZLSJ & _). pose proof (relro_clean_of_zl _ ZLSJ) as RCJ.

    assert (AGJ : agree_on (As + 212) (As + 5881) m1 m0)
      by (eapply (dinit_ags_munch m1 mP5 m0 S As); [exact AGs5| unfold WI; exact MU5| exact WM5| lia| lia| lia]).
    assert (AGw : agree_on Aw (Aw + 2 * WSv) mP2 m0).
    { replace (2 * WSv) with (WSv * 2) by lia.
      eapply agree_on_trans; [exact (BKw pw eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsw SIF' LOSP' CEIL BRw3 RSP RWS. unfold apart in Qsw. lia. }
    assert (AGp : agree_on Ap (Ap + 2 * WSv) mP3 m0).
    { replace (2 * WSv) with (WSv * 2) by lia.
      eapply agree_on_trans; [exact (BKp pp eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsp SIF' LOSP' CEIL BRp3 RSP RWS. unfold apart in Qsp. lia. }
    assert (AGh : agree_on Ah (Ah + 2 * HSv) mP4 m0).
    { replace (2 * HSv) with (HSv * 2) by lia.
      eapply agree_on_trans; [exact (BKh ph eq_refl)|]. apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsh SIF' LOSP' CEIL BRh3 RSP RHS. unfold apart in Qsh. lia. }
    assert (AGb : agree_on Ab (Ab + 4 * LBv) mP5 m0).
    { replace (4 * LBv) with (LBv * 4) by lia.
      apply (agree_on_of_munch _ _ _ _ _ MU5 WM5); [lia| lia|]. cbn [disjoint_from]. clear - Qsb SIF' LOSP' CEIL BRb3 RSP RLB. unfold apart in Qsb. lia. }

    remember (init_u64 (orc jks) 32 0 - Ab) as po eqn:Epo.
    assert (ST : DSTiG m0 L (spreGSG (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st)).
    { pose proof (recast_Bi m1 As jks 0%N dinit_cs CBs) as GB. pose proof (recast_C m1 As jks 0%N dinit_cs CBs) as GC.
      pose proof (recast_lt m1 As jks 0%N dinit_cs CBs) as Glt. pose proof (recast_dt m1 As jks 0%N dinit_cs CBs) as Gdt.
      pose proof (recast_bt m1 As jks 0%N dinit_cs CBs) as Gbt. pose proof (recast_blc m1 As jks 0%N dinit_cs CBs) as Gblc.
      pose proof (recast_heap m1 As jks 0%N dinit_cs CBs) as Gheap. pose proof (recast_dep m1 As jks 0%N dinit_cs CBs) as Gdep.
      replace (WSv * 2) with (2 * WSv) in CBw, CBp by lia. replace (HSv * 2) with (2 * HSv) in CBh by lia.
      pose proof (recast_bytes mP2 Aw jkw (2 * WSv) CBw ltac:(lia)) as Gwin. pose proof (recast_ush mP3 Ap jkp WSv CBp ltac:(lia)) as Gprev.
      pose proof (recast_ush mP4 Ah jkh HSv CBh ltac:(lia)) as Ghead. pose proof (recast_bytes mP5 Ab jkb (LBv * 4) CBb ltac:(lia)) as Gpend.
      replace (av8 (blk_bytes (orc jkb) (LBv * 4)) (LBv * 4)) with (av8 (blk_bytes (orc jkb) (LBv * 4)) (4 * LBv)) in Gpend
        by (f_equal; lia).
      unfold jw in GA. subst L. constructor.
      - abstract (do 5 eexists; rewrite spreGSG_A_cells; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab G5]; close_cells GA).
      - abstract (do 9 eexists; rewrite spreGSG_Bi_cells; unfold s_raw; cbn [dl_As G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.rw_cells_agree m1 m0); [exact GB| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 72 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (unfold dsC; rewrite spreGSG_C_cells; unfold s_raw; cbn [dl_As G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.rw_cells_agree m1 m0); [exact GC| lazymatch goal with |- agree_on _ (_ + Z.of_nat ?n) _ _ => replace (Z.of_nat n) with 8 by reflexivity end; eapply agree_on_sub; [exact AGJ| lia| lia]]).
      - abstract (do 5 eexists; rewrite spreGSG_D_cells; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab G5]; close_cells GD).
      - abstract (apply spreGSG_lt; unfold s_raw; cbn [G5]; apply (dlt_agree m1 m0 _ _ Glt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_dt; unfold s_raw; cbn [G5]; apply (ddt_agree m1 m0 _ _ Gdt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_bt; unfold s_raw; cbn [G5]; apply (dbt_agree m1 m0 _ _ Gbt); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_blc; unfold s_raw; cbn [G5]; apply (dblc_agree m1 m0 _ _ Gblc); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_heap; unfold s_raw; cbn [G5]; apply (dheap_agree m1 m0 _ _ Gheap); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_dep; unfold s_raw; cbn [G5]; apply (ddep_agree m1 m0 _ _ Gdep); cbn [dl_As]; eapply agree_on_sub; [exact AGJ| lia| lia]).
      - abstract (apply spreGSG_win; cbn [dl_Aw G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_agree mP2 m0); [exact Gwin| rewrite av8_length, Z2Nat.id by lia; exact AGw]).
      - abstract (apply spreGSG_prev; cbn [dl_Ap G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u16arr_agree mP3 m0); [exact Gprev| rewrite av16_length, Z2Nat.id by lia; exact AGp]).
      - abstract (apply spreGSG_head; cbn [dl_Ah G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u16arr_agree mP4 m0); [exact Ghead| rewrite av16_length, Z2Nat.id by lia; exact AGh]).
      - abstract (apply spreGSG_pend; cbn [dl_Ab G5]; eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_agree mP5 m0); [exact Gpend| rewrite av8_length, Z2Nat.id by lia; exact AGb]).
      - exact (spreGSG_lens _ _ _ _ _ _ _).
      - abstract (exact LAY).
      - abstract (exact (spreGSG_geo (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st Hwb Hml)). }
    destruct (spreGSG_facts (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st) as (Fchk & Fwrap & Flev & Fws & Fhs & Flb).
    (* 1.4: deflateResetKeep keeps matches at level 0; here it is the memset's 0 *)
    assert (HM0 : ds_matches (spreGSG (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st) = 0).
    { change (ds_matches (spreGSG (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st)) with (init_u32 (orc jks) 5928 0).
      rewrite (init_u32_ole (orc jks) (orc_range jks)), Z.mul_0_r, Z.add_0_r.
      apply ole_zero. intros k Hk. unfold orc. rewrite HZs by lia. reflexivity. }
    eapply evt_mono.
    { eapply (deflateResetG_specG HTRI L WSv HSv LBv (spreGSG (G5 jks jkw jkp jkh jkb) po 1 wb ml lv st) ni ai ti no ao to p1 p2 (wz 0) (wz 0) dt0 p30 adl0 resv0 lo).
      - exact ST.
      - unfold dszG. split; [exact Fws| split; [exact Fhs| exact Flb]].
      - subst L. unfold zs_raw, zs_pub. cbn [app dl_S dl_As]. exact ZS.
      - exact RCJ.
      - exact Fchk.
      - rewrite Fwrap. lia.
      - rewrite Flev. exact Hlv. - exact HM0. - reflexivity.
      - exact STK.
      - subst L. unfold dlay_belowG. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab]. clear - SIF' LOSP' CEIL GLO' BRs3 BRw3 BRp3 BRh3 BRb3. lia.
      - unfold Z_DRESET_STACK. clear - LOSP'. lia.
      - exact MIF.
      - subst L. reflexivity. }
    intros ms' POST. cbv beta.
    destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & EA0 & ZS' & ST' & SZ').
    rewrite dinitGSG_state_eq in ST', SZ'.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm st5 (deflateInit_postGASG lv st wb ml ra sp gp (wz RATP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB S ni ai no ao p1 p2 lo B canary m As Aw Ap Ah Ab) msx) end.
    cbn [ret lops Target.ops]. apply implM_ret. apply evt_done.
    unfold deflateInit_postGASG. do 15 eexists. exists F, fc, m'.
    split; [reflexivity|]. cbv beta iota.
    exists (G5 jks jkw jkp jkh jkb).
    subst L. cbn [dl_S dl_As dl_Ah] in MU'. cbn [dl_S dl_As] in ZS'.

    assert (LBR : forall bx, In bx LB -> blk_addr bx + blk_size bx <= lo
                                    /\ (blk_addr bx + blk_size bx <= As \/ As + 5968 <= blk_addr bx) /\ (blk_addr bx + blk_size bx <= Ah \/ Ah + HSv * 2 <= blk_addr bx)).
    { intros bx Hb. pose proof (HBR _ _ _ bx HP5 ltac:(do 5 right; exact Hb)) as (_ & _ & _ & X1 & _).
      pose proof (heap_sep st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2); (ps, As, 5968)] LB mP5 (ps, As, 5968) bx HND HBD HP5
                    ltac:(do 4 right; left; reflexivity) Hb) as X2.
      pose proof (heap_sep st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2); (ps, As, 5968)] LB mP5 (ph, Ah, HSv * 2) bx HND HBD HP5
                    ltac:(right; left; reflexivity) Hb) as X3.
      cbn [blk_addr blk_size fst snd] in X2, X3. clear - X1 X2 X3 CEIL. lia. }

    assert (ENVE : lx_env m' st5 [(pb, Ab, LBv * 4); (ph, Ah, HSv * 2); (pp, Ap, WSv * 2); (pw, Aw, WSv * 2); (ps, As, 5968)] LB sp (wz RATP) B lo errv5 canary).
    { eapply (lx_env_munch _ m0 m'); [exact HFRAME| exact ENVJ| exact MU'| exact WM'| exact MI'| exact STK'| clear - SIF'; lia| |].
      - constructor; [left; cbn [fst]; clear - CEIL; lia|].
        constructor; [left; cbn [fst]; clear - CEIL SIF' LOSP'; lia|].
        constructor; [right; right; exists (ps, As, 5968); split; [do 4 right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]|].
        constructor; [right; right; exists (ph, Ah, HSv * 2); split; [right; left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]| constructor].
      - intros a Ha. cbn [outside fst snd]. clear - Ha SIF' LOSP' CEIL GLO' BRs3 BRh3 BRs4 BRh4 B63 RSP RHS.
        split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    split.
    { unfold lx_post_env. split; [exists errv5; exact ENVE|]. split; [exact FRM|]. split; [| split; [exact ESO5| exact EFA5]].
      eapply lx_pres_trans; [exact PRJ|]. eapply lx_pres_of_munch; [exact MU'| exact WM'|].
      intros a (NX & [Ha|[(bx & Hb & Hr)|[Ha _]]]); cbn [rin_ivs fst snd] in NX; unfold ZS_SIZEOF in NX; cbn [outside fst snd].
      - clear - NX Ha SIF' LOSP' CEIL BRs3 BRh3. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
      - destruct (LBR bx Hb) as (Y1 & Y2 & Y3). clear - NX Hr Y1 Y2 Y3 SIF' LOSP' CEIL. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]].
      - clear - NX Ha GLO' SIF' LOSP' CEIL BRs4 BRh4. split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    split; [rewrite EA0; unfold wint, ZApi.Z_OK, MallocRep.wz; apply bv_eq; reflexivity|].
    unfold zs_raw in ZS'. apply Startup_glue.rw_cells_app in ZS'. destruct ZS' as [ZP ZQ].
    split; [exact ZP|].
    split.
    - split; [| exact ST']. unfold dzq. cbn [zs_msg zs_data_type zs_adler zsG]. exists p30, resv0.
      unfold zs_priv_cells. cbn [dl_S dl_As].
      lazymatch type of ZQ with rw_cells _ _ (_ + Z.of_nat ?n) _ => replace (Z.of_nat n) with 48 in ZQ by reflexivity end.
      close_cells ZQ.
    - split.
      + exact (dinitGSG_dsz _ _ _ _ _ _).
      + unfold dlay_ceilG. cbn [dl_As dl_Aw dl_Ap dl_Ah dl_Ab]. clear - BRs3 BRw3 BRp3 BRh3 BRb3. lia.
  Qed.
End DINIT_TAILG.
End WithCeiling0.
