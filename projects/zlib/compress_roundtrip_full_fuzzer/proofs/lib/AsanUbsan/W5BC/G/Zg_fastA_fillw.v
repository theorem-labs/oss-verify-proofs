(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_fastA_fillw.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_fastA_fillw.v from live:BOBB/Zg_fastA_fillw.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_fastA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section FW.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Let FRM (j32 : word) := FRMF L flush j0 j32 (SH96r L) (SH172r L) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Local Notation WI := (WINVF L wsG hsG lbG flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma FF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Definition head_lo_st (x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem) : machine_state :=
  MS (mkR (wz FA_FILL_RA) (wz (sp + -320)) gp tp x5 x6 (SH128r L) (SH112r L) (wz (dl_As L + 172)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16 x17
           (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) (SH160r L) x29 x30 x31)
     F (wz ZA_FILL_WINDOW) fc None m' (seg_rom bosegs).

Definition head_hi_st (x1 x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem) : machine_state :=
  MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_lookahead X)) (wz 261) x12 x13 x14 x15 x16 x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
     F (wz FA_HASH) fc None m' (seg_rom bosegs).

Lemma fastA_head : forall (Q : machine_state -> Prop) (mb : mem) (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem)
    (j32 j176 j192 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono bosegs mb m' -> ART RT Σ m') ->
  WI mb X m j32 j176 j192 zp1 zp2 zp3 zresv -> 0 <= ds_lookahead X < 2^31 ->
  (forall m', WI mb X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv -> ds_lookahead X < 262 -> Q (head_lo_st x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m')) ->
  (forall m', WI mb X m' j32 (SH96r L) (SH172r L) zp1 zp2 zp3 zresv -> 262 <= ds_lookahead X -> Q (head_hi_st x1 x5 x6 x12 x13 x14 x15 x16 x17 x29 x30 x31 F fc m')) ->
  evt bosegs Q (MS (fastRA L sp gp tp x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x23 x24 x28 x29 x30 x31) F (wz FA_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL IO LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until zresv. intros AM (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM) LA KLO KHI.
  unfold head_lo_st, head_hi_st in KLO, KHI.
  unfold WINVF, FRF, FRMF, fastRA, fastA_slots, slowA_saved, FA_HEAD, FA_FILL_RA, FA_HASH, ZA_FILL_WINDOW, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *.
  cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  pose proof IO as IO'. destruct IO' as [_ NO0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. cbn [di_top haG] in NO0.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(sp + -144, sp + -120)] mm) as MUf end.

  zstep. zstep. zstep. if_false. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
  -
    apply evt_done. apply KHI; [| lia].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [exact FRL|]. split.
    { apply (DSTAGs_agree haG bosegs m _ L X ST0). eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn
      [disjoint_from]; lia. }
    split; [exact ZS|]. split; [| exact ROOM].
    unfold dout in *. apply (u8arr_agree bosegs m _ _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
  -
    zstep. zstep. zstep. zstep.
    apply evt_done. apply KLO; [| lia].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact ZSH|]. split; [exact FRL|]. split.
    { apply (DSTAGs_agree haG bosegs m _ L X ST0). eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn
      [disjoint_from]; lia. }
    split; [exact ZS|]. split; [| exact ROOM].
    unfold dout in *. apply (u8arr_agree bosegs m _ _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
Qed.

Definition fillRF (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (SH112r L) (wz (dl_As L + 172)) x10 x11 x12 x13 x14 x15 x16 x17
      (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) x28 x29 x30 x31.

Lemma fastA_f2ret : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j32 : word),
  ART RT Σ m -> DSTAGs haG bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -320) (FRM j32) ->
  0 <= ds_lookahead X < 262 -> flush = 0 ->
  evt bosegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz FA_EPI) fc None m (seg_rom bosegs))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j32. intros HA ST FRL LA F0. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_EPI, FA_RET0, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. rewrite F0. zstep. zstep. try brF. zstep. zstep. brT. zstep. zstep.
  apply evt_done. exn_27. all: reflexivity.
Qed.

Lemma fastA_f2tail : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j32 : word),
  ART RT Σ m -> DSTAGs haG bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -320) (FRM j32) ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt bosegs (eq (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (SH112r L) (wz (dl_As L + 172)) (wz 0) (wz flush) x12 x13 (wz (dl_As L + 5888)) x15 x16 x17
                         (wz (dl_As L + 88)) (wz SHB) (SH160r L) (SH88r L) (wz (dl_As L + 128)) (SH120r L) (SH140r L) (wz (dl_As L + 160)) (wz (dl_As L + 140)) (SH128r L) x28 x29 x30 x31)
                    F (wz FA_TAIL) fc None m (seg_rom bosegs)))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j32. intros HA ST FRL LA F1 FR. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_TAIL, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. rewrite LA. zstep. zstep. zstep. brT. zstep. brT.
  apply evt_done. reflexivity.
Qed.

Lemma fastA_f2hash : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem) (j32 : word),
  ART RT Σ m -> DSTAGs haG bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -320) (FRM j32) ->
  1 <= ds_lookahead X -> ds_lookahead X < 2^31 -> (flush <> 0 \/ 262 <= ds_lookahead X) -> 0 <= flush < 2^32 ->
  evt bosegs (eq (MS (fastRA L sp gp tp x1 x5 x6 (SH128r L) (SH112r L) (wz (ds_lookahead X)) (wz 3) x12 x13 (wz (dl_As L + 5888)) x15 x16 x17 (SH88r L) (SH120r L) (SH140r L) (SH160r L) x29 x30 x31)
                    F (wz (if 3 <=? ds_lookahead X then FA_HASH else FA_MTEST)) fc None m (seg_rom bosegs)))
    (MS (fillRF x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until j32. intros HA ST FRL L1 LB FL FR. unfold FRM, FRMF, fillRF, fastRA, fastA_slots, slowA_saved, FA_FILL_RA, FA_HASH, FA_MTEST, SH96r, SH172r, SH160r, SH128r, SH112r, SH88r, SH120r, SH140r, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zstep. zs. zstep. zstep.

  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [| zstep; zstep; brF].
  all: zstep; brF.
  all: zstep; zstep; zstep; if_false; zstep; zs.
  all: zstep; zstep; zstep; zstep; zstep; zstep.
  all: if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  all: first [ replace (3 <=? ds_lookahead X) with false by (symmetry; apply Z.leb_gt; lia) | replace (3 <=? ds_lookahead X) with true by (symmetry; apply Z.leb_le; lia) ].
  all: apply evt_done; reflexivity.
Qed.
End FW.
