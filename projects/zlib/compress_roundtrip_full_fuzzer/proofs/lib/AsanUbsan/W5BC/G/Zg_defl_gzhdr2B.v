(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_gzhdr2B.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_defl_gzhdr2B.v from live:BOBB/Zg_defl_gzhdr2B.v, source md5                                  *)
(** * B.Zg_defl_gzhdr2B: deflate()'s gzip header (GZIP_STATE, gzhead = Z_NULL) on gzio's patched both image, part 2
    (H-both B2, pc-deflate; GzWA/WA_GzHdr2's lemmas on the both image)

    [defl_gzhdr2GB]: from the XFL code (       , [Zg_defl_gzhdrB.DKGZ2B]) through XFL, OS_CODE and status = BUSY_STATE
    to the call of flush_pending ([DKFPGZB], return address        ).  [defl_gzhdrGB]: the whole arm, from the status
    chain to that call at [gzhdr_st].  [defl_gzhdr_retGB]: from flush_pending's return ([DKFRGZB]): pending <> 0
    returns Z_OK with last_flush = -1 ([DKE]); pending = 0 falls through the EXTRA / NAME / COMMENT / HCRC tests to
    the blocks ([DK90]).  [cut_fpGZB]: the call between, as B.Zg_deflA's [cut_fpG].  [defl_dispG3B]: the status
    dispatch with GZIP_STATE (57) added, which goes to the chain as BUSY_STATE (113) does. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pendA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_deflA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_gzhdrB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBGzCrcB.CrcB_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.
Local Ltac gXT := rewrite xor_guard by lia; gT.

(** [join_xflB X PC]: the walk continues at PC for any a1 / a3 and any a2 whose low byte is XFL (both level cases end
    there) *)
Local Ltac join_xflB X PC :=
  CrcB_kit.with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let R := fresh "REST" in
      enough (R : forall y11 y12 y13 : word, bv_unsigned y12 mod 2^8 = wrap8 (gz_xfl X) mod 2^8 ->
                  evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                    x28 x29 x30 x31) F (Z_to_bv 64 PC) fc rv mm ro));
      [ | intros ? ? ? XFL ] end).

Definition ZB_GZH_RET : Z := (symaddr (Symbols.AsanUbsan.s_deflate + 0x1424)%Z).

Section GZHDR2GB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** the gzip arm's call of flush_pending (B.Zg_defl_hdr2A's [DKFPG] at return address        ) *)
Definition DKFPGZB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR (wz ZB_GZH_RET) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_S L)) y11 y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bosegs)).

(** flush_pending's return into the gzip arm (B.Zg_defl_hdr2A's [DKFRG] at        ) *)
Definition DKFRGZB (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y22 y25 y26 y27 y28 y29 y30 y31 : word) (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bosegs Q (MS (mkR (wz ZB_GZH_RET) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18
                         (wz (dl_As L)) y20 (wz SHB) y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz ZB_GZH_RET) fc None m (seg_rom bosegs)).

Lemma defl_gzhdr2GB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 2 <= 4 * lbG ->
  DKFPGZB Σ c Q (gzhdr2_st X) ->
  DKGZ2B RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X LV SG RP0 RP2 KFP. unfold DKGZ2B. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof ST as ST0. open_DSTAGs ST. clear GA0 || idtac. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold ZB_GZH_XFL.
  zhide.
  (* XFL: level 9 gives 2, else ((level < 2) | (strategy >= 2)) << 2 *)
  zstep. ck3. slT. zstep. zstep.
  (* both level cases meet at         with a2 = XFL (a1, a3 scratch) *)
  join_xflB X (symaddr (Symbols.AsanUbsan.s_deflate + 0x1324)%Z).
  { zstep. if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia; rewrite ?sx32_wz, ?unsigned_lit in KL9 by lia.
    - zstep. ck3. slT. zstep. zstep. zstep. zstep. zstep. zstep.
      apply REST.
      assert (N9 : ds_level X <> 9) by lia.
      unfold gz_xfl. rewrite (proj2 (Z.eqb_neq _ _) N9).
      clear - GRw GRh GRl GRwa GRha GRla LV SG N9.
      remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est.
      assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
      assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
      destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
        destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
    - zstep. zstep.
      apply REST. unfold gz_xfl. replace (ds_level X =? 9) with true by (symmetry; apply Z.eqb_eq; lia). vm_compute. reflexivity. }
  (*                      *) zstep.
  (*                                        *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                        *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gXT.
  (*                                        *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                                        *) slT.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (gz_xfl X)) ltac:(exact XFL).
  (*                      *) zstep.
  (*                                        *) slT.
  (*                       *) zs.
  (*                      *) zstep.
  (*                                        *) slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gT.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gXT.
  (*                                        *) gT.
  (*                       *) zstep.
  (*                      *) zstep.
  (*                     *) zstep.
  (*                      *) zs.
  (*                                        *) slT.
  (*                 *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  (*                      *) zs.
  (*                     *) zstep.
  (*                       *) zs.
  (*                                        *) slT.
  (*                   *) zstep.
  (*                     *) zs.
  (*                                   *) zstep.
  name_mem mC.
  (* the state is gzhdr2_st X: the call of flush_pending *)
  unfold DKFPGZB in KFP. eapply KFP with (j0 := j0) (j128 := j128).
  tr_groupsAGs MUf.
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  - split; [exists zp1, zp2, zp3, zresv; unfold gzhdr2_st, zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc
    di_zcfree haG];
            unfold ZG_ZALLOC, ZG_ZFREE; dsred; exact ZS|].
    unfold gzhdr2_st. dsred.
    constructor; [exn_5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc
                 | exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY| assumption| assumption].
  - unfold gzhdr2_st. dsred.
    apply (dout_agree bosegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
  - unfold gzhdr2_st. dsred. exact ROOM.
  - unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.

(** the whole arm, from the status chain (status 57) to the call of flush_pending at [gzhdr_st] *)
Lemma defl_gzhdrGB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_pending X -> ds_pending X + 10 <= 4 * lbG ->
  DKFPGZB Σ c Q (gzhdr_st X) ->
  DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X EST GZH LV SG RP0 RP10 KFP.
  apply (defl_gzhdr1GB (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X EST GZH RP0 ltac:(lia)).
  apply (defl_gzhdr2GB Σ c Q (gzh8_st X)); [unfold gzh8_st; dsred; lia ..| rewrite gzhdr2_gzh8; exact KFP].
Qed.

Lemma defl_gzhdr_retGB : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= ds_pending X2 < 2^64 -> ds_status X2 = 113 ->
  (ds_pending X2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (ds_pending X2 = 0 -> DK90 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X2) ->
  DKFRGZB Σ c Q X2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X2 RPF ST113 KLF K90. unfold DKFRGZB. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  rewrite ST113 in GA.
  pose proof (rw_cells_app_r' m _[CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76)))] _ FR) as FR80.
  cbn [cells_size csize Nat.add app Z.of_nat Pos.of_succ_nat Pos.succ] in FR80.
  replace (bv_unsigned (r_sp r) + -256 + 80) with (sp + -176) in FR80 by lia.
  pose proof FR as FR0. unfold spF, deflA_saved in FR. cbn [app] in FR.
  unfold ZB_GZH_RET.
  zhide.
  zs. zstep. slT. zs. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  - (* pending = 0: status 113 falls through the EXTRA / NAME / COMMENT / HCRC tests to the blocks *)
    zstep. slT. zs. zs. zs. zstep. zstep. closed_br.
    zstep. slT. zs. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. zstep. zstep. closed_br.
    unfold DK90, DKG in K90. eapply (K90 ltac:(lia)). exact DI0.
  - (* pending <> 0: last_flush = -1, return Z_OK *)
    zs. zstep. sl. zstep.
    eapply (defl_lfG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X2); [exact DI0| reflexivity| exact FR80| exact (KLF ltac:(lia))].
Qed.

(** the status dispatch (ZA_DEFL_DISP) with GZIP_STATE added: status 57 takes the 666 test's fall-through to the
    chain, as 113 does (B.Zg_defl_hdrA's [defl_dispG] for the other three) *)
Lemma defl_dispG3B : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  (ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  (ds_status X = 42 -> DKHG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 57 \/ ds_status X = 113 -> DKC RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) = 0 -> DK98 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X) ->
  (ds_status X = 666 -> cs_avail_in (ds_strm X) <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return X Z_BUF_ERROR))) ->
  DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X HST RAI KH KC K98 KERR.
  destruct HST as [E|[E57|[E|E]]].
  1, 3, 4: apply (defl_dispG (ALLOC := ALLOC) RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X ltac:(lia) RAI KH (fun E'
    => KC (or_intror E')) K98 KERR).
  unfold DKB. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(lo, sp)] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RST : - 2^31 <= ds_status X < 2^31) by lia.
  unfold spP, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_DISP.
  zhide.
  zstep. slT. zs. zstep. zstep. zstep. zstep. zstep. name_mem mF.
  assert (DIF : DI Σ c X (spF L flush (firstn 56 (firstn 64 j0)) j128) mF).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mF _ _ DI0 MU WM); [assumption| exact STK| assumption| | | exact ROOM|].
    - apply (DREPAGs_agree haG bosegs m mF L X DR).
      + eapply (ag_blocksAGs_munch haG); [exact LAY| exact MUf| | | | |]; cbn [disjoint_from]; slia.
      + apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - apply (dout_agree bosegs m mF L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mF _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  rewrite E57 in *.
  zstep. closed_br. zstep. zstep. closed_br. unfold DKC, DKG in KC. rewrite E57 in KC. eapply (KC (or_introl eq_refl)). exact DIF.
Qed.
End GZHDR2GB.
Arguments DKFPGZB : clear implicits. Arguments DKFPGZB {ALLOC}.
Arguments DKFRGZB : clear implicits. Arguments DKFRGZB {ALLOC}.

(** the flush_pending call between the two arms, as B.Zg_deflA's [cut_fpG] for the zlib header *)
Section CUTGZB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.

Lemma cut_fpGZB : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = lbG -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRGZB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ' c (CK RT PMc POST Σ') (flush_pending X)) ->
  DKFPGZB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c (CK RT PMc POST Σ) X.
Proof using AF HFP FDO MST CTX CRB GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPGZB. intros F fc. intros until j128. intros m DI0. apply evt_done. unfold CK.
  apply (call_fpG (ALLOC := ALLOC) RT AF HFP Σ0 PMc L flush inp rest0 lo r me FDO MST CTX B CRB POST Σ c X ZB_GZH_RET y9
    y18 y20 y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27
           (spF L flush j0 j128) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m ltac:(unfold ZB_GZH_RET; lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply (CK_evt RT AF PMc MST POST).
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.
End CUTGZB.
