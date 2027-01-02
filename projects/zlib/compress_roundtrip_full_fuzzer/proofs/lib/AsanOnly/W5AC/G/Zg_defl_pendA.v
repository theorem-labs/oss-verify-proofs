(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 deflate pending flush 1.4: frame 336, the 1.4 stores (96 104 176 184 112 224 160 168), 64-bit pending in s1 with the other min branch, memcpy args without the zero-extension; source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_pendA.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_pendA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta c7a39989a4c4d8c30fb18c3c3c908d0e *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_flushpend
  ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pendM_stG (L : dlay) (r : sregs) (X1 : deflate_state) (flen : Z) (F : bvmap 5 word) (fc : fcsr0)
    (y5 y6 y7 y8 y14 y15 y16 y17 y23 y28 y29 y30 y31 : word) (m : word -> option byte) : machine_state :=
  MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_deflate + 0x314)%Z)) (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (Z_to_bv 64 flen)
          (Z_to_bv 64 (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1))))) (Z_to_bv 64 (dl_Ab L + ds_pending_out X1)) (Z_to_bv 64 flen) (Z_to_bv 64 (dl_S L))
          y14 y15 y16 y17 (Z_to_bv 64 SHB) (Z_to_bv 64 (dl_As L + 32)) (Z_to_bv 64 (gsh (dl_As L + 32))) (Z_to_bv 64 (dl_As L + 76)) (Z_to_bv 64 (gsh (dl_As L + 40))) y23
          (Z_to_bv 64 (dl_S L + 24)) (Z_to_bv 64 (dl_As L + 40)) (Z_to_bv 64 (dl_S L + 32)) (Z_to_bv 64 (dl_As L)) y28 y29 y30 y31)
     F (Z_to_bv 64 e_asan_memcpy) fc None m (seg_rom asegs).

(* unit-d 1.4: the min(pending, avail_out) join sets s1 (x9 = position 10 = root.left.right.left), not s4 (x20). *)
Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?L1 ?o1 (TNode (TNode ?E (Some _) ?E') ?o5 ?R5)) None ?R) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode (TNode L1 o1 (TNode (TNode E (Some v) E') o5 R5)) None R) F (Z_to_bv 64 pcj) fc None m rom))
  end.

(** A branch fact [K] of the rank test (deflate.c's RANK(flush) <= RANK(old_flush)), for each last flush and each flush.
  *)
Local Ltac rank_cases d flush RLF HFL K :=
  revert K; revert RLF HFL; generalize (ds_last_flush d) flush; clear; intros lf fl RLF HFL;
  assert (L8 : lf = -2 \/ lf = -1 \/ lf = 0 \/ lf = 1 \/ lf = 2 \/ lf = 3 \/ lf = 4 \/ lf = 5) by lia;
  assert (F6 : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4 \/ fl = 5) by lia;
  clear RLF HFL; destruct L8 as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; destruct F6 as [->|[->|[->|[->|[->| ->]]]]];
  vm_compute; intros K; first [discriminate K | exact (K eq_refl) | reflexivity | intros K2; discriminate K2].


Section PENDG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Definition DKMG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (flen : Z) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y14 y15 y16 y17 y23 y28 y29 y30 y31 : word) (j0 j120 j128 j136 j144 j152 j192 j200 j208 : list byte) (m1 : mem),
    DI Σ c X1 (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) m1 ->
    evt asegs Q (pendM_stG L r X1 flen F fc y5 y6 y7 y8 y14 y15 y16 y17 y23 y28 y29 y30 y31 m1).

Lemma defl_pendG : forall Σ c (Q : machine_state -> Prop) (d : deflate_state),
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 4 * lbG -> ds_lit_bufsize d = lbG ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_len (tr_flush_bits (set_last_flush d flush)) = 0 ->
   DKB RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (flush_pending (set_last_flush d flush))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 < fp_len (tr_flush_bits (set_last_flush d flush)) ->
   DKMG Σ c Q (tr_flush_bits (set_last_flush d flush)) (fp_len (tr_flush_bits (set_last_flush d flush)))) ->
  DK1 RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q d.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q d RAO RAI RLF RP LBS FPOK KBUF KRK KB0 K0 KM.
  unfold DK1. intros F fc. intros until j224. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf2.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  unfold spE, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_P1.
  zhide.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q d (symaddr (Symbols.Asan.s_deflate + 0x400)%Z)); [left; split; reflexivity| exact DI0| reflexivity| exact (KBUF ltac:(lia))].
  - zs. zs. zs. zs. zstep. zstep. zstep. zs. zstep. slT. zs.
    zs. zs. name_mem mA.
    zstep. ck3. slT. zstep.
    zs. zs. name_mem mB.
    tr_groupsAGs MUf1.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
    assert (ST1 : DSTAGs haG asegs mB L s1 wsG hsG lbG).
    { rewrite Es1. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY| assumption| assumption]. }
    assert (DOUT1 : dout asegs mB L rest0 (ds_strm s1)).
    { rewrite ESS. apply (dout_agree asegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia]. }
    zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear K0 KM KBUF FPOK.
      assert (DI1 : DI Σ c s1 (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) mB).
      { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | exact DOUT1| rewrite ESS; exact ROOM|].
        - split; [exists zp1, zp2, zp3, zresv; rewrite ESS; exact ZS| exact ST1].
        - unfold spP, deflA_saved. cbn [app]. exact FR. }
      assert (C_DISP : forall (a10 a12 a14 : word), ~ rank_err d flush ->
        evt asegs Q (MS (mkR y1 (wz (sp + -336)) (r_gp r) (r_tp r) (wz (dl_S L + 8)) (wz (gsh (dl_S L + 8))) y7 y8 (wz (gsh (dl_S L + 24))) a10 (wz flush) a12 (wz (dl_S L))
                         a14 y15 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (gsh (dl_As L + 40))) y23 (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_DISP) fc None mB (seg_rom asegs))).
      { intros a10 a12 a14 NR. specialize (KB0 NR). unfold DKB in KB0. eapply KB0. exact DI1. }
      zstep. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      *
        zstep. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
        -- apply C_DISP. unfold rank_err, Z_FINISH. lia.
        -- do 12 zstep. if_cases KR.
           ++ assert (RK : RANK (ds_last_flush d) < RANK flush) by (rank_cases d flush RLF HFL KR).
              apply C_DISP. unfold rank_err. lia.
           ++ assert (RK : RANK flush <= RANK (ds_last_flush d)) by (rank_cases d flush RLF HFL KR).
              eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1
                        (symaddr (Symbols.Asan.s_deflate + 0x82c)%Z));
                [right; left; split; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, Z_FINISH; lia].
      * apply C_DISP. unfold rank_err. lia.
    +
      assert (PN0 : ds_pending d <> 0) by lia.
      specialize (FPOK ltac:(lia) PN0). specialize (K0 ltac:(lia) PN0). specialize (KM ltac:(lia) PN0). clear KRK KB0 KBUF.
      destruct FPOK as [BI FPK]. rewrite Es1 in BI, FPK. change (ds_lit_bufsize (set_last_flush d flush)) with (ds_lit_bufsize d) in BI, FPK. rewrite LBS in BI, FPK.
      try rewrite (Z.mul_comm lbG 4) in BI. try rewrite (Z.mul_comm lbG 4) in FPK. rewrite <- Es1 in BI, FPK. cbv zeta in FPK.
      pose proof (ubsan_halts.W5U.U.Z_slow_model.tr_flush_bits_strm' s1) as ES1.
      pose proof (flush_pending_eq s1) as EF. cbv zeta in EF.
      destruct FPK as (RP1 & RPB & RPO0 & RPO1 & RTO).
      remember (tr_flush_bits s1) as d1 eqn:Ed1. rewrite ESS in ES1.
      clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf1.
      zstep. zstep.
      call (TRFB Σ L wsG hsG lbG s1 lo).
      1:{ exact ST1. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOWf. } 1:{ exact LVf. }
      1:{ rewrite EU352. assumption. } 1:{ rewrite EU352. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU352. unfold USTACK_TOP. lia. }
      1:{ exact BI. } 1:{ rewrite <- Ed1. exact RPB. } 1:{ reflexivity. }
      rewrite <- Ed1 in POST. rewrite EU352 in PC. name_mem mC.
      pose proof POST as ST2. open_DSTAGs POST. open_A GA.

      assert (DI2 : DI Σ c d1 (spP L flush j0 j120 j128 j136 j144 j152 j192 j200 j208) mC).
      { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mC _ _ DI0 MU WM); [assumption| exact PC| assumption| | | |].
        - split; [exists zp1, zp2, zp3, zresv; rewrite ES1; exact ZS| exact ST2].
        - unfold dout. rewrite ES1. apply (dout_agree asegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf2); [lia| lia| cbn [disjoint_from]; slia].
        - rewrite ES1. exact ROOM.
        - unfold spP, deflA_saved. cbn [app]. exact FR. }
      zstep. slT.
      zstep. zstep. zs. slT.
      zs. zstep. zstep.
      assert (EL : fp_len d1 = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
      { unfold fp_len. rewrite ES1, wrap32_id by lia. reflexivity. }
      remember (fp_len d1) as flen eqn:Eflen. clear Eflen.
      assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      zstep. join_x9 (wz flen) (symaddr (Symbols.Asan.s_deflate + 0x2d8)%Z).
      { if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
        - assert (E : flen = ds_pending d1) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
          rewrite E. apply evt_done. reflexivity.
        - assert (E : flen = cs_avail_out (ds_strm d)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
          rewrite E. zstep. apply evt_done. reflexivity. }
      intros ms' ->. clear EL.
      zstep. if_cases KL0; zify_cond KL0; rewrite ?unsigned_lit in KL0 by lia.
      *
        assert (EX : flush_pending s1 = d1) by (rewrite EF; replace (flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
        zstep. rewrite ?swrap32_small by lia. zstep. brT.
        specialize (K0 ltac:(lia)). rewrite EX in K0. unfold DKB in K0. eapply K0. exact DI2.
      *
        zstep. zstep. slT.
        zstep. ck3. slT.
        zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
        zstep.
        specialize (KM ltac:(lia)). unfold DKMG, pendM_stG in KM. rewrite ES1 in KM. eapply KM. exact DI2.
Qed.
End PENDG.
Arguments DKMG : clear implicits. Arguments DKMG {ALLOC}.
