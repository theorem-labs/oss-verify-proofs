(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_emit2.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_emit2.v, source md5                                  *)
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
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_dkit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6
  ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflSafeS ubsan_halts.Z.BitsModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac slT := zstep; if_true.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Section EM2.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVS L wsG hsG lbG flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma E2_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X3 : deflate_state) (len left bs ss last : Z).
Hypothesis RP3 : 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31.
Hypothesis RPO3 : 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 4 * lbG.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X3) < 2^31.

(* mmap-port             the 1.4 flush_pending inline after _tr_flush_bits (FB1_RA         ..        ). There are
   no slot stores here at 1.4 (emit stored left / len / last before the call), so the memory is unchanged up to
   the memcpy. pending is loaded 64-bit (ld s3,0(s5)) and compared `pending < avail_out` (lwu a0); len is s3;
   the left dispatch is DISP         (`bne s2,s7`, s2 = strstart, s7 = block_start). *)
Lemma stoA_emitA2 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L wsG hsG lbG rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X3 m (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb X3 m' (wz left) (wz len) (wz last) zp1 zp2 zp3 zresv
      /\ ((fp_len X3 = 0 /\ exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
             ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) y19 y20 y21 y22 (wz bs) y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz STA_DISP) fc None m' (seg_rom asegs))
          \/ (0 < fp_len X3 /\ exists (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
             ms = MS (mkR (wz STA_MC1_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (dl_S L + 32)) (wz SHB)
                          (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X3))))) (wz (dl_Ab L + ds_pending_out X3)) (wz (fp_len X3))
                          y13 y14 y15 y16 y17 (wz ss) (wz (fp_len X3)) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 40)) (wz (dl_As L)) (wz bs)
                          (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (gsh (dl_S L + 32))) (wz (dl_S L)) y28 y29 y30 y31)
                     F (wz e_asan_memcpy) fc None m' (seg_rom asegs))))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) (wz left) (wz flush) (wz ss) (wz (dl_As L))
             (wz bs) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_S L)) x28 x29 x30 x31)
        F (wz STA_FB1_RA) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until zresv. intros AM W. pose proof W as W0. winv_intro W. unfold STA_FB1_RA, STA_DISP, STA_MC1_RA in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E2_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  open_DSTAGs ST. open_A GA.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.

  (* add s5,s6,40 + its shadow check; add s0,s11,32; srl s10; add s10; lb (strm+32's shadow); ld s3,0(s5) (pending); bnez; lwu a0 (avail_out) *)
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zs. sl.
  zs.
  assert (FL : 0 <= fp_len X3 /\ fp_len X3 <= cs_avail_out (ds_strm X3) /\ fp_len X3 <= ds_pending X3).
  { unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  assert (EL : fp_len X3 = if cs_avail_out (ds_strm X3) <? ds_pending X3 then cs_avail_out (ds_strm X3) else ds_pending X3).
  { unfold fp_len. rewrite wrap32_id by lia. reflexivity. }
  (* bltu s3,a0 (pending < avail_out keeps s3 = pending); else mv s3,a0 *)
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X3) <? ds_pending X3) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending X3)) with (wz (fp_len X3)) by (f_equal; lia). apply evt_done. reflexivity.
    - zstep. replace (wz (cs_avail_out (ds_strm X3))) with (wz (fp_len X3))
        by (f_equal; rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->. clear EL.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  { apply evt_done. eexists. split; [exact W0| left; split; [lia| do 25 eexists; reflexivity]]. }

  (* add a0,s11,24; srl; ld s1,208(sp) (SHB); add; lbu; beqz; add s8,s6,32 + its shadow check (s9); ld a0 (next_out); ld a1 (pending_out); mv a2,s3; jal *)
  zstep. zstep. zstep. zstep. zstep. slT.
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [exact W0| right; split; [lia| do 12 eexists; reflexivity]].
Qed.

(* 1.4 (        .. DISP        ): the same C, s3 = len, s0 = &strm->avail_out, s1 = SHB until `ld s1,128(sp)`
   (s + 96) at        , s2 = strstart and s7 = block_start kept for the dispatch. *)
Lemma stoA_emitC : forall (flen : Z) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (j168 j192 j200 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  flen = fp_len X3 -> 0 < flen -> mem_inv asegs me2 ->
  (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haG L (ds_strm X3) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L X3 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) y19 y20 y21 y22 (wz bs) y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz STA_DISP) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMS L wsG hsG lbG flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j168 j192 j200)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm (fp_tail X3 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3
        (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail X3 flen) k1 k2 k3 k4 k5)))
    (MS (mkR (wz STA_MC1_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_S L + 32)) (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) (wz flen) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 40))
             (wz (dl_As L)) (wz bs) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (gsh (dl_S L + 32))) (wz (dl_S L)) x28 x29 x30 x31)
        F (wz STA_MC1_RA) fc None me2 (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until h5. intros Eflen FP MI AM2 FRL ZS ZSH GA. unfold STA_MC1_RA, STA_DISP, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E2_INs as INs.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  pose proof (lag_zs _ _ _ _ _ LAY) as Qzs. pose proof (lag_Ss _ _ _ _ _ LAY) as QSs. pose proof (lag_zS _ _ _ _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X3) /\ flen <= ds_pending X3).
  { subst flen. unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zs. zs. zs. zs. zs.
  ck3. slT. zs. zs. zs.
  zstep. zstep. sl.
  zs. zs. zs.
  zstep. slT. zs. zs. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. do 26 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. zstep. zstep. zstep. zstep. slT. zstep. slT. zs. zs.
    apply evt_done. do 26 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.
End EM2.
