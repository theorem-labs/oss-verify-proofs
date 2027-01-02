(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_flushpendA.v md5                                  *)
(* w5a-carry (            ): A/Z_flushpendA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta b26b461c2802804551153703b4d3cefd *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.SendModel
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.DeflateSafe.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

(* 1.4 (unit-d           ): flush_pending at         saves 11 registers (ra, s0..s9; no s10) in the same 96-byte frame,
   so the lowest 8-byte slot stays the caller's junk.  Register roles move: strm s3 -> s4, the pending_out pointer
   s4 -> s5, and len is the 64-bit pending in s3 (1.3.1: the 32-bit min in s10, zero-extended into s5); pending is read
   with ld (1.3.1: lw of its low word) and avail_out with lwu. *)
Definition fpA_saved (j : list byte) (s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Section FP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.

Section W.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (rest0 : list byte) (nin lo sp : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Let WF := fp_W L wsG hsG lbG rest0 lo sp.

Let WF2 := [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)].
Hypothesis LO : lo + 128 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG nin (Z.of_nat (length rest0)) lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch WF me m' -> wmono asegs me m' -> ART RT Σ m'.

Hypothesis FPOK : fp_ok d.
Hypothesis PBL : ds_lit_bufsize d * 4 = 4 * lbG.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm d) < 2^31.
Hypothesis ROOM : (length (cs_out_rev (ds_strm (flush_pending d))) <= length rest0)%nat.
Let d1 := tr_flush_bits d.
Let flen := fp_len d1.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma W_INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Lemma fp_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F (fc : fcsr0) (zp1 zp2 zp3 : list byte) (zresv : word),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  DSTAGs haG asegs me L d wsG hsG lbG -> rw_cells asegs me S (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh
    asegs me S 14 ->
  dout asegs me L rest0 (ds_strm d) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F' (fc' : fcsr0),
      ms = MS (mkR (wz (symaddr (Symbols.Asan.s_flush_pending + 0x60)%Z)) (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17
                   (wz (S + 32)) (wz flen) (wz S) s5 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (Z.shiftr (S + 32) 3 + SHB)) s9 s10 s11 x28 x29 x30 x31)
              F' (wz (symaddr (Symbols.Asan.s_flush_pending + 0x98)%Z)) fc' None m1 (seg_rom asegs)
      /\ munch WF me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -96)
      /\ rw_cells asegs m1 (sp + -96) (fpA_saved j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh asegs m1 S 14
      /\ DSTAGs haG asegs m1 L d1 wsG hsG lbG /\ dout asegs m1 L rest0 (ds_strm d))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None me (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until zresv. intros STK MI CC ST ZS ZSH OUT. unfold ZA_FLUSH_PENDING, fpA_saved. subst S.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. io_openAG IO.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_Sb _ _ _ _ _ LAY) as SEP2. pose proof (lag_sb _ _ _ _ _ LAY) as SEP3. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_zb _ _ _ _ _ LAY) as SEP5.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEP6. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEP7. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as SEP8. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP6, SEP7, SEP8.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  unfold dout in OUT. pose proof (u8arr_bound asegs me _ _ OUT) as OB.
  assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { pose proof ROOM as RM. rewrite (flush_pending_eq d) in RM. cbv zeta in RM. fold d1 flen in RM.
    destruct (flen =? 0); [rewrite ES in RM; exact RM|].
    unfold fp_tail in RM. cbv zeta in RM. rewrite ES in RM.
    destruct (ds_pending d1 - flen =? 0); dsred in RM; unfold cs_emit in RM; dsred in RM; rewrite rev_append_rev, length_app, length_rev in RM; lia. }
  pose proof (outv_length rest0 (ds_strm d) OL0) as OL.
  pose proof (munch_refl WF me) as MU. pose proof (wmono_refl asegs me) as WM. subst WF. unfold fp_W in MU, AM.
  pose proof (munch_refl [(lo, sp)] me) as MUf.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 96%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 12 zstep.
  zstep. zstep. clear G1. zstep.
  zstep. zstep. ck3. sl. zs. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST0 : DSTAGs haG asegs mm L d wsG hsG lbG) by (apply (DSTAGs_agree haG asegs me mm L d ST); eapply
      (ag_blocksAGs_munch haG); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia) end.
  clear MUf ST.
  call (TRFB Σ L wsG hsG lbG d lo).
  1:{ exact ST0. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU96. assumption. } 1:{ rewrite EU96. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU96. unfold USTACK_TOP. lia. }
  1:{ exact BI. } 1:{ exact RPB. } 1:{ reflexivity. }

  fold d1 in POST. clear ST0. rewrite EU96 in PC.
  pose proof POST as ST1. open_DSTAGs POST. open_A GA.
  zstep. ck3. sl.
  zstep. ck3. zs. sl.
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
  (* 1.4: bltu s3 (pending), a0 (avail_out) keeps pending when it is the smaller, else mv s3, a0 *)
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm d) <? ds_pending d1) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending d1)) with (wz flen) by (f_equal; lia). apply evt_done. reflexivity.
    - zstep.
      replace (wz (cs_avail_out (ds_strm d))) with (wz flen)
        by (f_equal; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  apply evt_done. do 18 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|].
  split; [exact ZS|]. split; [assumption|]. split; [exact ST1| exact OUT].
Qed.

(* 1.4: s3 = x19 (len), s4 = strm, s5 = x21, s9 = x25; s10 is never written (the caller's) *)
Definition fpR (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x25 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 40)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_S L + 32)) x19 (wz (dl_S L))
      x21 (wz SHB) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) x25 s10 s11 x28 x29 x30 x31.

Definition fp_retA (ra : word) (m1 : mem) : machine_state -> Prop :=
  fun ms => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F' (fc' : fcsr0),
    ms = MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (ret_pc ra) fc' None m1 (seg_rom asegs)
    /\ stk asegs m1 lo sp.

Lemma fp_w1r : forall (j : list byte) (ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m1 : mem),
  flen = 0 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (sp + -96) (fpA_saved j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk asegs m1 lo (sp + -96) ->
  evt asegs (fp_retA ra m1)
    (MS (fpR (wz (symaddr (Symbols.Asan.s_flush_pending + 0x60)%Z)) x5 x6 x7 (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s9 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_flush_pending + 0x98)%Z)) fc None m1 (seg_rom asegs)).
Proof using LO LOS SPH.
  clear ROOM AM LV LOW IO BEL FPOK PBL RAO. intros until m1. intros F0 MI FR STK. unfold fpR, fpA_saved in *. rewrite F0.
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  zstep. if_true. do 12 zstep.
  release_frame FR STK sp. zstep.
  apply evt_done. unfold fp_retA. do 17 eexists. split; [reflexivity| exact STK].
Qed.

Lemma fp_w1m : forall (ra x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m1 : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs m1 -> munch WF me m1 -> wmono asegs me m1 ->
  rw_cells asegs m1 (dl_S L) (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs m1 (dl_S L) 14 ->
  rw_cells asegs m1 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (x5' x6' x7' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word) F' (fc' : fcsr0),
      ms = MS (fpR (wz (symaddr (Symbols.Asan.s_flush_pending + 0xd4)%Z)) x5' x6' x7' (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm d))))) (wz (dl_Ab L + ds_pending_out d1)) (wz flen)
                    x13' x14' x15' x16' x17' (wz flen) (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) x28' x29' x30' x31')
              F' (wz e_asan_memcpy) fc' None m1 (seg_rom asegs))
    (MS (fpR (wz (symaddr (Symbols.Asan.s_flush_pending + 0x60)%Z)) x5 x6 x7 (wz (cs_avail_out (ds_strm d))) x11 x12 x13 x14 x15 x16 x17 (wz flen) s5 s9 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_flush_pending + 0x98)%Z)) fc None m1 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV AM FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI MU WM ZS ZSH GA. unfold fpR, e_asan_memcpy in *.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. io_openAG IO.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF. unfold fp_W in MU, AM.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold dsA_cells in GA.
  zstep. brF.
  zstep. ck3. sl. zstep. ck3. sl.
  zs. zs. zstep. zstep. (* 1.4: mv a2, s3; jal memcpy (1.3.1 first zero-extended len) *)
  rewrite ?Z.mod_small by lia.
  apply evt_done. do 14 eexists. reflexivity.
Qed.

Lemma fp_w2 : forall (j : list byte) (ra x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (me2 : mem) (zp1 zp2 zp3 : list byte) (zresv : word)
    (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs me2 -> (forall m', munch WF2 me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -96) (fpA_saved j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) -> stk asegs me2 lo (sp + -96) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haG L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists m3, fp_retA ra m3 ms /\ munch WF2 me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haG L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3
        (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (fpR (wz (symaddr (Symbols.Asan.s_flush_pending + 0xd4)%Z)) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (wz flen) (wz (dl_As L + 32)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) x28 x29 x30 x31)
        F (wz (symaddr (Symbols.Asan.s_flush_pending + 0xd4)%Z)) fc None me2 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FPOK PBL RAO ROOM.
  intros until h5. intros F0 MI AM2 FR STK ZS ZSH GA. unfold fpR, fpA_saved in *.
  destruct FPOK as [BI FPK]. rewrite PBL in BI, FPK. cbv zeta in FPK. destruct FPK as (RP & RPB & RPO0 & RPO1 & RTO).
  pose proof (P.Z_flushpend.tr_flush_bits_strm d) as ES. fold d1 in ES, RPB, RP, RPO0, RPO1.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. io_openAG IO.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEP1. pose proof (lag_zs _ _ _ _ _ LAY) as SEP4. pose proof (lag_zS _ _ _ _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs. pose proof W_INb as INb. subst WF2.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia. }
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU.
  pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zs. zs. zs. zs. zs.
  ck3. sl. zs. zs. zs.
  zstep. sl. zs. zs. zs.
  zstep. sl. zs. zs. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    do 12 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold fp_retA; do 17 eexists; split; [reflexivity| exact STK]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. ck3. sl. zstep. sl. zs. zs.
    do 12 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold fp_retA; do 17 eexists; split; [reflexivity| exact STK]|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haG]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.
End W.
End FP.
