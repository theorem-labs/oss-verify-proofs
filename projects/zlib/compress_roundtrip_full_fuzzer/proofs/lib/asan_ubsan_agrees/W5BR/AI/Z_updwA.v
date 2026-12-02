(*         1.4 (B,           ): the 1.4 inflate_state field map (g-residue transplant14b FMAP): +72 -> +88, +80 -> +96, the block 7160 -> 7176, as in the ASan 1.4 W5AR edition; the register file is unchanged at B *)
(* W5BR twin (       ,           ;           s1 (a)):                    MERGE3 from                   md5                                 , A_D                   md5                                 , A_R                   md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                 md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 841e8b2fcaa0065af6e076f455f3b7bf *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_updwin_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefUpdWin1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Notation wz := (Z_to_bv 64).

Definition ZA_UPDATEWINDOW : Z := 0xa74f8.
Definition UPDW_J : Z := 0xa75fc.
Definition UPDW_RA2 : Z := 0xa7710.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Definition updw_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma sx32_wz' : forall v, - 2^31 <= v < 2^31 -> sx32 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx32. apply bv_eq. rewrite !Z_to_bv_unsigned. f_equal.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div].
  change (2 ^ 31) with 2147483648 in Hv. change (4294967296 / 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma zx32_wb : forall v, 0 <= v < 2^32 -> zx32 (wz v) = wz v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
(* [N4a] sllw 1, wbits (and the zcalloc product items * 1, zero-extended) is 2 ^ wbits at every wbits 8..15 *)
Lemma sllw1_pow_wb : forall n, 8 <= n <= 15 ->
  bv_swrap 32 (Z.shiftl 1 (n mod 32)) = 2 ^ n
  /\ Z.land (Z.land (1 * Z.land (bv_swrap 32 (Z.shiftl 1 (n mod 32))) 18446744073709551615) 18446744073709551615) 4294967295 = 2 ^ n.
Proof.
  intros n Hn.
  assert (Hc : n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15) by lia.
  destruct Hc as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; split; reflexivity.
Qed.

Section UPDW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (L : ilay) (s : inflate_state) (c : icall) (gp tp : word).
Variables (p1 p2 p3 : list byte) (dt resv : word).
Hypothesis ES : il_S L = S.
Hypothesis LO : lo + 0x10070 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis SLO : il_S L + 112 <= lo.
Hypothesis AsLO : il_As L + 7176 <= lo.
Hypothesis Hwb : 8 <= is_wbits s <= 15.   (* [N4a] was is_wbits s = 15 *)

Definition strm : list cell := izs_call_cells haII L c p1 p2 dt p3 resv.

Lemma M_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma M_EU112 : bv_unsigned (wz (sp + -112)) = sp + -112. Proof. apply unsigned_lit. lia. Qed.
Lemma M_geom : 0 < il_As L /\ il_As L mod 16 = 0 /\ 0 < il_S L /\ il_S L mod 8 = 0 /\ 0x5fc840 <= il_S L
  /\ (il_S L + 112 <= il_As L \/ il_As L + 7176 <= il_S L) /\ (il_As L + 7176 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_As L)
  /\ (il_S L + 112 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_S L).
Proof.
  pose proof LAY as ((a1 & a2 & a3 & _) & (f1 & f2 & f3 & f4) & AP & SH1 & SH2 & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in *. cbn [ii_top haII] in f4. unfold ZA_SEGTOP in f4.
  repeat split; lia.
Qed.

Lemma updw_wa : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S strm -> zsh bsegs m S 14 -> rw_cells bsegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = Some b ->
  evt bsegs (fun ms => exists (m1 : mem) (x12 : word) (j : list byte),
      ms = MS (mkR ra (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) (wz S) (wz (il_Aw L)) x12 a3 a4 a5 a6 a7 (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L))
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_J) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 112, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S strm /\ zsh bsegs m1 S 14 /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L s))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros ST CC MI HA LOW IN CELLS ZS GA HB. unfold ZA_UPDATEWINDOW, UPDW_J, updw_saved in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *. pose proof M_EU as EU. pose proof M_EU112 as EU112.
  pose proof (iwsz_range s Hwb) as WZR.   (* [N4a] the window's size, for the bounds *)
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm, izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS.
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.

  do 14 lstep. zstep. zstep. al8 S. zstep. if_false. zstep. lstep. lstep. clear G1. lstep.

  xsteps_to 0xa7558. zstep. zstep. if_false. zstep. zstep. if_false. zstep. al8 (il_As L). zstep. if_false.

  xsteps_to 0xa757c. zstep. zstep. if_false. zstep. zstep. br_true.
  apply evt_done. eexists. eexists. exists (firstn 8 junk). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [unfold strm, izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; exact CELLS|]. split; [exact ZS|].
  unfold isA_cells. rewrite HB, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.

Lemma updw_wm : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  stk bsegs m lo sp -> client_consts m -> mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S strm -> zsh bsegs m S 14 -> rw_cells bsegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = None ->
  (*         resolution (mk_w5br g1, Z_updwA #1): B's registers (OURS) with the harness allocator's change (THEIRS):
     the walk stops AT rt_zalloc's entry (ZA_ZCALLOC), so a0 (the opaque) is unknown, not zcalloc's product *)
  evt bsegs (fun ms => exists (m1 : mem) (x10 : word) (j : list byte),
      ms = MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 (wz 1) (wz E) x10 (wz (2 ^ is_wbits s)) (wz 1) (wz ZA_ZCALLOC) a4 a5 a6 a7                                    
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz ZA_ZCALLOC) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 112, sp)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells bsegs m1 S strm /\ zsh bsegs m1 S 14 /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L s))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros ST CC MI HA LOW IN CELLS ZS GA HB. unfold ZA_UPDATEWINDOW, ZA_UPDW_RA, updw_saved, e_malloc, ZA_ZCALLOC in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS). rewrite ES in *.
  pose proof M_EU as EU. pose proof M_EU112 as EU112.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm, izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS. unfold ZA_ZCALLOC in CELLS.
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.   (* [N4a] wbits stays symbolic *)
  zhide.
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. zstep. al8 S. zstep. if_false. zstep. lstep. lstep. clear G1. lstep.
  xsteps_to 0xa7558. zstep. zstep. if_false. zstep. zstep. if_false. zstep. al8 (il_As L). zstep. if_false.

  xsteps_to 0xa757c. zstep. zstep. if_false. zstep. zstep. br_false.

  (*         resolution (mk_w5br g1, Z_updwA #2): B's walk (OURS) minus zcalloc's four instructions (THEIRS drops the
     second zstep group: the walk stops at rt_zalloc's entry), with the post's extra witness (x10) *)
  xsteps_to 0xa7598. zstep. zstep. if_false. zstep. rewrite (sx32_wz' (is_wbits s)) by lia. zstep. zstep. br_false.   (* [N4a]         P4: the loaded wbits is the state's (was 15) *)
  xsteps_to 0xa75b8. zstep. zstep. if_false. xsteps_to 0xa75cc. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (sllw1_pow_wb (is_wbits s) Hwb) as [EP1 EP2]. rewrite ?EP2, ?EP1.   (* [N4a] the window size, 2 ^ wbits *)
  apply evt_done. eexists. eexists. exists (firstn 8 junk). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [unfold strm, izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC; exact CELLS|]. split; [exact ZS|].
  unfold isA_cells. rewrite HB, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.   (* [N4a] *)
Qed.

Lemma updw_wr : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy Aw : Z) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = None -> 0 < Aw < 2^47 ->
  evt bsegs (fun ms => exists (m1 : mem) (x11 : word),
      ms = MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 (wz 1) (wz E) (wz Aw) x11 a2 a3 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_J) fc None m1 (seg_rom bsegs)
      /\ munch [(il_As L + 88, il_As L + 96)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII (Z_irep.mkIL (il_S L) (il_As L) Aw (il_NI L) (il_NO L)) (iset_window_blk s (Some 6%N))))
    (MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 (wz 1) (wz E) (wz Aw) a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz ZA_UPDW_RA)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN GA HB HAw. rewrite (ret_pc_even ZA_UPDW_RA) by (unfold ZA_UPDW_RA; lia). unfold ZA_UPDW_RA, UPDW_J in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS). rewrite ES in *.
  pose proof M_EU as EU. pose proof M_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia). assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 88, il_As L + 96)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 88, il_As L + 96)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  zstep. zstep. if_false. lstep. zstep. br_false.
  apply evt_done. eexists. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  unfold isA_cells. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr Z_irep.il_S Z_irep.il_As Z_irep.il_Aw]. rewrite ?ES. exact GA.
Qed.
Lemma zx32_32768 : zx32 (wz 32768) = wz 32768.
Proof. unfold zx32. rewrite (unsigned_lit 32768) by lia. reflexivity. Qed.

Lemma land_ones32 : forall v, 0 <= v < 2^32 -> Z.land v 4294967295 = v.
Proof. intros v Hv. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

End Mid.
End UPDW.
