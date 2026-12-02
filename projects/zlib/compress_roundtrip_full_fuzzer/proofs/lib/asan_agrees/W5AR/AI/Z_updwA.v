(* TWIN at the round-trip allocator words, e3 V class (pc-inflate                        ): from                 md5                                 ; global table                    (1 hits); per-file table                                                                                    TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_updwA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_updwA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 00c694bf1dcc6000adda3294a217e28a *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P Require Import Str_tac Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_updwin_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState RefUpdWin1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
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

Definition ZA_UPDATEWINDOW : Z := 0xa4cf8.
Definition UPDW_J : Z := 0xa4de8.
Definition UPDW_RA2 : Z := 0xa4ec4.

Ltac br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Ltac br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with false; [cbv iota| symmetry; br_norm; solve_cond_rec] end.
Ltac br_true := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => replace c with true; [cbv iota| symmetry; br_norm; solve_cond_rec] end.

Definition updw_saved (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma zx32_15 : zx32 (wz 15) = wz 15.
Proof. unfold zx32. rewrite (unsigned_lit 15) by lia. reflexivity. Qed.
(* [N4a] the same at every window bits *)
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
Lemma M_geom : 0 < il_As L /\ il_As L mod 16 = 0 /\ 0 < il_S L /\ il_S L mod 8 = 0 /\ 0x5fc000 <= il_S L
  /\ (il_S L + 112 <= il_As L \/ il_As L + 7176 <= il_S L) /\ (il_As L + 7176 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_As L)
  /\ (il_S L + 112 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_S L).
Proof.
  pose proof LAY as ((a1 & a2 & a3 & _) & (f1 & f2 & f3 & f4) & AP & SH1 & SH2 & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.apart, sh_apart in *. cbn [ii_top haII] in f4. unfold ZA_SEGTOP in f4.
  repeat split; lia.
Qed.

Lemma updw_wa : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S strm -> zsh asegs m S 14 -> rw_cells asegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = Some b ->
  evt asegs (fun ms => exists (m1 : mem) (x10 x11 x12 x13 : word) (j : list byte),
      ms = MS (mkR ra (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) x10 x11 x12 x13 a4 a5 a6 a7 (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) s7
                   (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_J) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 (sp + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S strm /\ zsh asegs m1 S 14 /\ rw_cells asegs m1 (il_As L) (isA_cells haII L s))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_UPDATEWINDOW) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros ST CC MI HA LOW IN CELLS ZS GA HB. unfold ZA_UPDATEWINDOW, UPDW_J, updw_saved in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *. pose proof M_EU as EU. pose proof M_EU112 as EU112.
  pose proof (iwsz_range s Hwb) as WZR.   (* [N4a] the window's size, for the bounds *)
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm, izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS.
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.

  do 14 lstep. zstep. lstep. lstep. clear G1. lstep.

  xsteps_to 0xa4d4c. zstep. zstep. if_false. zstep. lstep.

  xsteps_to 0xa4d68. zstep. zstep. if_false. lstep. zstep. br_true.
  apply evt_done. eexists. do 4 eexists. exists (firstn 8 junk). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [unfold strm, izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; exact CELLS|]. split; [exact ZS|].
  unfold isA_cells. rewrite HB, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.

Lemma updw_wm : forall (ra t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  stk asegs m lo sp -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S strm -> zsh asegs m S 14 -> rw_cells asegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = None ->
  evt asegs (fun ms => exists (m1 : mem) (x14 x10 : word) (j : list byte),
      ms = MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) x10 (wz (2 ^ is_wbits s)) (wz 1) (wz ZA_ZCALLOC) x14 a5 a6 a7   (* [N4a] was 32768 *)
                   (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) s7 (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz ZA_ZCALLOC) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 112, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -112)
      /\ rw_cells asegs m1 (sp + -112) (CB 8 j :: updw_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S strm /\ zsh asegs m1 S 14 /\ rw_cells asegs m1 (il_As L) (isA_cells haII L s))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wz E) (wz copy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_UPDATEWINDOW) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros ST CC MI HA LOW IN CELLS ZS GA HB. unfold ZA_UPDATEWINDOW, ZA_UPDW_RA, updw_saved, e_malloc, ZA_ZCALLOC in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS). rewrite ES in *.
  pose proof M_EU as EU. pose proof M_EU112 as EU112.
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold strm, izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS. unfold ZA_ZCALLOC in CELLS.
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.   (* [N4a] wbits stays symbolic *)
  zhide.
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  do 14 lstep. zstep. lstep. lstep. clear G1. lstep.
  xsteps_to 0xa4d4c. zstep. zstep. if_false. zstep. lstep.

  xsteps_to 0xa4d68. zstep. zstep. if_false. lstep. zstep. if_false.

  xsteps_to 0xa4d84. zstep. zstep. if_false. xsteps_to 0xa4d98. zstep. zstep. if_false.
  lstep. xsteps_to 0xa4db0. zstep. lstep. zstep. if_false.
  lstep. rewrite (zx32_wb (is_wbits s)) by lia. zstep. zstep. zstep. zstep.   (* [N4a] *)
  destruct (sllw1_pow_wb (is_wbits s) Hwb) as [EP1 EP2]. rewrite ?EP2, ?EP1.   (* [N4a] the window size, 2 ^ wbits *)
  apply evt_done. eexists. eexists. eexists. exists (firstn 8 junk). split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
  split; [unfold strm, izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC; exact CELLS|]. split; [exact ZS|].
  unfold isA_cells. rewrite HB, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.   (* [N4a] *)
Qed.

Lemma updw_wr : forall (t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s4 s7 s9 s10 s11 t3 t4 t5 t6 : word) (E copy Aw : Z) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells asegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = None -> 0 < Aw < 2^47 ->
  evt asegs (fun ms => exists (m1 : mem) (x12 : word),
      ms = MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) (wz 1) (wz Aw) x12 a3 a4 a5 a6 a7
                   (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) s7 (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_J) fc None m1 (seg_rom asegs)
      /\ munch [(il_As L + 88, il_As L + 96)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 (il_As L) (isA_cells haII (Z_irep.mkIL (il_S L) (il_As L) Aw (il_NI L) (il_NO L)) (iset_window_blk s (Some 6%N))))
    (MS (mkR (wz ZA_UPDW_RA) (wz (sp + -112)) gp tp t0 t1 t2 s0 (wz E) (wz Aw) a1 a2 a3 a4 a5 a6 a7
             (wz copy) (wz (il_As L + 88)) s4 (wz SHB) (wz (il_As L)) s7 (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (wz ZA_UPDW_RA)) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  intros until m. intros MI HA LOW IN GA HB HAw. rewrite (ret_pc_even ZA_UPDW_RA) by (unfold ZA_UPDW_RA; lia). unfold ZA_UPDW_RA, UPDW_J in *.
  pose proof M_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS). rewrite ES in *.
  pose proof M_EU as EU. pose proof M_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia). assert (EUW : bv_unsigned (wz Aw) = Aw) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 88, il_As L + 96)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 88, il_As L + 96)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  zstep. zstep. if_false. zstep. lstep. zstep. zstep. br_false.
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
