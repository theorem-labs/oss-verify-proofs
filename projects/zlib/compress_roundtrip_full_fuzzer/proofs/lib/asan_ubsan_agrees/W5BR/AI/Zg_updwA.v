(*         1.4 (B,           ): the 1.4 inflate_state field map applied SIMULTANEOUSLY (                      , transplant14b FMAP) to the b5 text: +60/64/68/72/80 -> +72/76/80/88/96 and the block 7160 -> 7176; b8 carried a partial map (60 -> 72 and 68 -> 80 only, so 72 meant two fields) *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                    md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                  md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_updwA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (4) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_updwA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_updwA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_updwA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 010038be117c6ba5a583e97c25b0e1b6 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_updwin_pure.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_updwA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A Require Import RetF.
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

Definition UPDW_K : Z := 0xa768c.
Definition UPDW_RA3 : Z := 0xa77b0.
Definition UPDW_RA4 : Z := 0xa7748.

Lemma xor_guard_sub1 : forall a b, 0 < a -> 0 <= b -> a <> b -> Z.lxor 1 (Z.b2z (Z.lxor a b <? 1)) = 1.
Proof.
  intros a b Ha Hb Hne. assert (NZ : Z.lxor a b <> 0) by (intros E0; apply Hne; apply Z.lxor_eq; exact E0).
  pose proof (Z.lxor_nonneg a b) as NN.
  replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Section UPDWG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section Mid.
Variables (sp lo S : Z) (L : ilay) (s : inflate_state) (c : icall) (gp tp : word).
Hypothesis ES : il_S L = S.
Hypothesis LO : lo + 0x10070 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : ilay_okA haII L s.
Hypothesis SLO : il_S L + 112 <= lo.
Hypothesis AsLO : il_As L + 7176 <= lo.
Hypothesis Hwb : 8 <= is_wbits s <= 15.   (* [N4a] was is_wbits s = 15 *)

Lemma G_EU : bv_unsigned (wz sp) = sp. Proof. apply unsigned_lit. lia. Qed.
Lemma G_EU112 : bv_unsigned (wz (sp + -112)) = sp + -112. Proof. apply unsigned_lit. lia. Qed.
Lemma G_geom : 0 < il_As L /\ il_As L mod 16 = 0 /\ 0 < il_S L /\ il_S L mod 8 = 0 /\ 0x5fc840 <= il_S L
  /\ (il_S L + 112 <= il_As L \/ il_As L + 7176 <= il_S L) /\ (il_As L + 7176 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_As L)
  /\ (il_S L + 112 <= shad (il_S L) \/ shad (il_S L) + 14 <= il_S L).
Proof.
  pose proof LAY as ((a1 & a2 & a3 & _) & (f1 & f2 & f3 & f4) & AP & SH1 & SH2 & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in *. cbn [ii_top haII] in f4. unfold ZA_SEGTOP in f4.
  repeat split; lia.
Qed.

Lemma updw_wjG : forall (x1 t0 t1 t2 x8 x10 x11 x12 x13 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s) -> is_window_blk s = Some b ->
  (is_wsize s <> 0 -> is_wsize s = (iwsz s)) ->
  evt bsegs (fun ms => exists (m1 : mem) (x11' : word),
      ms = MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11' (wz (iwsz s)) x13 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz UPDW_K) fc None m1 (seg_rom bsegs)
      /\ munch [(il_As L + 72, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (sA s)))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 x8 (wz E) x10 x11 x12 x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_J) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB Hws. unfold UPDW_J, UPDW_K in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 72, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 72, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.   (* [N4a] *)
  pose proof HWR as HWR2. unfold iwsz in HWR2.
  zhide.

  xsteps_to 0xa7608. zstep. zstep. if_false. zstep.
  destruct (Z.eq_dec (is_wsize s) 0) as [W0z|W0n].
  -
    rewrite W0z in GA |- *.
    assert (ESA : sA s = iset_whave (iset_wnext (iset_wsize s (iwsz s)) 0) 0) by (unfold sA; rewrite W0z, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_win.shl32_1_pow (is_wbits s)) by lia; reflexivity).   (* [N4a] *)
    rewrite ESA.
    rewrite (sx32_wz' 0) by lia. zstep. if_false.

    xsteps_to 0xa7624. zstep. zstep. if_false. zstep. rewrite ?sx32_wz by lia. zstep. zstep. br_false.   (* [N4a]         P4: wbits = is_wbits s (was 15) *)
    zstep. zstep. if_false. zstep. destruct (sllw1_pow_wb (is_wbits s) Hwb) as [EP1 EP2]. rewrite ?EP2, ?EP1. zstep. rewrite ?EP2, ?EP1. zstep. rewrite ?EP2, ?EP1. lstep.   (* [N4a] 1 << wbits *)
    xsteps_to 0xa7658. zstep. zstep. if_false. lstep.
    xsteps_to 0xa7670. zstep. zstep. if_false. lstep.

    zstep. zstep. if_false. zstep. first [rewrite (zx32_wz (iwsz s)) by lia | rewrite (zx32_wz (2 ^ is_wbits s)) by lia]. zstep. rewrite ?swrap32_small by lia. try replace (iwsz s + 0) with (iwsz s) by lia.   (* [N4a] *)
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. ired. rewrite HB. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.   (* [N4a] *)
  -
    specialize (Hws W0n). rewrite Hws in GA |- *.
    assert (ESA : sA s = s) by (unfold sA; rewrite Hws; replace (iwsz s =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).   (* [N4a] *)
    rewrite ESA. rewrite ?sx32_wz by lia. zstep. br_true.   (* [N4a]         P4: wsize = iwsz s, not 0 (was the literal 32768) *)
    zstep. zstep. if_false. zstep. first [rewrite (zx32_wz (iwsz s)) by lia | rewrite (zx32_wz (2 ^ is_wbits s)) by lia]. zstep. rewrite ?swrap32_small by lia. try replace (iwsz s + 0) with (iwsz s) by lia.   (* [N4a] *)
    apply evt_done. eexists. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    unfold isA_cells. rewrite HB, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.   (* [N4a] *)
Qed.

Lemma updw_wcG_part : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= copy < (iwsz s) -> 0 < E - copy -> E < 2^47 ->
  let dist := (iwsz s) - is_wnext s1 in let n1 := Z.min dist copy in
  evt bsegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L + is_wnext s1)) (wz (E - copy)) (wz n1) (wz (is_wnext s1)) a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz n1) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m1 (seg_rom bsegs)
      /\ munch [(sp - 112, sp + -104)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -112)
      /\ rw_cells bsegs m1 (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra)
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L s1))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)  intros until m. intros MI HA LOW IN ST FR GA HB1 HB Hws Hwn Hc E0 E1. cbv zeta. unfold UPDW_K, UPDW_RA2, e_asan_memcpy, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112. pose proof ST as (STa & STb & _).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(sp - 112, sp + -104)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(sp - 112, sp + -104)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia| apply wclient_nil]. }
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  xsteps_to 0xa769c. zstep. zstep. if_false. zstep. rewrite (zx32_wz (is_wnext s1)) by lia. zstep. rewrite ?swrap32_small by lia. zstep.
  zstep. if_cases Kd; revert Kd; br_norm; intros Kd.
  -
    zify_bool Kd. replace (Z.min ((iwsz s) - is_wnext s1) copy) with ((iwsz s) - is_wnext s1) by lia.

    zstep. zstep. if_false. lstep. zstep. zstep. zstep. br_false. zstep. zstep. zstep. gX.
    zstep. zstep. rewrite (land_ones32 copy) by lia. zstep. br_false.
    zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
    zstep. zstep. zstep. rewrite (land_ones32 ((iwsz s) - is_wnext s1)) by lia. zstep.   (* [N4a]         P4: wsize = iwsz s (was 32768) *)
    replace (E + - copy) with (E - copy) by lia. replace (0 <? E) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    unfold isA_cells. rewrite HB1, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
  -
    zify_bool Kd. replace (Z.min ((iwsz s) - is_wnext s1) copy) with copy by lia.
    zstep.
    zstep. zstep. if_false. lstep. zstep. zstep. zstep. br_false. zstep. zstep. zstep. gX.
    zstep. zstep. rewrite (land_ones32 copy) by lia. zstep. br_false.
    zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
    zstep. zstep. zstep. rewrite (land_ones32 copy) by lia. zstep.
    replace (E + - copy) with (E - copy) by lia. replace (0 <? E) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
    apply evt_done. eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [exact FR|].
    unfold isA_cells. rewrite HB1, Hws, ?ES. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.

Lemma updw_wcG_full : forall (x1 t0 t1 t2 x11 x13 a4 a5 a6 a7 s4 s9 s10 s11 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> (iwsz s) <= copy < 2^32 -> 0 < E - copy -> E < 2^47 ->
  evt bsegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E)
                   (wz (il_Aw L)) (wz (E - (iwsz s))) (wz (iwsz s)) x13 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (mkR x1 (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (iwsz s)) x11 (wz (iwsz s)) x13 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) s4 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
        F (wz UPDW_K) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hc E0 E1. unfold UPDW_K, UPDW_RA3, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. br_false.
  zstep. zstep. zstep. zstep. rewrite xor_guard_sub by lia. zstep. br_false.
  zstep. zstep. if_false. zstep. zstep. zstep.
  replace (E + - (iwsz s)) with (E - (iwsz s)) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_app : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= is_whave s1 <= (iwsz s) -> 0 <= copy <= (iwsz s) - is_wnext s1 ->
  evt bsegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L)
           (isA_cells haII L (iset_whave (iset_wnext s1 (if is_wnext s1 + copy =? (iwsz s) then 0 else is_wnext s1 + copy))
                                         (if is_whave s1 <? (iwsz s) then is_whave s1 + copy else is_whave s1))))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz copy) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz ((iwsz s) - is_wnext s1)) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hwn Hwh Hc. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia). unfold UPDW_RA2, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  assert (EU68 : bv_unsigned (wz (il_As L + 80)) = il_As L + 80) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_true.

  zstep. zstep. if_false. zstep. lstep. zstep. rewrite (sx32_wz (is_wnext s1)) by lia. zstep. if_false. zstep. rewrite (sx32_wz (iwsz s)) by lia.
  zstep. rewrite ?swrap32_small by lia. zstep. zstep. zstep. zstep.
  rewrite mask_eq_clang by lia.
  zstep. lstep.

  zstep. zstep. zstep. zstep. if_false. zstep. rewrite (sx32_wz (is_whave s1)) by lia. zstep.
  destruct (Z_lt_le_dec (is_whave s1) (iwsz s)) as [WH|WH].
  - br_false. zstep. zstep. if_false. zstep. zstep. lstep. zstep.
    replace (is_whave s1 <? (iwsz s)) with true by (symmetry; apply Z.ltb_lt; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
  - br_true. zstep. zstep.
    replace (is_whave s1 <? (iwsz s)) with false by (symmetry; apply Z.ltb_ge; exact WH).
    zstep. do 13 lstep. release_frame FR ST sp. lstep. lstep.
    apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
    unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_wrap1 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b -> is_window_blk s = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= is_wnext s1 < (iwsz s) -> 0 <= copy < (iwsz s) -> (iwsz s) - is_wnext s1 < copy -> 0 < E - copy -> E < 2^47 ->
  let dist := (iwsz s) - is_wnext s1 in
  evt bsegs (fun ms =>
      ms = MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) (wz (il_Aw L)) (wz (E - (copy - dist))) (wz (copy - dist)) a3 a4 a5 a6 a7
                   (wz (il_As L + 88)) (wz (copy - dist)) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
                   (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
              F (wz e_asan_memcpy) fc None m (seg_rom bsegs))
    (MS (mkR (wz UPDW_RA2) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) (wz 1) (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA2)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN GA HB1 HB Hws Hwn Hc Hd E0 E1. cbv zeta. rewrite (ret_pc_even UPDW_RA2) by (unfold UPDW_RA2; lia).
  unfold UPDW_RA2, UPDW_RA4, e_asan_memcpy in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof (proj2 (proj2 (ilayA_ranges haII L s LAY)) ltac:(rewrite HB; discriminate)) as (Aw0 & Aw16 & AwH). rewrite ES in *.
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold isA_cells in GA. rewrite HB1, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. br_false.
  zstep. rewrite ?swrap32_small by lia. zstep. zstep. rewrite (land_ones32 (copy - ((iwsz s) - is_wnext s1))) by lia. zstep. br_false.   (* [N4a]         P4: wsize = iwsz s *)
  zstep. zstep. zstep. rewrite xor_guard_sub1 by lia. zstep. br_false.
  zstep. zstep. if_false. zstep. zstep. zstep.
  replace (E + - (copy - ((iwsz s) - is_wnext s1))) with (E - (copy - ((iwsz s) - is_wnext s1))) by lia.
  apply evt_done. reflexivity.
Qed.

Lemma updw_wdG_wrap2 : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word)
    (E n2 dist : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (C8 (wz (il_As L + 80)) :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) -> 0 <= n2 < (iwsz s) ->
  evt bsegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 n2) (iwsz s))))
    (MS (mkR (wz UPDW_RA4) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz n2) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) (wz dist) (wz (Z.shiftr (il_As L + 80) 3 + SHB)) (wz dist) t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA4)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws Hn2. rewrite (ret_pc_even UPDW_RA4) by (unfold UPDW_RA4; lia). unfold UPDW_RA4, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_true. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  rewrite ?sx32_wz in GA by lia.   (* [N4a] the stored whave = wsize = iwsz s, sign-extended *)
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.

Lemma updw_wdG_full : forall (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (j : list byte)
    (E copy : Z) (s1 : inflate_state) (b : blk) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (il_As L, 7176) (rt_live RT Σ) ->
  stk bsegs m lo (sp + -112) -> rw_cells bsegs m (sp + -112) (CB 8 j :: updw_saved c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells bsegs m (il_As L) (isA_cells haII L s1) -> is_window_blk s1 = Some b ->
  is_wsize s1 = (iwsz s) ->
  evt bsegs (fun ms => exists m1 : mem, ret_stF cra (wz sp) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) m1 ms
      /\ munch [(il_As L + 76, il_As L + 88)] m m1 /\ wmono bsegs m m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo sp
      /\ rw_cells bsegs m1 (il_As L) (isA_cells haII L (iset_whave (iset_wnext s1 0) (iwsz s))))
    (MS (mkR (wz UPDW_RA3) (wz (sp + -112)) gp tp t0 t1 t2 (wz (il_As L + 72)) (wz E) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (il_As L + 88)) (wz copy) x20 (wz SHB) (wz (il_As L)) (wz (Z.shiftr (il_As L + 88) 3 + SHB))
             (wz (Z.shiftr (il_As L + 72) 3 + SHB)) x25 x26 x27 t3 t4 t5 t6)
        F (ret_pc (wz UPDW_RA3)) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY ES SLO AsLO Hwb.
  pose proof (iwsz_range s Hwb) as HWR.   (* [N4a] *)
  intros until m. intros MI HA LOW IN ST FR GA HB Hws. rewrite (ret_pc_even UPDW_RA3) by (unfold UPDW_RA3; lia). unfold UPDW_RA3, updw_saved in *.
  pose proof G_geom as (As0 & As16 & S0 & S8 & SHI & SA & SHA & SHS).
  pose proof G_EU as EU. pose proof G_EU112 as EU112.
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(il_As L + 76, il_As L + 88)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 76, il_As L + 88)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx.
    right; right; left. exists (il_As L), 7176. split; [exact IN| lia]. }
  unfold isA_cells in GA. rewrite HB, Hws, ?ES in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. zstep. zstep. zstep. zstep. if_false. lstep.

  zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep. if_false. zstep. lstep. zstep.
  do 13 lstep. release_frame FR ST sp. lstep. lstep.
  apply evt_done. eexists. split; [unfold ret_stF; do 16 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  rewrite ?sx32_wz in GA by lia.   (* [N4a] the stored whave = wsize = iwsz s, sign-extended *)
  unfold isA_cells. ired. rewrite HB, Hws. cbn [Z_irep.win_addr ZG_irep.cp_addr]. rewrite ?ES. exact GA.
Qed.
End Mid. End UPDWG.
