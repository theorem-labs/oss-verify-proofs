(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 9366b787ebc0c1ab70fd60ece01bb998 *)
(* [comment removed for export] *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeS2.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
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

Definition IPRO_D : Z := 0xa0fdc.
(* [B14 build b5zr3] g-residue             ipro_wC re-walked at the 1.4 B prologue (binfl14.dis        ..        against
   1.3.1        ..       ): shadow(S) is spilled to 304 (1.3.1 312), S + 24 to 312 (320), flush to 368 (360), and 1.4
   spills the state pointer to 360 and reloads it (a6) before the mode test, so the frame chunk starts at spb + 304;
   at IPRO_D a1 is clobbered, a4 = S + 8 (1.3.1 a6) and a6 = As (1.3.1 a1).  The state size is 7176. *)

Definition mode_td (md : Z) : Z := if md =? TYPE then TYPEDO else md.

Section IPRO3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ipro_wC : forall (usp spb Fr lo flush : Z) (L : ilay) (s : inflate_state) (c : icall) (p1 p2 p3 : list byte) (dt resv : word)
    (q304 q312 q320 q328 q336 q344 q352 q360 q368 q376 q384 q392 q400 q408 q416 q424 q432 q440 q448 q456 q464 q472 q480 q488 q496 q504 q512 q520 q528 q536 : list byte)
    (gp tp t0 t1 t2 x12 x13 a5 a6 a7 s5 s7 s8 s10 t3 t4 t5 t6 : word) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  let S := il_S L in let As := il_As L in
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 688 < 2^47 -> 0 <= usp < 2^63 -> 0 < Fr -> Fr + 64 <= lo ->
  ilay_okA haII L s -> S + 112 <= lo -> As + 7176 <= lo -> 0 < il_NI L + ic_next_in c < 2^47 -> 0 < il_NO L + ic_next_out c < 2^47 ->
  HEAD <= is_mode s <= SYNC ->
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (izs_call_cells haII L c p1 p2 dt p3 resv) -> zsh bsegs m S 14 -> rw_cells bsegs m As (isA_cells haII L s) ->
  rw_cells bsegs m (spb + 304) [CB 8 q304; CB 8 q312; CB 8 q320; CB 8 q328; CB 8 q336; CB 8 q344; CB 8 q352; CB 8 q360; CB 8 q368; CB 8 q376; CB 8 q384; CB 8 q392; CB 8 q400; CB 8 q408; CB 8 q416; CB 8 q424; CB 8 q432; CB 8 q440; CB 8 q448; CB 8 q456; CB 8 q464; CB 8 q472; CB 8 q480; CB 8 q488; CB 8 q496; CB 8 q504; CB 8 q512; CB 8 q520; CB 8 q528; CB 8 q536] ->
  evt bsegs (fun ms => exists (m' : mem) (x10' x11' x12' x13' : word),
      ms = MS (mkR (wz Fr) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) x10'
               x11' x12' x13' (wz (S + 8)) (wz (As + 8)) (wz As) (wz (il_NI L + ic_next_in c))
               (wz S) (wz flush) s5 (wz SHB) s10 s8 (wz (shad Fr)) s7 (wz (-2)) (wz Fr) t3 t4 t5 t6)
             F (wz IPRO_D) fc None m' (seg_rom bsegs)
      /\ munch [(As + 8, As + 12); (spb + 304, spb + 544)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' S (izs_call_cells haII L c p1 p2 dt p3 resv) /\ zsh bsegs m' S 14
      /\ rw_cells bsegs m' As (isA_cells haII L (iset_mode s (mode_td (is_mode s))))
      /\ rw_cells bsegs m' (spb + 304) [C8 (wz (Z.shiftr S 3 + SHB)); C8 (wz (S + 24)); CB 8 q320; CB 8 q328; CB 8 q336; CB 8 q344; CB 8 q352; C8 (wz As); C8 (wz flush); CB 8 q376; CB 8 q384; C8 (wz (S + 8)); CB 8 q400; CB 8 q408; C8 (wz (Z.shiftr (S + 24) 3 + SHB)); CB 8 q424; CB 8 q432; CB 8 q440; CB 8 q448; CB 8 q456; C8 (wz (il_NO L + ic_next_out c)); CB 8 q472; CB 8 q480; C8 (wz 16209); CB 8 q496; C8 (wz (Z.shiftr (As + 8) 3 + SHB)); CB 8 q512; CB 8 q520; CB 8 q528; C8 (wz (il_NI L + ic_next_in c))])
    (MS (mkR (wz Fr) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-15)) x12 x13 (wz (-13)) a5 a6 a7
             (wz S) (wz flush) s5 (wz SHB) s10 s8 (wz (shad Fr)) s7 (wz (-2)) (wz Fr) t3 t4 t5 t6)
        F (wz IPRO_B) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LOS LOB SPH USP F0 FLO LAY SLO AsLO NIR NOR MR MI HA LOW IN CELLS ZS GA SL.
  unfold IPRO_B, IPRO_D in *. unfold HEAD, SYNC in MR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 12); (spb + 304, spb + 544)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 8, il_As L + 12); (spb + 304, spb + 544)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. al8 (il_S L). zstep. if_true.

  xsteps_to 0xa0e34. zstep. zstep. if_true. zstep. zstep. if_true.
  xsteps_to 0xa0e58. zstep. zstep. if_true. zstep. zstep. if_true.

  xsteps_to 0xa0e7c. zstep. zstep. if_true. zstep. zstep. ifT.
  zstep. al8 (il_As L). zstep. if_true.
  xsteps_to 0xa0ea8. zstep. zstep. if_true. zstep. zstep. ifT.

  xsteps_to 0xa0ecc. zstep. zstep. if_true. zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_true.

  xsteps_to 0xa0f00. lstep. zstep. zstep. if_true. zstep. lstep. zstep. ifT.

  zstep. zstep. zstep. zstep. if_true. zstep. zstep. zstep. ifT.
  lstep. lstep. lstep. lstep. lstep.

  zstep. zstep. if_true. zstep. lstep. zstep. ifT. lstep. zstep. al8 (il_As L). zstep. if_true.
  lstep. zstep. zstep. zstep. lstep. zstep. zstep. if_true.

  zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep. lstep. lstep.
  zstep. br_cases K.
  -
    apply evt_done. do 5 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with false by (symmetry; apply Z.eqb_neq; unfold TYPE; exact K).
    unfold isA_cells. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
  -
    lstep. zstep. zstep. if_true. lstep. zstep. lstep.
    apply evt_done. do 5 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with true by (symmetry; apply Z.eqb_eq; unfold TYPE; lia).
    unfold isA_cells, TYPEDO. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.
End IPRO3.
