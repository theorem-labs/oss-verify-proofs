(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                        md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                      md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA4.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA4.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA4.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA4.v, source md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_proA3.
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

Definition r_load (c : icall) (s : inflate_state) : iregs :=
  mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c) (ic_avail_out c) 0.

Definition ipro_slots (L : ilay) (c : icall) (Fr flush : Z) (q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q320 q328 q336 q344 q352 q376 q384 q400 q408 q424 q432 q440 q448 q456 q472 q480 q496 q512 q520 q528 q544 q552 : list byte) : list cell :=
    [CB 8 q0; CB 8 q8; CB 8 q16; CB 8 q24; CB 8 q32; CB 8 q40; CB 8 q48; CB 8 q56;
     CB 8 q64; CB 8 q72; CB 8 q80; CB 8 q88; CB 8 q96; CB 8 q104; CB 8 q112; CB 8 q120;
     CB 8 q128; CB 8 q136; CB 8 q144; CB 8 q152; CB 8 q160; CB 8 q168; CB 8 q176; CB 8 q184;
     CB 8 q192; CB 8 q200; CB 8 q208; CB 8 q216; CB 8 q224; CB 8 q232; CB 8 q240; CB 8 q248;
     CB 8 q256; CB 8 q264; CB 8 q272; CB 8 q280; CB 8 q288; CB 8 q296; C8 (wz (Z.shiftr (il_S L) 3 + SHB)); C8 (wz (il_S L + 24));
     CB 8 q320; CB 8 q328; CB 8 q336; CB 8 q344; CB 8 q352; C8 (wz (il_As L)); C8 (wz flush); CB 8 q376;
     CB 8 q384; C8 (wz (il_S L + 8)); CB 8 q400; CB 8 q408; C8 (wz (Z.shiftr (il_S L + 24) 3 + SHB)); CB 8 q424; CB 8 q432; CB 8 q440;
     CB 8 q448; CB 8 q456; C8 (wz (il_NO L + ic_next_out c)); CB 8 q472; CB 8 q480; C8 (wz 16209); CB 8 q496; C8 (wz (Z.shiftr (il_As L + 8) 3 + SHB));
     CB 8 q512; CB 8 q520; CB 8 q528; C8 (wz (il_NI L + ic_next_in c)); CB 8 q544; CB 8 q552; C8 (wz Fr)].

Lemma le8_of_bytes8 : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. destruct (le8_of_bytes bs HL) as (z & _ & E). rewrite <- E. rewrite Mem.le_bytes_to_word_le8. reflexivity.
Qed.
Lemma cb8_c8_in : forall (m : mem) A pre post bs, rw_cells bsegs m A (pre ++ CB 8 bs :: post) -> rw_cells bsegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite le8_of_bytes8 by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Ltac c8ify_at H b0 := lazymatch type of H with rw_cells _ ?m ?A ?cs =>
  let rec go pre l := lazymatch l with
     | CB 8 b0 :: ?post => apply (cb8_c8_in m A pre post b0) in H; cbn [app] in H
     | ?c :: ?l' => go constr:(pre ++ [c]) l'
     end in go constr:(@nil cell) cs end.

(* [B14 build b5zr5] g-residue             ipro_wD re-walked at the 1.4 B prologue (binfl14.dis        ..       ):
   the frame fill stores the same field pointers in another slot order (the keystone's 1.4 islots, 7 junk lists);
   the pre-state is ipro_wC's 1.4 post; the step script is                         's (               ). *)
Section IPRO4.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ipro_wD : forall (usp spb Fr lo flush : Z) (L : ilay) (s : inflate_state) (c : icall) (p1 p2 p3 : list byte) (dt resv : word) (q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q320 q328 q336 q344 q352 q376 q384 q400 q408 q424 q432 q440 q448 q456 q472 q480 q496 q512 q520 q528 q544 q552 : list byte)
    (gp tp t0 t1 t2 x10 x11 x12 x13 s5 s7 s8 s10 t3 t4 t5 t6 : word) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  let S := il_S L in let As := il_As L in
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 688 < 2^47 -> 0 <= usp < 2^63 -> 0 < Fr -> Fr + 64 <= lo -> 0 <= flush <= 6 ->
  ilay_okA haII L s -> S + 112 <= lo -> As + 7176 <= lo -> 0 < il_NI L + ic_next_in c < 2^47 -> 0 < il_NO L + ic_next_out c < 2^47 ->
  0 <= ic_avail_in c < 2^31 -> 0 <= ic_avail_out c < 2^31 -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2^64 ->
  mem_inv bsegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells bsegs m S (izs_call_cells haII L c p1 p2 dt p3 resv) -> zsh bsegs m S 14 -> rw_cells bsegs m As (isA_cells haII L s) ->
  rw_cells bsegs m spb (ipro_slots L c Fr flush q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q320 q328 q336 q344 q352 q376 q384 q400 q408 q424 q432 q440 q448 q456 q472 q480 q496 q512 q520 q528 q544 q552) ->
  evt bsegs (fun ms => exists (m' : mem) (x10' x11' x12' x13' x14' x16' : word),
      ms = MS (mkR (wz Fr) (wz spb) gp tp (wz (is_bits s)) t1 t2 (wz usp) (wz spb) x10'
               x11' x12' x13' x14' (wz (As + 8)) x16' (wz (ic_avail_in c))
               (wz S) (wz flush) s5 (wz SHB) s10 (wz (is_hold s)) (wz (shad Fr)) s7 (wz (-2)) (wz Fr) t3 t4 t5 t6)
             F (wz PC_DISPATCH) fc None m' (seg_rom bsegs)
      /\ munch [(spb, spb + 568)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' S (izs_call_cells haII L c p1 p2 dt p3 resv) /\ zsh bsegs m' S 14 /\ rw_cells bsegs m' As (isA_cells haII L s)
      /\ rw_cells bsegs m' spb (islots L flush Fr (r_load c s) (wz 0) (le_bytes_to_word q512) q0 q8 q16 q232 q320 q544 q552))
    (MS (mkR (wz Fr) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) x10 x11 x12 x13 (wz (S + 8)) (wz (As + 8)) (wz As) (wz (il_NI L + ic_next_in c))
             (wz S) (wz flush) s5 (wz SHB) s10 s8 (wz (shad Fr)) s7 (wz (-2)) (wz Fr) t3 t4 t5 t6)
        F (wz IPRO_D) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LOS LOB SPH USP F0 FLO RF LAY SLO AsLO NIR NOR AIR AOR BR HR MI HA LOW IN CELLS ZS GA FR.
  unfold IPRO_D, PC_DISPATCH, ipro_slots in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spb, spb + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch [(spb, spb + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. lstep. zstep. zstep. lstep. zstep. zstep. if_true.
  zstep. zstep. lstep. zstep. zstep. rewrite (sx32_wz (ic_avail_out c)) by lia. lstep. zstep.
  if_true. zstep. zstep. zstep. lstep. zstep. zstep. if_true.
  zstep. rewrite (sx32_wz (ic_avail_in c)) by lia. zstep. lstep. zstep. zstep. lstep. zstep.
  lstep. zstep. zstep. if_true. lstep. zstep. lstep. zstep.
  zstep. rewrite (sx32_wz (is_bits s)) by lia. zstep. lstep. zstep. lstep. zstep. lstep.
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep.
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep.
  zstep. lstep. zstep. zstep. lstep. zstep. lstep. zstep.
  lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep.
  lstep. zstep. lstep. zstep. zstep. rewrite ?swrap32_small by lia. zstep. rewrite ?swrap32_small by lia.
  lstep. zstep. zstep. lstep. zstep. lstep. zstep. lstep.
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep.
  lstep. zstep. rewrite ?swrap32_small by lia. lstep. zstep. lstep. zstep. lstep.
  zstep. lstep. zstep. lstep. lstep. zstep. rewrite (zb_lxor_ones (il_As L + 168)) by lia. rewrite <- (Z_to_bv_minus_mod (18446744073709551615 - (il_As L + 168))).
  replace (18446744073709551615 - (il_As L + 168) - 2 ^ 64) with (-1 - (il_As L + 168)) by lia. lstep.
  zstep. lstep. lstep. zstep. lstep. lstep. zstep. lstep.
  lstep. lstep. lstep.
  rewrite ?SysStep.swrap32_small in FR by lia.
  apply evt_done. do 7 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
  split; [exact ZS|]. split; [unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
  unfold islots, r_load; cbv zeta; cbn [ir_in ir_out ir_put ir_next ir_left]. c8ify_at FR q512.
  exact FR.
Qed.
End IPRO4.
