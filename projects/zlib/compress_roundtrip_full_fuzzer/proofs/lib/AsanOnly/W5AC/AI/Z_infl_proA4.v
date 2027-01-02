(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_proA4.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (2) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_infl_proA4.v,
  source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_proA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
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

Definition r_load (c : icall) (s : inflate_state) : iregs :=
  mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c) (ic_avail_out c) 0.

(*                    (G2): the 1.4 frame at IPRO_D (                          ): only +472 (16209,        ) and
   +528 (Fr,        ) are set; 1.3.1 had 16209 at +488 and next_in at +496. *)
Definition ipro_slots (L : ilay) (c : icall) (Fr : Z) (q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q304 q312 q320 q328 q336 q344 q352 q360 q368 q376 q384 q392 q400 q408 q416 q424 q432 q440 q448 q456 q464 q480 q488 q496 q504 q512 q520 : list byte) : list cell :=
    [CB 8 q0; CB 8 q8; CB 8 q16; CB 8 q24; CB 8 q32; CB 8 q40; CB 8 q48; CB 8 q56; CB 8 q64; CB 8 q72; CB 8 q80; CB 8 q88;
     CB 8 q96; CB 8 q104; CB 8 q112; CB 8 q120; CB 8 q128; CB 8 q136; CB 8 q144; CB 8 q152; CB 8 q160; CB 8 q168; CB 8 q176; CB 8 q184;
     CB 8 q192; CB 8 q200; CB 8 q208; CB 8 q216; CB 8 q224; CB 8 q232; CB 8 q240; CB 8 q248; CB 8 q256; CB 8 q264; CB 8 q272; CB 8 q280;
     CB 8 q288; CB 8 q296; CB 8 q304; CB 8 q312; CB 8 q320; CB 8 q328; CB 8 q336; CB 8 q344; CB 8 q352; CB 8 q360; CB 8 q368; CB 8 q376;
     CB 8 q384; CB 8 q392; CB 8 q400; CB 8 q408; CB 8 q416; CB 8 q424; CB 8 q432; CB 8 q440; CB 8 q448; CB 8 q456; CB 8 q464; C8 (wz 16209);
     CB 8 q480; CB 8 q488; CB 8 q496; CB 8 q504; CB 8 q512; CB 8 q520; C8 (wz Fr)].

Lemma le8_of_bytes8 : forall bs : list byte, length bs = 8%nat -> le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. destruct (le8_of_bytes bs HL) as (z & _ & E). rewrite <- E. rewrite Mem.le_bytes_to_word_le8. reflexivity.
Qed.
Lemma cb8_c8_in : forall (m : mem) A pre post bs, rw_cells asegs m A (pre ++ CB 8 bs :: post) -> rw_cells asegs m A (pre ++ C8 (le_bytes_to_word bs) :: post).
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

Section IPRO4.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(*                    (G2): re-stated from the 1.4 listing        ..        (g-residue's         run to PC_DISPATCH,
                    ).  Pre = Z_infl_proA3.ipro_wC's 1.4 post (ra = As + 8, t2 = next_in, s5 = SHB, s6 = flush, s7 = -2,
   s8 = shad Fr, s9 = Fr, t5 = (As + 8) >> 3 + SHB).  Post = IHEAD's register file at PC_DISPATCH (t2 = As + 56,
   s3 = bits, s4 = hold, s11 = avail_in, t3 = As + 28, t4 = avail_out, t6 = As + 108; s6 = flush - 5 and s10 are
   existential) and the keystone's 1.4 islots frame.  1.4 never stores +488 / +504 on this path: their old contents
   leave as words. *)
Lemma ipro_wD : forall (usp spb Fr lo flush : Z) (L : ilay) (s : inflate_state) (c : icall) (p1 p2 p3 : list byte) (dt resv : word) (q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q304 q312 q320 q328 q336 q344 q352 q360 q368 q376 q384 q392 q400 q408 q416 q424 q432 q440 q448 q456 q464 q480 q488 q496 q504 q512 q520 : list byte)
    (gp tp x11 x12 x13 s3 s4 s10 s11 t3 t4 t6 : word) (Σ : rts RT) F (fc : fcsr0) (m : mem),
  let S := il_S L in let As := il_As L in
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 656 < 2^47 -> 0 <= usp < 2^63 -> 0 < Fr -> Fr + 64 <= lo -> 0 <= flush <= 6 ->
  ilay_okA haII L s -> S + 112 <= lo -> As + 7176 <= lo -> 0 < il_NI L + ic_next_in c < 2^47 -> 0 < il_NO L + ic_next_out c < 2^47 ->
  0 <= ic_avail_in c < 2^31 -> 0 <= ic_avail_out c < 2^31 -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2^64 ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (izs_call_cells haII L c p1 p2 dt p3 resv) -> zsh asegs m S 14 -> rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m spb (ipro_slots L c Fr q0 q8 q16 q24 q32 q40 q48 q56 q64 q72 q80 q88 q96 q104 q112 q120 q128 q136 q144 q152 q160 q168 q176 q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 q288 q296 q304 q312 q320 q328 q336 q344 q352 q360 q368 q376 q384 q392 q400 q408 q416 q424 q432 q440 q448 q456 q464 q480 q488 q496 q504 q512 q520) ->
  evt asegs (fun ms => exists (m' : mem) (x5 x6 x11' x12' x13' x14' x15 x16 x17 x22 x26 : word),
      ms = MS (mkR (wz (As + 8)) (wz spb) gp tp x5 x6 (wz (As + 56)) (wz usp) (wz spb) (wz Fr)
               x11' x12' x13' x14' x15 x16 x17 (wz S) (wz (is_bits s)) (wz (is_hold s)) (wz SHB) x22 (wz (-2))
               (wz (shad Fr)) (wz Fr) x26 (wz (ic_avail_in c)) (wz (As + 28)) (wz (ic_avail_out c)) (wz (Z.shiftr (As + 8) 3 + SHB)) (wz (As + 108)))
             F (wz PC_DISPATCH) fc None m' (seg_rom asegs)
      /\ munch [(spb, spb + 536)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (izs_call_cells haII L c p1 p2 dt p3 resv) /\ zsh asegs m' S 14 /\ rw_cells asegs m' As (isA_cells haII L s)
      /\ rw_cells asegs m' spb (islots L flush Fr (r_load c s) (wz 0) (le_bytes_to_word q488) (le_bytes_to_word q504) q0 q112 q512 q520))
    (MS (mkR (wz (As + 8)) (wz spb) gp tp (wz (il_NO L + ic_next_out c)) (wz (Z.shiftr S 3 + SHB)) (wz (il_NI L + ic_next_in c)) (wz usp) (wz spb) (wz Fr) x11 x12 x13 (wz As) (wz (S + 24)) (wz (Z.shiftr (S + 24) 3 + SHB)) (wz (S + 8)) (wz S) s3 s4 (wz SHB) (wz flush) (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 (wz (Z.shiftr (As + 8) 3 + SHB)) t6)
        F (wz IPRO_D) fc None m (seg_rom asegs)).
Proof.
  intros until m. cbv zeta. intros LOS LOB SPH USP F0 FLO RF LAY SLO AsLO NIR NOR AIR AOR BR HR MI HA LOW IN CELLS ZS GA FR.
  unfold IPRO_RA1, IPRO_D, PC_DISPATCH, ipro_slots in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spb, spb + 536)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(spb, spb + 536)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI
    Z_irep.il_NO] in CELLS. unfold ZG_ZALLOC, ZG_ZFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  zstep. lstep. zstep. zstep. lstep. zstep. zstep. if_true. zstep. zstep. lstep. zstep. zstep. rewrite (sx32_wz (ic_avail_out c)) by lia. zstep. if_true.

  (*         G2: 1.4 order from                    / the As+96 check / FIVE frame stores (+496 next_in is new at 1.4) / lw s11 *)
  lstep. zstep. lstep. zstep. zstep. lstep. zstep. zstep. if_true. lstep. lstep. lstep. lstep. lstep. zstep. rewrite (sx32_wz (ic_avail_in c)) by lia.

  (*        : the As+104 check (ld s4 in its shadow window), sd zero,288, add + sd 56, lui, lw s3 *)
  zstep. lstep. zstep. zstep. lstep. zstep. zstep. zstep. if_true. lstep. zstep. lstep. zstep. zstep. rewrite (sx32_wz (is_bits s)) by lia.

  (*        ..       : the frame block, instruction for instruction from the 1.4 listing *)
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. zstep. lstep.
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep.
  zstep. zstep. zstep. rewrite ?swrap32_small by lia. lstep.
  zstep. zstep. lstep.
  zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep. zstep. lstep.
  lstep. zstep. rewrite ?swrap32_small by lia. lstep.
  zstep. lstep.
  zstep. zstep. lstep. lstep.
  zstep. lstep.
  zstep. lstep. lstep. zstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  rewrite SysStep.swrap32_small in FR by lia.
  apply evt_done. do 12 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI
    Z_irep.il_NO]; unfold ZG_ZALLOC, ZG_ZFREE; exact CELLS|].
  split; [exact ZS|]. split; [unfold isA_cells; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
  unfold islots, r_load; cbv zeta; cbn [ir_in ir_out ir_put ir_next]. c8ify_at FR q488. c8ify_at FR q504. exact FR.
Qed.
End IPRO4.
