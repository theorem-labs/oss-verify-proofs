(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflateHdr4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 232 of its 250 lines of code are new or changed and 93 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzWA/WA_GzHdr.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_kit CrcA_wrap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZA_trkit Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Local Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** ** The model (GzW.DeflGzHdr's, restated over this tree's Z models) *)

(** the XFL header byte *)
Definition gz_xfl (s : deflate_state) : Z :=
  if ds_level s =? 9 then 2
  else if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 4 else 0.

Definition gzhdr_chain (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (gz_xfl s) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.

(** the same, flat: four field updates *)
Definition gzhdr_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl s)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE).

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzhdr_pb s))
                          (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
             BUSY_STATE.

Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s5 := flush_pending (gzhdr_st s) in
   if negb (ds_pending s5 =? 0) then (set_last_flush s5 (-1), Some Z_OK) else (s5, None)).
Proof.
  intros s. rewrite <- gzhdr_chain_st.
  unfold deflate_gzip_header, gzhdr_chain, gz_xfl. cbv zeta. reflexivity.
Qed.

(** The machine arm is walked in two halves, split before XFL (0x8f338): [gzh8_st] is the state after adler = 0 and
    the first eight bytes; [gzhdr2_st] adds XFL, OS_CODE and BUSY_STATE to any state. *)
Definition gzh8_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0).

Definition gzh8_st (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzh8_pb s))
              (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Definition gzhdr2_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf s (arr_set (arr_set (ds_pending_buf s) (ds_pending s) (wrap8 (gz_xfl s)))
                                                       (ds_pending s + 1) (wrap8 OS_CODE)))
                          (ds_pending s + 1 + 1))
             BUSY_STATE.

Lemma gzhdr2_gzh8 : forall s, gzhdr2_st (gzh8_st s) = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

(** ** The machine arms *)

(** byte-list facts for the 1.4 frame premises ([fr32] / [fr144]) *)
Lemma fsk8_mid : forall (a w c : list byte) (n : nat), length a = n -> length w = 8%nat ->
  firstn 8 (skipn n (a ++ w ++ c)) = w.
Proof.
  intros a w c n La Lw. subst n. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
  rewrite firstn_app, Lw, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- Lw. apply firstn_all.
Qed.

Lemma fsk8_pre : forall (j x : list byte), length j = 32%nat ->
  firstn 8 (skipn 16 (firstn 24 j ++ x)) = firstn 8 (skipn 16 j).
Proof.
  intros j x Lj. rewrite skipn_app, length_firstn, Lj. replace (16 - Nat.min 24 32)%nat with 0%nat by reflexivity.
  cbn [skipn]. rewrite skipn_firstn_comm. replace (24 - 16)%nat with 8%nat by reflexivity.
  rewrite firstn_app, length_firstn, length_skipn, Lj. replace (8 - Nat.min 8 (32 - 16))%nat with 0%nat by reflexivity.
  rewrite firstn_O, app_nil_r, firstn_firstn. reflexivity.
Qed.

Definition ZA_GZH_XFL : Z := 0x8f2d8.
Definition ZA_GZH_RET : Z := 0x8f648.

Section GZHDRG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition fr32 (j0 : list byte) : Prop := firstn 8 (skipn 32 j0) = le8 (wz (dl_As L + 76)).
Definition fr144 (j128 : list byte) : Prop := firstn 8 (skipn 16 j128) = le8 (wz (dl_S L + 24)).

(** s0 (x8) and s7 (x23) are FREE in [DKGZG], [DKGZ2], [DKFPGZ] and [DKFRGZ].
    Their pins (s0 = shadow(strm + 56), s7 = strm + 56, true from deflate's prologue) had no producer at
    compress_fuzzer's [DKB]; gzio's gzip arm (gzhead NULL, [ds_gzhead X = 0] in [defl_gzhdr1G]) never reads them before the
    blocks ([DK90], where compress_fuzzer's DKG leaves them free too). *)

(** s7 is PINNED again, x23 = strm + 56 in the four
    DKGZ*.  The compress_fuzzer proof's continuations are pinned in x23 twin (                 ), so DAA_Disp4's DKB now gives
    the producer, and [defl_gzhdr_retG] reaches the pinned DK90 / DKE with it; s0 (x8) stays free. *)

(** the status chain's first test (GZIP_STATE), a0 = status; 144(sp) holds s + 24 ([fr144]) *)
Definition DKGZG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (z9_ : word) (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y12 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' -> fr144 j128 ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 z9_ (wz (ds_status X)) (wz flush) y12
                         (wz (dl_S L)) y14 y15 y16 y17 (wz SHB) y19 y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_DEFL_CHAIN) fc None m' (seg_rom asegs)).

(** the gzip arm's call of flush_pending (A.Zg_defl_hdrA's [DKFPG] at return address 0x8f6a8) *)
Definition DKFPGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m -> fr32 j0 -> fr144 j128 ->
    evt asegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz (Z.shiftr (dl_S L + 96) 3 + SHB)) (wz (dl_S L))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) (wz (dl_As L + 56)) y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 96)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)).

(** flush_pending's return into the gzip arm (A.Zg_defl_hdr2A's [DKFRG] at 0x8f6a8) *)
Definition DKFRGZ (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m -> fr32 j0 -> fr144 j128 ->
    evt asegs Q (MS (mkR (wz ZA_GZH_RET) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz (Z.shiftr (dl_S L + 96) 3 + SHB)) y10 y11 y12 y13 y14
                         y15 y16 y17 (wz SHB) (wz (dl_As L + 56)) y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 96)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZH_RET) fc None m (seg_rom asegs)).

(** the XFL code (0x8f338): a0 = &s->pending_buf, a4 its shadow, a3 = strm, s9 / s6 = pending's address and shadow *)
Definition DKGZ2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y8 y9 y11 y12 y15 y16 y17 y18 y19 y20 y26 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' -> fr32 j0 -> fr144 j128 ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (wz (Z.shiftr (dl_S L + 96) 3 + SHB)) (wz (dl_As L + 16)) y11 y12
                         (wz (dl_S L)) (wz (Z.shiftr (dl_As L + 16) 3 + SHB)) y15 y16 y17 (wz SHB) (wz (dl_As L + 56)) y20 (wz (dl_As L + 76))
                         (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40)) (wz (dl_S L + 96)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZH_XFL) fc None m' (seg_rom asegs)).

Lemma defl_gzhdr1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_pending X -> ds_pending X + 8 <= 65536 ->
  DKGZ2 Σ c Q (gzh8_st X) ->
  DKGZG Σ c Q X.
Proof.
  intros Σ c Q X EST GZH RP0 RP8 K2. unfold DKGZG. intros z9_ F fc. intros until j128. intros m DI0 P144.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU336 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. pose proof (la_zS _ _ LAY) as SEPzS.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb, SEPzS.
  pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof DR as [ZS ST]. destruct ZS as (q1 & q2 & q3 & q4 & ZS). unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST'. open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  pose proof FR as FRW. destruct FRW as [[FWW _] _]. cbn [cells_wf] in FWW. destruct FWW as (FW1 & _ & _ & _ & _ & FW6 & _). cbn [cell_wf] in FW1, FW6.
  assert (LJ : length j128 = 32%nat) by exact FW6. assert (LJ0 : length j0 = 96%nat) by exact FW1.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  rewrite EST.
  zhide.
  (* status = 57: crc32(0L, Z_NULL, 0) *)
  zstep. zstep. zs. zs. zstep. closed_br.
  zstep. zstep. zstep. zstep. zstep.
  call (crc32_null_specA RT AF Σ lo).
  1: assumption.
  1: (apply AM; assumption).
  1: (first [assumption| lia]).
  1: (rewrite EU336; assumption).
  1: (rewrite EU336; unfold ZA_CRC32_STACK; lia).
  1: (rewrite EU336; unfold USTACK_TOP in *; lia).
  1: reflexivity.
  name_mem m1.
  (* strm->adler = 0 *)
  zstep. ck3. slT. zs.
  (* put_byte 31 *)
  zstep. ck3. slT. zstep. zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  (* put_byte 139, put_byte 8 *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (* gzhead == Z_NULL *)
  rewrite GZH in GA.
  ck3. slT. zstep. zstep. closed_br.
  zstep. slT. zstep. slT.
  (* four zero MTIME bytes and a zero FLG byte *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  name_mem mC.
  (* the state is gzh8_st X, at the XFL code *)
  unfold DKGZ2 in K2; eapply (K2 F fc _ _ _ _ _ (wz 0) _ _ _ _ _ (wz 0) (wz 0) _ (wz 0) _ _ _ _
                                             (firstn 32 j0 ++ le8 (wz (dl_As L + 76)) ++ skipn 40 j0)
                                             (firstn 24 j128 ++ le8 (wz (dl_As L + 56)))).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| | assumption| | | |].
  all: try (rewrite EU336 in POST; exact POST).
  all: lazymatch goal with
       | |- DREP _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzh8_st, crc32_init;
             cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS
           | tr_groupsA MUf; unfold gzh8_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite GZH; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| unfold gzh8_pb; close_lens_set LENS
                          | exact LAY0] ]
       | |- dout _ _ _ _ _ =>
           unfold gzh8_st; dsred;
           replace (dout asegs mC L rest0 (cset_adler (ds_strm X) crc32_init)) with (dout asegs mC L rest0 (ds_strm X)) by reflexivity;
           apply (dout_agree asegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzh8_st; dsred; exact ROOM
       | |- fr32 _ => unfold fr32; apply fsk8_mid; [rewrite length_firstn, LJ0; reflexivity | reflexivity]
       | |- fr144 _ => unfold fr144 in *; rewrite fsk8_pre by exact LJ; exact P144
       | |- rw_cells _ _ _ _ =>
           unfold spF, deflA_saved; cbn [app];
           eapply rw_cells_recast;
           [ exact FR
           | cbn [cells_wf cell_wf]; repeat split; try exact I;
             try (rewrite ?length_app, ?length_firstn, ?length_skipn, ?length_le8, ?LJ, ?LJ0; lia)
           | cbn [cells_bytes cbytes]; rewrite ?app_assoc; reflexivity ]
       end.
Qed.
End GZHDRG.
