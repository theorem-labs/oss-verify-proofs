(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflateTrl1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 159 of its 173 lines of code are new or changed and 74 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzWA/WA_GzTrl.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZA_trkit Zg_defl_armsA Zg_defl_finA.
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
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Local Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

(** ** The model (GzW.DeflGzTrl's, restated over this tree's Z models) *)

(** the trailer bytes, flat *)
Definition gztrl_pb (s : deflate_state) : arr :=
  let a := cs_adler (ds_strm s) in let t := cs_total_in (ds_strm s) in
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 (Z.land a 255)))
    (ds_pending s + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)))
    (ds_pending s + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)))
    (ds_pending s + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)).

Definition put_gztrl (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf s (gztrl_pb s)) (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1).

Lemma gztrl_chain : forall s,
  (let st := ds_strm s in
   let a := cs_adler st in let t := cs_total_in st in
   let s := put_byte s (Z.land a 255) in
   let s := put_byte s (Z.land (Z.shiftr a 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 16) 255) in
   let s := put_byte s (Z.land (Z.shiftr a 24) 255) in
   let s := put_byte s (Z.land t 255) in
   let s := put_byte s (Z.land (Z.shiftr t 8) 255) in
   let s := put_byte s (Z.land (Z.shiftr t 16) 255) in
   put_byte s (Z.land (Z.shiftr t 24) 255)) = put_gztrl s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_trailer_eq : forall s, ds_wrap s = 2 ->
  deflate_trailer s =
  (let s1 := flush_pending (put_gztrl s) in
   let s2 := if 0 <? ds_wrap s1 then set_wrap s1 (- ds_wrap s1) else s1 in
   (s2, if negb (ds_pending s2 =? 0) then Z_OK else Z_STREAM_END)).
Proof.
  intros s W2. rewrite <- gztrl_chain. unfold deflate_trailer. rewrite W2. cbv zeta. reflexivity.
Qed.

(** a stored byte is the low byte of the register *)
Lemma byte_lo : forall x, x mod 2^8 = wrap8 (Z.land x 255) mod 2^8.
Proof.
  intros x. unfold wrap8. change 255 with (Z.ones 8). rewrite !Z.land_ones by lia. rewrite !Z.mod_mod by lia. reflexivity.
Qed.

(** The machine arm is walked in two halves, split before total_in's bytes (0x90f08): [gzt4_st] is the state after
    the crc32's four bytes, [gzt8_st] adds total_in's four bytes to any state. *)
Definition gzt4_pb (s : deflate_state) : arr :=
  let a := cs_adler (ds_strm s) in
  arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 (Z.land a 255)))
    (ds_pending s + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)))
    (ds_pending s + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)))
    (ds_pending s + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)).

Definition gzt4_st (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf s (gzt4_pb s)) (ds_pending s + 1 + 1 + 1 + 1).

Definition gzt8_pb (s : deflate_state) : arr :=
  let t := cs_total_in (ds_strm s) in
  arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 (Z.land t 255)))
    (ds_pending s + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)))
    (ds_pending s + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)))
    (ds_pending s + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)).

Definition gzt8_st (s : deflate_state) : deflate_state :=
  set_pending (set_pending_buf s (gzt8_pb s)) (ds_pending s + 1 + 1 + 1 + 1).

Lemma gzt8_gzt4 : forall s, gzt8_st (gzt4_st s) = put_gztrl s.
Proof. intros s. destruct s. reflexivity. Qed.

(** ** The machine arms *)

Definition ZA_GZT_TI : Z := 0x90ea8.

Section FINGZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition DKTZ2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y19 y20 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128) m' ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 (wz (Z.shiftr (dl_As L + 48) 3 + SHB)) y9 (wz (dl_As L + 16))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_S L + 56)) (wz (dl_S L + 24)) (wz (dl_As L + 40))
                         (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZT_TI) fc None m' (seg_rom asegs)).

Lemma defl_fin1GZ1 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 2 ->
  (flush = 4 -> 0 <= ds_pending X /\ ds_pending X + 4 <= 65536 /\ 0 <= cs_adler (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> DKTZ2 Σ c Q (gzt4_st X)) ->
  DKF RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X W2 TRL KOK KT. unfold DKF, DKG. intros x10 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. cbv [Z_NO_FLUSH Z_FINISH Z_BLOCK] in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW' : - 2^31 <= ds_wrap X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_FIN.
  zhide.
  zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - (* flush <> Z_FINISH: return Z_OK *)
    zstep. zstep. unfold DKE in KOK. eapply (KOK ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
  - assert (F4 : flush = 4) by lia. specialize (KT F4). destruct (TRL F4) as (RP0 & RP4 & RAD). clear KOK TRL.
    (* wrap = 2: neither <= 0 nor the zlib trailer *)
    zstep. zstep. zstep. zstep. sl. zs. rewrite W2. zstep. closed_br.
    pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
    pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
    pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
    pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
    pose proof ST as ST0. open_DST ST. clear GA0. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
    remember (cs_adler (ds_strm X)) as a eqn:Ea.
    assert (Ra1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Ra2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Ra3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    zstep. ck3. slT. zstep. zstep. zstep. closed_br.
    (* the crc32, least significant byte first *)
    zstep. zstep. ck3. slT. zstep. zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zs. ck3. sl.
    pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land a 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
    zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl. zstep.
    pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
    zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl. zstep.
    pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
    zstep. zstep. zstep. zstep. zstep. zs. ck3. zstep. sl. zstep.
    pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)) ltac:(rewrite unsigned_lit by lia; apply byte_lo).
    name_mem mB.
    (* the state is gzt4_st X, at total_in's bytes *)
    unfold DKTZ2 in KT. eapply (KT F fc _ _ _ _ _ _ _ _ _ _ _ _ (wz 0) _ (wz 0) (wz 0) _ _ _ _).
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split.
      * exists zp1, zp2, zp3, zresv. unfold gzt4_st, zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI].
        unfold ZA_ZCALLOC, ZA_ZCFREE. dsred. rewrite <- Ea. exact ZS.
      * clear ST0. tr_groupsA MUf. unfold gzt4_st, gzt4_pb. cbv zeta. rewrite <- Ea.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                     | exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS | exact LAY0].
    + unfold gzt4_st, dout. dsred. exact DOUT.
    + unfold gzt4_st. dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End FINGZ.
