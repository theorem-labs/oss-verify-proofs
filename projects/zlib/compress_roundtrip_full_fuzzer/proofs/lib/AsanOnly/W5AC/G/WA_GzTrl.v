(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzWA/WA_GzTrl.v md5                                  *)
(* w5a-carry (            ): GzWA/WA_GzTrl.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 5e75a7b2641017bbe6b05cce2a25e35a *)
(** * GzWA.WA_GzTrl: deflate()'s trailer at wrap 2 (the gzip trailer) on gzio_fuzzer's ASan image (gzio P2a), part 1

    In tier 1's split (A.Zg_defl_finA), over two files.  Here: the model, and [defl_fin1GZ1], from the finish test
    (ZA_DEFL_FIN) with wrap 2 and Z_FINISH through the four bytes of strm->adler (the crc32), least significant first,
    to total_in's bytes (       , [DKTZ2]).  WA_GzTrl2 has the rest: total_in's four bytes to the trailers' shared
    call of flush_pending ([DKFP2G], return address        ), the whole arm [defl_fin1GZ] at [put_gztrl], the return
    at wrap 2 ([defl_fin2GZ]: wrap = -wrap, then Z_STREAM_END when nothing is pending, else Z_OK), and the joins with
    tier 1's wrap <> 2 arms ([defl_fin1G3] / [defl_fin2G3]).  The model is the plain proof's (GzW.DeflGzTrl),
    restated: [put_gztrl], and [gzip_trailer_eq] for Deflate.deflate_trailer at wrap 2. *)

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
  Core.P.Z_drep Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_finA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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

(** The machine arm is walked in two halves, split before total_in's bytes (       ): [gzt4_st] is the state after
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

Definition ZA_GZT_TI : Z := (symaddr (Symbols.Asan.s_deflate + 0x28f0)%Z).

Section FINGZ.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** strm->total_in's bytes (       ): a0 = &s->pending_buf, s0 / s2 = wrap's shadow and address *)
(*                    (1.4): wrap's address As+48 in s3 (its shadow in s0), SHB s2, As+76 s5, S+32 s10, As s11;
   gsh(As+8) is in the spill (176). *)
Definition DKTZ2 (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y20 y22 y23 y24 y25 y28 y29 y30 y31 : word)
         (j0 j128 j136 j152 : list byte) (m' : mem),
    DI Σ c X (spF L flush j0 j128 j136 j152) m' ->
    evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 (wz (gsh (dl_As L + 48))) y9 (wz (dl_As L + 16))
                         y11 y12 y13 y14 y15 y16 y17 (wz SHB) (wz (dl_As L + 48)) y20 (wz (dl_As L + 76)) y22 y23 y24 y25
                         (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz ZA_GZT_TI) fc None m' (seg_rom asegs)).

Lemma defl_fin1GZ1 : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 2 ->
  (flush = 4 -> 0 <= ds_pending X /\ ds_pending X + 4 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64) ->
  (flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> DKTZ2 Σ c Q (gzt4_st X)) ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X W2 TRL KOK KT. unfold DKF, DKG. intros x10 F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. cbv [Z_NO_FLUSH Z_FINISH Z_BLOCK] in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW' : - 2^31 <= ds_wrap X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_FIN.
  zhide.
  zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - (* flush <> Z_FINISH: return Z_OK *)
    zstep. zstep. unfold DKE in KOK. eapply (KOK ltac:(lia)) with (spc := spF L flush j0 j128 j136 j152); [exact DI0| reflexivity].
  - assert (F4 : flush = 4) by lia. specialize (KT F4). destruct (TRL F4) as (RP0 & RP4 & RAD). clear KOK TRL.
    (* wrap = 2: neither <= 0 nor the zlib trailer *)
    zstep. zstep. zstep. zstep. sl. zs. rewrite W2. zstep. closed_br.
    pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
    pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
    pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
    pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
    pose proof ST as ST0. open_DSTAGs ST. clear GA0. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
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
    unfold DKTZ2 in KT. eapply KT.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split.
      * exists zp1, zp2, zp3, zresv. unfold gzt4_st, zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree
        haG].
        unfold ZG_ZALLOC, ZG_ZFREE. dsred. rewrite <- Ea. exact ZS.
      * clear ST0. tr_groupsAGs MUf. unfold gzt4_st, gzt4_pb. cbv zeta. rewrite <- Ea.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt
                     | exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| close_lens_set LENS | exact LAY0| assumption| assumption].
    + unfold gzt4_st, dout. dsred. exact DOUT.
    + unfold gzt4_st. dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End FINGZ.
Arguments DKTZ2 : clear implicits. Arguments DKTZ2 {ALLOC}.
