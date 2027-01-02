(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/BOBB/Zg_defl_gztrlB.v md5                                  *)
(*              (       , RT-both carry share): W5B/BOBB/Zg_defl_gztrlB.v from live:BOBB/Zg_defl_gztrlB.v, source md5                                  *)
(** * B.Zg_defl_gztrlB: deflate()'s gzip trailer (wrap 2) on gzio's patched both image (H-both B2,
    pc-deflate; the model is GzWA/WA_GzTrl's, the walk the both image's code: each put_byte with its UBSan
    pointer checks) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pshortA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_hdr2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_finA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (
  applier): winner W5BR/A/ZG_dioG.v *)
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)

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

Section FINGZB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

(** From the finish test (ZA_DEFL_FIN) with wrap 2: Z_OK unless Z_FINISH; at Z_FINISH the eight trailer bytes, then
    the shared flush_pending call at [put_gztrl] *)
Lemma defl_fin1GZB : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 2 ->
  (flush = 4 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64
                 /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = lbG) ->
  (flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X W2 TRL KOK KFP. unfold DKF, DKG. intros x10 F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HFL _ _]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW' : - 2^31 <= ds_wrap X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_FIN.
  zhide.
  zstep. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - (* flush <> Z_FINISH: return Z_OK *)
    zstep. zstep. unfold DKE in KOK. eapply (KOK ltac:(lia)) with (spc := spF L flush j0 j128); [exact DI0| reflexivity].
  - assert (F4 : flush = 4) by lia. specialize (KFP F4). destruct (TRL F4) as (RP0 & RP8 & RAD & RTI & LBS). clear KOK TRL.
    (* wrap = 2: positive, and not the zlib trailer *)
    zstep. ck3. sl. zs. rewrite W2. zstep. closed_br.
    pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb. pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb.
    unfold apart, sh_apart in SEPzb, SEPsb, SEPSb.
    pose proof (munch_refl [(lo, sp + -256); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
    pose proof ST as ST0. open_DSTAGs ST. clear GA0 || idtac. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend. rewrite ?LBS in Lpend.
    remember (cs_adler (ds_strm X)) as a eqn:Ea.
    remember (cs_total_in (ds_strm X)) as t eqn:Et.
    assert (Ra1 : 0 <= Z.shiftr a 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Ra2 : 0 <= Z.shiftr a 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Ra3 : 0 <= Z.shiftr a 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Rt1 : 0 <= Z.shiftr t 8 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Rt2 : 0 <= Z.shiftr t 16 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (Rt3 : 0 <= Z.shiftr t 24 < 2^64) by (rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    zstep. ck3. slT. zstep. zstep. zstep. closed_br.
    (* the gzip trailer: the crc32's four bytes, then total_in's, least significant first *)
  (*                      *) zstep.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (Z.land a 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                       *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 (Z.land (Z.shiftr a 8) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                        *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 (Z.land (Z.shiftr a 16) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                        *) zstep.
  (*                       *) zs.
  (*                      *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr a 24) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 (Z.land t 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                       *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 8) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                        *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 16) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*         lbu; beqz +8 *) zstep. slT.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                       *) zs.
  (*         lbu; beqz +8 *) zstep. slT.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zs.
  (*                     *) zstep.
  (*                      *) zstep.
  (*                     *) zs.
  (*                                           *) gF.
  (*                    *) zstep.
  (*                    *) zstep.
  (*                      *) zstep.
  (*                                        *) gX.
  (*                                        *) gF.
  (*                       *) zstep.
  (*                      *) zstep.
  (*         lb; bnez report *) zstep. sl.
  (*                        *) zstep.
  (*                     *) pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (Z.land (Z.shiftr t 24) 255)) ltac:(rewrite ?unsigned_lit by lia; apply byte_lo).
  (*                                  *) zstep.
    (* the shared flush_pending call *)
    zs. zstep.
    name_mem mE.
    tr_groupsAGs MUf.
    unfold DKFP2G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; unfold put_gztrl, zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc
      di_zcfree haG]; unfold ZG_ZALLOC, ZG_ZFREE; dsred; try rewrite <- Ea; try rewrite <- Et; exact ZS|].
      unfold put_gztrl, gztrl_pb. cbv zeta. rewrite <- Ea, <- Et. dsred.
      constructor; [exn_5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY| assumption| assumption].
    + unfold put_gztrl, dout. dsred. apply (dout_agree bosegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUf); [lia| lia| cbn [disjoint_from]; slia].
    + unfold put_gztrl. dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.

Lemma defl_fin2GZB : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  ds_wrap s2 = 2 -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q s2.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q s2 EW RPF KT1 KT0. unfold DKFR2G. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  zstep. sl. zs. rewrite EW. zstep. closed_br. zstep. sl. zs. zs. name_mem mE.
  zstep. zstep. sl. zstep.
  assert (DIE : DI Σ c (set_wrap s2 (- ds_wrap s2)) (spF L flush j0 j128) mE).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c s2 _ m mE _ _ DI0 MU WM); [assumption| exact STK| assumption| | | dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      clear GA0 || idtac. open_DSTAGs ST. clear GA0. tr_groupsAGs MUg. rewrite EW.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0| assumption| assumption].
    - dsred. apply (dout_agree bosegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUg); [lia| lia| cbn [disjoint_from]; slia]. }
  destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
  - rewrite P0. zstep. zstep. unfold DKE in KT1. eapply (KT1 P0) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
  - zstep. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
    zstep. unfold DKE in KT0. eapply (KT0 PN) with (spc := spF L flush j0 j128); [exact DIE| reflexivity].
Qed.

(** the finish test at any wrap -2..2: B's zlib arm, or the gzip trailer at wrap 2 *)
Lemma defl_fin1G3B : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  - 2 <= ds_wrap X <= 2 ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> 0 <= ds_pending X /\ ds_pending X + 4 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64
                                                   /\ ds_lit_bufsize X = lbG) ->
  (flush = 4 -> ds_wrap X = 2 -> 0 <= ds_pending X /\ ds_pending X + 8 <= 4 * lbG /\ 0 <= cs_adler (ds_strm X) < 2^64
                                 /\ 0 <= cs_total_in (ds_strm X) < 2^64 /\ ds_lit_bufsize X = lbG) ->
  (flush <> 4 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_wrap X <> 2 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_adler X)) ->
  (flush = 4 -> ds_wrap X = 2 -> DKFP2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (put_gztrl X)) ->
  DKF RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X RW TRL TRLZ KOK KEND KFP KFPZ.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2].
  - apply defl_fin1GZB; [exact W2| intros F4; exact (TRLZ F4 W2)| exact KOK| intros F4; exact (KFPZ F4 W2)].
  - apply (defl_fin1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X RW W2); [| exact KOK| exact KEND|].
    + intros F4 WP. exact (TRL F4 WP W2).
    + intros F4 WP. exact (KFP F4 WP W2).
Qed.

(** flush_pending's return at wrap 1 or 2 *)
Lemma defl_fin2G3B : forall Σ c (Q : machine_state -> Prop) (s2 : deflate_state),
  (ds_wrap s2 = 1 \/ ds_wrap s2 = 2) -> 0 <= ds_pending s2 < 2^64 ->
  (ds_pending s2 = 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 1) (set_wrap s2 (- ds_wrap s2))) ->
  (ds_pending s2 <> 0 -> DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c Q (wz 0) (set_wrap s2 (- ds_wrap s2))) ->
  DKFR2G RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q s2.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q s2 [EW|EW] RPF KT1 KT0.
  - exact (defl_fin2G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s2 EW RPF KT1 KT0).
  - exact (defl_fin2GZB Σ c Q s2 EW RPF KT1 KT0).
Qed.
End FINGZB.
