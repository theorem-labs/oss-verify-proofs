(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_defl_hdr3A.v md5                                  *)
(* w5a-carry (            ): A/Zg_defl_hdr3A.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d7f3977436c031adefb43c1751a690fc *)
(* [comment removed for export] *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model
  Core.P.Zg_defl_hdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_armsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdrA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_hdr2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HDR3G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Ltac decide_closed := vm_compute; repeat split; first [ reflexivity | discriminate | intro; discriminate | congruence ].
Ltac unhide_sym := repeat match goal with H : Box (?v = _) |- _ => apply unbox in H; subst v end.
Ltac clear_sym := repeat match goal with H : Box (_ = _) |- _ => clear H end.

Ltac by_flags X EF :=
  unhide_sym; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF;
  lazymatch type of EF with ?f = ?c => subst f end; decide_closed.

Ltac hide_q X EF RF16 Eh14 h :=
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.shiftr ?a 4))] =>
    remember (Z.shiftr a 4) as jq eqn:Ejq in |- *; apply box in Ejq;
    assert (Qd : 31 * jq <= h < 31 * jq + 31) by (generalize Ejq Eh14; clear - GR EF RF16; intros Ejq Eh14; by_flags X EF) end.

Ltac hide_r X EF RF16 Eh14 Ejq h14 jq :=
  match goal with |- context [Some (Z_to_bv 64 ?t)] =>
    lazymatch t with context [h14] => lazymatch t with context [jq] =>
      remember t as jr eqn:Ejr in |- *; apply box in Ejr;
      assert (Rd : 0 <= jr < 31) by (generalize Ejr Eh14 Ejq; clear - GR EF RF16; intros Ejr Eh14 Ejq; by_flags X EF) end end end.

Ltac pb_store_h ARR a n A idx v HB :=
  let SOK := fresh "SOK" in
  pose proof (u8arr_store_ok asegs _ A (av8 a n) idx (wa (A + idx)) ARR ltac:(lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av8_write_le1 m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(exact (unbox _ HB))) as ARR';
      replace (A + idx) with E in ARR' by lia;
      let LN := fresh "LPB" in pose proof (av8_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNP" in pose proof (arr_len_set a idx v) as LA;
      clear ARR HB; store_done; rename ARR' into ARR
  end.

Lemma defl_hbytes1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (f16 : Z) F (fc : fcsr0)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y15 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
  f16 = 64 * hflags X -> ds_strstart X <> 0 ->
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * lbG -> ds_lit_bufsize X = lbG ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c X (spF L flush j0 j128 j136 j152) m ->
  DKFPG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (zhdr_st X) ->
  evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 (wz (dl_S L)) (wz (ds_w_bits X)) y15 (wz f16)
                   y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
              F (wz (symaddr (Symbols.Asan.s_deflate + 0x56c)%Z)) fc None m (seg_rom asegs)).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EF SSN WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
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
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as SEPos. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (zhdr_eqg X WB SG) as EH. cbv zeta in EH.
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as Lpend.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (RF16 : 0 <= f16 <= 192) by (pose proof (hflags_range X) as HF; clear - GRw GRh GRl GRwa GRha GRla EF HF; lia).
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.

  assert (DI2 : forall (b2 : Z) (mB : mem),
    munch (deflA_W L wsG hsG lbG rest0 lo r) m mB -> wmono asegs m mB -> mem_inv asegs mB -> stk asegs mB lo (sp + -336) -> zsh asegs mB (dl_S L) 14 ->
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (put_byte (put_byte X 120) b2) hA1 hA2 hA3 hA4 hA5) ->
    u8arr asegs mB (dl_Ab L) (av8 (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 120)) (ds_pending X + 1) (wrap8 b2)) (4 * lbG)) ->
    u8arr asegs mB (dl_NO L) (outv rest0 (ds_strm X)) ->
    munch [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 4 * lbG)] m mB ->
    DI Σ c (put_byte (put_byte X 120) b2) (spF L flush j0 j128 j136 j152) mB).
  { intros b2 mB MU' WM' MI' STK' ZSH' FR' ZS' GA' PB' OUT' MUf'.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU' WM' MI' STK' ZSH'); [| unfold dout, put_byte; dsred; exact OUT'| unfold put_byte; dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR'].
    split; [exists zp1, zp2, zp3, zresv; unfold put_byte; dsred; exact ZS'|].
    clear GA Gpend. pose proof ST0 as ST1. open_DSTAGs ST1. clear GA Gpend. tr_groupsAGs MUf'. unfold put_byte.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact PB'| close_lens_set LENS0 | exact LAY1| assumption| assumption]. }
  replace (ds_strstart X =? 0) with false in EH by (symmetry; apply Z.eqb_neq; exact SSN).
  zstep. ck3. slT.
  zstep. ck3. slT.
  zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. zs. slT.
  rewrite WB. zstep. zstep. zstep. zstep. zstep. zstep.

  lazymatch goal with |- context [Some (Z_to_bv 64 (bv_swrap 32 ?a))] =>
    replace (bv_swrap 32 a) with 120 by (clear - GRw GRh GRl GRwa GRha GRla EF RF16; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; vm_compute; reflexivity) end.
  remember (Z.lor f16 30720) as h14 eqn:Eh14 in |- *.
  assert (R14 : 30720 <= h14 < 30976)
    by (clear - GRw GRh GRl GRwa GRha GRla Eh14 EF RF16; subst h14; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF; cbn [Z.mul] in EF; subst f16; decide_closed).
  apply box in Eh14.
  pb_store Gpend (ds_pending_buf X) (4 * lbG) (dl_Ab L) (ds_pending X) (wrap8 120) ltac:(vm_compute; reflexivity).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.b2z true) with 1. do 4 xstep.
  match goal with |- context [Some (Z_to_bv 64 (Z.lor ?a ?b))] =>
    replace (Z.lor a b) with (h14 + 32) by (generalize Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14; by_flags X EF) end.
  assert (R14' : 30752 <= h14 + 32 < 31008) by (clear - GRw GRh GRl GRwa GRha GRla R14; lia).
  do 8 xstep. hide_q X EF RF16 Eh14 (h14 + 32). do 3 xstep. hide_r X EF RF16 Eh14 Ejq h14 jq. do 2 xstep.
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lxor ?a 31))] =>
    assert (HB2 : Box (bv_unsigned (Z_to_bv 64 (Z.lxor a 31)) mod 2^8 = wrap8 (hb1 (hflags X)) mod 2^8))
      by (apply box; generalize Eh14 Ejq Ejr; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Eh14 Ejq Ejr; unhide_sym; destruct (hflags_range X) as [E|[E|[E|E]]]; rewrite E in EF |- *; cbn [Z.mul] in EF; subst f16; unfold hb1; cbn [Z.eqb Pos.eqb]; vm_compute; reflexivity);
    remember (Z.lxor a 31) as v14 eqn:Ev14 in HB2 |- *; apply box in Ev14;
    assert (Rv14 : 0 <= v14 < 2^32) by (generalize Ev14 Ejr Ejq Eh14; clear - GRw GRh GRl GRwa GRha GRla EF RF16; intros Ev14 Ejr Ejq Eh14; by_flags X EF) end.
  clear Eh14 Ejq Ejr Ev14 Qd Rd R14 R14'.
  pb_store_h Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 120)) (4 * lbG) (dl_Ab L) (ds_pending X + 1) (wrap8 (hb1 (hflags X))) HB2.
  zs. zstep. brF. name_mem mB.
  eapply (defl_hdr_dictG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X (put_byte (put_byte X 120) (hb1 (hflags X)))); [exact EH| reflexivity| unfold put_byte; dsred; lia| unfold put_byte; dsred; lia| exact RAD| | exact KFP].
  apply (DI2 (hb1 (hflags X)) mB MU WM); [assumption| exact STK| assumption| exact FR| exact ZS| unfold dsA_cells, put_byte; dsred; close_cells GA| exact Gpend| exact DOUT| exact MUf].
Qed.

Lemma defl_hdrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> ds_w_bits X = 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 1 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= 4 * lbG -> ds_lit_bufsize X = lbG ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DKFPG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q (zhdr_st X) ->
  DKHG RT Σ0 L wsG hsG lbG flush rest0 lo r me Σ c Q X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c Q X WR WB LV SG RSS RP0 RP6 LBS RAD KFP. unfold DKHG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'. pose proof IO as IO'. io_openAG IO'.
  unfold zlength in *. cbn [di_top haG] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haG] in ZS. unfold ZG_ZALLOC, ZG_ZFREE in ZS.
  pose proof (stg_A _ _ _ _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  (* 1.4: the level >= 6 join (       ) reloads s8 from slot 144 (S+24), so s8 is quantified here too *)
  assert (JN : forall (f16 : Z) (y10 y11 y12 y24 : word), f16 = 64 * hflags X ->
    evt asegs Q (MS (mkR y1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 (wz (dl_S L)) (wz (ds_w_bits X)) y15 (wz f16)
                     y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz (symaddr (Symbols.Asan.s_deflate + 0x56c)%Z)) fc None m (seg_rom asegs))).
  { intros f16 z10 z11 z12 z24 EF. destruct (Z.eq_dec (ds_strstart X) 0) as [SS0|SSN].
    - exact (defl_hbytes0G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X f16 F fc y1 y5 y6 y7 y8 y9 z10 z11 z12 y15 y17 y19 y20 y23 z24 y28 y29 y30 y31 j0 j128 j136 j152 m
               EF SS0 WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP).
    - exact (defl_hbytes1G Σ c Q X f16 F fc y1 y5 y6 y7 y8 y9 z10 z11 z12 y15 y17 y19 y20 y23 z24 y28 y29 y30 y31 j0 j128 j136 j152 m
               EF SSN WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP). }
  zhide.
  zstep. ck3. slT. zs. zstep. brF.
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zs. slT.
  zs. zstep. zstep. brFs.
  zstep. ck3. slT. zs.

  zstep. zstep. if_cases KL2; zify_cond KL2; rewrite ?signed_wz, ?unsigned_lit in KL2 by lia.
  -
    zstep. zstep. if_cases KL6; zify_cond KL6; rewrite ?signed_wz, ?unsigned_lit in KL6 by lia.
    +
      zstep. zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); lia.
    +
      zstep. zstep. if_cases KE6; zify_cond KE6; rewrite ?signed_wz, ?unsigned_lit in KE6 by lia.
      *
        do 8 zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6 KE6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
      *
        zstep. zstep. do 7 zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2 KL6 KE6. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
  -
    zstep. apply JN. clear - GRw GRh GRl GRwa GRha GRla KL2. unfold hflags. destruct (Z.ltb_spec (ds_level X) 2); lia.
Qed.
End HDR3G.
