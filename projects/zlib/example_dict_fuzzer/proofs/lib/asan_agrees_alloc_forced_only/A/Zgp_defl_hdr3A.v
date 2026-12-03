(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep Zp_slow_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_trees_iface Zp_defl_iface Zp_defl_kitA Zgp_defl_kitA.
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
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A.ZA_kit.shz_sc ::= first [ reflexivity | lia8 ].
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_defl_model Zgp_defl_hdr3.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZAp_trkit Z_adler32 Zgp_defl_armsA Zgp_defl_hdrA Zgp_defl_hdr2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac brFs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brTs := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz, ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section HDR3G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Ltac decide_closed := vm_compute; repeat split; first [ reflexivity | discriminate | intro; discriminate | congruence ].
Ltac unhide_sym := repeat match goal with H : Box (?v = _) |- _ => apply unbox in H; subst v end.
Ltac clear_sym := repeat match goal with H : Box (_ = _) |- _ => clear H end.

Ltac enum_wb X WB := let E := fresh "Ewb" in destruct (wbits_cases _ WB) as [E|[E|[E|[E|[E|[E|E]]]]]]; rewrite ?E in *.
Ltac by_flags X EF WB :=
  unhide_sym; enum_wb X WB; destruct (hflags3_range X) as [E|[E|[E|E]]]; rewrite E in EF; rewrite ?E; cbn [Z.mul] in EF;
  lazymatch type of EF with ?f = ?c => subst f end; decide_closed.

Ltac hide_q X EF WB RF16 Eh14 h :=
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.shiftr ?a 4))] =>
    remember (Z.shiftr a 4) as jq eqn:Ejq in |- *; apply box in Ejq;
    assert (Qd : 31 * jq <= h < 31 * jq + 31) by (generalize Ejq Eh14; clear - EF RF16 WB; intros Ejq Eh14; by_flags X EF WB) end.

Ltac hide_r X EF WB RF16 Eh14 Ejq h14 jq :=
  match goal with |- context [Some (Z_to_bv 64 ?t)] =>
    lazymatch t with context [h14] => lazymatch t with context [jq] =>
      remember t as jr eqn:Ejr in |- *; apply box in Ejr;
      assert (Rd : 0 <= jr < 31) by (generalize Ejr Eh14 Ejq; clear - EF RF16 WB; intros Ejr Eh14 Ejq; by_flags X EF WB) end end end.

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

Lemma defl_hbytes1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (f16 : Z) F fc
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y15 y17 y19 y20 y23 y24 y28 y29 y30 y31 : word) (j0 j128 j136 j152 : list byte) (m : mem),
  f16 = 64 * hflags3 X -> ds_strstart X <> 0 ->
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= dl_lb L * 4 -> ds_lit_bufsize X = dl_lb L ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DI Σ c X (spF L flush j0 j128 j136 j152) m ->
  DKFPG RT Σ0 L flush rest0 lo r me Σ c Q (zhdr_st X) ->
  evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 (wz (dl_S L)) (wz (ds_w_bits X)) y15 (wz f16)
                   y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
              F (wz 0x88ab4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros EF SSN WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (EUB : bv_unsigned (wz (dl_Ab L)) = dl_Ab L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  pose proof (io_os _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ IO) as SEPob. unfold apart in SEPos, SEPob.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (zhdr_eqp3 X SG) as EH. cbv zeta in EH. unfold zh_d in EH.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + (dl_lb L * 4))] m) as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. open_pend Gpend. pose proof (ln_pend _ _ LENS) as Lpend.
  pose proof (unbox _ ROOM) as RM0. unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) RM0) as OL.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  assert (RF16 : 0 <= f16 <= 192) by (pose proof (hflags3_range X) as HF; clear - EF HF; lia).
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.

  assert (DI2 : forall (b1 b2 : Z) (mB : mem),
    munch (deflA_W L rest0 lo r) m mB -> wmono asegs m mB -> mem_inv asegs mB -> stk asegs mB lo (sp + -336) -> zsh asegs mB (dl_S L) 14 ->
    rw_cells asegs mB (sp + -336) (spF L flush j0 j128 j136 j152 ++ deflA_saved r) ->
    rw_cells asegs mB (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv) ->
    rw_cells asegs mB (dl_As L) (dsA_cells L (put_byte (put_byte X b1) b2) hA1 hA2 hA3 hA4 hA5) ->
    u8arr asegs mB (dl_Ab L) (av8 (arr_set (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 b1)) (ds_pending X + 1) (wrap8 b2)) (dl_lb L * 4)) ->
    u8arr asegs mB (dl_NO L) (outv rest0 (ds_strm X)) ->
    munch [(lo, sp); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + (dl_lb L * 4))] m mB ->
    DI Σ c (put_byte (put_byte X b1) b2) (spF L flush j0 j128 j136 j152) mB).
  { intros b1 b2 mB MU' WM' MI' STK' ZSH' FR' ZS' GA' PB' OUT' MUf'.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU' WM' MI' STK' ZSH'); [| unfold dout, put_byte; dsred; exact OUT'| unfold put_byte; dsred; exact ROOM| unfold spF, deflA_saved; cbn [app]; exact FR'].
    split; [exists zp1, zp2, zp3, zresv; unfold put_byte; dsred; exact ZS'|].
    clear GA Gpend. pose proof ST0 as ST1. open_DST ST1. clear GA Gpend. tr_groupsA MUf'. unfold put_byte.
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA'| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact PB'| close_lens_set LENS0 | exact LAY1]. }
  replace (ds_strstart X =? 0) with false in EH by (symmetry; apply Z.eqb_neq; exact SSN). cbv iota in EH.
  zstep. ck3. slT.
  zstep. ck3. slT.
  zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. zs. slT.
  zstep. zstep. zstep. zstep. zstep. zstep.

  lazymatch goal with |- context [Some (Z_to_bv 64 (bv_swrap 32 ?a))] =>
    replace (bv_swrap 32 a) with (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8) by (clear - EF RF16 WB; by_flags X EF WB) end.
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lor f16 ?b))] => remember (Z.lor f16 b) as h14 eqn:Eh14 in |- * end.
  assert (R14 : 256 * Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8 <= h14 < 256 * Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8 + 224)
    by (clear - Eh14 EF RF16 WB; subst h14; by_flags X EF WB).
  apply box in Eh14.
  pb_store Gpend (ds_pending_buf X) (dl_lb L * 4) (dl_Ab L) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8))
    ltac:(clear - EF RF16 WB; by_flags X EF WB).
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. replace (0 <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia). change (Z.b2z true) with 1. do 4 xstep.
  match goal with |- context [Some (Z_to_bv 64 (Z.lor ?a ?b))] =>
    replace (Z.lor a b) with (h14 + 32) by (generalize Eh14; clear - EF RF16 WB; intros Eh14; by_flags X EF WB) end.
  do 8 xstep. hide_q X EF WB RF16 Eh14 (h14 + 32). do 3 xstep. hide_r X EF WB RF16 Eh14 Ejq h14 jq. do 2 xstep.
  lazymatch goal with |- context [Some (Z_to_bv 64 (Z.lxor ?a 31))] =>
    assert (HB2 : Box (bv_unsigned (Z_to_bv 64 (Z.lxor a 31)) mod 2^8 = wrap8 (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255) mod 2^8))
      by (apply box; generalize Eh14 Ejq Ejr; clear - EF RF16 WB; intros Eh14 Ejq Ejr; by_flags X EF WB);
    remember (Z.lxor a 31) as v14 eqn:Ev14 in HB2 |- *; apply box in Ev14;
    assert (Rv14 : 0 <= v14 < 2^32) by (generalize Ev14 Ejr Ejq Eh14; clear - EF RF16 WB; intros Ev14 Ejr Ejq Eh14; by_flags X EF WB) end.
  clear Eh14 Ejq Ejr Ev14 Qd Rd R14.
  pb_store_h Gpend (arr_set (ds_pending_buf X) (ds_pending X) (wrap8 (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8))) (dl_lb L * 4) (dl_Ab L) (ds_pending X + 1)
    (wrap8 (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255)) HB2.
  zs. zstep. brF. name_mem mB.
  eapply (defl_hdr_dictG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X
            (put_byte (put_byte X (Z.shiftr (zh_full (ds_w_bits X) (hflags3 X) 1) 8)) (Z.land (zh_full (ds_w_bits X) (hflags3 X) 1) 255)));
    [exact EH| reflexivity| unfold put_byte; dsred; lia| unfold put_byte; dsred; lia| exact RAD| | exact KFP].
  apply (DI2 _ _ mB MU WM); [assumption| exact STK| assumption| exact FR| exact ZS| unfold dsA_cells, put_byte; dsred; close_cells GA| exact Gpend| exact DOUT| exact MUf].
Qed.

Lemma defl_hdrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_wrap X = 1 -> 9 <= ds_w_bits X <= 15 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_strstart X < 2^31 -> 0 <= ds_pending X -> ds_pending X + 6 <= dl_lb L * 4 -> ds_lit_bufsize X = dl_lb L ->
  0 <= cs_adler (ds_strm X) < 2^64 ->
  DKFPG RT Σ0 L flush rest0 lo r me Σ c Q (zhdr_st X) ->
  DKHG RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X WR WB LV SG RSS RP0 RP6 LBS RAD KFP. unfold DKHG. intros F fc. intros until j152. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof (dlayA_sizes haI L LAY) as (DLSZw & DLSZh & DLSZl). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RW : - 2^31 <= ds_wrap X < 2^31) by lia. assert (RWB : - 2^31 <= ds_w_bits X < 2^31) by lia.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  assert (JN : forall (f16 : Z) (y10 y11 y12 y24 : word), f16 = 64 * hflags3 X ->
    evt asegs Q (MS (mkR y1 (wz (sp + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 (wz (dl_S L)) (wz (ds_w_bits X)) y15 (wz f16)
                     y17 (wz SHB) y19 y20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) y23 y24 (wz (dl_As L + 40)) (wz (dl_S L + 32)) (wz (dl_As L)) y28 y29 y30 y31)
                F (wz 0x88ab4) fc None m (seg_rom asegs))).
  { intros f16 z10 z11 z12 z24 EF. destruct (Z.eq_dec (ds_strstart X) 0) as [SS0|SSN].
    - exact (defl_hbytes0G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X f16 F fc y1 y5 y6 y7 y8 y9 z10 z11 z12 y15 y17 y19 y20 y23 z24 y28 y29 y30 y31 j0 j128 j136 j152 m
               EF SS0 WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP).
    - exact (defl_hbytes1G Σ c Q X f16 F fc y1 y5 y6 y7 y8 y9 z10 z11 z12 y15 y17 y19 y20 y23 z24 y28 y29 y30 y31 j0 j128 j136 j152 m
               EF SSN WR WB LV SG RSS RP0 RP6 LBS RAD DI0 KFP). }
  zhide.
  zstep. ck3. slT. zs. zstep. brF.
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep. zs. slT.
  zs. zstep. zstep. if_cases KS; zify_cond KS; rewrite ?signed_wz, ?unsigned_lit in KS by lia.
  -
    zstep. apply JN. clear - KS. unfold hflags3. replace (2 <=? ds_strategy X) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  -
  zstep. ck3. slT. zs.

  zstep. zstep. if_cases KL2; zify_cond KL2; rewrite ?signed_wz, ?unsigned_lit in KL2 by lia.
  +
    zstep. zstep. if_cases KL6; zify_cond KL6; rewrite ?signed_wz, ?unsigned_lit in KL6 by lia.
    *
      zstep. zstep. apply JN. clear - KS KL2 KL6. unfold hflags3. replace (2 <=? ds_strategy X) with false by (symmetry; apply Z.leb_gt; lia). cbn [orb].
      destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); lia.
    *
      zstep. zstep. if_cases KE6; zify_cond KE6; rewrite ?signed_wz, ?unsigned_lit in KE6 by lia.
      --
        do 8 zstep. apply JN. clear - KS KL2 KL6 KE6. unfold hflags3. replace (2 <=? ds_strategy X) with false by (symmetry; apply Z.leb_gt; lia). cbn [orb].
        destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
      --
        zstep. zstep. do 7 zstep. apply JN. clear - KS KL2 KL6 KE6. unfold hflags3. replace (2 <=? ds_strategy X) with false by (symmetry; apply Z.leb_gt; lia). cbn [orb].
        destruct (Z.ltb_spec (ds_level X) 2); [lia|]. destruct (Z.ltb_spec (ds_level X) 6); [lia|].
        destruct (Z.eqb_spec (ds_level X) 6); lia.
  +
    zstep. apply JN. clear - KS KL2. unfold hflags3. replace (2 <=? ds_strategy X) with false by (symmetry; apply Z.leb_gt; lia). cbn [orb].
    destruct (Z.ltb_spec (ds_level X) 2); lia.
Qed.
End HDR3G.
