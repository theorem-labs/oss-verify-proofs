(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 264 of its 290 lines of code are new or changed and 235 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzWA/WA_GzHdr2.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzCrcA Require Import CrcA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZA_trkit Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzWA Require Import WA_GzHdr.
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

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 (GzW.DeflGzHdr's) *)
Lemma xfl_byte_ne9 : forall X, 0 <= ds_level X <= 9 -> ds_level X <> 9 -> 0 <= ds_strategy X <= 4 ->
  bv_unsigned (wz (Z.shiftl (Z.lor (Z.b2z (Z.lxor (ds_level X) 9223372036854775808 <? 9223372036854775810))
                               (Z.lxor (Z.b2z (Z.lxor (ds_strategy X) 9223372036854775808 <? 9223372036854775810)) 1))
                       2)) mod 2^8
  = wrap8 (gz_xfl X) mod 2^8.
Proof.
  intros X HL HN HS. unfold gz_xfl.
  remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est X.
  assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
  assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
  destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

(** [join_xfl X PC]: the walk continues at PC for any a1 / a5 and any a2 whose low byte is XFL (both level cases end
    there); CrcA_kit's [join] with the stored value's fact *)
Local Ltac join_xfl X PC :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let R := fresh "REST" in
      enough (R : forall y11 y12 y15 : word, bv_unsigned y12 mod 2^8 = wrap8 (gz_xfl X) mod 2^8 ->
                  evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 y12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                    x28 x29 x30 x31) F (Z_to_bv 64 PC) fc rv mm ro));
      [ | intros ? ? ? XFL ] end).

(** a frame slot read back: [WA_GzHdr.fr32] / [fr144] split a byte cell at the slot (1.4) *)
Lemma split8 : forall (j : list byte) (k : nat) (w : list byte), firstn 8 (skipn k j) = w ->
  j = firstn k j ++ w ++ skipn (k + 8) j.
Proof.
  intros j k w H. rewrite <- H. rewrite <- (firstn_skipn k j) at 1. f_equal.
  rewrite <- (firstn_skipn 8 (skipn k j)) at 1. f_equal. rewrite skipn_skipn. f_equal. lia.
Qed.

Section GZHDR2G.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_gzhdr2G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 2 <= 65536 ->
  DKFPGZ RT Σ0 L flush rest0 lo r me Σ c Q (gzhdr2_st X) ->
  DKGZ2 RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof.
  intros Σ c Q X LV SG RP0 RP2 KFP. unfold DKGZ2. intros F fc. intros until j128. intros m DI0 P32 P144.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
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
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold ZA_GZH_XFL.
  zhide.
  (* XFL: level 9 gives 2, else ((level < 2) | (strategy >= 2)) << 2 *)
  zstep. ck3. slT. zstep. zstep.
  join_xfl X 0x8f5b0.
  { zstep. if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia; rewrite sx32_wz, unsigned_lit in KL9 by lia.
    - zstep. ck3. slT. zstep. zstep. zstep. zstep. zstep. zstep.
      apply REST.
      assert (E1 : bv_unsigned (sx32 (wz (ds_level X))) = ds_level X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      assert (E2 : bv_unsigned (sx32 (wz (ds_strategy X))) = ds_strategy X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      rewrite E1, E2. exact (xfl_byte_ne9 X LV KL9 SG).
    - zstep. zstep.
      apply REST. unfold gz_xfl. rewrite KL9. vm_compute. reflexivity. }
  zstep. slT. zstep. slT.
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (gz_xfl X)) ltac:(exact XFL).
  (* OS_CODE, status = BUSY_STATE, flush_pending(strm) *)
  zstep. zstep. zstep. zstep. zs. ck3. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  zstep. zstep. slT. zstep. zstep. zs. zstep. zstep.
  name_mem mC.
  (* the state is gzhdr2_st X: the call of flush_pending *)
  unfold DKFPGZ in KFP; eapply (KFP F fc _ _ _ _ _ _ _ _ _ _ _ (wz 0) (wz 0) _ _ _ _ _ j0 j128).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
  all: lazymatch goal with
       | |- DREP _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzhdr2_st;
             cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS
           | tr_groupsA MUf; unfold gzhdr2_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS
                          | exact LAY0] ]
       | |- dout _ _ _ _ _ =>
           unfold gzhdr2_st; dsred;
           apply (dout_agree asegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzhdr2_st; dsred; exact ROOM
       | |- rw_cells _ _ _ _ => unfold spF, deflA_saved; cbn [app]; exact FR
       | |- fr32 _ _ => exact P32
       | |- fr144 _ _ => exact P144
       end.
Qed.

(** the whole arm, from the status chain's first test to the call of flush_pending at [gzhdr_st] *)
Lemma defl_gzhdrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_pending X -> ds_pending X + 10 <= 65536 ->
  DKFPGZ RT Σ0 L flush rest0 lo r me Σ c Q (gzhdr_st X) ->
  DKGZG RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof using AF CTX.
  intros Σ c Q X EST GZH LV SG RP0 RP10 KFP.
  apply (defl_gzhdr1G RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X EST GZH RP0 ltac:(lia)).
  apply (defl_gzhdr2G Σ c Q (gzh8_st X)); [unfold gzh8_st; dsred; lia ..| rewrite gzhdr2_gzh8; exact KFP].
Qed.

Lemma defl_gzhdr_retG : forall Σ c (Q : machine_state -> Prop) (X2 : deflate_state),
  0 <= ds_pending X2 < 2^64 -> ds_status X2 = 113 ->
  (ds_pending X2 <> 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz 0) (set_last_flush X2 (-1))) ->
  (ds_pending X2 = 0 -> DK90 RT Σ0 L flush rest0 lo r me Σ c Q X2) ->
  DKFRGZ RT Σ0 L flush rest0 lo r me Σ c Q X2.
Proof.
  intros Σ c Q X2 RPF ST113 KLF K90. unfold DKFRGZ. intros F fc. intros until j128. intros m DI0 P32 P144.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  rewrite ST113 in GA.
  unfold ZA_GZH_RET.
  zhide.
  zstep. slT. zstep. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  - (* pending = 0: status 113 falls through the EXTRA / NAME / COMMENT / HCRC tests to the blocks.  1.4 reloads
       a3 / a1 / s11 / s10 / s3 / s8 from the frame (0x8f6fc..0x8f710) and s5 at 0x8fae0: the frame is split at the two
       slots [fr32] / [fr144] name, so the reloads read s + 76 and s + 24 back *)
    pose proof FR as FRW. destruct FRW as [[FWW _] _]. cbn [cells_wf] in FWW. destruct FWW as (FW1 & _ & _ & _ & _ & FW6 & _). cbn [cell_wf] in FW1, FW6.
    unfold fr32, fr144 in P32, P144.
    rewrite (split8 j0 32 _ P32), (split8 j128 16 _ P144) in FR.
    eassert (FR2 : rw_cells asegs m _
      [CB 32 (firstn 32 j0); C8 (wz (dl_As L + 76)); CB 56 (skipn 40 j0); C8 (wz (gsh (dl_S L + 8))); C8 (wz (dl_S L + 8));
       C8 (wz (gsh (dl_As L + 76))); C8 (wz (dl_As L)); CB 16 (firstn 16 j128); C8 (wz (dl_S L + 24)); CB 8 (skipn 24 j128);
       C8 (wz flush); C8 (wz (gsh (dl_S L + 24))); C8 (wz (gsh (dl_As L + 8))); C8 (wz (dl_As L + 8));
       C8 (wz (gsh (dl_As L + 40))); C8 (wz (dl_As L + 40)); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L));
       C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r);
       C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)]).
    { eapply rw_cells_recast;
        [ exact FR
        | cbn [cells_wf cell_wf]; repeat split; try exact I; try (rewrite ?length_firstn, ?length_skipn, ?FW1, ?FW6; lia)
        | cbn [cells_bytes cbytes]; rewrite ?app_assoc; reflexivity ]. }
    clear FR.
    zstep. zstep. slT. zstep. zs.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. closed_br.
    zstep. zstep. slT. zstep. zs. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. zstep. closed_br.
    unfold DK90, DKG in K90. eapply (K90 ltac:(lia)). exact DI0.
  - (* pending <> 0: last_flush = -1, return Z_OK *)
    zstep. zstep. sl. zstep.
    zstep. zstep. zs. name_mem m4.
    unfold DKE in KLF. eapply (KLF ltac:(lia)) with (spc := spF L flush j0 j128); [| reflexivity].
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X2 _ m m4 _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      tr_groupsA MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite ST113; close_cells GA| exact GB| exact GC| exact GD| exact Glt
                   | exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    + dsred. apply (dout_agree asegs m m4 L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m m4 _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End GZHDR2G.

(** the flush_pending call between the two arms, as A.Zg_deflA's [cut_fpG] for the zlib header *)
Section CUTGZ.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Variable B : Z.
Hypothesis CRB : B <= rt_credit RT Σ0.
Variable POST : config -> Prop.

Lemma call_fpGZ : forall Σ c X (ra : Z) (x8 x9 x19 x20 x23 x26 : word) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j0 j128 : list byte) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DINVA RT Σ0 L rest0 lo r me Σ c X (spF L flush j0 j128) m ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DINVA RT Σ0 L rest0 lo r me Σ' c (flush_pending X) (spF L flush j0 j128) m' ->
     cps asegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) u0 u1 u2 x8 x9 v b1 b2 b3 b4 b5 b6 b7
                                            (wz SHB) x19 x20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) x23 (wz (dl_S L + 24))
                                            (wz (dl_As L + 40)) x26 (wz (dl_As L)) u3 u4 u5 u6)
                                        F' (wz ra) fc' None m' (seg_rom asegs)))) POST) ->
  cps asegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
                                         (wz SHB) x19 x20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) x23 (wz (dl_S L + 24))
                                         (wz (dl_As L + 40)) x26 (wz (dl_As L)) t3 t4 t5 t6)
                                     F (wz ZA_FLUSH_PENDING) fc None m (seg_rom asegs)))) POST.
Proof using AF HFP FDO MST CTX CRB.
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -336)) = bv_unsigned (r_sp r) + -336) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) t0 t1 t2 x8 x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7
           (wz SHB) x19 x20 (wz (dl_As L + 76)) (wz (gsh (dl_As L + 40))) x23 (wz (dl_S L + 24)) (wz (dl_As L + 40)) x26 (wz (dl_As L))
           t3 t4 t5 t6 F fc m L X rest0 (zlength inp) lo FDO MST eq_refl TP).
  - exact DR.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
  - unfold ZA_FP_COST. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - eapply dio_sep_lower; [| exact IO]. first [rewrite EU; lia| lia].
  - rewrite LVe. exact OUC.
  - exact FPOK.
  - rewrite LBS. reflexivity.
  - exact RAO.
  - exact ROOM.
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _ DI0 eq_refl RA
                  ltac:(unfold ZA_FP_COST in ZS'; exact ZS') PRES) as DI1.
    rewrite Z.add_0_r in DI1. apply DI1.
    + intros x Hx. unfold deflA_W, slow_W in Hx. unfold fp_W. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _ & _ & _ & H7 & H8 & _).
      refine (conj _ (conj H2 (conj H3 (conj H7 (conj H8 I))))). clear - H1. lia.
    + intros x Hx. unfold fp_W. cbn [outside]. clear - Hx LO Bs Bb BS IOo. repeat split; lia.
    + exact DR1.
    + exact DOUT1.
    + apply box. exact ROOM.
Qed.

Lemma cut_fpGZ : forall Σ c X,
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  (forall Σ', DKFRGZ RT Σ0 L flush rest0 lo r me Σ' c (CK RT PMc POST Σ') (flush_pending X)) ->
  DKFPGZ RT Σ0 L flush rest0 lo r me Σ c (CK RT PMc POST Σ) X.
Proof using AF HFP FDO MST CTX CRB.
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPGZ. intros F fc. intros until m. intros DI0 P32 P144. apply evt_done. unfold CK.
  apply (call_fpGZ Σ c X ZA_GZH_RET y8 (wz (Z.shiftr (dl_S L + 96) 3 + SHB)) (wz (dl_As L + 56)) y20
           (wz (dl_S L + 56)) (wz (dl_S L + 96)) F fc y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 j0 j128 m
           ltac:(unfold ZA_GZH_RET; lia) eq_refl FPOK LBS RAO ROOM HC DI0).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply (CK_evt RT AF PMc MST POST).
  exact (KR Σ' F' fc' u0 u1 u2 y8 v b1 b2 b3 b4 b5 b6 b7 y18 y19 y20 u3 u4 u5 u6 j0 j128 m' DI1 P32 P144).
Qed.
End CUTGZ.
