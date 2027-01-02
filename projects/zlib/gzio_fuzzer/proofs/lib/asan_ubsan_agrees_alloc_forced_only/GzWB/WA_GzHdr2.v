(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/X_close.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 233 of its 257 lines of code are new or changed and 237 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_GzHdr2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_flushpend.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_trkit Z_bkit Zg_defl_pendA Zg_defl_blocksA Zg_deflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_GzHdr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac gXT := rewrite xor_guard by lia; gT.

(* many range side goals of the steps hold without the disjunctive separation facts of the blocks *)
Local Ltac lia_nd := (repeat match goal with H : _ \/ _ |- _ => clear H end); lia.
(* a separation goal between two blocks of the layout needs at most the separation facts that name those blocks *)
Local Ltac lia_rel :=
  (repeat match goal with
   | L0 : dlay, H : _ \/ _ |- ?G =>
       match type of H with
       | context [?f L0] => lazymatch G with context [f L0] => fail | _ => clear H end
       end
   end); lia.
Local Ltac lia_sep := first [ lia_rel | sf_unhide; lia_rel ].
Local Ltac sp_lin :=
  lazymatch goal with
  | |- context [Z.shiftl _ _] => fail
  | |- context [bv_swrap _ _] => fail
  | _ => idtac
  end.
Local Ltac flia ::= first [ assumption | sp_lin; first [ lia_nd | lia | slim; lia ] ].
Local Ltac tslia ::= first [ exact I | solve [ repeat match goal with |- _ /\ _ => split end; first [ exact I | lia_sep ] ]
                           | lia_sep | split; [ lia_sep | exact I ] ].
Local Ltac store_ctx_pose full a bs k kfail ::=
  let Ha := fresh "dHa" in let Hl := fresh "dHl" in
  let nT := constr:(Z.of_nat (@length byte bs)) in

  tryif (first [ assert (Ha : (0 <= a)%Z) by first [ lia_rel | lia ]
               | lazymatch a with
                 | (?A0 + ?k)%Z =>
                     lazymatch goal with
                     | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                         pose proof (store_lb_of_bound A0 sz k nT HB (@eq_refl bool true)) as Ha
                     end
                 end ])
  then (
   tryif (first [ assert (Hl : (a + nT <= 2^64)%Z) by (simpl_sizes; slia)
                | lazymatch a with
                  | (?A0 + ?k)%Z =>
                      lazymatch goal with
                      | HB : (0 <= A0 /\ A0 + ?sz <= 2 ^ 64)%Z |- _ =>
                          pose proof (store_ub_of_bound A0 sz k nT HB (@eq_refl bool true)) as Hl
                      end
                  end ])
   then (store_ctx_of_facts full a bs Ha Hl ltac:(simpl_sizes; slia) k; clear Ha Hl)
   else (clear Ha; kfail))
  else kfail.
Local Ltac gXT ::= rewrite xor_guard by first [ lia_rel | lia ]; gT.

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 (as in the ASan proof, image-free) *)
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

(** [join_xfl X PC]: the walk continues at PC for any a1 / a3 and any a2 whose low byte is XFL (both level cases end
    there, 0x89488) *)
Local Ltac join_xfl X PC :=
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      let R := fresh "REST" in
      enough (R : forall y11 y12 y13 : word, bv_unsigned y12 mod 2^8 = wrap8 (gz_xfl X) mod 2^8 ->
                  evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                                    x28 x29 x30 x31) F (Z_to_bv 64 PC) fc rv mm ro));
      [ | intros ? ? ? XFL ] end).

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
  intros Σ c Q X LV SG RP0 RP2 KFP. unfold DKGZ2. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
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
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (unbox _ ROOM) as RM0.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  unfold ZA_GZH_XFL.
  zhide.
  (* XFL: level 9 gives 2, else ((level < 2) | (strategy >= 2)) << 2 *)
  zstep. ck3. slT. zstep. zstep.
  join_xfl X 0x9f3c8.
  { zstep. if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia_nd; rewrite sx32_wz, unsigned_lit in KL9 by first [ lia_nd | lia ].
    - zstep. ck3. slT. zstep. zstep. zstep. zstep. zstep. zstep.
      apply REST.
      assert (E1 : bv_unsigned (sx32 (wz (ds_level X))) = ds_level X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      assert (E2 : bv_unsigned (sx32 (wz (ds_strategy X))) = ds_strategy X) by (rewrite sx32_wz, unsigned_lit by lia; reflexivity).
      rewrite E1, E2. exact (xfl_byte_ne9 X LV KL9 SG).
    - zstep. zstep.
      apply REST. unfold gz_xfl. rewrite KL9. vm_compute. reflexivity. }
  (* put_byte XFL (sb a2) *)
  zstep. slT. zstep. zstep. slT.
  zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. slT.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 (gz_xfl X)) ltac:(exact XFL).
  (* put_byte OS_CODE (3), with s7 = s + 8 reloaded from 88(sp) between the shadow load and its test *)
  zstep. slT. zstep. zstep. slT.
  zs. zs. zstep. zstep. zs. zstep. brT. zstep. zstep. zstep. gXT. zstep. brT. ck3. zstep. slT.
  zstep. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  (* s8 reloaded from 96(sp), status = BUSY_STATE, flush_pending(strm) *)
  zstep. zstep. zstep. slT. zstep. zs. zstep.
  name_mem mC.
  (* the state is gzhdr2_st X: the call of flush_pending *)
  unfold DKFPGZ in KFP; eapply (KFP F fc).
  apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| exact STK| assumption| | | |].
  all: lazymatch goal with
       | |- DREP _ _ _ _ _ =>
           split;
           [ exists q1, q2, q3, q4; unfold zs_call_cells, zs_priv_cells, gzhdr2_st;
             cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS
           | clear - MUf GA hA1 hA2 hA3 hA4 hA5 GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY0 LAY IO IOi IOo Bs Bw Bp Bh BS Blh Bimg Bb LO SPH LOS Rs Rw Rp Rh Rb RS SEPSs SEPzs SEPzb SEPsb SEPSb SEPzS SEPos SEPob; tr_groupsA MUf; unfold gzhdr2_st;
             constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA
                          | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                          | exact Gwin| exact Gprev| exact Ghead| unfold dpend; dsred; exact Gpend| close_lens_set LENS
                          | exact LAY0] ]
       | |- dout _ _ _ _ _ =>
           unfold gzhdr2_st; dsred;
           apply (dout_agree bsegs m mC L rest0 _ DOUT RM0); apply (agree_iv_of_munch _ m mC _ _ MUf); [lia| lia| clear - LAY IO IOi IOo Bs Bw Bp Bh BS Blh Bimg Bb LO SPH LOS Rs Rw Rp Rh Rb RS SEPSs SEPzs SEPzb SEPsb SEPSb SEPzS SEPos SEPob; cbn [disjoint_from]; slia]
       | |- Box _ => unfold gzhdr2_st; dsred; exact ROOM
       | |- rw_cells _ _ _ _ => unfold spF, deflA_saved; cbn [app]; exact FR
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
  intros Σ c Q X2 RPF ST113 KLF K90. unfold DKFRGZ. intros F fc. intros until j128. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof DR as [ZS ST]. pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  assert (RST' : - 2^31 <= ds_status X2 < 2^31) by lia.
  pose proof (rw_cells_app_r' m _ [CB 56 j0; C8 (wz (gsh (dl_S L + 32))); C8 (wz (dl_S L + 32)); C8 (wz (gsh (dl_As L + 76)))] _ FR) as FR80.
  cbn [cells_size csize Nat.add app Z.of_nat Pos.of_succ_nat Pos.succ] in FR80.
  replace (bv_unsigned (r_sp r) + -256 + 80) with (sp + -176) in FR80 by lia.
  pose proof FR as FR0. unfold spF, deflA_saved in FR. cbn [app] in FR.
  rewrite ST113 in GA.
  unfold ZA_GZH_RET.
  zhide.
  zstep. zstep. slT. zstep. zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  - (* pending = 0: status 113 falls through the EXTRA / NAME / COMMENT / HCRC tests to the blocks (compress_fuzzer's [defl_chainG] steps from the EXTRA test on) *)
    zstep. slT. zs. zstep. zstep.
    zstep. zstep. closed_br.
    zstep. slT. zs. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. zstep. zstep. zstep. closed_br.
    unfold DK90, DKG in K90. eapply (K90 ltac:(lia)). exact DI0.
  - (* pending <> 0: last_flush = -1, return Z_OK *)
    zstep. zstep. sl. zstep.
    eapply (defl_lfG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q X2); [exact DI0| reflexivity| exact FR80| exact (KLF ltac:(lia))].
Qed.
End GZHDR2G.

(** the flush_pending call between the two arms, as B.Zg_deflA's [cut_fpG] for the zlib header *)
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
Let DI := DINVA RT Σ0 L rest0 lo r me.
Local Notation fbw := (Z_to_bv 64 (bv_unsigned (r_sp r) + -256)).

(** B.Zg_deflA's [call_fpG], restated here (its section's other hypotheses are not needed) *)
Lemma call_fpGZ : forall Σ c X (ra : Z) (x9 x18 x20 x22 x23 x24 x25 x26 x27 : word) (spc : list cell) (F : bvmap 5 word) (fc : fcsr0)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem),
  0 <= ra < 2^64 -> ra mod 2 = 0 ->
  fp_ok X -> ds_lit_bufsize X = 16384 -> 0 <= cs_avail_out (ds_strm X) < 2^31 ->
  (length (cs_out_rev (ds_strm (flush_pending X))) <= length rest0)%nat -> c <= B ->
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  (forall (Σ' : rts RT) (F' : bvmap 5 word) (fc' : fcsr0) (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (m' : mem),
     DI Σ' c (flush_pending X) spc m' ->
     cps bsegs (ASTA RT Σ' PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) u0 u1 u2 (wz (dl_As L + 40)) x9 v b1 b2 b3 b4 b5 b6 b7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                            x23 x24 x25 x26 x27 u3 u4 u5 u6) F' (wz ra) fc' None m' (seg_rom bsegs)))) POST) ->
  cps bsegs (ASTA RT Σ PMc (eq (MS (mkR (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22
                                         x23 x24 x25 x26 x27 t3 t4 t5 t6) F (wz ZA_FLUSH_PENDING) fc None m (seg_rom bsegs)))) POST.
Proof using AF HFP FDO MST CTX CRB.
  intros until m. intros RA0 RA2 FPOK LBS RAO ROOM HC DI0 SZ K. intros T cfg Hc Hk.
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof DI0 as (DR & DOUT & ROOMX & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  apply (HFP Σ PMc (wz ra) fbw (r_gp r) (r_tp r) t0 t1 t2 (wz (dl_As L + 40)) x9 (wz (dl_S L)) a1 a2 a3 a4 a5 a6 a7 x18 (wz (dl_As L)) x20 (wz SHB) x22 x23 x24 x25 x26 x27
           t3 t4 t5 t6 F fc m L X rest0 (zlength inp) lo FDO MST eq_refl TP).
  - exact DR.
  - exact DOUT.
  - rewrite EU. exact ENV.
  - rewrite EU. unfold ZA_FP_STACK, RT_STACK. lia.
  - unfold ZA_FP_COST. lia.
  - rewrite EU. unfold dlay_below in BEL |- *. lia.
  - eapply dio_sep_lower; [| exact IO]. rewrite EU; lia.
  - rewrite LVe. exact OUC.
  - exact FPOK.
  - rewrite LBS. reflexivity.
  - exact RAO.
  - exact ROOM.
  - exact (fc_ok fc).
  - exact Hc.
  - intros c1 (Σ' & Hc1 & ZS'). clear Hc.
    destruct (ASTA_unpack RT Σ' _ _ c1 Hc1) as (ms1 & (v & m1 & RST & RA & PRES & DR1 & DOUT1) & Hc1'). clear Hc1.
    destruct RST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & ->).
    rewrite EU in RA, PRES. rewrite (ret_pc_even ra) in Hc1' by lia.
    apply (K Σ' F1 fc1 u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m1); [| exact Hc1'| exact Hk].
    pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
    pose proof (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c 0 X _ m m1 (flush_pending X) _ DI0 SZ RA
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
  intros Σ c X FPOK LBS RAO ROOM HC KR. unfold DKFPGZ. intros F fc. intros until m. intros DI0. apply evt_done. unfold CK.
  apply (call_fpGZ Σ c X ZA_GZH_RET y9 y18 y20 y22 (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 (spF L flush j0 j128) F fc
           y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m ltac:(unfold ZA_GZH_RET; lia) eq_refl FPOK LBS RAO ROOM HC DI0 eq_refl).
  intros Σ' F' fc' u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 m' DI1. apply (CK_evt RT AF PMc MST POST).
  exact (KR Σ' F' fc' u0 u1 u2 y9 v b1 b2 b3 b4 b5 b6 b7 y18 y20 y22 y25 y26 y27 u3 u4 u5 u6 j0 j128 m' DI1).
Qed.
End CUTGZ.
