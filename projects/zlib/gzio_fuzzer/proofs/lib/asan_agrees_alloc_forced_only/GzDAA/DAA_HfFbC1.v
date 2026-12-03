(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 164 of its 180 lines of code are new or changed and 344 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_HfFbC1.v of this fuzz target, with its module paths changed. *)
(** * GzDAA.DAA_HfFbC1: deflate_huff's FLUSH_BLOCK(s, 1) after flush_pending's copy, on gzio's ASan image

    [hfbC_w3]: back from __asan_memcpy at 0x934a4, the copy's pointer and count updates, on to the join at
    0x93530; [hfbC_wx]: from the join, avail_out == 0 ? finish_started : finish_done in a0, to the epilogue. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require DeflateOverlay RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_slowA_defs Z_slowA_pass ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Z_slowA_fbC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_HfDefs DAA_HfKit DAA_HfKit2.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Section FC1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variable jsp0 : list byte.   (* 1.4 deflate_huff never writes sp+0 (hufA_slots' junk cell) *)
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI2 := (WINVH2 L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 jsp0).
Lemma HC1_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.
Lemma HC1_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof. apply LV. left. reflexivity. Qed.

Local Ltac winv2_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRH2, FRMH2, hufA_slots2, slowA_saved in FRL; cbn [app] in FRL.

Variable X : deflate_state.
Hypothesis FOK : flush_ok X 1.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis WSX : ds_w_size X = 32768.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Let X1 := P.Z_slow_model.fbo1 X 1.
Let d1 := P.Z_slow_model.fbo3 X 1.
Let flen := fp_len d1.
Let J8 : list byte := le8 (wz (dl_As L + 5904)).

(** 0x934a4 .. 0x9352c: the copy's pointer and count updates *)
Lemma hfbC_w3 : forall (z19_ z20_ : word) (j128 : list byte) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  0 < flen -> mem_inv asegs me2 -> (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -288) (FRMH2 L flush jsp0 j128 J8 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm X1) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L d1 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (q19_ q20_ q21_ q26_ : word) (m3 : mem) (z10 z11 z12 : word),
      ms = MS (mkR (wz HA_MCC_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
                   z10 z11 z12 y13 y14 y15 y16 y17
                   (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) q20_ q21_ (wz (dl_As L + 32)) (wz (dl_S L))
                   (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) q26_ (wz (dl_As L)) y28 y29 y30 y31)
              F (wz HA_FBC_J) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -288) (FRMH2 L flush jsp0 j128 J8 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail d1 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail d1 flen) k1 k2 k3 k4 k5)))
    (MS (mkR (wz HA_MCC_RA) (wz (sp + -288)) gp tp y5 y6 y7 (wz (Z.shiftr (dl_As L + 40) 3 + SHB)) (wz (dl_As L))
             y10 y11 y12 y13 y14 y15 y16 y17
             (wz (dl_As L + 40)) (wz (Z.shiftr (dl_As L) 3 + SHB)) (wz flen) (wz SHB) (wz (dl_As L + 32)) (wz (dl_S L))
             (wz (dl_S L + 32)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB)) (wz (Z.shiftr (dl_As L + 32) 3 + SHB)) (wz (dl_As L)) y28 y29 y30 y31)
        F (wz HA_MCC_RA) fc None me2 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO.
  intros until h5. intros FP MI AM2 FRL ZS ZSH GA. unfold HA_MCC_RA, HA_FBC_J, FRMH2, hufA_slots2, slowA_saved in *. cbn [app] in FRL.
  destruct (P.Z_slow_model.flush_ok_fbo X 1 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X 1) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 1) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HC1_INs as INs. pose proof HC1_INb as INb.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zstep. zs.
  zstep. zstep. zs.
  ck3. sl. zs. zstep. zs.
  zstep. sl.
  zs. zs. zs.
  zstep. sl. zs. zstep. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. exists (wz 0), (wz flen), (wz SHB), (wz (Z.shiftr (dl_As L + 32) 3 + SHB)). do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. zstep. zstep. zstep. zstep. sl. zstep. sl. zs. zs.
    apply evt_done. exists (wz 0), (wz flen), (wz SHB), (wz (Z.shiftr (dl_As L + 32) 3 + SHB)). do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending d1 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia). rewrite ES.
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE, cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.

Lemma hfbC_wx : forall (mb : mem) (Y : deflate_state) (j128 : list byte) (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI2 mb Y m zp1 zp2 zp3 zresv j128 J8 -> 0 <= cs_avail_out (ds_strm Y) < 2^31 ->
  evt asegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -288)) gp tp y5 y6 y7 y8 y9 (wz (Z_slowA_fbC.slowA_fin_code Y)) y11 y12 y13 y14 y15 y16 y17
                   y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz HA_EPI) fc None m (seg_rom asegs))
    (MS (mkR x1 (wz (sp + -288)) gp tp x5 x6 x7 x8 (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
             x18 (wz (Z.shiftr (dl_As L) 3 + SHB)) x20 x21 x22 x23 x24 x25 x26 (wz (dl_As L)) x28 x29 x30 x31)
        F (wz HA_FBC_J) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO.
  intros until zresv. intros AM W RAOY. winv2_intro W. unfold HA_FBC_J, HA_EPI in *.
  unfold J8 in FRL. apply (hCB8_to_C8 m _ [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _]) in FRL.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof HC1_INs as INs. pose proof HC1_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -288)) = sp + -288) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  open_DST ST. open_A GA.
  (* lbu a0,0(s3); bnez / ld a0,0(s11); add a0,a0,32; srl; ld a3,136(sp); add; lb; bnez / lw a0,0(a0) *)
  zstep. sl.
  zstep. zstep. zstep. zstep. zstep. zstep. sl.
  zs.
  unfold Z_slowA_fbC.slowA_fin_code.
  zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
  - replace (cs_avail_out (ds_strm Y) =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zstep. ck3. sl. zs. zstep.
    zstep. if_cases KP; zify_cond KP; rewrite ?Z_to_bv_unsigned in KP; unfold bv_wrap, bv_modulus in KP; cbn [Z.of_N] in KP.
    + replace (ds_pending Y mod 2^64 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E0; apply KP; change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; exact E0).
      apply evt_done. do 27 eexists. reflexivity.
    + replace (ds_pending Y mod 2^64 =? 0) with true by (symmetry; apply Z.eqb_eq; change 18446744073709551615 with (Z.ones 64) in KP; rewrite Z.land_ones in KP by lia; exact KP). cbn [andb].
      zstep. ck3. sl. zs.
      zstep. if_cases KW; zify_cond KW.
      * replace (ds_wrap Y mod 2^32 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E0; apply KW; first [apply (proj2 (Z_slowA_fbC.sx32_zero_iff _)); exact E0 | lazymatch type of KW with ?T => fail 2 "KWTYPE" T end]).
        apply evt_done. do 27 eexists. reflexivity.
      * replace (ds_wrap Y mod 2^32 =? 0) with true by (symmetry; apply Z.eqb_eq; first [apply (proj1 (Z_slowA_fbC.sx32_zero_iff _)); exact KW | lazymatch type of KW with ?T => fail 2 "KWTYPE" T end]).
        zstep. zstep. zstep. apply evt_done. do 27 eexists. reflexivity.
  - replace (cs_avail_out (ds_strm Y) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    zstep. zstep. apply evt_done. do 27 eexists. reflexivity.
Qed.
End FC1.
