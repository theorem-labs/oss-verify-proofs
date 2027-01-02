(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_allocate1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 220 of its 237 lines of code are new or changed and 593 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzIA/IR14_WW.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_dkit ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Kit IA_Init14S.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require IR14_W1 IR14_W2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | ia_solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation shz E := (Z_to_bv 64 (Z.shiftr E 3 + SHB)).

Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.
Local Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Local Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
Local Ltac zl := zstep; rewrite ?sx32_wz, ?zx32_wz, ?bv_swrap32_id by lia.
Local Ltac ir_br_norm := unfold bv_eqb, bv_ltu, bv_lts, bv_leu; rewrite ?unsigned_lit by lia.
Local Ltac ir_br_false := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  replace c with false; [cbv iota| symmetry; ir_br_norm; solve_cond_rec] end.
(** the mode checks at a symbolic mode *)
Local Ltac ir_mode_md md := zstep; try (rewrite (sx32_wz md) by lia).
Local Ltac ir_mode_sub_md md := try (rewrite (IR14_W1.ir14w1_swrap32_sub md 16180 _ eq_refl) by lia).

(** 1.4's inflate state's 168 bytes of scalars, every field its own cell and its own parameter ([ia14_scal]'s
    layout: strm 0, mode 8, last 12, wrap 16, reqwrap 20, havedict 24, flags 28, dmax 32, pad 36; check 40, total 48,
    head 56; reqbits 64, wbits 68, wsize 72, whave 76, wnext 80, pad 84; window 88, hold 96; bits 104, length 108,
    offset 112, extra 116; lencode 120, distcode 128; lenbits .. have 136 .. 156; next 160) *)
Definition ia14_scalW (strm : word) (md : Z) (vlast : word) (wrap reqwrap : Z) (vhd vfl vdm vp36 vchk vtot vhead : word)
    (reqbits wbits : Z)
    (vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext : word) : list cell :=
  [C8 strm; C4 (wz md); C4 vlast; C4 (wz wrap); C4 (wz reqwrap); C4 vhd; C4 vfl; C4 vdm; C4 vp36;
   C8 vchk; C8 vtot; C8 vhead;
   C4 (wz reqbits); C4 (wz wbits); C4 vws; C4 vwh; C4 vwn; C4 vp84;
   C8 vwin; C8 vhold;
   C4 vbits; C4 vlen; C4 voff; C4 vext;
   C8 vlc; C8 vdc;
   C4 v136; C4 v140; C4 v144; C4 v148; C4 v152; C4 v156;
   C8 vnext].

Lemma ia14_scalW_size : forall v md l w rw hd fl dm p36 chk tot head rb wb ws wh wn p84 win hold bits len off ext lc dc
    a b c d e f nx,
  Z.of_nat (cells_size (ia14_scalW v md l w rw hd fl dm p36 chk tot head rb wb ws wh wn p84 win hold bits len off ext lc dc
                          a b c d e f nx)) = 168.
Proof. intros. reflexivity. Qed.

(** the stream before a standalone inflateReset: IA_Init14S's [ia14_strm2] with msg [msgp]; and at the memset call:
    [ir14_strm3] with msg [msgp] *)
Definition ir14_strm2W (ni ai ti no ao to : Z) (p1 p2 : list byte) (msgp A : Z) (jrest : list byte) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz msgp); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); CB 24 jrest].
Definition ir14_strm3W (ni ai no ao to : Z) (p1 p2 : list byte) (msgp A : Z) (j20 : list byte) : list cell :=
  zs_pub ni ai 0 no ao to p1 p2 ++ [C8 (wz msgp); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
                                    C4 (wz 0); CB 20 j20].

Section StmtsW.
Variable RT : rt_sig.

(** (4W) inflateReset's entry to its __asan_memset(strm + 40, 0, 16)'s entry, from any state *)
Definition ir14_w1WS : Prop :=
  forall (spr lo S Sg ng A md msgp : Z) (gp tp : word) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jrest : list byte)
    (Σ : rts RT) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
     v152 v156 vnext : word)
    F fc (m : mem),
  16180 <= md <= 16211 ->
  lo + 144 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  stk asegs m lo spr -> client_consts m -> mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (ir14_strm2W ni ai ti no ao to p1 p2 msgp A jrest) ->
  rw_cells asegs m A (ia14_scalW (wz S) md vlast 6 6 vhd vfl vdm vp36 vchk vtot vhead 15 15 vws vwh vwn vp84 vwin vhold
                        vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext) ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte) (j20 : list byte) (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 : word),
      ms = MS (mkR (wz IA14_IRESET_RA_MEMSET) (wz (spr - 144)) gp tp y1 y2 y3 (wz A) (wz (A + 8))
                   (wz (S + 40)) (wz 0) (wz 16) y4 y5 y6 y7 y8
                   (wz (A + 16)) (shz (A + 8)) (wz S) s5 (wz SHB) (shz (S + 64)) (shz (S + 72)) (shz (S + 56))
                   (shz (A + 68)) (wz A) y9 y10 y11 y12)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch [(spr - 144, spr); (S, S + 112); (A, A + 168)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ stk asegs m1 lo (spr - 144)
      /\ rw_cells asegs m1 (spr - 144) (ir14_saved j s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (ir14_strm3W ni ai no ao to p1 p2 msgp A j20)
      /\ rw_cells asegs m1 A (ia14_scalW (wz S) md vlast 6 6 vhd vfl vdm vp36 vchk (wz 0) vhead 15 15 (wz 0) (wz 0) (wz 0)
                                vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext))
    (MS (mkR ra (wz spr) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz IA14_IRESET) fc None m (seg_rom asegs)).

(** (5W) that memset's return to inflateReset's return, from any state: the reset's stores; the fields it does not
    store (pad 36, check, total, the window fields, length / offset / extra, lenbits .. have) keep their words *)
Definition ir14_w2WS : Prop :=
  forall (spr lo S Sg ng A md : Z) (gp tp : word) (ni ai no ao : Z) (p1 p2 j20 : list byte)
    (Σ : rts RT) (x1 t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 s5 t3 t4 t5 t6 : word)
    (j : list byte) (c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra : word) (vsane vback vwas : word) (padT : list byte)
    (vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
     v152 v156 vnext : word)
    F fc (m : mem),
  lo + 144 <= spr -> 0x7fff7f800000 <= lo -> spr + 16 <= 2^47 ->
  0 < S -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) -> S + 112 <= lo -> Sg <= S -> S + 112 <= Sg + ng ->
  ia14_blk lo S A ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  In (Sg, ng) (rt_live RT Σ) -> In (A, 7176) (rt_live RT Σ) ->
  stk asegs m lo (spr - 144) -> rw_cells asegs m (spr - 144) (ir14_saved j c11 c10 c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 cra) ->
  rw_cells asegs m S (ir14_strm3 ni ai no ao 0 p1 p2 A j20) ->
  rw_cells asegs m A (ia14_scalW (wz S) md vlast 6 6 vhd vfl vdm vp36 vchk vtot vhead 15 15 vws vwh vwn vp84 vwin vhold
                        vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext) ->
  rw_cells asegs m (A + 7160) (ia_tail14 vsane vback vwas padT) ->
  evt asegs (fun ms => exists m' : mem,
      ia_ret_fc cra (wz spr) gp tp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (wz 0) fc m' ms
      /\ munch [(spr - 144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' /\ wmono asegs m m'
      /\ mem_inv asegs m' /\ stk asegs m' lo spr
      /\ rw_cells asegs m' S (ir14_strm4 ni ai no ao p1 p2 A j20)
      /\ rw_cells asegs m' A (ia14_scalW (wz S) 16180 (wz 0) 6 6 (wz 0) (wz (-1)) (wz 32768) vp36 vchk vtot (wz 0) 15 15
                                vws vwh vwn vp84 vwin (wz 0) (wz 0) vlen voff vext (wz (A + 1384)) (wz (A + 1384))
                                v136 v140 v144 v148 v152 v156 (wz (A + 1384)))
      /\ rw_cells asegs m' (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT))
    (MS (mkR x1 (wz (spr - 144)) gp tp t0 t1 t2 (wz A) (wz (A + 8)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (A + 16)) (shz (A + 8)) (wz S) s5 (wz SHB) (shz (S + 64)) (shz (S + 72)) (shz (S + 56))
             (shz (A + 68)) (wz A) t3 t4 t5 t6)
        F (wz IA14_IRESET_RA_MEMSET) fc None m (seg_rom asegs)).

End StmtsW.

Section IRWW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ir14_w1W : ir14_w1WS RT.
Proof using AF.
  unfold ir14_w1WS. intros until m.
  intros MD LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK STK CC MI HA LOW ING INA CELLS GA.
  unfold IA14_IRESET, IA14_IRESET_RA_MEMSET, e_asan_memset, ir14_saved in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 144) with (spr + -144) by lia.
  pose proof STK as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (spr + -144)) = spr + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -144, spr); (S, S + 112); (A, A + 168)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(spr + -144, spr); (S, S + 112); (A, A + 168)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  (* the stream's last 24 bytes cut at data_type (4) and the 20 after it *)
  apply (rw_cells_split_CB asegs m S
           (zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz msgp); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)])
           24 jrest [] [4; 20]%nat) in CELLS; [| reflexivity].
  unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [mk_CB_cells app] in CELLS.
  unfold ia14_scalW in GA.
  carve_frame 144%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 144 _ [] [40; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* add sp,sp,-144; the 13 saves *)
  zstep. do 13 zstep.
  (* li a2,-2; beqz a0 *)
  zstep. zstep; try brF.
  (* auipc; ld a1 (the shadow-offset GOT cell); ld s6 *)
  zstep. zstep. clear G1. zstep.
  (* inflateStateCheck: zalloc, zfree, state, state->strm, mode *)
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_md md. zstep. zstep. zstep. ir_mode_sub_md md. zstep. zstep. ir_br_false.
  (* inflateReset2(strm, state->wbits): wbits (68) = reqbits (64), so no window free *)
  zstep. sl. zstep.
  zstep. ck3. sl.
  zstep. ck3. zl. sl. zl. zstep; try brT.
  (* wrap := reqwrap *)
  zstep. ck3. sl.
  zstep. ck3. zl. sl. zs.
  (* wsize, whave, wnext := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* inflateResetKeep: inflateStateCheck again *)
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  zstep. sl. zstep. zstep; try brF.
  ck3. sl. zstep. zstep; try brF.
  zstep. ck3. sl.
  ir_mode_md md. zstep. ir_mode_sub_md md. zstep. zstep. ir_br_false.
  (* total := 0; total_in := 0; data_type := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* add s2,s0,16; li a2,16; li a1,0; jal __asan_memset *)
  zstep. zstep. zstep. zstep.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. split; [exact FR|].
  split; [unfold ir14_strm3W, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS| unfold ia14_scalW; exact GA].
Qed.

Lemma ir14_w2W : ir14_w2WS RT.
Proof using AF.
  unfold ir14_w2WS. intros until m.
  intros LO LOS SPH RS1 RS2 RS3 RS4 RG1 RG2 BLK MI HA LOW ING INA ST FR CELLS GA TL.
  unfold IA14_IRESET_RA_MEMSET, ir14_saved in *.
  unfold ZA_SEGTOP in RS3. destruct BLK as (A0 & A8 & ALO & SA).
  replace (spr - 144) with (spr + -144) in * by lia.
  pose proof ST as (STa & STb & _).
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range A ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU : bv_unsigned (wz spr) = spr) by (apply unsigned_lit; lia).
  assert (EU144 : bv_unsigned (wz (spr + -144)) = spr + -144) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz S) = S) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(spr + -144, spr); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] m m' ->
                          wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  apply (IR14_W2.ir14_tail_cut asegs m S
           (zs_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0)]))
    in CELLS.
  unfold zs_pub, ZA_ZCALLOC, ZA_ZCFREE in CELLS. cbn [app] in CELLS.
  unfold ia14_scalW in GA. unfold ia_tail14 in TL.
  zhide.
  (* wrap (6) non-zero: adler := wrap & 1 *)
  ck3. sl. zl. zstep; try brF.
  zstep. ck3. sl. zstep. zs.
  (* mode := HEAD *)
  zstep. sl. zstep. zstep. zstep. zs.
  (* last := 0 *)
  ck3. sl. zs.
  (* havedict := 0 *)
  zstep. ck3. sl. zs.
  (* flags := -1 *)
  zstep. ck3. sl. zstep. zstep. zs.
  (* dmax := 32768 *)
  ck3. sl. zstep. zstep. zs.
  (* head := NULL *)
  ck3. sl. zs.
  (* hold := 0, bits := 0 *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  (* next := codes; distcode := codes *)
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  (* lencode := codes *)
  zstep. ck3. sl. zstep. zstep. zstep. zs.
  (* sane := 1; back := -1 *)
  ck3. sl. zstep. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  (* mv a0,a2; the 13 restores; add sp,sp,144 *)
  zstep.
  do 13 lstep. lstep.
  release_frame FR ST spr.
  (* ret *)
  lstep.
  apply evt_done. eexists. split; [unfold ia_ret_fc; do 15 eexists; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [unfold ir14_strm4, gi_privG, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact CELLS|].
  split; [unfold ia14_scalW; exact GA| unfold ia_tail14; exact TL].
Qed.

End IRWW.
