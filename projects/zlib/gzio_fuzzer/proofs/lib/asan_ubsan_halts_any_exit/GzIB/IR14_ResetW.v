(* SPDX-License-Identifier: MIT *)
(** * GzIB.IR14_ResetW: inflateReset on gzio_fuzzer's zlib 1.4 combined (both) image from ANY state, as one cps


    S4's inflateReset_proofW14 at the both image's code: GzIB/IR14_WW's general-state walk, to_cps'd. The both image's
    inflateReset calls no memset (the ASan image's clears total_out / msg with __asan_memset), so there is one walk and
    no runtime call: the statement is S4's without [memset_icontract], and the stream's post is the light form
    directly ([zs_pub] with both totals 0, then GiEnd's [gi_privG] with some [jdt] / [jrs]). gz_look's GZIP arm calls
    inflateReset on a state of any mode in inflateStateCheck's range, msg any; wrap = reqwrap = 6 and
    wbits = reqbits = 15 (the light state's), so the window is not freed. The frame is 144 bytes.
    NEW rel. Nothing here is assumed or admitted. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzI Require Import GiReset2 GiEnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzIB Require Import IA_Kit IA_Init14S IR14_WW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** S4's IA_Kit lemma, over the both image's [ia_ret_fc] *)
Lemma ir14b_ret_fc_ret_st : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms,
  ia_ret_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms ->
  ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms.
Proof. intros until ms. intros H. exact H. Qed.

Section StmtR.
Variable RT : rt_sig.

(** inflateReset(strm) on a state of any mode (wrap = reqwrap = 6, wbits = reqbits = 15), window and msg: the reset's
    fields, both totals 0, msg NULL, Z_OK; nothing else of the client's changes; the runtime state is the same. *)
Definition inflateReset_cpsW14 : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (S A Sg ng md msgp : Z) (ni ai ti no ao to : Z) (p1 p2 jrest padT : list byte)
         (vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
          v152 v156 vnext vsane vback vwas : word) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> a0 = wz S -> tp = wz TP_A ->
  rw_cells bsegs m S (ir14_strm2W ni ai ti no ao to p1 p2 msgp A jrest) ->
  rw_cells bsegs m A (ia14_scalW (wz S) md vlast 6 6 vhd vfl vdm vp36 vchk vtot vhead 15 15 vws vwh vwn vp84 vwin vhold
                        vbits vlen voff vext vlc vdc v136 v140 v144 v148 v152 v156 vnext) ->
  rw_cells bsegs m (A + 7160) (ia_tail14 vsane vback vwas padT) -> 16180 <= md <= 16211 ->
  In (A, 7176) (rt_live RT Σ) -> In (Sg, ng) (rt_live RT Σ) -> A mod 8 = 0 ->
  Sg <= S -> S + 112 <= Sg + ng -> S mod 8 = 0 -> (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) ->
  (S + 112 <= A \/ A + 7176 <= S) ->
  ART RT Σ m -> mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  lo + 144 + RT_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  cps bsegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc IA14_IRESET m)))
    (ASTA RT Σ PMc (fun ms => exists m', ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_OK) fc m' ms
       /\ rt_after_f RT Σ (bv_unsigned sp) lo m m' /\ wmono bsegs m m'
       /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) [(S, S + 112); (A, A + 7176)] m m'
       /\ (exists jdt jrs : list byte,
             rw_cells bsegs m' S (zs_pub ni ai 0 no ao 0 p1 p2 ++ gi_privG ZA_ZCALLOC ZA_ZCFREE A jdt jrs))
       /\ rw_cells bsegs m' A (ia14_scalW (wz S) 16180 (wz 0) 6 6 (wz 0) (wz (-1)) (wz 32768) vp36 vchk (wz 0) (wz 0) 15 15
                                 (wz 0) (wz 0) (wz 0) vp84 vwin (wz 0) (wz 0) vlen voff vext (wz (A + 1384)) (wz (A + 1384))
                                 v136 v140 v144 v148 v152 v156 (wz (A + 1384)))
       /\ rw_cells bsegs m' (A + 7160) (ia_tail14 (wz 1) (wz (-1)) vwas padT)
       (* the bytes the reset does not write and the cells above leave unnamed: the state's arrays *)
       /\ (forall a : word, A + 168 <= bv_unsigned a < A + 7160 -> m' a = m a))).
End StmtR.

Section IRESETW14.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem inflateReset_proofW14 : inflateReset_cpsW14 RT.
Proof.
  unfold inflateReset_cpsW14.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    S A Sg ng md msgp ni ai ti no ao to p1 p2 jrest padT
    vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144 v148
    v152 v156 vnext vsane vback vwas lo.
  intros FDO MST -> -> CELLS GA TL MD INA ING A8 G1 G2 S8 SEG SAx ART0 MI0 ST0 LOW LOR SPT SPA. intros T c Hc Hk.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (af_live_range RT AF Σ m A 7176 ART0 INA) as (A0 & AR & _).
  pose proof (af_live_range RT AF Σ m Sg ng ART0 ING) as (Sg0 & SgR & _).
  unfold RT_STACK, STACK_WIN, USTACK_TOP in *.
  assert (G_LO : lo + 144 <= sp_) by lia.
  assert (G_LOS : 0x7fff7f800000 <= lo) by lia.
  assert (G_SPH : sp_ + 16 <= 2^47) by lia.
  assert (RSx : 0 < S /\ S mod 8 = 0 /\ (S + 112 <= 0x10000 \/ ZA_SEGTOP <= S) /\ S + 112 <= lo) by lia.
  assert (RGx : Sg <= S /\ S + 112 <= Sg + ng) by lia.
  assert (RAx : 0 < A /\ A mod 8 = 0 /\ A + 7176 <= lo) by lia.
  assert (BLK : ia14_blk lo S A) by exact (conj (proj1 RAx) (conj (proj1 (proj2 RAx)) (conj (proj2 (proj2 RAx)) SAx))).

  (* inflateReset's entry to its return *)
  pose proof (ir14_w2W RT AF sp_ lo S Sg ng A md msgp gp (wz TP_A) ni ai ti no ao to p1 p2 jrest
                Σ ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                vsane vback vwas padT
                vlast vhd vfl vdm vp36 vchk vtot vhead vws vwh vwn vp84 vwin vhold vbits vlen voff vext vlc vdc v136 v140 v144
                v148 v152 v156 vnext F fc m MD G_LO G_LOS G_SPH (proj1 RSx) (proj1 (proj2 RSx)) (proj1 (proj2 (proj2 RSx)))
                (proj2 (proj2 (proj2 RSx))) (proj1 RGx) (proj2 RGx) BLK
                ST0 (af_client_consts RT AF Σ m ART0) MI0 ART0 LOW ING INA CELLS GA TL) as W.
  rewrite <- ESP in W.
  walk_cps W c Hc Σ MST. intros c1 Hc1.

  apply Hk.
  eapply ASTA_conseq; [exact Hc1|]. intros ms (m1 & RS1 & MU1 & WM1 & MI1 & ST1 & CELLS1 & GA1 & TL1).
  exists m1. split; [exact (ir14b_ret_fc_ret_st _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RS1)|].
  assert (WC1 : wclient [(sp_ - 144, sp_); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] (rt_live RT Σ) (rt_frames RT Σ) lo).
  { apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exists Sg, ng; split; [exact ING| lia]|].
    apply wclient_cons; [intros x Hx; right; right; left; exists A, 7176; split; [exact INA| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists A, 7176. split; [exact INA| lia]. }
  split; [split; [exact (ART_of_munch RT AF Σ m m1 _ lo ART0 LOW MU1 WM1 WC1)| split; [exact MI1| exact ST1]]|].
  split; [exact WM1|].
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (HoS & HoA & _).
    pose proof (aclient_low RT AF Σ m sp_ lo (bv_unsigned a) ART0 LOW Ha) as AL.
    apply MU1. cbn [outside]. repeat split; lia. }
  split; [exact CELLS1|].
  split; [exact GA1|]. split; [exact TL1|].
  intros a Ha.
  apply MU1. cbn [outside]. repeat split; lia.
Qed.
End IRESETW14.
