(* SPDX-License-Identifier: MIT *)
(* the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzDAA/DAA_Kit.v, written because T4 (DAB_BdStored, DAB_BdFull2) needs it and no B text of it existed. *)
(** * GzDAB.DAB_Kit: deflate()'s walk invariant on gzio's both image across a call whose post gives the state's [DST]
    only, the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_halts_any_exit/GzDAA/DAA_Kit.v

    [dinvG_tcall]: G's [B.Zg_defl_kitA.dinvG_call] for a callee that writes only its footprint [Wc] (outside the
    stream struct at [dl_S L] and the output) and leaves the stream fields of the deflate state as they were, as
    _tr_stored_block and __asan_memset do: the stream struct's cells and the output carry over by agreement.  The
    frame is B's (256 bytes, its spill cells 152 bytes). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section TCALL.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma dinvG_tcall : forall Σ Σ' c cost X spc (m m' : mem) X' (Wc : list (Z * Z)),
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -256) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) Wc m m' ->
  (forall x, outside (deflA_W L rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  (forall x, dl_S L <= x < dl_S L + 112 -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DST haI bsegs m' L X' -> ds_strm X' = ds_strm X ->
  DI Σ' (c + cost) X' spc m'.
Proof using AF CTX.
  intros until Wc. intros DI0 SZ RA ZS' PR' HWo HWf HWs HWn ST ES.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof ENV as [_ _ _ _ TOPe _ _ _ HOME _ _ _]. unfold USTACK_TOP in TOPe.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 ->
             (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) ->
             agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP.
    apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) m m');
      [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PR' a Ha Ho). }
  apply (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c cost X spc m m' X' Wc DI0 SZ RA ZS' PR' HWo HWf).
  - destruct DR as [ZSc _]. destruct ZSc as (zp1 & zp2 & zp3 & zresv & ZSc).
    split; [| exact ST]. exists zp1, zp2, zp3, zresv. rewrite ES. apply (rw_cells_agree bsegs m m' _ _ ZSc). apply AGc; [lia| |].
    + unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
    + intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
      split; [home_ac| apply HWs; lia].
  - unfold dout in DOUT |- *. rewrite ES. apply (u8arr_agree bsegs m m' _ _ DOUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    pose proof (io_no _ _ _ _ _ _ IO) as NO0.
    destruct OUC as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite LVe; exact INp| lia]| apply HWn; exact Hx].
  - rewrite ES. exact ROOM.
Qed.
End TCALL.
