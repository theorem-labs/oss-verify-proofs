(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            a14 DAA_Kit 1.4: deflate frame 336 (1.3.1 352), spill 232 (1.3.1 248); source md5                                  *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_Kit.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_Kit.v, source md5                                  *)
(** * GzDAA.DAA_Kit: deflate()'s ASan walk invariant across a call whose post gives the state's [DST] only (gzio P2a)

    [dinvG_tcall]: tier 1's [A.Zg_defl_kitA.dinvG_call] for a callee that writes only its footprint [Wc] (outside
    the stream struct at [dl_S L] and the output) and leaves the stream fields of the deflate state as they were,
    as _tr_stored_block and __asan_memset do: the stream struct's cells and the output carry over by agreement. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section TCALL.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.

Lemma dinvG_tcall : forall Σ Σ' c cost X spc (m m' : mem) X' (Wc : list (Z * Z)),
  DI Σ c X spc m -> cells_size spc = 232%nat ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -336) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -336) Wc m m' ->
  (forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -336 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  (forall x, dl_S L <= x < dl_S L + 112 -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DSTAGs haG asegs m' L X' wsG hsG lbG -> ds_strm X' = ds_strm X ->
  DI Σ' (c + cost) X' spc m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until Wc. intros DI0 SZ RA ZS' PR' HWo HWf HWs HWn ST ES.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZS). pose proof ZS as (LVe & FRe & SPe & CRe).
  pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  pose proof ENV as [_ _ _ _ TOPe _ _ _ HOME _ _ _]. unfold USTACK_TOP in TOPe.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). cbn [di_top haG] in RS. unfold ZA_SEGTOP
    in RS.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 ->
             (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -336) x /\ outside Wc x) ->
             agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP.
    apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -336) x /\ outside Wc x) m m');
      [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PR' a Ha Ho). }
  apply (dinvG_call RT Σ0 L flush inp rest0 lo r me AF CTX Σ Σ' c cost X spc m m' X' Wc DI0 SZ RA ZS' PR' HWo HWf).
  - destruct DR as [ZSc _]. destruct ZSc as (zp1 & zp2 & zp3 & zresv & ZSc).
    split; [| exact ST]. exists zp1, zp2, zp3, zresv. rewrite ES. apply (rw_cells_agree asegs m m' _ _ ZSc). apply AGc; [lia| |].
    + unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length]. lia.
    + intros x Hx. unfold zs_call_cells, zs_priv_cells in Hx. cbn [cells_size csize Nat.add app length] in Hx.
      split; [home_ac| apply HWs; lia].
  - unfold dout in DOUT |- *. rewrite ES. apply (u8arr_agree asegs m m' _ _ DOUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
    destruct OUC as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite LVe; exact INp| lia]| apply HWn; exact Hx].
  - rewrite ES. exact ROOM.
Qed.
End TCALL.
