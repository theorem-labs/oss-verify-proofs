(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Zg_defl_finG — deflate()'s finish (the zlib trailer) at every deflateInit2 geometry: live
    W5R.P.Zg_defl_fin (md5                                 ) drafted by                           (            
              ), then by hand: pending bound 4 * LB and lit_bufsize LB in the trailer arm (as fin_path3G states
    them), [defl_put4G], [flush_pending_specG] (DREPG + dszG premises and post).  NEW; live Zg_defl_fin unchanged. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_defl_fin.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 07762d3f48a3ae545a6d0dc9b73346a2 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_put4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_armsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpendG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_put4G.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FING.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmtG.

Lemma defl_fingG : forall (Q : machine_state -> Prop) (X : deflate_state),
  (flush = 0 \/ flush = 4 \/ flush = 5) -> - 2 <= ds_wrap X <= 2 -> ds_wrap X <> 2 ->
  (flush = 4 -> 0 < ds_wrap X ->
   0 <= ds_pending X /\ ds_pending X + 4 <= 4 * LB /\ 0 <= cs_adler (ds_strm X) < 2^64 /\ ds_lit_bufsize X = LB
   /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ fp_ok (put_adler X)
   /\ ds_wrap (flush_pending (put_adler X)) = ds_wrap X /\ 0 <= ds_pending (flush_pending (put_adler X)) < 2^64
   /\ Box (length (cs_out_rev (ds_strm (flush_pending (put_adler X)))) <= length rest0)%nat) ->
  (flush <> 4 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) X) ->
  (flush = 4 -> ds_wrap X <= 0 -> DKEG L WS HS LB rest0 lo r F fc me Q (wz 1) X) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) = 0 ->
   DKEG L WS HS LB rest0 lo r F fc me Q (wz 1) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  (flush = 4 -> 0 < ds_wrap X -> ds_pending (flush_pending (put_adler X)) <> 0 ->
   DKEG L WS HS LB rest0 lo r F fc me Q (wz 0) (set_wrap (flush_pending (put_adler X)) (- ds_wrap (flush_pending (put_adler X))))) ->
  DKG L WS HS LB flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xe4c)%Z) X.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX HTFB.
  intros Q X HFL RW W2 TRL KOK KEND KT1 KT0. unfold DKG. intros until m'. intros DI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  unfold deflR.
  zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  -
    assert (F4 : flush = 4) by lia. specialize (KEND F4). specialize (KT1 F4). specialize (KT0 F4). specialize (TRL F4). clear KOK.
    pose proof DI as DI0. destruct DI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI).
    destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1 GEO]. open_zs ZS. open_A GA.
    lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
    assert (HW : ds_wrap X = -2 \/ ds_wrap X = -1 \/ ds_wrap X = 0 \/ ds_wrap X = 1) by lia.
    zs.
    destruct HW as [EW|[EW|[EW|EW]]]; rewrite EW; zstep; closed_br.
    1,2,3: zs; zs; eapply (KEND ltac:(lia)); exact DI0.
    assert (WP : 0 < ds_wrap X) by lia. specialize (KT1 WP). specialize (KT0 WP). destruct (TRL WP) as (RP0 & RP4 & RAD & LBS & RAO & FPOK & EWR & RPF & ROOMF).
    clear KEND TRL.
    zs. zs. zstep. closed_br.
    clear GA ZS.
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
    eapply (defl_put4G L WS HS LB flush inp rest0 lo r F fc me CTX Q X (symaddr (Symbols.Plain.s_deflate + 0xf58)%Z)); [right; reflexivity| exact DI0| exact RP0| exact RP4| exact RAD|].
    intros z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z18 z19 z21 z22 z28 z29 z30 z31 mm (DR4 & SZ4 & DOUT4 & ROOM4 & FR4 & STK4 & MU4 & WM4 & MI4).
    change (wz ((symaddr (Symbols.Plain.s_deflate + 0xf58)%Z) + 112)) with (wz (symaddr (Symbols.Plain.s_deflate + 0xfc8)%Z)). unfold deflR. unfold defl_frame in FR4. unfold defl_WG in MU4.
    zs.
    call (flush_pending_specG HTFB L WS HS LB (put_adler X) rest0 (zlength inp) lo).
    1:{ exact DR4. } 1:{ exact SZ4. } 1:{ exact DOUT4. } 1:{ exact MI4. } 1:{ rewrite ESP. exact STK4. } 1:{ rewrite ESP. lia. }
    1:{ rewrite ESP. unfold dlay_belowG. lia. }
    1:{ exact IO. } 1:{ exact FPOK. }
    1:{ unfold put_adler, putShortMSB, put_byte. dsred. exact RAO. } 1:{ exact (unbox _ ROOMF). } 1:{ reflexivity. }
    name_mem mD.
    lazymatch goal with H : stk psegs mD _ _ |- _ => rename H into STKF end. rewrite ESP in STKF.
    lazymatch goal with H : DREPG mD L _ |- _ => rename H into DRF end.
    lazymatch goal with H : dszG (flush_pending _) _ _ _ |- _ => rename H into SZF end.
    lazymatch goal with H : dout mD L _ _ |- _ => rename H into DOF end.
    revert DRF SZF DOF EWR RPF ROOMF KT1 KT0. generalize (flush_pending (put_adler X)). intros s2 DRF SZF DOF EWR RPF ROOMF KT1 KT0.

    destruct DRF as [ZSF STF]. destruct STF as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENSF LAYF GEOF]. open_A GA.
    pose proof SZF as (SZFw & SZFh & SZFl). pose proof (geoG_ranges _ GEOF) as (RgwF & RghF & RglF).
    pose proof (munch_refl [(dl_As L, dl_As L + 212)] mD) as MUf. pose proof (wmono_refl psegs mD) as WMf.
    assert (RW2 : - 2^31 <= ds_wrap s2 < 2^31) by lia.
    zs. rewrite EWR, EW. zstep. closed_br. zs. zs. name_mem mE. zs.
    tr_groupsG MUf WMf.
    assert (DIE : DINVG L WS HS LB rest0 lo r me (set_wrap s2 (- ds_wrap s2)) mE).
    { split; [split|].
      - exact ZSF.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENSF | exact LAYF| exact GEOF].
      - split; [exact SZF|]. split; [dsred; apply (dout_munch _ mD mE L rest0 _ DOF ROOMF MUf WMf); cbn [disjoint_from]; slia|].
        split; [exact ROOMF|]. split; [exact FR4|]. split; [exact STKF|]. split; [exact MU4|]. split; [exact WM4| eassumption]. }
    destruct (Z.eq_dec (ds_pending s2) 0) as [P0|PN].
    + rewrite P0. zs. zs. eapply (KT1 P0). exact DIE.
    + zs. replace (ds_pending s2 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). change (Z.b2z false) with 0.
      zs. eapply (KT0 PN). exact DIE.
  - zs. zs. eapply (KOK ltac:(lia)). exact DI.
Qed.
End FING.
