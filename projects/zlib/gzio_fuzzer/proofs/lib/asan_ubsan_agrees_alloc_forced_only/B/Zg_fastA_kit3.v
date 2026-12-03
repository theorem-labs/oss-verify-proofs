(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 73 of its 85 lines of code are new or changed and 778 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fastA_kit3.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_env Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_defl_iface Z_slowA_defs Zg_defl_iface2A Zg_fastA_defs Zg_fastA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Section KIT3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 : word) (me : mem).
Hypothesis LO : lo + ZA_FAST_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Local Notation FI := (FINVA RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 me).
Local Notation FRF := (FRF L flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).

Lemma FINVA_callo : forall Σc Σ' k k' X X' (m m' : mem) j32 j176 j192 zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv (Wc : list (Z * Z)),
  FI Σc k X m j32 j176 j192 zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -320) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -320 <= x < sp_ -> outside Wc x) ->
  DST haI bsegs m' L X' -> rw_cells bsegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) ->
  dout bsegs m' L rest0 (ds_strm X') -> (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  FI Σ' (k + k') X' m' j32 j176 j192 zq1 zq2 zq3 zqv.
Proof.
  intros until Wc. intros SINV RA SAME' PRESc W1 W2 ST ZS OUT' ROOM'. pose proof SINV as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG.
  pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -320) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (Zg_fastA_kit.za_same_trans RT sp_ _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -320) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
    - intros x Hx. apply W1. clear - Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. apply W1. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). pose proof (la_w _ _ LAY) as (_ & _ & _ & Iw). pose proof (la_p _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (la_h _ _ LAY) as (_ & _ & _ & Ih). pose proof (la_b _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split.
  { intros a Ha Ho. rewrite (PRESc a); [exact (PRES a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - apply W1. exact Ho. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|]. split.
  { apply (rw_cells_agree bsegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRF, FRMF, fastA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRF, FRMF, fastA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split; [exact OUT'|]. split; [constructor; exact ROOM'|].
  unfold din in *. apply (bytes_at_agree bsegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.
End KIT3.
