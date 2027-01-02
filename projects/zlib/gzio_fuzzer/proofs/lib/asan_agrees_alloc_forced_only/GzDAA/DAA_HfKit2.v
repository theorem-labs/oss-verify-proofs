(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 81 of its 99 lines of code are new or changed and 772 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_HfKit2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Iface DAA_HfDefs DAA_HfKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section KIT2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Variable jsp0 : list byte.   (* 1.4 deflate_huff never writes sp+0 *)
Local Notation FR2 := (FRH2 L flush ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 jsp0).
Local Notation HI2 := (HINVA2 RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0).

Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma HINVA2_wclient : forall Σc k X m zp1 zp2 zp3 zresv j128 j176,
  HI2 Σc k X m zp1 zp2 zp3 zresv j128 j176 -> wclient (slow_W L rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof.
  intros until j176. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (de_live _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (de_frame _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (de_top _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma HINVA2_AM : forall Σc k X m zp1 zp2 zp3 zresv j128 j176,
  HI2 Σc k X m zp1 zp2 zp3 zresv j128 j176 -> forall m', munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> ART RT Σc m'.
Proof.
  intros until j176. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM (HINVA2_wclient _ _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma HINVA2_walk : forall Σc k X X' m m' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j128 j176 j128' j176',
  HI2 Σc k X m zp1 zp2 zp3 zresv j128 j176 ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -288) -> zsh asegs m' (dl_S L) 14 ->
  rw_cells asegs m' (sp_ + -288) (FR2 j128' j176') -> DST haI asegs m' L X' ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> dout asegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  HI2 Σc k X' m' zq1 zq2 zq3 zqv j128' j176'.
Proof.
  intros until j176'. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG.
  pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvA_ret RT AF Σc Σc m m' L (sp_ + -288) lo 0 (slow_W L rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (HINVA2_AM _ _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
    - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]].
    - intros a Ha Ho. apply MU. exact Ho.
    - intros x Hx. clear - Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (la_s _ _ LAY) as (_ & _ & _ & Is). pose proof (la_w _ _ LAY) as (_ & _ & _ & Iw). pose proof (la_p _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (la_h _ _ LAY) as (_ & _ & _ & Ih). pose proof (la_b _ _ LAY) as (_ & _ & _ & Ib). cbn [di_top haI] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  split; [exact (wmono_trans _ _ _ _ WMe WM)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT|]. split; [exact ROOM|].
  unfold din in *.
  apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0' _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold io_low in NI0'. unfold apart in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.

Definition WINVH2 (mb : mem) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j128 j176 : list byte) : Prop :=
  munch (slow_W L rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -288) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -288) (FR2 j128 j176) /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINVH2_refl : forall Σc k X m zp1 zp2 zp3 zresv j128 j176,
  HI2 Σc k X m zp1 zp2 zp3 zresv j128 j176 -> WINVH2 m X m zp1 zp2 zp3 zresv j128 j176.
Proof.
  intros until j176. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (de_mi _ _ _ _ _ _ ENV)|]. split; [exact (de_stk _ _ _ _ _ _ ENV)|].
  split; [exact (de_zsh _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma HINVA2_of_WINVH2 : forall Σc k X X' mb m zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j128 j176 j128' j176',
  HI2 Σc k X mb zp1 zp2 zp3 zresv j128 j176 -> WINVH2 mb X' m zq1 zq2 zq3 zqv j128' j176' -> HI2 Σc k X' m zq1 zq2 zq3 zqv j128' j176'.
Proof.
  intros until j176'. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (HINVA2_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.
End KIT2.
