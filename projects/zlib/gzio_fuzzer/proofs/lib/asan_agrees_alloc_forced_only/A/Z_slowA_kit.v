(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 247 of its 264 lines of code are new or changed and 773 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_slowA_kit.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRMA (j16 j24 j32 j248 : word) : list cell := slowA_slots L flush j16 j24 j32 j248 ++ slowA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition SINVA (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (j16 j24 j32 j248 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  za_same RT Σ0 Σc k /\ denvA RT Σc m L (sp_ + -368) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -368) (FRMA j16 j24 j32 j248)
  /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

Definition SKA (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j16 j24 j32 j248 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) x6 x7 x10 x11 x12 x13 x14 x15 x19 x20 x21 x22 x24 x25 x27 x28) F (wz pc) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition SKAret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (j16 j24 j32 j248 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz SL_EPI) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Hypothesis LO : lo + ZA_SLOW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma SINVA_wclient : forall Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv -> wclient (slow_W L rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof using ONO SPH.
  intros until zresv. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (de_live _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (de_frame _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (de_top _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma SINVA_AM : forall Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv -> forall m', munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> ART RT Σc m'.
Proof using ONO SPH AF.
  intros until zresv. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM (SINVA_wclient _ _ _ _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma SINVA_walk : forall Σc k X X' m m' j16 j24 j32 j248 j16' j24' j32' j248' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -368) -> zsh asegs m' (dl_S L) 14 ->
  rw_cells asegs m' (sp_ + -368) (FRMA j16' j24' j32' j248') -> DST haI asegs m' L X' ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> dout asegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  SINVA Σc k X' m' j16' j24' j32' j248' zq1 zq2 zq3 zqv.
Proof using ONO IO BEL LAY SPH LOS AF.
  intros until zqv. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG.
  pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvA_ret RT AF Σc Σc m m' L (sp_ + -368) lo 0 (slow_W L rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (SINVA_AM _ _ _ _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
    - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity|]; lia]]].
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

Definition SH96 : word := wz (Z.shiftr (dl_As L + 96) 3).

Definition KHQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x10 x11 x12 x13 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 SH96 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 x12 x13 x14 x15
                              (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                              x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_HASHQ) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition SL_DEC2 : Z := 0x97778.
Definition KD2 (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x10 x11 x12 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 SH96 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 x12 (wz (ds_prev_length X)) x14 x15
                              (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                              x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_DEC2) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KLQ (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x10 x11 x12 x13 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 SH96 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 x12 x13 x14 x15
                              (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                              x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_LITQ) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KTL (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 SH96 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz SL_FILL_RA) (wz (sp_ + -368)) gp (wz TP_A) x5 x6 x7 (wz (Z.shiftr (dl_As L + 160) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz 0)
                                 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L + 180)) (wz (dl_As L + 168)) (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3))
                                 (wz (Z.shiftr (dl_As L + 128) 3)) (wz SHB) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 144) 3)) (wz (dl_As L + 184))
                                 (wz (Z.shiftr (dl_As L + 140) 3)) x28 x29 x30 x31) F (wz SL_TAIL) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KDI (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x10 x11 x14 x15 x24 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 SH96 zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (slowRA L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 172) 3)) (wz (Z.shiftr (dl_As L + 160) 3)) x10 x11 (wz (Z.shiftr (dl_As L + 160) 3 + SHB))
                              (wz (ds_prev_length X)) x14 x15
                              (wz (Z.shiftr (dl_As L + 128) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (Z.shiftr (dl_As L + 88) 3)) (wz (Z.shiftr (dl_As L + 144) 3))
                              x24 (wz (Z.shiftr (dl_As L + 140) 3)) (wz (Z.shiftr (dl_As L + 120) 3)) x28) F (wz SL_DIST) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Definition KLT (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x7 x8 x10 x11 x12 x13 x14 x15 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (j16 j24 j32 : word)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    SINVA Σc k X m j16 j24 j32 (wz (Z.shiftr (dl_As L) 3)) zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR (wz (dl_As L + 5888)) (wz (sp_ + -368)) gp (wz TP_A) (wz (dl_As L + 164)) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) x7 x8 (wz (dl_As L + 172))
                                 x10 x11 x12 x13 x14 x15 (wz (dl_As L + 176)) (wz (dl_As L + 160)) x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28
                                 (wz (dl_As L)) (wz (dl_As L + 96)) (wz (dl_As L + 5900))) F (wz SL_LTAIL) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Lemma za_same_trans : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof using sp_. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A5 & A4) (B1 & B2 & B3 & B5 & B4). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia]. Qed.

Lemma SINVA_call : forall Σc Σ' k k' X X' (m m' : mem) j16 j24 j32 j248 zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv (Wc : list (Z * Z)),
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -368) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -368 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DST haI asegs m' L X' -> rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  SINVA Σ' (k + k') X' m' j16 j24 j32 j248 zq1 zq2 zq3 zqv.
Proof using ONO INO IO BEL LAY SPH LOS AF.
  intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG.
  pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -368) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_trans _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -368) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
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
  { apply (rw_cells_agree asegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRMA, slowA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRMA, slowA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split.
  { unfold dout. unfold dout in OUT.
    assert (E : outv rest0 (ds_strm X') = outv rest0 (ds_strm X)) by (unfold outv; rewrite EO; reflexivity). rewrite E.
    apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W3; exact Hx]. }
  split; [rewrite EO; exact ROOM|].
  unfold din in *. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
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

Lemma SINVA_slots : forall Σc k X (m m' : mem) j16 j24 j32 j248 j16' j24' j32' j248' zp1 zp2 zp3 zresv (o1 o2 : Z),
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
  munch [(o1, o2)] m m' -> sp_ + -368 <= o1 -> o2 <= sp_ + -104 ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' (sp_ + -368) (FRMA j16' j24' j32' j248') ->
  SINVA Σc k X m' j16' j24' j32' j248' zp1 zp2 zp3 zresv.
Proof using ONO IO BEL LAY SPH LOS LO AF.
  intros until o2. intros SI MUf O1 O2 MU WM MI FR. pose proof SI as (SAME & ENV & PRES & WMe & _ & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof LO as LO'. unfold ZA_SLOW_STACK, RT_STACK in LO'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  apply (SINVA_walk Σc k X X m m' j16 j24 j32 j248 j16' j24' j32' j248' zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv SI MU WM MI).
  - apply (stk_transport_disjoint asegs _ m m' lo (sp_ + -368) (de_stk _ _ _ _ _ _ ENV) MUf WM). cbn [disjoint_from]. lia.
  - apply (zsh_munch asegs _ m m' (dl_S L) 14 (de_zsh _ _ _ _ _ _ ENV) MUf). cbn [disjoint_from]. lia.
  - exact FR.
  - apply (DST_agree haI asegs m m' L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia.
  - apply (rw_cells_transport asegs _ m m' _ _ ZS MUf WM). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia.
  - unfold dout in *. apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
  - exact ROOM.
Qed.

Lemma SINVA_stchunk : forall Σc k X X' (m m' : mem) j16 j24 j32 j248 zp1 zp2 zp3 zresv (o1 o2 : Z),
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv ->
  munch [(o1, o2)] m m' -> dl_As L <= o1 -> o2 <= dl_As L + 5968 ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> DST haI asegs m' L X' -> ds_strm X' = ds_strm X ->
  SINVA Σc k X' m' j16 j24 j32 j248 zp1 zp2 zp3 zresv.
Proof using ONO AL IO BEL LAY SPH LOS LO AF.
  intros until o2. intros SI MUf O1 O2 MU WM MI ST' ES. pose proof SI as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof LO as LO'. unfold ZA_SLOW_STACK, RT_STACK in LO'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof (la_zs _ _ LAY) as Z1. unfold sh_apart in Z1.
  pose proof (la_Ss _ _ LAY) as SEP1. unfold apart in SEP1.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. unfold apart in SEPos.
  apply (SINVA_walk Σc k X X' m m' j16 j24 j32 j248 j16 j24 j32 j248 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv SI MU WM MI).
  - apply (stk_transport_disjoint asegs _ m m' lo (sp_ + -368) (de_stk _ _ _ _ _ _ ENV) MUf WM). cbn [disjoint_from]. lia.
  - apply (zsh_munch asegs _ m m' (dl_S L) 14 (de_zsh _ _ _ _ _ _ ENV) MUf). cbn [disjoint_from]. lia.
  - apply (rw_cells_transport asegs _ m m' _ _ FR MUf WM). unfold FRMA, slowA_slots, slowA_saved. cbn [disjoint_from cells_size csize Nat.add app length]. lia.
  - exact ST'.
  - rewrite ES. apply (rw_cells_transport asegs _ m m' _ _ ZS MUf WM). unfold zs_call_cells, zs_priv_cells. cbn [disjoint_from cells_size csize Nat.add app length]. lia.
  - rewrite ES. unfold dout in *. apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia].
  - rewrite ES. exact ROOM.
Qed.

Definition WINV (mb : mem) (X : deflate_state) (m : mem) (j16 j24 j32 j248 : word) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  munch (slow_W L rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -368) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -368) (FRMA j16 j24 j32 j248) /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINV_refl : forall Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv,
  SINVA Σc k X m j16 j24 j32 j248 zp1 zp2 zp3 zresv -> WINV m X m j16 j24 j32 j248 zp1 zp2 zp3 zresv.
Proof using.
  intros until zresv. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (de_mi _ _ _ _ _ _ ENV)|]. split; [exact (de_stk _ _ _ _ _ _ ENV)|].
  split; [exact (de_zsh _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma SINVA_of_WINV : forall Σc k X X' mb m j16 j24 j32 j248 j16' j24' j32' j248' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  SINVA Σc k X mb j16 j24 j32 j248 zp1 zp2 zp3 zresv -> WINV mb X' m j16' j24' j32' j248' zq1 zq2 zq3 zqv -> SINVA Σc k X' m j16' j24' j32' j248' zq1 zq2 zq3 zqv.
Proof using ONO IO BEL LAY SPH LOS AF.
  intros until zqv. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (SINVA_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.
End KIT.
