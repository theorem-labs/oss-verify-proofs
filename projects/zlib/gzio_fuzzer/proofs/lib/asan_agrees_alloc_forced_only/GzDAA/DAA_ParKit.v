(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (STACK_SPAN as the guaranteed stack span and the string-end bound below USTACK_TOP). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/D_open.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 270 of its 303 lines of code are new or changed and 757 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParKit.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_libiface L_libA Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Z_slowA_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit Zg_defl_ifaceA Zg_dresetGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel DAA_ParDefs DAA_ParStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** ** configuration_table's function cells *)

Lemma cfuncA_eqb : forall a b, (cfuncA a =? cfuncA b) = (cfunc_id a =? cfunc_id b).
Proof.
  intros a b. unfold cfuncA, cfunc_id, PA_STORED, PA_FAST, PA_SLOW.
  destruct (a =? 0); [| destruct (a <=? 3)]; (destruct (b =? 0); [| destruct (b <=? 3)]); reflexivity.
Qed.

Lemma cfuncA_range : forall l, 0 <= cfuncA l < 2^32.
Proof. intros l. unfold cfuncA, PA_STORED, PA_FAST, PA_SLOW. destruct (l =? 0); [| destruct (l <=? 3)]; lia. Qed.

Lemma cfgA_func : forall (m : mem) l, ro_cells asegs m PA_CFG LIBC_configuration_table -> 0 <= l <= 9 ->
  ro_cells asegs m (PA_CFG + l * 16 + 8) [C8 (wz (cfuncA l))].
Proof.
  intros m l T H. unfold PA_CFG in *. unfold cfuncA, PA_STORED, PA_FAST, PA_SLOW.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [Z.mul Z.add Pos.mul Pos.add Z.eqb Z.leb Pos.eqb Z.compare Pos.compare Pos.compare_cont].
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 4 LIBC_configuration_table) _ (skipn 5 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 9 LIBC_configuration_table) _ (skipn 10 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 14 LIBC_configuration_table) _ (skipn 15 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 19 LIBC_configuration_table) _ (skipn 20 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 24 LIBC_configuration_table) _ (skipn 25 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 29 LIBC_configuration_table) _ (skipn 30 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 34 LIBC_configuration_table) _ (skipn 35 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 39 LIBC_configuration_table) _ (skipn 40 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 44 LIBC_configuration_table) _ (skipn 45 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xc5dc0 _ (firstn 49 LIBC_configuration_table) _ (skipn 50 LIBC_configuration_table) T _); reflexivity.
Qed.

(** ** The walk invariant *)

Section KIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRP' (j0 : list byte) : list cell := FRP j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition PINVA (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) : Prop :=
  za_same RT Σ0 Σc k /\ denvA RT Σc m L (sp_ + -96) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -96) (FRP' j0)
  /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

(** the level test 0x8d3a8 *)
Definition PKLV (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) (c : config),
    PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
    ASTA RT Σc PMc (eq (MS (parR L sp_ gp (wz TP_A) s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31)
                           F (wz PA_LV) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(** the flush 0x8d414, s3 = the stream *)
Definition PKFL (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) (c : config),
    PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
    ASTA RT Σc PMc (eq (MS (parR L sp_ gp (wz TP_A) s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 (wz (dl_S L)) x23 x24 x25 x28 x29 x30 x31)
                           F (wz PA_FL) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

(** the epilogue 0x8d274, the code in a0 *)
Definition PKE (T : TSet) (Σc : rts RT) (k : Z) (rc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) (c : config),
    PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
    ASTA RT Σc PMc (eq (MS (parE sp_ gp (wz TP_A) s10 s11 rc x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31)
                           F (wz PA_EPI) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Hypothesis LO : lo + ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma PINVA_wclient : forall Σc k X m zp1 zp2 zp3 zresv j0,
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 -> wclient (slow_W L rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof.
  intros until j0. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (de_live _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (de_frame _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (de_top _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma PINVA_AM : forall Σc k X m zp1 zp2 zp3 zresv j0,
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 -> forall m', munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> ART RT Σc m'.
Proof.
  intros until j0. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (de_art _ _ _ _ _ _ ENV) (de_low _ _ _ _ _ _ ENV) MU WM (PINVA_wclient _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma PINVA_walk : forall Σc k X X' m m' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 j0',
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
  munch (slow_W L rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -96) -> zsh asegs m' (dl_S L) 14 ->
  rw_cells asegs m' (sp_ + -96) (FRP' j0') -> DST haI asegs m' L X' ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> dout asegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  PINVA Σc k X' m' zq1 zq2 zq3 zqv j0'.
Proof.
  intros until j0'. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvA_ret RT AF Σc Σc m m' L (sp_ + -96) lo 0 (slow_W L rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (PINVA_AM _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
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
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold io_low in NI0'. unfold apart in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.

Lemma za_same_transP : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia]. Qed.

Lemma PINVA_call : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 (Wc : list (Z * Z)),
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
  rt_after RT Σ' (sp_ + -96) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -96 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DST haI asegs m' L X' -> rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  PINVA Σ' (k + k') X' m' zq1 zq2 zq3 zqv j0.
Proof.
  intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_transP _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -96) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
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
    - unfold FRP', FRP. cbn [cells_size csize Nat.add]. lia.
    - intros x Hx. unfold FRP', FRP in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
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
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

(** a call that writes the output too (deflate): the callee's post gives the output view *)
Lemma PINVA_callO : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 (Wc : list (Z * Z)),
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 ->
  rt_after RT Σ' (sp_ + -96) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) Wc m m' ->
  (forall x, outside (slow_W L rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -96 <= x < sp_ -> outside Wc x) ->
  DST haI asegs m' L X' -> rw_cells asegs m' (dl_S L) (zs_call_cells haI L (ds_strm X') zq1 zq2 zq3 zqv) ->
  dout asegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  PINVA Σ' (k + k') X' m' zq1 zq2 zq3 zqv j0.
Proof.
  intros until Wc. intros SI RA SAME' PRESc W1 W2 ST ZS OUT' ROOM'. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & _ & _ & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_zs _ _ LAY) as Z1. pose proof (la_zw _ _ LAY) as Z2. pose proof (la_zp _ _ LAY) as Z3. pose proof (la_zh _ _ LAY) as Z4.
  pose proof (la_zb _ _ LAY) as Z5. pose proof (la_zS _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_img _ _ _ _ _ _ IO) as IMG. pose proof (io_zo _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (de_top _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_transP _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvA_ret RT AF Σc Σ' m m' L (sp_ + -96) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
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
    - unfold FRP', FRP. cbn [cells_size csize Nat.add]. lia.
    - intros x Hx. unfold FRP', FRP in Hx. cbn [cells_size csize Nat.add] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split; [exact OUT'|]. split; [exact ROOM'|].
  unfold din in *. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

Definition WINVP (mb : mem) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) : Prop :=
  munch (slow_W L rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -96) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -96) (FRP' j0) /\ DST haI asegs m L X /\ rw_cells asegs m (dl_S L) (zs_call_cells haI L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINVP_refl : forall Σc k X m zp1 zp2 zp3 zresv j0,
  PINVA Σc k X m zp1 zp2 zp3 zresv j0 -> WINVP m X m zp1 zp2 zp3 zresv j0.
Proof.
  intros until j0. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (de_mi _ _ _ _ _ _ ENV)|]. split; [exact (de_stk _ _ _ _ _ _ ENV)|].
  split; [exact (de_zsh _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma PINVA_of_WINVP : forall Σc k X X' mb m zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 j0',
  PINVA Σc k X mb zp1 zp2 zp3 zresv j0 -> WINVP mb X' m zq1 zq2 zq3 zqv j0' -> PINVA Σc k X' m zq1 zq2 zq3 zqv j0'.
Proof.
  intros until j0'. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (PINVA_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.

(** after the prologue: the frame written, nothing else *)
Lemma PINVA_entry : forall (d : deflate_state) (m1 : mem) (j0 : list byte),
  denvA RT Σ0 me L sp_ lo -> DREP haI asegs me L d -> din asegs me L inp -> dout asegs me L rest0 (ds_strm d) ->
  Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  munch [(lo, sp_)] me m1 -> wmono asegs me m1 -> mem_inv asegs m1 -> stk asegs m1 lo (sp_ + -96) ->
  rw_cells asegs m1 (sp_ + -96) (FRP' j0) ->
  exists zp1 zp2 zp3 zresv, PINVA Σ0 0 d m1 zp1 zp2 zp3 zresv j0.
Proof.
  intros d m1 j0 ENV [ZS ST] DIN DOUT RMd MU1 WM1 MI1 STK1 FR1.
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof LO as LO'. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in LO'.
  assert (ART1 : ART RT Σ0 m1).
  { apply (ART_of_munch RT AF Σ0 me m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv.
  split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]]]|]. split.
  { constructor.
    - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
    - apply (zsh_munch asegs _ me m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
    - exact FRS.
    - apply (LIB_A_of_munch me m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
  split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
  split; [exact WM1|]. split; [exact FR1|]. split.
  { apply (DST_agree haI asegs me m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
  split.
  { pose proof (rw_cells_bound asegs me _ _ ZS) as ZB. apply (rw_cells_agree asegs me m1 _ _ ZS). revert ZB.
    unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  split; [| split; [exact RMd|]].
  { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  unfold din in *. apply (bytes_at_agree asegs me m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia].
Qed.
End KIT.

(** the post "the continuation at this state", as in [DAA_HfTop] *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQP (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz asegs c T.

Lemma KQP_close : forall T Σc ms0 c, evt asegs (KQP T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz asegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.
