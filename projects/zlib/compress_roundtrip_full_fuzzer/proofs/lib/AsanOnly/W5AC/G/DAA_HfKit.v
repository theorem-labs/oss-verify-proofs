(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/GzDAA/DAA_HfKit.v md5                                  *)
(* w5a-carry (            ): GzDAA/DAA_HfKit.v, source md5                                  *)
(** * GzDAA.DAA_HfKit: deflate_huff's walk invariant on gzio's ASan image (gzio P2a)

    [HINVA]: tier 1's [A.Zg_fastA_kit.FINVA] over deflate_huff's 288-byte frame ([DAA_HfDefs.FRMH]), with the
    junk slot at sp+128 as an argument; [HKA] / [HKAret] are its continuations at a site with the loop-head
    registers ([hufRA]) and at the epilogue.  [HINVA_walk] / [HINVA_call] carry it across a silent stretch and
    across a call, [WINVH] is the walk-side form. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.DAA_HfDefs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** a frame slot between C8 and junk *)
Lemma hC8_to_CB8 : forall (m : mem) A pre (w : word) post,
  rw_cells asegs m A (pre ++ C8 w :: post) -> rw_cells asegs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recastG asegs m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [reflexivity| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.

Lemma hCB8_to_C8 : forall (m : mem) A pre (w : word) post,
  rw_cells asegs m A (pre ++ CB 8 (le8 w) :: post) -> rw_cells asegs m A (pre ++ C8 w :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recastG asegs m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [first [exact I | reflexivity | constructor]| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.

Section KIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRH (j0 j128 : list byte) : list cell := FRMH L flush j0 j128 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition FRH2 (j0 j128 j176 : list byte) : list cell := FRMH2 L flush j0 j128 j176 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition HINVA (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j128 : list byte) : Prop :=
  za_same RT Σ0 Σc k /\ denvAG RT Σc m L wsG hsG lbG (sp_ + -288) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -288) (FRH j0 j128)
  /\ DSTAGs haG asegs m L X wsG hsG lbG /\ rw_cells asegs m (dl_S L) (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

(** the same at the exits, where the slot at sp+176 may hold junk too *)
Definition HINVA2 (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j128 j176 : list byte) : Prop :=
  za_same RT Σ0 Σc k /\ denvAG RT Σc m L wsG hsG lbG (sp_ + -288) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m /\ wmono asegs me m
  /\ rw_cells asegs m (sp_ + -288) (FRH2 j0 j128 j176)
  /\ DSTAGs haG asegs m L X wsG hsG lbG /\ rw_cells asegs m (dl_S L) (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din asegs m L inp.

Lemma HINVA_HINVA2 : forall Σc k X m zp1 zp2 zp3 zresv j0 j128,
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 -> HINVA2 Σc k X m zp1 zp2 zp3 zresv j0 j128 (le8 (wz (dl_As L + 5904))).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  repeat (split; [eassumption|]). split; [| repeat (split; [eassumption|]); exact DIN].
  unfold FRH, FRMH, hufA_slots, slowA_saved in FR. cbn [app] in FR.
  apply (hC8_to_CB8 m _ [_; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _; _]) in FR.
  unfold FRH2, FRMH2, hufA_slots2, slowA_saved. cbn [app]. exact FR.
Qed.

(** a site with the loop-head registers *)
Definition HKA (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j128 : list byte) (c : config),
    HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 ->
    ASTA RT Σc PMc (eq (MS (hufRA L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31) F (wz pc) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

(** the epilogue, the block state's code in a0 *)
Definition HKAret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j128 j176 : list byte) (c : config),
    HINVA2 Σc k X m zp1 zp2 zp3 zresv j0 j128 j176 ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -288)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz HA_EPI) fc None m (seg_rom asegs))) c ->
    realizes asegs c T.

Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma HINVA_wclient : forall Σc k X m zp1 zp2 zp3 zresv j0 j128,
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 -> wclient (slow_W L wsG hsG lbG rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (deg_live _ _ _ _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (deg_frame _ _ _ _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma HINVA_AM : forall Σc k X m zp1 zp2 zp3 zresv j0 j128,
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 -> forall m', munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono asegs m m' -> ART RT Σc m'.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM (HINVA_wclient _ _ _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma HINVA_walk : forall Σc k X X' m m' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 j128 j128',
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 ->
  munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (sp_ + -288) -> zsh asegs m' (dl_S L) 14 ->
  rw_cells asegs m' (sp_ + -288) (FRH j0 j128') -> DSTAGs haG asegs m' L X' wsG hsG lbG ->
  rw_cells asegs m' (dl_S L) (zs_call_cells haG L (ds_strm X') zq1 zq2 zq3 zqv) -> dout asegs m' L rest0 (ds_strm X') ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  HINVA Σc k X' m' zq1 zq2 zq3 zqv j0 j128'.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128'. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG.
  pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvAG_ret RT AF Σc Σc m m' L (sp_ + -288) lo 0 (slow_W L wsG hsG lbG rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (HINVA_AM _ _ _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
    - split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]].
    - intros a Ha Ho. apply MU. exact Ho.
    - intros x Hx. clear - GRw GRh GRl GRwa GRha GRla Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Iw). pose proof (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Ib). cbn
        [di_top haG] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - GRw GRh GRl GRwa GRha GRla Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split; [intros a Ha Ho; rewrite (MU a Ho); exact (PRES a Ha Ho)|].
  split; [exact (wmono_trans _ _ _ _ WMe WM)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT|]. split; [exact ROOM|].
  unfold din in *.
  apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0' _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - GRw GRh GRl GRwa GRha GRla SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold io_low in NI0'. unfold apart in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.

Lemma za_same_transH : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [lia| intros mo H; exact (B6 mo (A6 mo H))]. Qed.

Lemma HINVA_call : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 j128 (Wc : list (Z * Z)),
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 ->
  rt_after RT Σ' (sp_ + -288) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -288) Wc m m' ->
  (forall x, outside (slow_W L wsG hsG lbG rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -288 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DSTAGs haG asegs m' L X' wsG hsG lbG -> rw_cells asegs m' (dl_S L) (zs_call_cells haG L (ds_strm X') zq1 zq2 zq3 zqv)
    -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  HINVA Σ' (k + k') X' m' zq1 zq2 zq3 zqv j0 j128.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG.
  pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -288) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -288) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_transH _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvAG_ret RT AF Σc Σ' m m' L (sp_ + -288) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
    - intros x Hx. apply W1. clear - GRw GRh GRl GRwa GRha GRla Hx Z1 Z2 Z3 Z4 Z5 Z6 SEPzo SR LOS BS Blh. unfold slow_W. cbn [outside]. lia.
    - intros x Hx. apply W1. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. clear Hx.
      pose proof (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Iw). pose proof (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Ip).
      pose proof (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Ib). cbn
        [di_top haG] in Is, Iw, Ip, Ih, Ib, IMG, RS. unfold ZA_SEGTOP in *.
      clear - GRw GRh GRl GRwa GRha GRla Rx Is Iw Ip Ih Ib IMG RS LOS Blh. unfold slow_W. cbn [outside]. lia. }
  split.
  { intros a Ha Ho. rewrite (PRESc a); [exact (PRES a Ha Ho)| |].
    - rewrite EL, EF. apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) sp_); [exact Ha| auto| auto| lia].
    - apply W1. exact Ho. }
  split; [exact (wmono_trans _ _ _ _ WMe WM')|]. split.
  { apply (rw_cells_agree asegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRH, FRMH, hufA_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRH, FRMH, hufA_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split.
  { unfold dout. unfold dout in OUT.
    assert (E : outv rest0 (ds_strm X') = outv rest0 (ds_strm X)) by (unfold outv; rewrite EO; reflexivity). rewrite E.
    apply (u8arr_agree asegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W3; exact Hx]. }
  split; [rewrite EO; exact ROOM|].
  unfold din in *. apply (bytes_at_agree asegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _ _].
  unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - GRw GRh GRl GRwa GRha GRla Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

Definition WINVH (mb : mem) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) (j0 j128 : list byte) : Prop :=
  munch (slow_W L wsG hsG lbG rest0 lo sp_) mb m /\ wmono asegs mb m /\ mem_inv asegs m /\ stk asegs m lo (sp_ + -288) /\ zsh asegs m (dl_S L) 14
  /\ rw_cells asegs m (sp_ + -288) (FRH j0 j128) /\ DSTAGs haG asegs m L X wsG hsG lbG /\ rw_cells asegs m (dl_S L)
    (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout asegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINVH_refl : forall Σc k X m zp1 zp2 zp3 zresv j0 j128,
  HINVA Σc k X m zp1 zp2 zp3 zresv j0 j128 -> WINVH m X m zp1 zp2 zp3 zresv j0 j128.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact (deg_stk _ _ _ _ _ _ _ _ _ ENV)|].
  split; [exact (deg_zsh _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma HINVA_of_WINVH : forall Σc k X X' mb m zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv j0 j128 j128',
  HINVA Σc k X mb zp1 zp2 zp3 zresv j0 j128 -> WINVH mb X' m zq1 zq2 zq3 zqv j0 j128' -> HINVA Σc k X' m zq1 zq2 zq3 zqv j0 j128'.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until j128'. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (HINVA_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.
End KIT.
Arguments HINVA : clear implicits. Arguments HINVA {ALLOC}.
Arguments HINVA2 : clear implicits. Arguments HINVA2 {ALLOC}.
Arguments HKA : clear implicits. Arguments HKA {ALLOC}.
Arguments HKAret : clear implicits. Arguments HKAret {ALLOC}.
Arguments WINVH : clear implicits. Arguments WINVH {ALLOC}.
