(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfKit.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfKit.v from live:BOBGzDAB/DAB_HfKit.v, source md5                                  *)
(** * GzDAB.DAB_HfKit — deflate_huff's walk invariant on gzio's combined image B (port-design-2,           )

    [HINVB]: GzDAA.DAA_HfKit's HINVA at bosegs over deflate_huff's 208-byte frame ([DAB_HfDefs.FRMHB]; no junk slot:
    the prologue fills all 13 and nothing rewrites them).  [HKB] / [HKBret] are its continuations at a site with the
    loop-head registers ([hufRB]) and at the epilogue; [HINVB_walk] / [HINVB_call] / [HINVB_callO] carry it across a
    silent stretch and a call, [WINVHB] is the walk-side form, [HINVB_entry] makes it after the prologue. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
(*                    (          s1,             's finding): the dead `Require Import ...W5B.A.Zg_dresetGA.` is dropped
   (no name of it is used; no module alias names it), so the four B dreset texts leave the B cone, as at ASan 1.4 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDP.DP_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Cost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_Iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.DAB_HfDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** ** The walk invariant *)

Section KIT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).

Definition FRHB : list cell := FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

Definition HINVB (Σc : rts RT) (k : Z) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  za_same RT Σ0 Σc k /\ denvAG RT Σc m L wsG hsG lbG (sp_ + -208) lo
  /\ rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) sp_ (slow_W L wsG hsG lbG rest0 lo sp_) me m /\ wmono bosegs me m
  /\ rw_cells bosegs m (sp_ + -208) FRHB
  /\ DSTAGs haG bosegs m L X wsG hsG lbG /\ rw_cells bosegs m (dl_S L) (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3
    zresv)
  /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat /\ din bosegs m L inp.

(** a site with the loop-head registers *)
Definition HKB (T : TSet) (Σc : rts RT) (k : Z) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    HINVB Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (hufRB L sp_ gp (wz TP_A) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31)
                           F (wz pc) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

(** the epilogue        , the block state's code in a0 *)
Definition HKBret (T : TSet) (Σc : rts RT) (k : Z) (code : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    HINVB Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (mkR x1 (wz (sp_ + -208)) gp (wz TP_A) x5 x6 x7 x8 x9 (wz code) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz HB_EPI) fc None m (seg_rom bosegs))) c ->
    realizes bosegs c T.

Hypothesis LO : lo + ZB_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Lemma HINVB_wclient : forall Σc k X m zp1 zp2 zp3 zresv,
  HINVB Σc k X m zp1 zp2 zp3 zresv -> wclient (slow_W L wsG hsG lbG rest0 lo sp_) (rt_live RT Σc) (rt_frames RT Σc) lo.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros ((EL & EF & _ & _) & ENV & _). rewrite EL, EF.
  apply (slowA_wclient RT Σ0 L rest0 lo sp_).
  - intros c Hc. rewrite <- EL. exact (deg_live _ _ _ _ _ _ _ _ _ ENV c Hc).
  - rewrite <- EL, <- EF. exact (deg_frame _ _ _ _ _ _ _ _ _ ENV).
  - exact ONO.
  - pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV). unfold USTACK_TOP in *. lia.
Qed.

Lemma HINVB_AM : forall Σc k X m zp1 zp2 zp3 zresv,
  HINVB Σc k X m zp1 zp2 zp3 zresv -> forall m', munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> ART RT Σc m'.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros SI m' MU WM. pose proof SI as (_ & ENV & _).
  exact (ART_of_munch RT AF Σc m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM (HINVB_wclient _ _ _ _ _ _ _ _ SI)).
Qed.

Lemma HINVB_walk : forall Σc k X X' m m' zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  HINVB Σc k X m zp1 zp2 zp3 zresv ->
  munch (slow_W L wsG hsG lbG rest0 lo sp_) m m' -> wmono bosegs m m' -> mem_inv bosegs m' -> stk bosegs m' lo (sp_ + -208) -> zsh bosegs m' (dl_S L) 14 ->
  rw_cells bosegs m' (sp_ + -208) FRHB -> DSTAGs haG bosegs m' L X' wsG hsG lbG ->
  rw_cells bosegs m' (dl_S L) (zs_call_cells haG L (ds_strm X') zq1 zq2 zq3 zqv) -> dout bosegs m' L rest0 (ds_strm X')
    ->
  Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  HINVB Σc k X' m' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zqv. intros SI MU WM MI STK ZSH FR ST ZS OUT ROOM. pose proof SI as (SAME & ENV & PRES & WMe & _ & _ & _ & _ & _ & DIN).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  split; [exact SAME|]. split.
  { apply (denvAG_ret RT AF Σc Σc m m' L (sp_ + -208) lo 0 (slow_W L wsG hsG lbG rest0 lo sp_) ENV ltac:(lia)).
    - split; [exact (HINVB_AM _ _ _ _ _ _ _ _ SI m' MU WM)| split; [exact MI| split; [exact WM| exact STK]]].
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
  apply (bytes_at_agree bosegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  eapply agree_iv_munch; [exact MU| lia| lia|]. clear - GRw GRh GRl GRwa GRha GRla SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0'. unfold io_low in NI0'. unfold apart in *. unfold slow_W. cbn [disjoint_from]. lia.
Qed.

Lemma za_same_transHB : forall (Σ1 Σ2 Σ3 : rts RT) a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof. intros Σ1 Σ2 Σ3 a b (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [lia| intros mo H; exact (B6 mo (A6 mo H))]. Qed.

Lemma HINVB_call : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv(Wc : list (Z * Z)),
  HINVB Σc k X m zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -208) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) Wc m m' ->
  (forall x, outside (slow_W L wsG hsG lbG rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -208 <= x < sp_ -> outside Wc x) ->
  (forall x, dl_NO L <= x < dl_NO L + Z.of_nat (length rest0) -> outside Wc x) ->
  DSTAGs haG bosegs m' L X' wsG hsG lbG -> rw_cells bosegs m' (dl_S L) (zs_call_cells haG L (ds_strm X') zq1 zq2 zq3
    zqv) -> cs_out_rev (ds_strm X') = cs_out_rev (ds_strm X) ->
  HINVB Σ' (k + k') X' m' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until Wc. intros SI RA SAME' PRESc W1 W2 W3 ST ZS EO. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & OUT & ROOM & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_transHB _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvAG_ret RT AF Σc Σ' m m' L (sp_ + -208) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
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
  { apply (rw_cells_agree bosegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRHB, FRMHB, hufB_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRHB, FRMHB, hufB_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split.
  { unfold dout. unfold dout in OUT.
    assert (E : outv rest0 (ds_strm X') = outv rest0 (ds_strm X)) by (unfold outv; rewrite EO; reflexivity). rewrite E.
    apply (u8arr_agree bosegs m m' _ _ OUT). rewrite (outv_length rest0 (ds_strm X) (unbox _ ROOM)).
    destruct ONO as [E0|(p & kk & INp & P1 & P2)]; [rewrite E0; cbn; intros a Ha; lia|].
    apply AGc; [lia| lia|]. intros x Hx. split; [right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia]| apply W3; exact Hx]. }
  split; [rewrite EO; exact ROOM|].
  unfold din in *. apply (bytes_at_agree bosegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - GRw GRh GRl GRwa GRha GRla Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

(** a call that writes the output too (deflate): the callee's post gives the output view *)
Lemma HINVB_callO : forall Σc Σ' k k' X X' (m m' : mem) zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv(Wc : list (Z * Z)),
  HINVB Σc k X m zp1 zp2 zp3 zresv ->
  rt_after RT Σ' (sp_ + -208) lo m m' -> za_same RT Σc Σ' k' -> rt_pres_fp (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) Wc m m' ->
  (forall x, outside (slow_W L wsG hsG lbG rest0 lo sp_) x -> outside Wc x) -> (forall x, sp_ + -208 <= x < sp_ -> outside Wc x) ->
  DSTAGs haG bosegs m' L X' wsG hsG lbG -> rw_cells bosegs m' (dl_S L) (zs_call_cells haG L (ds_strm X') zq1 zq2 zq3
    zqv) ->
  dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  HINVB Σ' (k + k') X' m' zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until Wc. intros SI RA SAME' PRESc W1 W2 ST ZS OUT' ROOM'. pose proof SI as (SAME & ENV & PRES & WMe & FR & _ & _ & _ & _ & DIN).
  pose proof RA as (ART' & MI' & WM' & STK').
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0. pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as IMG. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as SEPzo. unfold sh_apart in SEPzo.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof SAME as (EL & EF & _ & _). pose proof (deg_top _ _ _ _ _ _ _ _ _ ENV) as TOP.
  assert (AGc : forall lo' hi', 0 <= lo' -> hi' <= 2^64 -> (forall x, lo' <= x < hi' -> aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) -> agree_iv lo' hi' m m').
  { intros lo' hi' H0 H1 HP. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -208) x /\ outside Wc x) m m'); [| exact H0| exact H1| exact HP].
    intros a [Ha Ho]. exact (PRESc a Ha Ho). }
  split; [exact (za_same_transHB _ _ _ _ _ SAME SAME')|]. split.
  { apply (denvAG_ret RT AF Σc Σ' m m' L (sp_ + -208) lo k' Wc ENV ltac:(lia) RA SAME' PRESc).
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
  { apply (rw_cells_agree bosegs m m' _ _ FR). apply AGc; [lia| |].
    - unfold FRHB, FRMHB, hufB_slots, slowA_saved. cbn [cells_size csize Nat.add app length]. lia.
    - intros x Hx. unfold FRHB, FRMHB, hufB_slots, slowA_saved in Hx. cbn [cells_size csize Nat.add app length] in Hx. split; [left; unfold USTACK_TOP in *; lia| apply W2; lia]. }
  split; [exact ST|]. split; [exact ZS|]. split; [exact OUT'|]. split; [exact ROOM'|].
  unfold din in *. apply (bytes_at_agree bosegs m m' _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  destruct INO as [E0|[(p & kk & INp & P1 & P2)|(K1 & K2 & _)]]; [rewrite E0; intros a Ha; unfold zlength in Ha; cbn in Ha; lia| |];
    (apply AGc; [lia| lia| intros x Hx; split; [| apply W1;
       clear - GRw GRh GRl GRwa GRha GRla Hx SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS NI0 Blh BS; unfold io_low in NI0; unfold slow_W; cbn [outside]; lia]]).
  - right; right; left; exists p, kk; split; [rewrite EL; exact INp| lia].
  - left. lia.
Qed.

Definition WINVHB (mb : mem) (X : deflate_state) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word) : Prop :=
  munch (slow_W L wsG hsG lbG rest0 lo sp_) mb m /\ wmono bosegs mb m /\ mem_inv bosegs m /\ stk bosegs m lo (sp_ + -208) /\ zsh bosegs m (dl_S L) 14
  /\ rw_cells bosegs m (sp_ + -208) FRHB /\ DSTAGs haG bosegs m L X wsG hsG lbG /\ rw_cells bosegs m (dl_S L)
    (zs_call_cells haG L (ds_strm X) zp1 zp2 zp3 zresv)
  /\ dout bosegs m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat.

Lemma WINVHB_refl : forall Σc k X m zp1 zp2 zp3 zresv,
  HINVB Σc k X m zp1 zp2 zp3 zresv -> WINVHB m X m zp1 zp2 zp3 zresv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zresv. intros (SAME & ENV & PRES & WMe & FR & ST & ZS & OUT & ROOM & DIN).
  split; [apply munch_refl|]. split; [apply wmono_refl|]. split; [exact (deg_mi _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact (deg_stk _ _ _ _ _ _ _ _ _ ENV)|].
  split; [exact (deg_zsh _ _ _ _ _ _ _ _ _ ENV)|]. split; [exact FR|]. split; [exact ST|]. split; [exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma HINVB_of_WINVHB : forall Σc k X X' mb m zp1 zp2 zp3 zresv zq1 zq2 zq3 zqv,
  HINVB Σc k X mb zp1 zp2 zp3 zresv -> WINVHB mb X' m zq1 zq2 zq3 zqv -> HINVB Σc k X' m zq1 zq2 zq3 zqv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until zqv. intros SI (MU & WM & MI & STK & ZSH & FR & ST & ZS & OUT & ROOM).
  exact (HINVB_walk _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI MU WM MI STK ZSH FR ST ZS OUT ROOM).
Qed.

(** after the prologue: the frame written, nothing else *)
Lemma HINVB_entry : forall (d : deflate_state) (m1 : mem),
  denvAG RT Σ0 me L wsG hsG lbG sp_ lo -> DREPAGs haG bosegs me L d wsG hsG lbG -> din bosegs me L inp -> dout bosegs me
    L rest0 (ds_strm d) ->
  Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat ->
  munch [(lo, sp_)] me m1 -> wmono bosegs me m1 -> mem_inv bosegs m1 -> stk bosegs m1 lo (sp_ + -208) ->
  rw_cells bosegs m1 (sp_ + -208) FRHB ->
  exists zp1 zp2 zp3 zresv, HINVB Σ0 0 d m1 zp1 zp2 zp3 zresv.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros d m1 ENV [ZS ST] DIN DOUT RMd MU1 WM1 MI1 STK1 FR1.
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP ALs SP0 LV FRM0 ZSH FRS LIBm].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as NO0.
  pose proof LO as LO'. unfold ZB_HR_STACK, RT_STACK in LO'.
  assert (ART1 : ART RT Σ0 m1).
  { apply (ART_of_munch RT AF Σ0 me m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS). exists zp1, zp2, zp3, zresv.
  split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|]. split.
  { constructor.
    - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - GRw GRh GRl GRwa GRha GRla AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
    - apply (zsh_munch bosegs _ me m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
    - exact FRS.
    - apply (LIB_A_of_munch me m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
  split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
  split; [exact WM1|]. split; [exact FR1|]. split.
  { apply (DSTAGs_agree haG bosegs me m1 L d ST). eapply (ag_blocksAGs_munch haG); [exact LAY| exact MU1| ..]; cbn
    [disjoint_from]; lia. }
  split.
  { pose proof (rw_cells_bound bosegs me _ _ ZS) as ZB. apply (rw_cells_agree bosegs me m1 _ _ ZS). revert ZB.
    unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  split; [| split; [exact RMd|]].
  { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
  unfold din in *. apply (bytes_at_agree bosegs me m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
  pose proof (dio_fullAG_of _ _ _ _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
  destruct IO' as [NI0 _ _ SEPio SEPis SEPiw SEPip SEPih SEPib SEPiS _ _ _ _ _ _ _]. pose proof NI0 as NI0'.
  try unfold apart in SEPio, SEPis, SEPiw, SEPip, SEPih, SEPib, SEPiS.
  eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia].
Qed.
End KIT.
Arguments HINVB : clear implicits. Arguments HINVB {ALLOC}.
Arguments HKB : clear implicits. Arguments HKB {ALLOC}.
Arguments HKBret : clear implicits. Arguments HKBret {ALLOC}.
Arguments WINVHB : clear implicits. Arguments WINVHB {ALLOC}.

(** the post "the continuation at this state", as in [DAA_HfTop] *)
Section KQS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable PMc : Model -> Prop.
Hypothesis MST : mat_stable PMc.

Definition KQHB (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> realizes bosegs c T.

Lemma KQHB_close : forall T Σc ms0 c, evt bosegs (KQHB T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> realizes bosegs c T.
Proof.
  intros T Σc ms0 c W Hc. to_cps RT AF W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.
End KQS.
