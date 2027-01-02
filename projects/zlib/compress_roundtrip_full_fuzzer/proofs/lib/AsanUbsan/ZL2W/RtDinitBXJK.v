(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtDinitBXJK.v from ZL2W/RtDinitAXJK.v, stage md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(** * ZL2W.RtDinitBXJK — the AX init twin's K bridge (g-residue,           ;           "init / end twins").  NEW.
    - part 1: W5A's [za_env] / [strm_ok] from envAXS r14 and the K link's ceiling, for any W5A zlib callee's bridge;
    - part 3: the K pre's stream cells in deflateInit2_cpsAR's form ([zinit_recastA]);
    - part 4: the decodings agree (arm_* = D3Geom's, eff_levelAR = zdefl_level), deflateInit2_'s post gives
      RtM0DRepB's [dsrA] against RT's reset ([dsrA_initA], RtM0DRepG.dsrG_init's twin), the version byte from the
      image ([rva_vby]), and the list facts the post's env needs;
    - part 5: [rta_dinit_AXJK], RtM2ZDefsJKB.rta_dinit_specJK at the AX instance (env envAX, link glk2, rep dsrA /
      dsownA, cost ZA_DINITAR_COST, need 5), from ZL2W/RtDinitJB.deflateInit2_JA by JM_mono, with the glue
      RtW5AGlueBX (frameAX_w5a, envAXS_w5a).  Named hypotheses: RtDinitJB's (AF RAZ RESETR MSET MALLC MR_mat MR_clV; V class since           ,          ; MSET since           ), AXF
      (live addresses distinct), the glue's (KCS KS KC K5 KSH,        confirms at RTBA), ART_fr_det, ART_live_place,
      live_ff_apart_AF (from AF,           ), [H_VER] (ART gives the version byte's shadow:         is not in W5A
      RT_iface's ACC_LITS, for        at RTBA), and the instance's stack budget [ZSTK]. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtShomeB
  AsanUbsan.ZL2W.RtM2ZDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.Zh_kit.
(* part 4 / 5 *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.Image ubsan_halts.Lib.Tac
  ubsan_halts.Lib.ZBridge Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtDinitJB
  AsanUbsan.ZL2W.RtM2ZDefsJKB AsanUbsan.ZL2W.GzCallJB AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtW5AGlueBX
  AsanUbsan.ZL2W.RtM0DRepB Core.ZL2W.RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5AR.A.ZG_drepG Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5AR.P.ZAr_dinit_model
  AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.A.ZAr_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.A.ZAr_envV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DRebaseTz Core.M0J.DM0InitAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryG
  Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D3Geom Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2.RtMSpecA Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.ZA_kit AsanUbsan.W5E.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_clx AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.L_libA AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtJMcpsPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. 
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section ZaEnvAX.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

Local Notation glX := (envAXS (St := St) addr rts (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live
  RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT) (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).

(** W5A's za_env at a K call: envAXS r14 (conjunct 32 gives sp <= rt_sp0 and sp + 16 <= USTACK_TOP), the link's
    ceiling (rt_ceil = USTACK_TOP), the call's stack budget and alignment, the held slot (one frame) *)
Lemma za_env_AX : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp : word) (lo : Z),
  glX Σ c s m O sp tp lo -> AsanUbsan.W5B.A.RT_iface.rt_ceil RT Σ = AsanUbsan.W5B.A.RT_iface.USTACK_TOP ->
  lo + W5B.A.Zlib_iface.ZA_STACK <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)] ->
  W5B.A.Zlib_iface.za_env RT Σ m sp lo.
Proof.
  intros Σ c s m O sp tp lo ENV CE LOS SPA FR.
  pose proof ENV as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_sp0_range RT AF Σ m ART0) as SP0R.
  unfold W5B.A.Zlib_iface.za_env. split; [exact ART0|]. split; [exact MI0|]. split; [exact STK0|].
  split; [unfold STACK_WIN_X, AsanUbsan.W5B.A.RT_iface.STACK_WIN in *; lia|]. split; [exact LOS|].
  split; [unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP in *; lia|]. split; [exact SPA|]. split; [lia|].
  split; [rewrite FR; cbn [length]; unfold W5B.A.Zlib_iface.ZA_FRAMES, AsanUbsan.W5B.A.RT_iface.FRAMES_MAX; lia|].
  rewrite CE. unfold AsanUbsan.W5B.A.RT_iface.USTACK_TOP, UTOP in *. lia.
Qed.

(** RtEnvAXFs's runtime fact, its frames half: two runtime states of one memory hand out the same fake frames *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  AsanUbsan.W5B.A.RT_iface.ART RT Σ' m -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = AsanUbsan.W5B.A.RT_iface.rt_frames
  RT Σ'.

(** the held slot is the call's one frame (the K pre's shome, at the JM ghost's runtime state) *)
Lemma held_frames_AX : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (A n : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  RtShomeB.shome (ffrAX (St := St)) (ffheldAX (St := St) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
    (AsanUbsan.W5B.A.RT_iface.rt_frames RT) rt_flag5) c s m A n ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(rcX_ff c, 5%nat)].
Proof.
  intros Σ c s m A n AR (FF & (EF & _) & (EF' & Σ0 & AR0 & FR0 & _) & _ & _). subst FF.
  rewrite (ART_fr_det Σ Σ0 m AR AR0). exact FR0.
Qed.

(** W5A's strm_ok for a stream at home in the held slot *)
Lemma strm_ok_AX : forall (Σ : rts) (c : rcX) (s : St) (m : mem) (S : Z),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  RtShomeB.shome (ffrAX (St := St)) (ffheldAX (St := St) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
    (AsanUbsan.W5B.A.RT_iface.rt_frames RT) rt_flag5) c s m S 112 ->
  S mod 8 = 0 -> acc psegs m S 112 ->
  W5B.A.Zlib_iface.strm_ok RT Σ m S.
Proof.
  intros Σ c s m S AR H S8 ACC. pose proof (held_frames_AX Σ c s m S 112 AR H) as FR.
  destruct H as (FF & (EF & _) & _ & L1 & L2). subst FF.
  unfold W5B.A.Zlib_iface.strm_ok, W5B.A.Zlib_iface.ZS_SIZEOF. split; [exact S8|]. split; [| exact ACC].
  exists (rcX_ff c), 5%nat. rewrite FR. split; [left; reflexivity|].
  unfold AsanUbsan.W5B.A.RT_iface.fs_size, rta_ff_size in *. change (Z.shiftl 64 (Z.of_nat 5)) with 2048. lia.
Qed.
End ZaEnvAX.

(** ** part 3: the K pre's stream cells as deflateInit2_cpsAR's (the plain twin:                       , with the
    harness's allocator words rt_zalloc / rt_zfree) *)
Lemma zinit_recastA : forall (m : mem) S j52 jdt jrs,
  rw_cells psegs m S (RtM2ZDefsB.zinit_cellsA j52 jdt jrs) ->
  exists ti no ao to p1 p2 jmsg jstate j24,
    rw_cells psegs m S (W5B.A.Zlib_iface.zs_pub 0 0 ti no ao to p1 p2
                        ++ [C8 jmsg; C8 jstate; C8 (Z_to_bv 64 rtb_zalloc_entry); C8 (Z_to_bv 64 rtb_zfree_entry);
                            C8 (Z_to_bv 64 0); CB 24 j24]).
Proof.
  intros m S j52 jdt jrs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf RtM2ZDefsB.zinit_cellsA] in WF.
  destruct WF as (_ & _ & L52 & _ & _ & _ & Ldt & _ & Lrs & _).
  destruct (W5B.A.Zh_kit.le8_of_bytes (firstn 8 (skipn 4 j52))) as (ti & _ & Eti); [rewrite length_firstn, length_skipn;
    lia|].
  destruct (W5B.A.Zh_kit.le8_of_bytes (firstn 8 (skipn 12 j52))) as (no & _ & Eno); [rewrite length_firstn,
    length_skipn; lia|].
  destruct (W5B.A.Zh_kit.le4_of_bytes (firstn 4 (skipn 20 j52))) as (ao & _ & Eao); [rewrite length_firstn,
    length_skipn; lia|].
  destruct (W5B.A.Zh_kit.le8_of_bytes (firstn 8 (skipn 28 j52))) as (to & _ & Eto); [rewrite length_firstn,
    length_skipn; lia|].
  destruct (W5B.A.Zh_kit.le8_of_bytes (firstn 8 (skipn 36 j52))) as (zm & _ & Em); [rewrite length_firstn, length_skipn;
    lia|].
  destruct (W5B.A.Zh_kit.le8_of_bytes (firstn 8 (skipn 44 j52))) as (zs & _ & Es); [rewrite length_firstn, length_skipn;
    lia|].
  exists ti, no, ao, to, (firstn 4 j52), (firstn 4 (skipn 24 j52)), (Z_to_bv 64 zm), (Z_to_bv 64 zs),
    (jdt ++ le8 (Z_to_bv 64 0) ++ jrs).
  eapply W5B.A.Zh_kit.rw_cells_recast; [exact H| |].
  - unfold W5B.A.Zlib_iface.zs_pub. cbn [app cells_wf cell_wf].
    pose proof (cbytes_length (C8 (Z_to_bv 64 0)) I) as L8. cbn [cbytes csize] in L8.
    rewrite !length_firstn, !length_skipn, !length_app. repeat split; lia.
  - unfold W5B.A.Zlib_iface.zs_pub, RtM2ZDefsB.zinit_cellsA, RtM2ZDefsB.RZA_ZALLOC, RtM2ZDefsB.RZA_ZFREE. cbn [app
    cells_bytes cbytes].
    rewrite Eti, Eno, Eao, Eto, Em, Es, !app_nil_r.
    do 52 (destruct j52 as [|? j52]; [cbn in L52; lia|]). destruct j52; [|cbn in L52; lia].
    reflexivity.
Qed.

(** ** part 4: the decodings agree; deflateInit2_'s post gives dsrA against RT's reset *)
Lemma arm_d3_wrap : forall wba, ZAr_dinit_model.arm_wrap wba = D3Geom.d3_wrap wba.
Proof.
  intros wba. unfold ZAr_dinit_model.arm_wrap, D3Geom.d3_wrap.
  destruct (Z.ltb_spec wba 0); [reflexivity|].
  destruct (Z.ltb_spec wba 16); destruct (Z.ltb_spec 15 wba); try lia; reflexivity.
Qed.

Lemma arm_d3_w : forall wba, ZAr_dinit_model.arm_wbits wba = D3Geom.d3_w wba.
Proof.
  intros wba. unfold ZAr_dinit_model.arm_wbits, ZAr_dinit_model.arm_w, D3Geom.d3_w.
  destruct (Z.ltb_spec wba 0); [reflexivity|].
  destruct (Z.ltb_spec wba 16); destruct (Z.ltb_spec 15 wba); try lia; reflexivity.
Qed.

Lemma eff_zdefl : forall lva, W5BR.A.Zr_dinit_ifaceAR.eff_levelAR lva = Chunk.zdefl_level lva.
Proof. intros lva. reflexivity. Qed.

Lemma d3_w_rngA : forall wba, ZAr_dinit_model.arm_ok wba -> 9 <= D3Geom.d3_w wba <= 15.
Proof.
  intros wba Hw. unfold ZAr_dinit_model.arm_ok in Hw. unfold D3Geom.d3_w.
  destruct (Z.ltb_spec wba 0); [| destruct (Z.ltb_spec 15 wba)]; cbv zeta;
    match goal with |- context [if ?c =? 8 then _ else _] => destruct (Z.eqb_spec c 8) end; lia.
Qed.

Lemma d3_wrap_rngA : forall wba, 0 <= D3Geom.d3_wrap wba <= 2.
Proof. intros wba. unfold D3Geom.d3_wrap. destruct (wba <? 0); [lia|]. destruct (15 <? wba); lia. Qed.

Lemma zdefl_rngA : forall lva, -1 <= lva <= 9 -> 0 <= Chunk.zdefl_level lva <= 9.
Proof. intros lva H. unfold Chunk.zdefl_level. destruct (Z.eqb_spec lva (-1)); lia. Qed.

(** the post's private stream scalars are the init state's own (RtM0DRepG.zsGwG_eq at AR) *)
Lemma zsAR_strm : forall G w wb ml lv st, 0 <= w <= 2 ->
  W5BR.A.Zr_dinit_ifaceAR.zsAR w = ubsan_halts.Z.DeflateState.zstrm_of_cs (ubsan_halts.Z.DeflateState.ds_strm
    (ZAr_dinit_model.dinitAR_of G w wb ml lv st)).
Proof.
  intros G w wb ml lv st Hw.
  assert (E : w = 0 \/ w = 1 \/ w = 2) by lia. destruct E as [->|[->| ->]]; reflexivity.
Qed.

(** RtM0DRepG.dsrG_init at AX: deflateInit2_'s W5AR post (DREPqAG at the image constants haR, the sizes dszAG) is
    dsrA against RT's reset at the setting *)
Lemma dsrA_initA : forall (G : N -> Z -> Z) (wba lva ml st : Z) (b : Core.ZL2.RtMSpec.dblk) (L : Core.P.Z_drep.dlay) (m
  : mem),
  W5BR.A.Zr_dinit_ifaceAR.dset_okAR lva wba ml st ->
  RtM0DRepB.dblk_atA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr b L ->
  ZG_drepG.DREPqAG haG psegs m L (ZAr_dinit_model.dinitAR_of G (ZAr_dinit_model.arm_wrap wba) (ZAr_dinit_model.arm_wbits
    wba) ml (W5BR.A.Zr_dinit_ifaceAR.eff_levelAR lva) st)
    (W5BR.A.Zr_dinit_ifaceAR.zsAR (ZAr_dinit_model.arm_wrap wba)) ->
  ZG_drepG.dszAG (ZAr_dinit_model.dinitAR_of G (ZAr_dinit_model.arm_wrap wba) (ZAr_dinit_model.arm_wbits wba) ml
    (W5BR.A.Zr_dinit_ifaceAR.eff_levelAR lva) st)
    (W5BR.A.Zr_dinit_ifaceAR.wsAR (ZAr_dinit_model.arm_wbits wba)) (W5BR.A.Zr_dinit_ifaceAR.hsAR ml)
      (W5BR.A.Zr_dinit_ifaceAR.lbAR ml) ->
  RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr
    (Some b, PngModel.Deflate.deflate_reset (DMatchDefsG.cf_geom_g (D3Geom.d3_wrap wba) (Chunk.zdefl_level lva)
      (D3Geom.d3_w wba) ml st) (D3Geom.d3_wrap wba))
    m (Core.P.Z_drep.dl_S L).
Proof.
  intros G wba lva ml st b L m (HA & HM & HL & HS) Hb (Hz & Hd) Hsz.
  rewrite ?(arm_d3_wrap wba), ?(arm_d3_w wba), ?(eff_zdefl lva) in *.
  pose proof (d3_wrap_rngA wba) as RW. pose proof (d3_w_rngA wba HA) as RB. pose proof (zdefl_rngA lva HL) as RL.
  set (w := D3Geom.d3_wrap wba) in *. set (wb := D3Geom.d3_w wba) in *. set (lv := Chunk.zdefl_level lva) in *.
  set (sa := ZAr_dinit_model.dinitAR_of G w wb ml lv st) in *.
  apply (RtM0DRepB.dsrA_intro Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr b L sa (W5BR.A.Zr_dinit_ifaceAR.zsAR w));
    [exact Hb| | |].
  - split; [exact Hz|]. pose proof (ZG_drepGs.DSTxAGs_of _ _ _ _ _ _ Hd) as D. destruct Hsz as (E1 & E2 & E3).
    rewrite E1, E2, E3 in D. exact D.
  - rewrite (zsAR_strm G w wb ml lv st RW). apply RtM0DRepB.zrelA_self.
  - apply DRebaseTz.dm0_dm0w_proved. exact (DM0InitAll.dm0_init_all G w wb ml lv st RW RB HM RL HS).
Qed.

(** the version string's first byte, from the image (GzAInst/GzDInitA.dv_vby at the round trip's string) *)
Lemma rva_vby : forall (m : mem), mem_inv psegs m -> ro_cells psegs m RtM2ZDefsB.RZA_VERSION [C1 (Z_to_bv 8 49)].
Proof.
  intros m MI.
  pose proof (ubsan_halts.Lib.Image.ro_cells_image psegs m RtM2ZDefsB.RZA_VERSION [Z_to_bv 8 49] MI
                ltac:(vm_compute; reflexivity) ltac:(unfold RtM2ZDefsB.RZA_VERSION; lia)
                ltac:(unfold RtM2ZDefsB.RZA_VERSION; cbn [length Z.of_nat]; lia)) as H.
  destruct H as [_ B]. split; [cbn; split; [reflexivity| exact I]| exact B].
Qed.

Lemma seg_le_shtop : RTA_SEGTOP <= SHTOP.
Proof. vm_compute. congruence. Qed.

Lemma wint_wz : forall x, Z_to_bv 64 x = W5B.A.Zlib_iface.wint x.
Proof. intros x. unfold W5B.A.Zlib_iface.wint. symmetry. apply ubsan_halts.Lib.ZBridge.Z_to_bv_mod64. Qed.

(** list facts for the post's env: the runtime's distinct addresses, the new blocks inserted, the owned footprint *)
Lemma nodup_of_fst : forall (l : list (Z * Z)),
  (forall l1 p n l2, l = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2))) -> List.NoDup l.
Proof.
  induction l as [|[p n] l IH]; intros H; [constructor|].
  constructor.
  - intros Hin. apply (H [] p n l eq_refl). cbn [app]. apply in_map_iff. exists (p, n). split; [reflexivity| exact Hin].
  - apply IH. intros l1 q k l2 E Hin. apply (H ((p, n) :: l1) q k l2); [rewrite E; reflexivity|].
    cbn [app map In]. right. exact Hin.
Qed.

Lemma nodup_ins : forall {A : Type} (P D Q L : list A),
  List.NoDup (D ++ L) -> List.NoDup (P ++ Q) -> incl (P ++ Q) L -> List.NoDup ((P ++ D) ++ Q).
Proof.
  intros A P D Q L H1 H2 H3.
  assert (H4 : List.NoDup (D ++ (P ++ Q))).
  { induction D as [|d D IH]; cbn [app] in *; [exact H2|].
    apply List.NoDup_cons_iff in H1. destruct H1 as (N1 & N2). constructor.
    - intros Hin. apply N1. apply in_app_iff in Hin. apply in_app_iff.
      destruct Hin as [Hin|Hin]; [left; exact Hin| right; apply H3; exact Hin].
    - apply IH. exact N2. }
  rewrite <- app_assoc. eapply Stdlib.Sorting.Permutation.Permutation_NoDup; [| exact H4].
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Lemma incl_ins : forall {A : Type} (P D Q L : list A), incl (P ++ Q) L -> incl ((P ++ D) ++ Q) (D ++ L).
Proof.
  intros A P D Q L H x Hx. apply in_app_iff. rewrite !in_app_iff in Hx.
  destruct Hx as [[Hx|Hx]|Hx]; [right; apply H, in_app_iff; left; exact Hx| left; exact Hx| right; apply H, in_app_iff; right; exact Hx].
Qed.

Lemma fp_of_app : forall {ptr : Type} (addr : ptr -> Z) (l1 l2 : list (ptr * Z)),
  fp_of addr (l1 ++ l2) = fp_of addr l1 ++ fp_of addr l2.
Proof. intros. unfold fp_of. apply map_app. Qed.

(** M0J/IBrRT.fp_in at any address map *)
Lemma fp_in_A : forall {ptr : Type} (addr : ptr -> Z) (l : list (ptr * Z)) a, ~ outside (fp_of addr l) a ->
  exists q, In q l /\ addr (fst q) <= a < addr (fst q) + snd q.
Proof.
  intros ptr addr l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; [tauto|].
  intros Hx.
  destruct (Z_le_gt_dec (addr (fst q)) a) as [H1|H1];
    [destruct (Z_lt_ge_dec a (addr (fst q) + snd q)) as [H2|H2]|].
  - exists q. split; [left; reflexivity| lia].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
Qed.

(** ** part 5: rta_dinit_specJK at the AX instance *)
Definition dinit_costAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (S lv wb ml stg : Z) : Z :=
  W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST (ZAr_dinit_model.arm_wbits wb) ml.
Definition dinit_needAX (O : list (Core.ZL2.RtMSpec.gptr * Z)) (S lv wb ml stg : Z) : Z := 5.

Section DinitAXJK.
Context {CE__ : Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : AsanUbsan.W5B.A.RT_iface.rt_sig.
(** ZL2W/RtDinitJB's hypotheses *)
Hypothesis AF : AsanUbsan.W5B.A.RT_iface.art_facts RT.
Hypothesis RAZ : In 0x85474 AsanUbsan.W5B.A.RT_iface.ALLOC_RAS.
Hypothesis RESETR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.A.ZAr_envV.dresetAR_cpsV RT.
Hypothesis MSET : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_ifaceV.memset_icontractV
  RT AsanUbsan.W5B.A.RT_iface.e_asan_memset.
Hypothesis MALLC : W5E.MallocCoreJ.malloc_coreJ step nexit silent MR RT ubsan_halts.Spec.Prog.ps_so RtMSpecA.a_malloc_k.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> Asan.AS.AsanAcct.same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtJMcpsPB.mr_pcl
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_vmgrow.vmgrow_stable MR RT.
(** the runtime's live addresses are distinct (the post's NoDup) *)
Hypothesis AXF : W5B.A.ZA_kit.art_xfacts RT.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation rts := (AsanUbsan.W5B.A.RT_iface.rts RT).
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** RtW5AGlueBX's instance facts (       confirms each at RTBA) *)
Hypothesis KCS : forall a, rt_cstatic a -> AsanUbsan.W5B.A.RT_iface.client_static a.
Hypothesis KS : forall (Σ Σ' : rts) (m m' : mem) x,
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' = AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_sp0
    RT Σ' = AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_vsh RT Σ ->
  ((AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - AsanUbsan.W5B.A.RT_iface.STACK_WIN <= x <
    AsanUbsan.W5B.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) /\ In (p, n) (AsanUbsan.W5B.A.RT_iface.rt_live RT
     Σ') /\ p <= x < p + n)) ->
  m' (wa (shad x)) = m (wa (shad x)) /\ (wview psegs m (wa (shad x)) <> None -> wview psegs m' (wa (shad x)) <> None).
Hypothesis KC : forall (Σ Σ' : rts) (m m' : mem) f a,
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv psegs m -> mem_inv psegs m' ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
Hypothesis K5 : forall (Σ Σ' : rts) (m m' : mem),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> AsanUbsan.W5B.A.RT_iface.rt_frames RT
    Σ' = AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ -> AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ' =
    AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis KSH : forall (Σ : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> sha_consts m.
(** RtEnvAXFs's frames fact and RtEnvBXLawsJK's two placement facts *)
Hypothesis ART_fr_det : forall (Σ Σ' : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m ->
  AsanUbsan.W5B.A.RT_iface.ART RT Σ' m -> AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = AsanUbsan.W5B.A.RT_iface.rt_frames
  RT Σ'.
Hypothesis ART_live_place : forall Σ m p n, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> In (p, n)
  (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  RTA_SEGTOP <= p /\ p + n <= AsanUbsan.W5B.A.RT_iface.rt_sp0 RT Σ - STACK_WIN_X /\ apart_shA (p, p + n).
(** live blocks lie apart from the held frame: AF's af_frames_range at the K entry's one frame (          ,
                   witness table option (a): one runtime premise fewer, and it holds at RTC as well) *)
Lemma live_ff_apart_AF : forall Σ m p n f, AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> In (p, n)
  (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) ->
  AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> p + n <= f \/ f + rta_ff_cls <= p.
Proof.
  intros Σ m p n f AR Hp FR.
  assert (Hf : In (f, 5%nat) (AsanUbsan.W5B.A.RT_iface.rt_frames RT Σ)) by (rewrite FR; left; reflexivity).
  pose proof (AsanUbsan.W5B.A.RT_iface.af_frames_range RT AF Σ m f 5%nat AR Hf) as (_ & _ & _ & FL).
  pose proof (FL p n Hp) as H. change (AsanUbsan.W5B.A.RT_iface.fs_size 5) with 2048 in H. unfold rta_ff_cls. lia.
Qed.
(** the version byte's shadow (        is not in W5A RT_iface's ACC_LITS;        at RTBA) *)
Hypothesis H_VER : forall (Σ : rts) (m : mem), AsanUbsan.W5B.A.RT_iface.ART RT Σ m -> acc psegs m RtM2ZDefsB.RZA_VERSION
  1.
(** the instance's stack budget for deflateInit2_ *)
Variable zstk : RtM2ZDefs.rt_zcallee -> Z.
Hypothesis ZSTK : W5B.A.Zlib_iface.ZA_STACK <= zstk RtM2ZDefs.ZDInit.

Local Notation envX := (envAX (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glXP := (envAXS (St := ubsan_halts.Spec.Prog.PState) Core.ZL2.RtMSpec.gaddr rts
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
  (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT)
                        (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glk2X := (RtEnvBXLawsJK2.glk2 (St := ubsan_halts.Spec.Prog.PState) RT Core.ZL2.RtMSpec.gaddr
  (AsanUbsan.W5B.A.RT_iface.ART RT) (AsanUbsan.W5B.A.RT_iface.rt_live RT) (AsanUbsan.W5B.A.RT_iface.rt_frames RT)
                          (AsanUbsan.W5B.A.RT_iface.rt_sp0 RT) (AsanUbsan.W5B.A.RT_iface.rt_ceil RT) rt_slot5 rt_cstatic
                            rt_flag5 rt_allowB).
Local Notation ffheldX := (ffheldAX (St := ubsan_halts.Spec.Prog.PState) rts (AsanUbsan.W5B.A.RT_iface.ART RT)
  (AsanUbsan.W5B.A.RT_iface.rt_frames RT) rt_flag5).

(** a new owned list's blocks, live at the post, have the apart footprint *)
Lemma apart_fp_new : forall (Σ' : rts) (m' : mem) (N : list (Core.ZL2.RtMSpec.gptr * Z)),
  AsanUbsan.W5B.A.RT_iface.ART RT Σ' m' -> incl (map (oblk Core.ZL2.RtMSpec.gaddr) N) (AsanUbsan.W5B.A.RT_iface.rt_live
    RT Σ') -> Forall apart_shA (fp_of Core.ZL2.RtMSpec.gaddr N).
Proof.
  intros Σ' m' N AR IN. apply Forall_forall. intros x Hx. unfold fp_of in Hx. apply in_map_iff in Hx.
  destruct Hx as (q & <- & Hq).
  assert (Hl : In (Core.ZL2.RtMSpec.gaddr (fst q), snd q) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ'))
    by (apply IN; apply in_map_iff; exists q; split; [reflexivity| exact Hq]).
  destruct (ART_live_place Σ' m' _ _ AR Hl) as (_ & _ & HA). exact HA.
Qed.

Theorem rta_dinit_AXJK :
  @RtM2ZDefsJKB.rta_dinit_specJK step nexit silent MR RT ubsan_halts.Spec.Prog.PState Core.ZL2.RtMSpec.gptr rcX
    (RtMSpecA.rzc_specA cu u2win) Core.ZL2.RtMSpec.gaddr
    envX (frameAX (St := ubsan_halts.Spec.Prog.PState)) (clientAX (St := ubsan_halts.Spec.Prog.PState)) zstk
      (RtM0DRepB.dsrA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr)
    (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr) glk2X dinit_costAX dinit_needAX (ffrAX (St :=
      ubsan_halts.Spec.Prog.PState)) ffheldX.
Proof.
  unfold RtM2ZDefsJKB.rta_dinit_specJK, GzCallJB.call_contractJ2.
  intros kcr rrm O S lv wb ml stg COST NEED.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
  intros _ GL PRE LOS SPA FRM0.
  destruct GL as ((GLX & KC1 & RM1) & CE1).
  destruct PRE as (-> & -> & -> & -> & -> & -> & -> & -> & (j52 & jdt & jrs & ZI0) & S0 & S64 & RLV & RWB & RML & RST & DOK
                   & (CLI & S8) & HOME & ACC).
  pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                     & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
  pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
  pose proof (held_frames_AX RT rt_flag5 ART_fr_det Σ c s m S 112 ART0 HOME) as FR1.
  pose proof (za_env_AX Core.ZL2.RtMSpec.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m O sp tp lo GLX CE1
                ltac:(lia) SPA FR1) as ZAE.
  pose proof (strm_ok_AX RT rt_flag5 ART_fr_det Σ c s m S ART0 HOME S8 ACC) as STR.
  pose proof (rva_vby m MI0) as VBY. pose proof (H_VER Σ m ART0) as VACC.
  assert (DOK' : W5BR.A.Zr_dinit_ifaceAR.dset_okAR lv wb ml stg).
  { destruct DOK as (DL & DM & DS & DW). unfold W5BR.A.Zr_dinit_ifaceAR.dset_okAR, ZAr_dinit_model.arm_ok. lia. }
  destruct (zinit_recastA m S j52 jdt jrs ZI0) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS).
  assert (TPE : tp = Z_to_bv 64 AsanUbsan.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
  assert (LIVE : Z.of_nat (length (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) + 5 <= AsanUbsan.W5B.A.RT_iface.LIVE_MAX) by
    (unfold dinit_needAX in NEED; lia).
  assert (CRED : W5BR.A.Zr_dinit_ifaceAR.ZA_DINITAR_COST (ZAr_dinit_model.arm_wbits wb) ml <=
    AsanUbsan.W5B.A.RT_iface.rt_credit RT Σ) by (unfold dinit_costAX in COST; lia).
  pose proof (RtDinitJB.deflateInit2_JA step nexit silent MR RT AF RAZ RESETR MSET MALLC MR_mat MR_P cu u2win lv wb ml stg
                RtM2ZDefsB.RZA_VERSION ltac:(unfold RtM2ZDefsB.RZA_VERSION; lia)
                ltac:(unfold RtM2ZDefsB.RZA_VERSION,
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.Z_dimgA.ZA_SEGTOP; lia)
                eq_refl) as JA.
  unfold RtDinitJB.deflateInit2_JMstmt in JA.
  specialize (JA Σ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml)
                 (Z_to_bv 64 stg) (Z_to_bv 64 RtM2ZDefsB.RZA_VERSION) (Z_to_bv 64 112)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F (Asan.Lib.Fcsr0.mkFc fc FRM0) m S 0 0 ti no ao to p1 p2
                   jmsg jstate j24 lo s
                 DOK' eq_refl (wint_wz lv) (wint_wz 8) (wint_wz wb) (wint_wz ml) (wint_wz stg) eq_refl eq_refl TPE ZS STR ZAE
                 LIBm VBY VACC LIVE CRED).
  eapply JM_mono; [exact JA|].
  intros r s' Σ' ms' POST.
  unfold RtDinitJB.dinitJ_post in POST.
  destruct POST as (As & Aw & Ap & Ah & Ab & G & POST). cbv zeta in POST.
  destruct POST as (ER & (m' & RET & AFT & PRES & PUB & DRQ & DSZ) & ELV & EFR & ESP & EVS & ECR & ESO). subst r.
  destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & EMS). subst ms'.
  destruct AFT as (ART' & MI' & WM & STK').
  unfold GzCallJB.gz_postJ2, gz_post. cbn [ms_mem fst snd Z.eqb].
  set (bk := ((RtMSpecA.bA As, As), (RtMSpecA.bA Aw, Aw), (RtMSpecA.bA Ap, Ap), (RtMSpecA.bA Ah, Ah), (RtMSpecA.bA Ab,
    Ab)) : Core.ZL2.RtMSpec.dblk) in *.
  set (t := PngModel.Deflate.deflate_reset (DMatchDefsG.cf_geom_g (D3Geom.d3_wrap wb) (Chunk.zdefl_level lv)
    (D3Geom.d3_w wb) ml stg) (D3Geom.d3_wrap wb)) in *.
  set (ON := O ++ RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some bk, t)) in *.
  set (L := Core.P.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) in *.
  (* the new blocks are the post's new live chunks *)
  assert (CH : map (oblk Core.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some bk, t))
               = ZG_drepG.dchunksAG L (W5BR.A.Zr_dinit_ifaceAR.wsAR (ZAr_dinit_model.arm_wbits wb))
                 (W5BR.A.Zr_dinit_ifaceAR.hsAR ml) (W5BR.A.Zr_dinit_ifaceAR.lbAR ml)).
  { rewrite (arm_d3_w wb). reflexivity. }
  assert (NDL' : List.NoDup (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ')).
  { apply nodup_of_fst. intros l1 p n l2 E. exact (@W5B.A.ZA_kit.xf_live_nodup RT AXF Σ' m' l1 p n l2 ART' E). }
  rewrite ELV in NDL'.
  assert (INCL' : incl (map (oblk Core.ZL2.RtMSpec.gaddr) ON ++ rcX_live c) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ')).
  { unfold ON. rewrite map_app, CH, ELV. apply incl_ins. exact INCL. }
  assert (ND' : List.NoDup (map (oblk Core.ZL2.RtMSpec.gaddr) ON ++ rcX_live c)).
  { unfold ON. rewrite map_app, CH. apply (nodup_ins _ _ _ (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)); [exact NDL'| exact
    ND| exact INCL]. }
  assert (APO' : Forall apart_shA (fp_of Core.ZL2.RtMSpec.gaddr ON)).
  { unfold ON. rewrite fp_of_app. apply Forall_app. split; [exact APO|].
    apply (apart_fp_new Σ' m'); [exact ART'|]. intros x Hx. rewrite CH in Hx. rewrite ELV. apply in_or_app. left. exact Hx. }
  (* S is in the slot, at or above the image *)
  assert (SL : RTA_SEGTOP <= S) by (pose proof seg_le_shtop as Q; destruct FFR as [(F1 & _)| F2]; lia).
  assert (LIB' : W5B.A.L_libA.LIB_A m').
  { apply (W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha. apply (PRES a).
    - right; left. exact (proj1 (AsanUbsan.W5B.A.D_clx.LIB_img _ Ha)).
    - pose proof (LIB_FP_mid _ Ha) as R. cbn [outside]. split; [| exact I]. lia. }
  assert (ENVS' : glXP Σ' c s' m' ON sp tp lo).
  { exact (RtW5AGlueBX.envAXS_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB K5 KSH c s s' m m' O
    ON sp tp lo Σ Σ'
             GLX ART' MI' STK' EFR ESP EVS INCL' ND' APO' LIB'). }
  assert (FRAME : frameAX (St := ubsan_halts.Spec.Prog.PState) c s s' m m' sp [(S, S + 112)]).
  { apply (RtW5AGlueBX.frameAX_w5a Core.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB KCS KS KC c s s' m
    m' O sp tp lo Σ Σ'
             [(S, S + 112)] (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ) GLX ART' MI' EFR ESP EVS FR1).
    - intros x Hx. apply INCL. apply in_or_app. right. exact Hx.
    - intros x Hx. exact Hx.
    - intros x Hx. rewrite ELV. apply in_or_app. right. exact Hx.
    - intros a HC Ho. exact (PRES a HC Ho).
    - intros a _ _ W. exact (WM a W). }
  assert (KEEP : keeps psegs (fp_of Core.ZL2.RtMSpec.gaddr O) m m').
  { intros xw Hx. destruct (fp_in_A Core.ZL2.RtMSpec.gaddr O (bv_unsigned xw) Hx) as (q & Hq & Hr).
    assert (Hl : In (oblk Core.ZL2.RtMSpec.gaddr q) (AsanUbsan.W5B.A.RT_iface.rt_live RT Σ)) by (apply INCL; apply
      in_or_app; left; apply in_map; exact Hq).
    pose proof (live_ff_apart_AF Σ m _ _ (rcX_ff c) ART0 Hl FR1) as AP.
    split; [| apply WM].
    apply (PRES xw).
    - right; right; left. exists (Core.ZL2.RtMSpec.gaddr (fst q)), (snd q). split; [exact Hl| lia].
    - cbn [outside]. split; [| exact I]. unfold W5B.A.Zlib_iface.ZS_SIZEOF, rta_ff_cls, rta_ff_size in *. lia. }
  assert (HB : RtM0DRepB.dblk_atA Core.ZL2.RtMSpec.gptr Core.ZL2.RtMSpec.gaddr bk L) by (unfold RtM0DRepB.dblk_atA, bk,
    L, Core.ZL2.RtMSpec.gaddr; cbn; repeat split; reflexivity).
  pose proof (dsrA_initA G wb lv ml stg bk L m' DOK' HB DRQ DSZ) as DSR1.
  assert (ET0 : RtMProg.zc_dtin (RtMSpecA.rzc_specA cu u2win) (Some bk, t) = 0) by reflexivity.
  assert (EO0 : RtMProg.zc_dtout (RtMSpecA.rzc_specA cu u2win) (Some bk, t) = 0) by reflexivity.
  assert (CB112 : exists j : list byte, rw_cells psegs m' S [CB 112 j]).
  { destruct DRQ as ((p3 & resv & ZQ) & _).
    pose proof (proj2 (W5B.A.Zh_kit.rw_cells_app m' S _ _) (conj PUB ZQ)) as ALL.
    destruct (ubsan_halts.Lib.Tac.rw_cells_forget psegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj. }
  split.
  - do 18 eexists. split; [reflexivity|].
    split; [exact (Asan.Lib.Fcsr0.fc_ok fc')|].
    split; [exists Σ'; exact ENVS'|].
    split; [exact FRAME|].
    split; [exact KEEP|].
    split; [reflexivity|]. split; [lia|]. split.
    + intros _. split; [exact DSR1|]. rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
      exists 0, no, ao, p1, p2. exact PUB.
    + exact CB112.
  - split; [split; [exact ENVS'| split]|].
    + unfold dinit_costAX. lia.
    + rewrite ELV, !length_app. try unfold ON. rewrite ?length_app.
      assert (LD : length (RtM0DRepB.dsownA Core.ZL2.RtMSpec.gptr (Some bk, t)) = 5%nat) by reflexivity.
      assert (LC : length (ZG_drepG.dchunksAG L (W5BR.A.Zr_dinit_ifaceAR.wsAR (ZAr_dinit_model.arm_wbits wb))
        (W5BR.A.Zr_dinit_ifaceAR.hsAR ml) (W5BR.A.Zr_dinit_ifaceAR.lbAR ml)) = 5%nat) by reflexivity.
      rewrite LD, LC. lia.
    + rewrite <- CE1. unfold AsanUbsan.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
Qed.
End DinitAXJK.
