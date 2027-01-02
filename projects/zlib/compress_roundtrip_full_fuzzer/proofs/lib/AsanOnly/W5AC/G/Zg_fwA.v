(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fwA.v md5                                  *)
(* w5a-carry (            ): A/Zg_fwA.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 6774e054c4733c3f0924380b2b0bebe6 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Asan.P.Z_fw_model
  Asan.P.Z_fw_slide Asan.P.Z_fw_read Core.P.Z_dkit Core.P.Z_tr_kit Asan.P.Zg_fw_model Asan.P.Zg_fw_insert
  Asan.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.ZChecksum ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflStored1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_sloop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_w0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_high.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_slide.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_read.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_ins.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fwA_tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma fw_insert_strm : forall s, ds_strm (fw_insert s) = ds_strm s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| reflexivity]. cbv zeta.
  lazymatch goal with |- ds_strm (fill_window_insert ?n ?s2 ?str) = _ =>
    destruct (P.Zg_fw_insert.fill_window_insert_shape n s2 str) as (pv & hd & ih & ins & E & _ & _); rewrite E end.
  dsred. reflexivity.
Qed.

Lemma din_bytesAg : forall (m : mem) L inp i n, din asegs m L inp -> 0 <= i -> 0 <= n -> i + n <= zlength inp ->
  bytes_at asegs m (dl_NI L + i) (zb8 (arr_slice (arr_of_list inp) i n)).
Proof.
  intros m L inp i n D Hi Hn Hin. unfold din in D. unfold zlength in Hin.
  rewrite (P.Zg_sto_rdo.arr_slice_of_list inp i n Hi Hn ltac:(unfold zlength; lia)).
  rewrite <- (firstn_skipn (Z.to_nat i) (zb8 inp)) in D. apply bytes_at_app in D. destruct D as [_ D].
  rewrite length_firstn, zb8_length in D. replace (Z.of_nat (Nat.min (Z.to_nat i) (length inp))) with i in D by lia.
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat i) (zb8 inp))) in D. apply bytes_at_app in D. destruct D as [D _].
  unfold zb8 in *. rewrite skipn_map, firstn_map in D. exact D.
Qed.

Section FWG.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis ADL : adler32_specA.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Variables (Σ : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (d : deflate_state) (inp : list Z) (nout lo sp_ : Z).
Context `{SZR : szR d wsG hsG lbG}.
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 : list byte) (v8 v16 v24 : word) (me : mem) (T : TSet).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis ENV : denvAG RT Σ me L wsG hsG lbG sp_ lo.
Hypothesis LO : lo + 512 <= sp_.
Hypothesis DEPTH : lo + ZA_FW_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) nout lo sp_.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ sp_ (dl_NI L) (zlength inp).
Hypothesis Hk : forall c', dpostA RT Σ PMc ra (wz sp_) gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (fw_W L wsG hsG lbG lo sp_) ZA_FW_COST me
                             (fun _ m' => DREPAGs haG asegs m' L (fill_window d) wsG hsG lbG) c' -> realizes asegs c' T.
Let S := dl_S L.
Let FRM := (fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Let GI := GINV RT Σ L wsG hsG lbG lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me.

Lemma glue_highg : forall X m zp1 zp2 zp3 zresv (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> fw_wf wsG hsG X ->
  fill_window_high X = fill_window d -> ds_strm X = ds_strm (fill_window d) ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22
                              (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29) F (wz FW_HIGH) fc None m (seg_rom asegs))) c ->
  realizes asegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G FW EQF EQS Hc. pose proof G as (AM & PRES & WMe & MI & STK & FR & ZSH & ST & ZS). unfold GI, S, FRM in *.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb _].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU' : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (AM m (munch_refl _ m) (wmono_refl asegs m)) as HA.
  destruct (Z.le_gt_cases (ds_window_size X) (ds_high_water X)) as [C0|C0].
  { pose proof (fwA_h0g RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV FW x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 F fc m m zp1 zp2 zp3 zresv
                  AM (munch_refl _ m) (wmono_refl asegs m) MI STK ST FR ZS ZSH (or_introl C0)) as W.
    walk_cps W c Hc Σ MST. intros c1 Hc1.
    exact (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me T LO LOS SPH Hk X m zp1 zp2 zp3 zresv _ F fc c1 G EQF EQS Hc1). }
  destruct (Z.lt_ge_cases (ds_high_water X) (ds_strstart X + ds_lookahead X)) as [C1|C1].
  -
    set (curr := ds_lookahead X + ds_strstart X). set (init := P.Z_fw_model.fwh_init_a X).
    assert (RI : 0 <= init /\ curr + init <= (2 * wsG) /\ init <= 258).
    { subst init curr. unfold P.Z_fw_model.fwh_init_a, WIN_INIT, MAX_MATCH. cbv zeta.
      destruct (Z.ltb_spec 258 (ds_window_size X - (ds_strstart X + ds_lookahead X))); lia. }
    pose proof (fwA_hAg RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV FW x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 F fc m HA ST FR C0 C1) as W. fold curr init in W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
    apply (MSET Σ PMc (wz FW_MSA_RA) (wz (sp_ + -320)) gp (wz TP_A) x5 x6 x7 (wz init) (wz curr) (wz (dl_Aw L + curr)) (wz 0) (wz init) x13 x14 x15 x16 x17
             (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
             (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112))
             F fc m (dl_Aw L + curr) init z8 lo FDO MST).
    + reflexivity. + reflexivity. + reflexivity. + lia. + lia.
    + exact (checked_dst_live RT AF Σ m (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L + curr) init HA (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
    + exact HA. + exact MI.
    + unfold call_ok. rewrite EU'. split; [exact STK|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
    + exact Hc1.
    + intros c2 Hc2. clear Hc1.
      destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & ZB2) & Hc2'). clear Hc2.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU' in RA2, PRES2. unfold FW_MSA_RA in Hc2'. rewrite (ret_pc_even 0x89d0c) in Hc2' by lia. pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
      destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me ENV LO
        LOS SPH LAY BEL LOW LV AL X m m2 zp1 zp2 zp3 zresv (dl_Aw L + curr) init G RA2 PRES2 ltac:(lia) ltac:(lia)
        ltac:(lia))
        as (AM2 & PRESm2 & WMe2 & _ & _ & FR2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).
      pose proof (win_splice RT Σ m m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -320) curr init (repeat z8 (Z.to_nat init)) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 (G_INw RT Σ L LV) ZB2 ltac:(rewrite repeat_length; lia) WM2) as WIN2.
      replace (Z.to_nat curr + Z.to_nat init)%nat with (Z.to_nat (curr + init)) in WIN2 by lia.
      change z8 with (Z_to_bv 8 0) in WIN2. rewrite <- (P.Z_fw_model.av8_fill0 (ds_window X) (2 * wsG) curr init) in WIN2 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m m2 L X _ ST AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_fill;
        reflexivity)) as DST2.
      assert (G2 : GI (set_window X (arr_fill (ds_window X) curr init 0)) m2 zp1 zp2 zp3 zresv).
      { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact FR2|]. split; [exact ZSH2|].
        split; [exact DST2| exact ZS2]. }
      pose proof (fwA_hA2g (ALLOC := ALLOC) RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2
        s1 s0 ra LO LOS SPH LAY BEL LV FW u0 u1 u2 (wz (dl_Aw L + curr)) b1 b2 b3 b4 b5 b6 b7 x21 x22 u3 u4 u5 u6 F2 fc
        m2 m2 zp1 zp2 zp3 zresv
                    (set_window X (arr_fill (ds_window X) curr init 0)) init curr
                    AM2 (munch_refl _ m2) (wmono_refl asegs m2) MI2 STK2 DST2 FR2 ZS2 ZSH2 ltac:(lia) ltac:(lia) ltac:(lia)) as W2.
      walk_cps W2 c2 Hc2' Σ MST. intros c3 Hc3.
      apply (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me T LO LOS SPH Hk
               (set_window X (arr_fill (ds_window X) curr init 0)) m2 zp1 zp2 zp3 zresv (set_high_water (set_window X (arr_fill (ds_window X) curr init 0)) (curr + init))
               F2 fc c3 G2); [| exact EQS| exact Hc3].
      rewrite <- EQF, (P.Z_fw_model.fwh_a X) by lia. subst curr init.
      rewrite (Z.add_comm (ds_strstart X) (ds_lookahead X)). reflexivity.
  - destruct (Z.lt_ge_cases (ds_high_water X) (ds_strstart X + ds_lookahead X + 258)) as [C2|C2].
    +
      set (hw := ds_high_water X). set (init := P.Z_fw_model.fwh_init_b X).
      assert (RI : 0 <= init /\ hw + init <= (2 * wsG) /\ init <= 258).
      { subst init hw. unfold P.Z_fw_model.fwh_init_b, WIN_INIT, MAX_MATCH. cbv zeta.
        destruct (Z.ltb_spec (ds_window_size X - ds_high_water X) (ds_strstart X + ds_lookahead X + 258 - ds_high_water X)); lia. }
      pose proof (fwA_hBg RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV FW x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 F fc m HA ST FR C0 C1 C2) as W. fold hw init in W.
      walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
      pose proof (stg_win _ _ _ _ _ _ _ _ _ ST) as Gwin. unfold dwinGs in Gwin.
      apply (MSET Σ PMc (wz FW_MSB_RA) (wz (sp_ + -320)) gp (wz TP_A) x5 x6 x7 (wz init) (wz (ds_lookahead X + ds_strstart X)) (wz (dl_Aw L + hw)) (wz 0) (wz init)
               x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 5952) 3 + SHB)) (wz (dl_As L + 172)) (wz (dl_As L + 5952)) x21 x22 (wz (dl_As L + 80))
               (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L)) (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112))
               F fc m (dl_Aw L + hw) init z8 lo FDO MST).
      * reflexivity. * reflexivity. * reflexivity. * lia. * lia.
      * exact (checked_dst_live RT AF Σ m (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L + hw) init HA (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
      * exact HA. * exact MI.
      * unfold call_ok. rewrite EU'. split; [exact STK|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
        clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
      * exact Hc1.
      * intros c2 Hc2. clear Hc1.
        destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & ZB2) & Hc2'). clear Hc2.
        destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
        rewrite EU' in RA2, PRES2. unfold FW_MSB_RA in Hc2'. rewrite (ret_pc_even 0x89d5c) in Hc2' by lia. pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
        destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me ENV LO
          LOS SPH LAY BEL LOW LV AL X m m2 zp1 zp2 zp3 zresv (dl_Aw L + hw) init G RA2 PRES2 ltac:(lia) ltac:(lia)
          ltac:(lia))
          as (AM2 & PRESm2 & WMe2 & _ & _ & FR2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).
        pose proof (win_splice RT Σ m m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -320) hw init (repeat z8 (Z.to_nat init)) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 (G_INw RT Σ L LV) ZB2 ltac:(rewrite repeat_length; lia) WM2) as WIN2.
        replace (Z.to_nat hw + Z.to_nat init)%nat with (Z.to_nat (hw + init)) in WIN2 by lia.
        change z8 with (Z_to_bv 8 0) in WIN2. rewrite <- (P.Z_fw_model.av8_fill0 (ds_window X) (2 * wsG) hw init) in WIN2 by lia.
        pose proof (DST_rewindow (ALLOC := ALLOC) m m2 L X _ ST AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_fill;
          reflexivity)) as DST2.
        assert (G2 : GI (set_window X (arr_fill (ds_window X) hw init 0)) m2 zp1 zp2 zp3 zresv).
        { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact FR2|]. split; [exact ZSH2|].
          split; [exact DST2| exact ZS2]. }
        pose proof (fwA_hB2g (ALLOC := ALLOC) RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2
          s1 s0 ra LO LOS SPH LAY BEL LV FW u0 u1 u2 (wz (ds_lookahead X + ds_strstart X)) (wz (dl_Aw L + hw)) b1 b2 b3
          b4 b5 b6 b7 x21 x22 u3 u4 u5 u6 F2 fc m2 m2 zp1 zp2 zp3 zresv
                      (set_window X (arr_fill (ds_window X) hw init 0)) init
                      AM2 (munch_refl _ m2) (wmono_refl asegs m2) MI2 STK2 DST2 FR2 ZS2 ZSH2 ltac:(lia) ltac:(cbn [ds_high_water set_window]; lia) ltac:(cbn [ds_high_water set_window]; lia)) as W2.
        walk_cps W2 c2 Hc2' Σ MST. intros c3 Hc3.
        apply (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me T LO LOS SPH Hk
                 (set_window X (arr_fill (ds_window X) hw init 0)) m2 zp1 zp2 zp3 zresv
                 (set_high_water (set_window X (arr_fill (ds_window X) hw init 0)) (ds_high_water (set_window X (arr_fill (ds_window X) hw init 0)) + init))
                 F2 fc c3 G2); [| exact EQS| exact Hc3].
        rewrite <- EQF, (P.Z_fw_model.fwh_b X) by (unfold WIN_INIT, MAX_MATCH; lia). subst hw init. dsred. reflexivity.
    +
      pose proof (fwA_h0g RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV FW x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 F fc m m zp1 zp2 zp3 zresv
                    AM (munch_refl _ m) (wmono_refl asegs m) MI STK ST FR ZS ZSH (or_intror C2)) as W.
      walk_cps W c Hc Σ MST. intros c1 Hc1.
      exact (G_fin RT Σ PMc L d lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me T LO LOS SPH Hk X m zp1 zp2 zp3 zresv _ F fc c1 G EQF EQS Hc1).
Qed.

Lemma glue_tailg : forall X m zp1 zp2 zp3 zresv n (x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> fw_wf wsG hsG X -> 0 <= n -> ds_strstart X + ds_lookahead X + n <= (2 * wsG) ->
  (ds_lookahead X + n <= 261 -> cs_avail_in (ds_strm X) = 0) ->
  fill_window_high (fw_insert (set_lookahead X (ds_lookahead X + n))) = fill_window d ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) x21 x22 (wz n) x28 x29)
                        F (wz FW_TAIL) fc None m (seg_rom asegs))) c ->
  realizes asegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G FW Hn SLN EXIT EQF Hc. pose proof G as (AM & PRES & WMe & MI & STK & FR & ZSH & ST & ZS). unfold GI, S, FRM in *.
  pose proof (fwA_tailg RT AF Σ L X inp nout lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL IO LOW LV FW x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x21 x22 x28 x29 F fc m zp1 zp2 zp3 zresv n
                AM MI STK ST FR ZS ZSH Hn SLN EXIT) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y21 & y22 & y28 & y29 & ->
                                              & MU1 & WM1 & MI1 & STK1 & ST1 & FR1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
  set (X3 := fw_insert (set_lookahead X (ds_lookahead X + n))) in *.
  assert (FWL : fw_wf wsG hsG (set_lookahead X (ds_lookahead X + n))) by (destruct FW; constructor; dsred; first [assumption | lia]).
  destruct (fw_insert_wf wsG hsG _ FWL) as (FW3 & _ & _ & _ & _). fold X3 in FW3.
  assert (E3 : ds_strm X3 = ds_strm X) by (subst X3; rewrite fw_insert_strm; reflexivity).
  rewrite <- E3 in ZS1.
  pose proof (GINV_walk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me X X3 m m1 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv G MU1 WM1 MI1 STK1 FR1 ZSH1 ST1 ZS1) as G3.
  apply (glue_highg X3 m1 zp1 zp2 zp3 zresv y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y28 y29 F fc c1 G3 FW3 EQF); [| exact Hc1'].
  rewrite <- EQF, fwh_strm. reflexivity.
Qed.

Lemma glue_readg : forall X m zp1 zp2 zp3 zresv more (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 : word) F (fc : fcsr0) c,
  GI X m zp1 zp2 zp3 zresv -> din asegs m L inp -> fw_wf wsG hsG X -> cs_avail_in (ds_strm X) < 2^31 ->
  P.Z_defl_iface.din_tie inp X -> more = ds_window_size X - ds_lookahead X - ds_strstart X -> (more = 0 -> 262 < ds_lookahead X) ->
  (cs_avail_in (ds_strm X) <> 0 -> 262 <= ds_lookahead X + more) ->
  fill_window_high (P.Z_fw_model.fwB X more) = fill_window d ->
  ASTA RT Σ PMc (eq (MS (fwR L sp_ gp (wz TP_A) (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x5 x6 x7 (wz more) x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz 2) (wz wsG)
                              (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) x28 x29) F (wz FW_READ) fc None m (seg_rom asegs))) c ->
  realizes asegs c T.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until c. intros G DIN FW AI31 TIE EM ZM FULL EQF Hc. pose proof G as (AM & PRES & WMe & MI & STK & FR & ZSH & ST & ZS). unfold GI, S, FRM in *.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb Wib].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU' : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  pose proof (AM m (munch_refl _ m) (wmono_refl asegs m)) as HA.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|A1].
  {
    pose proof (fwA_r0 RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 F fc m zp1 zp2 zp3 zresv more HA ST FR ZS ZSH A0) as W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    rewrite (P.Z_fw_model.fwB_0 X more A0) in EQF.
    apply (glue_highg X m zp1 zp2 zp3 zresv x5 x6 x7 (wz more) (wz (dl_S L + 8)) (wz 0) (wz (Z.shiftr (dl_S L + 8) 3 + SHB)) x13 x14 x15 x16 x17 (wz 2) (wz (dl_S L))
             x28 x29 F fc c1 G FW EQF); [rewrite <- EQF, fwh_strm; reflexivity| exact Hc1]. }
  destruct (Z.eq_dec more 0) as [M0|M1].
  {
    rewrite M0 in Hc.
    pose proof (fwA_rzg RT AF Σ L X lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra LO LOS SPH LAY BEL LV FW AI31 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 F fc m zp1 zp2 zp3 zresv HA ST FR ZS ZSH A1) as W.
    walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (y14 & y15 & ->) & Hc1'). clear Hc1.
    assert (RB0 : P.Z_fw_model.rb_len X more = 0) by (unfold P.Z_fw_model.rb_len; rewrite M0; destruct (Z.ltb_spec 0 (cs_avail_in (ds_strm X))); lia).
    rewrite (P.Zg_fw_model.fwB_g0 X more A1 RB0) in EQF.
    apply (glue_tailg X m zp1 zp2 zp3 zresv 0 x5 x6 x7 (wz 0) (wz (dl_S L + 8)) (wz (cs_avail_in (ds_strm X))) (wz (Z.shiftr (dl_S L + 8) 3 + SHB)) (wz (dl_Aw L)) y14 y15 x16 x17 (wz 2) (wz (dl_S L))
             x28 x29 F fc c1 G FW ltac:(lia) ltac:(lia) ltac:(intros; exfalso; lia) EQF Hc1'). }

  assert (Rm : 1 <= more <= (2 * wsG)) by lia.
  remember (P.Z_fw_model.rb_len X more) as n eqn:En.
  assert (Rn : 1 <= n <= more /\ n <= cs_avail_in (ds_strm X) /\ (n = more \/ n = cs_avail_in (ds_strm X)))
    by (rewrite En; unfold P.Z_fw_model.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm X))); lia).
  pose proof (fwA_rmg (ALLOC := ALLOC) RT AF Σ L X inp nout lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4 s3
    s2 s1 s0 ra LO LOS SPH LAY BEL IO LOW LV FW AI31 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 F fc m zp1 zp2 zp3
    zresv more n
                AM ST FR ZS ZSH MI STK A1 ltac:(lia) EM En) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & y13 & y14 & y15 & -> & MU1 & WM1 & MI1 & STK1 & ST1 & FR1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
  set (Xa := set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))).
  pose proof (GINV_walk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me X Xa m m1 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv G MU1 WM1 MI1 STK1 FR1 ZSH1 (DST_set_strmA m1 L X _ ST1) ZS1) as G1.
  pose proof (proj1 G1 m1 (munch_refl _ m1) (wmono_refl asegs m1)) as HA1.

  destruct TIE as [TIE1 TIE2]. rewrite TIE1, arr_len_of_list in Winl, Wib.
  set (l := arr_slice (arr_of_list inp) (cs_next_in (ds_strm X)) n).
  assert (Ll : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (LBZ : Z.of_nat (length (zb8 l)) = n) by (rewrite zb8_length, Ll; lia).
  assert (Bl : Forall (fun b => 0 <= b < 256) l).
  { subst l. apply Forall_forall. intros b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply Wib. unfold zlength in *. lia. }
  assert (NE : inp <> []) by (intros E; rewrite E in Winl; unfold zlength in Winl; cbn in Winl; lia).
  pose proof (din_bytesAg m1 L inp (cs_next_in (ds_strm X)) n (din_walk (ALLOC := ALLOC) L inp nout lo sp_ LO SPH IO m
    m1 DIN MU1) ltac:(lia) ltac:(lia) ltac:(unfold zlength in *; lia)) as SRC. fold l in SRC.
  assert (NP : 0 < zlength inp) by (destruct inp as [|b inp']; [congruence|]; unfold zlength; cbn [length]; lia).
  pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO NP) as NI0. pose proof (iog_iw _ _ _ _ _ _ _ _ _ IO NP) as SEPiw. unfold apart in SEPiw.
  (* gzio: the input is a live chunk, or on the client's stack at or above sp (the deflate input widening) *)
  assert (CHK : checked_src RT Σ m1 (wz (sp_ + -320)) lo (dl_NI L + cs_next_in (ds_strm X)) n).
  { destruct INO as [E|[(p & pk & INp & P1 & P2)|(K1 & K2 & K3)]]; [exact (False_ind _ (NE E))| |].
    - exact (checked_src_live RT AF Σ m1 (wz (sp_ + -320)) lo p pk (dl_NI L + cs_next_in (ds_strm X)) n HA1 INp ltac:(lia)
               ltac:(unfold zlength in *; lia) LOW).
    - apply checked_src_stk; [lia| unfold zlength in *; lia| rewrite EU'; lia|].
      apply (acc_sub asegs m1 (dl_NI L) (zlength inp) _ n (K3 Σ m1 HA1 eq_refl eq_refl)); unfold zlength in *; lia. }
  set (dst := dl_Aw L + ds_strstart X + ds_lookahead X) in *.
  apply (MCPY Σ PMc (wz FW_READ_RA) (wz (sp_ + -320)) gp (wz TP_A) x5 x6 x7 (wz dst) (wz (dl_As L + 180))
           (wz dst) (wz (dl_NI L + cs_next_in (ds_strm X))) (wz n) y13 y14 y15 x16 x17
           (wz SHB) (wz n) (wz (dl_As L + 5932)) (wz 2) (wz (dl_S L)) (wz (dl_As L + 172)) (wz n) (wz (Z.shiftr (dl_S L) 3 + SHB))
           (wz (dl_As L + 88)) (wz (dl_As L + 128)) x28 x29 (wz (dl_As L + 120)) (wz (dl_As L + 112)) F fc m1
           dst (dl_NI L + cs_next_in (ds_strm X)) (zb8 l) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - rewrite LBZ. reflexivity.
  - subst dst. lia.
  - lia.
  - rewrite LBZ. lia.
  - exact SRC.
  - rewrite LBZ. exact CHK.
  - rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) dst n HA1 (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite LBZ. subst dst. unfold zlength in *. lia.
  - exact HA1.
  - exact MI1.
  - unfold call_ok. rewrite EU'. split; [exact STK1|]. split; [exact LOW|]. unfold ZA_FW_STACK, RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
    clear - GRw GRh GRl GRwa GRha GRla AL LO. Z.div_mod_to_equations. lia.
  - exact Hc1'.
  - intros c2 Hc2. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2) as (ms2 & (m2 & RS2 & RA2 & PRES2 & BS2) & Hc2'). clear Hc2.
    destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
    rewrite EU' in RA2, PRES2. rewrite LBZ in PRES2. unfold FW_READ_RA in Hc2'. rewrite (ret_pc_even 0x897a4) in Hc2' by lia.
    pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
    destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me ENV LO LOS
      SPH LAY BEL LOW LV AL Xa m1 m2 zp1 zp2 zp3 zresv dst n G1 RA2 PRES2 ltac:(lia) ltac:(lia) ltac:(lia))
      as (AM2 & PRESm2 & WMe2 & _ & _ & FR2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).

    pose proof (stg_win _ _ _ _ _ _ _ _ _ ST1) as Gwin. unfold dwinGs in Gwin.
    subst dst. pose proof BS2 as BY. replace (dl_Aw L + ds_strstart X + ds_lookahead X) with (dl_Aw L + (ds_strstart X + ds_lookahead X)) in PRES2, BS2 by lia.
    pose proof (win_splice RT Σ m1 m2 L (av8 (ds_window X) (2 * wsG)) (sp_ + -320) (ds_strstart X + ds_lookahead X) n (zb8 l) Gwin (av8_zlength (ds_window X) (2 * wsG) ltac:(lia))
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2 (G_INw RT Σ L LV) BS2 LBZ WM2) as WIN2.
    unfold zb8 in WIN2. unfold l in WIN2.
    rewrite (P.Z_tr_kit.av8_blit' (ds_window X) (arr_of_list inp) (2 * wsG) (ds_strstart X + ds_lookahead X) (cs_next_in (ds_strm X)) n) in WIN2 by lia.
    pose proof (DST_rewindow (ALLOC := ALLOC) m1 m2 L X _ ST1 AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_blit;
      reflexivity)) as DST2.
    rewrite arr_blit_upd in DST2. fold l in DST2.
    set (w' := arr_upd (ds_window X) (ds_strstart X + ds_lookahead X) l) in *.
    assert (G2 : GI (set_strm (set_window X w') (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))) m2 zp1 zp2 zp3 zresv).
    { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact FR2|]. split; [exact ZSH2|].
      split; [exact (DST_set_strmA m2 L _ _ DST2)| exact ZS2]. }
    destruct (af_acc_live RT AF Σ m2 (dl_Aw L) (2 * wsG) ART2 (G_INw RT Σ L LV)) as [_ ACCw].
    pose proof (acc_sub asegs m2 (dl_Aw L) (2 * wsG) (dl_Aw L + ds_strstart X + ds_lookahead X) n ACCw ltac:(lia) ltac:(lia)) as ACC.
    pose proof (fwA_r2g (ALLOC := ALLOC) RT AF Σ L X inp nout lo sp_ gp (wz TP_A) v8 v16 v24 s11 s10 s9 s8 s7 s6 s5 s4
      s3 s2 s1 s0 ra LO LOS SPH LAY BEL IO LOW LV FW AI31 ADL
                  u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 zp1 zp2 zp3 zresv w' l n
                  AM2 MI2 STK2 DST2 FR2 ZS2 ZSH2 ltac:(lia) ltac:(lia) Ll Bl BY ACC) as WK.
    walk_cps WK c2 Hc2' Σ MST. intros c3 Hc3. clear Hc2'.
    destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m3 & F3 & fc3 & y5 & y6 & y7 & y8 & y10 & y11 & y12 & z13 & z14 & z15 & y16 & y17 & y21 & y22 & y28 & y29 & ->
                                                & MU3 & WM3 & MI3 & STK3 & ST3 & FR3 & ZS3 & ZSH3) & Hc3'). clear Hc3.
    set (X2 := set_strm (set_window X w') (P.Zg_fw_model.rbn_strm X l n)).
    pose proof (GINV_walk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 me _ X2 m2 m3 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv G2 MU3 WM3 MI3 STK3 FR3 ZSH3 (DST_set_strmA m3 L _ _ ST3) ZS3) as G3.

    pose proof (read_buf_wf wsG hsG X (ds_strstart X + ds_lookahead X) more FW eq_refl ltac:(lia) ltac:(lia)) as RW.
    cbv zeta in RW. rewrite (P.Zg_fw_model.read_buf_eqn_any X _ more n En ltac:(lia)) in RW. cbn [fst snd] in RW.
    rewrite TIE1 in RW. fold l in RW. fold w' in RW. fold X2 in RW. destruct RW as (FW2 & _).
    rewrite (P.Zg_fw_model.fwB_gn_any X more n A1 En ltac:(lia)) in EQF. rewrite TIE1 in EQF. fold l in EQF. fold w' in EQF. fold X2 in EQF.
    apply (glue_tailg X2 m3 zp1 zp2 zp3 zresv n y5 y6 y7 y8 y10 y11 y12 z13 z14 z15 y16 y17 y21 y22 y28 y29 F3 fc3 c3 G3 FW2);
      [lia| subst X2; dsred; lia| subst X2; dsred; rewrite ?P.Zg_fw_model.rbn_avail_in; intros; lia| exact EQF| exact Hc3'].
Qed.
End FWG.

Section THM.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Hypothesis ADL : adler32_specA.

Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Theorem fill_window_proofG : fill_window_cpsG RT.
Proof.
  unfold fill_window_cpsG.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d inp nout lo.
  intros FDO MST -> -> [ZS ST] DIN TIE ENV DEPTH CRED BEL IO INO FW AI31. intros T c Hc Hk.
  pose proof (denvAG_geom RT AF Σ m L _ _ _ _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_FW_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY. pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh &
    Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  assert (EU' : bv_unsigned (wz (sp_ + -320)) = sp_ + -320) by (apply unsigned_lit; lia).
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).

  pose proof (fill_window_eqgG wsG hsG d FW) as EQ1. pose proof (fwA_factsgG wsG hsG d FW) as FA.
  pose proof (proj1 (fw_more_eqgG wsG hsG d FW)) as EMQ. pose proof (proj2 (fw_more_eqgG wsG hsG d FW)) as RMQ.
  pose proof FW as FW'. destruct FW' as [Wws _ Wwl Wwsz Wpl _ Whs _ Whl _ _ Wins Wlook Wsl Wms _ Whw Wni Wai Winl Wti _ _ _ _ Wpb Whb Wib].

  pose proof (fwA_w0g RT AF Σ L d inp nout lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL IO LOW LV FW
                ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc zp1 zp2 zp3 zresv
                ST0 MI0 (af_client_consts RT AF Σ m ART0) ART0 ST ZS ZSH) as W.
  walk_cps W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & j0 & v8 & v16 & v24 & x15 & -> & MU1 & WM1 & MI1 & STK1 & FR1 & ST1 & ZS1 & ZSH1) & Hc1'). clear Hc1.
  pose proof (G_WC RT Σ L lo sp_ m ENV LV) as WC.
  assert (AM1 : forall m', munch (fw_W L wsG hsG lbG lo sp_) m1 m' -> wmono asegs m1 m' -> ART RT Σ m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ m m' (fw_W L wsG hsG lbG lo sp_) lo ART0 LOW); [| exact (wmono_trans _ _ _ _ WM1 WM)| exact WC].
    apply (munch_trans _ m m1 m'); [| exact MU]. eapply munch_weaken; [| exact MU1]. unfold sub_fp, fw_W. cbn [outside]. intros x Hx. lia. }
  assert (G1 : GINV RT Σ L wsG hsG lbG lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m d m1 zp1 zp2 zp3 zresv).
  { split; [exact AM1|]. split; [intros a Ha Ho; apply MU1; unfold fw_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [exact MI1|]. split; [exact STK1|]. split; [exact FR1|]. split; [exact ZSH1|]. split; [exact ST1| exact ZS1]. }
  pose proof (din_walk (ALLOC := ALLOC) L inp nout lo sp_ G_LO G_SPH IO m m1 DIN ltac:(eapply munch_weaken; [| exact
    MU1]; unfold sub_fp, fw_W; cbn [outside]; intros x Hx; lia)) as DIN1.
  unfold fwAG, moreAG in EQ1, FA. destruct (slide_condG wsG d) eqn:SC.
  -
    unfold slide_condG in SC. apply Z.leb_le in SC. rewrite EMQ in EQ1, FA.
    destruct FA as (FW1 & WR1 & ZS1' & _ & EM1 & _ & ZL1 & FULL1).
    set (more := P.Z_fw_model.fw_more0 d) in *. assert (Rm : 0 <= more <= 262) by (subst more; unfold P.Z_fw_model.fw_more0 in *; lia).
    pose proof FR1 as FRs. change (rw_cells asegs m1 (sp_ + -320) ((fwA_slots L wsG hsG lbG v8 v16 v24) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) in FRs.
    apply (proj1 (rw_cells_app m1 _ _ _)) in FRs as [FRs _].
    pose proof (fwA_wS1 RT AF Σ L d lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL LV FW t0 t1 t2 x15 t3 t4 F fc m1 j0 v8 v16 v24
                  (AM1 m1 (munch_refl _ m1) (wmono_refl asegs m1)) ST1 FRs SC) as W. fold more in W.
    walk_cps W c1 Hc1' Σ MST. intros c2 Hc2x. clear Hc1'.
    destruct (ASTA_unpack RT Σ _ _ c2 Hc2x) as (ms2 & -> & Hc2). clear Hc2x. unfold fwR in Hc2.

    pose proof (stg_win _ _ _ _ _ _ _ _ _ ST1) as Gwin. unfold dwinGs in Gwin.
    pose proof (u8arr_sub_bytes asegs m1 (dl_Aw L) _ (Z.to_nat wsG) (Z.to_nat (wsG - more)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
    replace (dl_Aw L + Z.of_nat (Z.to_nat wsG)) with (dl_Aw L + wsG) in SRC by lia.
    set (src := firstn (Z.to_nat (wsG - more)) (skipn (Z.to_nat wsG) (av8 (ds_window d) (2 * wsG)))) in *.
    assert (LBZ : Z.of_nat (length src) = wsG - more) by (subst src; rewrite length_firstn, length_skipn, av8_length; first [lia | geo_facts; lia]).
    apply (MCPY Σ PMc (wz FW_SLIDE_RA) (wz (sp_ + -320)) gp (wz TP_A) t0 t1 t2 (wz more) (wz (dl_As L + 180))
             (wz (dl_Aw L)) (wz (dl_Aw L + wsG)) (wz (wsG - more)) (wz wsG) (wz (Z.shiftr (dl_As L + 5932) 3)) x15 (wz wsG) (wz (dl_As L + 96))
             (wz SHB) (wz (dl_As L + 172)) (wz (dl_As L + 5932)) (wz 2) (wz wsG) (wz (dl_As L + 80)) (wz (Z.shiftr (dl_As L + 96) 3 + SHB)) (wz (dl_As L))
             (wz (dl_As L + 88)) (wz (dl_As L + 128)) t3 t4 (wz (dl_As L + 120)) (wz (dl_As L + 112)) F fc m1
             (dl_Aw L) (dl_Aw L + wsG) src lo FDO MST).
    + reflexivity. + reflexivity. + rewrite LBZ. reflexivity. + first [lia | geo_facts; lia]. + first [lia | geo_facts; lia]. + first [lia | geo_facts; lia].
    + exact SRC.
    + rewrite LBZ. exact (checked_src_live RT AF Σ m1 (wz (sp_ + -320)) lo (dl_Aw L) (2 * wsG) (dl_Aw L + wsG) (wsG - more) (AM1 m1 (munch_refl _ m1) (wmono_refl asegs m1))
                             (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) LOW).
    + rewrite LBZ. exact (checked_dst_live RT AF Σ m1 (wz (sp_ + -320)) (dl_Aw L) (2 * wsG) (dl_Aw L) (wsG - more) (AM1 m1 (munch_refl _ m1) (wmono_refl asegs m1))
                             (G_INw RT Σ L LV) ltac:(lia) ltac:(lia) ltac:(lia)).
    + rewrite LBZ. lia.
    + exact (AM1 m1 (munch_refl _ m1) (wmono_refl asegs m1)).
    + exact MI1.
    + unfold call_ok. rewrite EU'. split; [exact STK1|]. split; [exact LOW|]. unfold RT_STACK, USTACK_TOP in *. split; [lia|]. split; [lia|].
      clear - AL G_LO. Z.div_mod_to_equations. lia.
    + exact Hc2.
    + intros c3 Hc3. clear Hc2.
      destruct (ASTA_unpack RT Σ _ _ c3 Hc3) as (ms3 & (m2 & RS2 & RA2 & PRES2 & BS2) & Hc3'). clear Hc3.
      destruct RS2 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & ->).
      rewrite EU' in RA2, PRES2. rewrite LBZ in PRES2. unfold FW_SLIDE_RA in Hc3'. rewrite (ret_pc_even 0x89544) in Hc3' by lia.
      pose proof RA2 as (ART2 & MI2 & WM2 & STK2).
      destruct (G_icpt (ALLOC := ALLOC) RT AF Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m ENV G_LO
        G_LOS G_SPH LAY BEL LOW LV AL
                  d m1 m2 zp1 zp2 zp3 zresv (dl_Aw L) (wsG - more) G1 RA2 PRES2 ltac:(lia) ltac:(lia) ltac:(lia))
        as (AM2 & PRESm2 & WMe2 & _ & _ & FR2 & ZSH2 & ZS2 & AGs & AGp & AGh & AGb).

      assert (PRES2' : rt_pres_ex (rt_live RT Σ) (rt_frames RT Σ) (sp_ + -320) (dl_Aw L + 0) (wsG - more) m1 m2) by (rewrite Z.add_0_r; exact PRES2).
      assert (BS2' : bytes_at asegs m2 (dl_Aw L + 0) src) by (rewrite Z.add_0_r; exact BS2).
      pose proof (win_splice RT Σ m1 m2 L (av8 (ds_window d) (2 * wsG)) (sp_ + -320) 0 (wsG - more) src Gwin (av8_zlength (ds_window d) (2 * wsG) ltac:(lia))
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PRES2' (G_INw RT Σ L LV) BS2' LBZ WM2) as WIN2.
      change (Z.to_nat 0) with 0%nat in WIN2. cbn [firstn app Nat.add] in WIN2. subst src.
      rewrite <- (P.Z_fw_slide.av8_blit_down (ds_window d) (2 * wsG) wsG (wsG - more)) in WIN2 by lia.
      pose proof (DST_rewindow (ALLOC := ALLOC) m1 m2 L d _ ST1 AGs AGp AGh AGb WIN2 ltac:(rewrite arr_len_blit;
        reflexivity)) as DST2.
      assert (G2 : GINV RT Σ L wsG hsG lbG lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m
                     (set_window d (arr_blit (ds_window d) 0 (ds_window d) wsG (wsG - more))) m2 zp1 zp2 zp3 zresv).
      { split; [exact AM2|]. split; [exact PRESm2|]. split; [exact WMe2|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact FR2|]. split; [exact ZSH2|].
        split; [exact DST2| exact ZS2]. }
      pose proof (fwA_wS2g RT AF Σ L d inp nout lo sp_ gp (wz TP_A) G_LO G_LOS G_SPH LAY BEL IO LOW LV FW
                    u0 u1 u2 (wz (dl_Aw L)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 F2 fc m2 j0 v8 v16 v24 zp1 zp2 zp3 zresv s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra
                    AM2 DST2 FR2 ZS2 ZSH2 MI2 STK2 SC) as W. fold more in W.
      walk_cps W c3 Hc3' Σ MST. intros c4 Hc4. clear Hc3'.
      destruct (ASTA_unpack RT Σ _ _ c4 Hc4) as (ms4 & (m3 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & ->
                                                  & MU3 & WM3 & MI3 & STK3 & ST3 & FR3 & ZS3 & ZSH3) & Hc4'). clear Hc4.
      rewrite <- ZS1' in ZS3.
      pose proof (GINV_walk RT Σ L lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m _ (fw_slide d wsG more) m2 m3 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv
                    G2 MU3 WM3 MI3 STK3 FR3 ZSH3 ST3 ZS3) as G3.
      pose proof (din_walk L inp nout lo sp_ G_LO G_SPH IO m2 m3 (din_icpt (ALLOC := ALLOC) RT Σ L inp nout lo sp_ G_LO
        G_LOS G_SPH IO AL INO m1 m2 _ _ DIN1 PRES2 ltac:(lia) ltac:(lia)) MU3) as DIN3.
      apply (glue_readg RT AF MCPY MSET ADL Σ PMc L d inp nout lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m T FDO MST ENV G_LO DEPTH G_LOS G_SPH LAY BEL IO LOW LV AL INO Hk
               (fw_slide d wsG more) m3 zp1 zp2 zp3 zresv (more + wsG) y5 y6 y7 (wz (dl_As L + 5960)) y11 y12 y13 y14 y15 y16 y17 y28 y29 F2 fc c4
               G3 DIN3 FW1); [rewrite ZS1'; exact AI31| unfold P.Z_defl_iface.din_tie; rewrite ZS1'; exact TIE| subst more; lia| subst more; exact ZL1
              | subst more; exact FULL1| rewrite <- EQ1; reflexivity| exact Hc4'].
  -
    unfold slide_condG in SC. apply Z.leb_gt in SC.
    destruct FA as (_ & _ & _ & _ & EM0 & _ & ZL0 & FULL0).
    apply (glue_readg RT AF MCPY MSET ADL Σ PMc L d inp nout lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v8 v16 v24 m T FDO MST ENV G_LO DEPTH G_LOS G_SPH LAY BEL IO LOW LV AL INO Hk
             d m1 zp1 zp2 zp3 zresv (P.Z_fw_model.fw_more0 d) t0 t1 t2 (wz (wsG + -262 + wsG)) (wz (Z.shiftr (dl_As L + 112) 3)) (wz (ds_strstart d)) (wz wsG)
             (wz (Z.shiftr (dl_As L + 5932) 3)) x15 (wz wsG) (wz (dl_As L + 96)) t3 t4 F fc c1 G1 DIN1 FW AI31 TIE EM0 ZL0 FULL0); [rewrite <- EQ1; reflexivity| exact Hc1'].
Qed.
End THM.
