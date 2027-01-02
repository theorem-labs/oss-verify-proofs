(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA_mid.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA_mid.v from live:BOBB/Z_trbtA_mid.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 555ebfc8d3676ef8d08e9014d3914f5a *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.TreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefBuildTree3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.GenCodesModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA10.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition STP_A (t : tree_id) : Z := match t with TL => Z_STATIC_LTREE | TD => Z_STATIC_DTREE | TB => 0 end.
Definition XP_A (t : tree_id) : Z := match t with TL => Z_EXTRA_LBITS | TD => Z_EXTRA_DBITS | TB => Z_EXTRA_BLBITS end.
Definition SDA_A (t : tree_id) : Z := match t with TL => 0xc0fe0 | TD => 0xc1020 | TB => 0xc1060 end.
Definition sdA_cells (t : tree_id) : list cell :=
  [C8 (wz (STP_A t)); C8 (wz (XP_A t)); C4 (wz (sd_extra_base t)); C4 (wz (sd_elems t)); C4 (wz (sd_max_length t));
   CB 4 [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]].

Lemma SDA_A_range : forall t, 0xc0fe0 <= SDA_A t <= 0xc1060. Proof. destruct t; cbn [SDA_A]; lia. Qed.
Lemma SDA_A_al32 : forall t, SDA_A t mod 32 = 0. Proof. destruct t; reflexivity. Qed.
Lemma STP_A_range : forall t, 0 <= STP_A t < 2 ^ 32. Proof. destruct t; cbn [STP_A]; unfold Z_STATIC_LTREE, Z_STATIC_DTREE; lia. Qed.
Lemma STP_A_mod4 : forall t, STP_A t mod 4 = 0. Proof. destruct t; reflexivity. Qed.
Lemma XP_A_range : forall t, 0 <= XP_A t < 2 ^ 32. Proof. destruct t; cbn [XP_A]; unfold Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS; lia. Qed.

Lemma bt_desc_facts : forall t, 2904 <= bt_desc t <= 2952 /\ bt_desc t mod 8 = 0.
Proof. destruct t; cbn [bt_desc]; (split; [lia| reflexivity]). Qed.
Lemma sd_ml_range : forall t, 7 <= sd_max_length t <= 15 /\ 0 <= sd_extra_base t <= 257.
Proof. destruct t; cbn [sd_max_length sd_extra_base]; unfold MAX_BITS, MAX_BL_BITS, LITERALS; lia. Qed.

Lemma sdesc_lib : forall t m, LIB_A m -> ro_cells bosegs m (SDA_A t) (sdA_cells t).
Proof.
  intros t m LB. destruct t; cbn [SDA_A sdA_cells STP_A XP_A sd_extra_base sd_elems sd_max_length];
    unfold LITERALS, L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS, Z_STATIC_LTREE, Z_STATIC_DTREE, Z_EXTRA_LBITS, Z_EXTRA_DBITS, Z_EXTRA_BLBITS.
  - exact (LIB_A_static_l_desc m LB).
  - exact (LIB_A_static_d_desc m LB).
  - exact (LIB_A_static_bl_desc m LB).
Qed.

Lemma client_static_sdesc : forall t x, SDA_A t <= x < SDA_A t + 32 -> client_static x /\ ~ (0xc5af0 <= x < 0xc6ab0).
Proof.
  intros t x Hx. pose proof (SDA_A_range t) as R. assert (C : 0xc0fe0 <= x < 0xc1000 \/ 0xc1020 <= x < 0xc1040 \/ 0xc1060 <= x < 0xc1080) by (destruct t; cbn [SDA_A] in Hx; lia).
  split; [| lia]. split.
  - exists 0xc0ea0, 0xc10a0. split; [left; reflexivity| lia].
  - intros (lo & hi & Hin & Hlh). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma static_ltree_dl_range : forall n, 0 <= n < 288 -> 0 <= arr_get static_ltree_dl n < 16.
Proof. intros n H. ztab_tac 288 (fun i => (0 <=? arr_get static_ltree_dl i) && (arr_get static_ltree_dl i <? 16)) H. lia. Qed.
Lemma static_dtree_dl_range : forall n, 0 <= n < 30 -> 0 <= arr_get static_dtree_dl n < 16.
Proof. intros n H. ztab_tac 30 (fun i => (0 <=? arr_get static_dtree_dl i) && (arr_get static_dtree_dl i <? 16)) H. lia. Qed.
Lemma extra_blbits_range : forall c, 0 <= c < 19 -> 0 <= arr_get extra_blbits_a c < 16.
Proof. intros c H. ztab_tac 19 (fun i => (0 <=? arr_get extra_blbits_a i) && (arr_get extra_blbits_a i <? 16)) H. lia. Qed.

Section Statics.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

Lemma shz_or_sdesc : forall t, shz_or RT Σ (SDA_A t) 32.
Proof using AF.
  intros t. pose proof (SDA_A_range t). pose proof (SDA_A_al32 t).
  apply (shz_or_static RT AF Σ (SDA_A t) 32); [lia| Z.div_mod_to_equations; lia| reflexivity| intros i Hi; apply (client_static_sdesc t); lia].
Qed.

Lemma shz_or_sltree : shz_or RT Σ Z_STATIC_LTREE 1152.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_LTREE 1152 1152 acc_lits_static_ltree); first [reflexivity| unfold Z_STATIC_LTREE; lia]. Qed.
Lemma shz_or_sdtree : shz_or RT Σ Z_STATIC_DTREE 120.
Proof using AF. apply (shz_or_lits RT AF Σ Z_STATIC_DTREE 120 120 acc_lits_static_dtree); first [reflexivity| unfold Z_STATIC_DTREE; lia]. Qed.

Lemma stree_viewA_of : forall t, stree_viewA RT Σ t (STP_A t).
Proof using AF.
  intros [| |]; cbn [STP_A].
  - right. split; [unfold Z_STATIC_LTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_LTREE 1152); [exact shz_or_sltree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_LTREE (avct static_ltree_fc static_ltree_dl 288) (2 * node + 1)); [apply rod_static_ltree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_ltree_dl_range. lia.
  - right. split; [unfold Z_STATIC_DTREE; lia|]. split; [reflexivity|]. split; [apply (shz_or_sub RT Σ Z_STATIC_DTREE 120); [exact shz_or_sdtree| lia| lia]|].
    intros mm node MI Hn. split.
    + apply (u16ro_read mm Z_STATIC_DTREE (avct static_dtree_fc static_dtree_dl 30) (2 * node + 1)); [apply rod_static_dtree; exact MI| apply avct_nth_dl; lia| lia| f_equal; lia].
    + cbn [stree_Len]. apply static_dtree_dl_range. lia.
  - left. split; reflexivity.
Qed.
End Statics.

Definition btA_slots (L : dlay) (T E Fr dsc mc : Z) (j8 j352 : list byte) : list cell :=
  [C8 (wz (Z.land (dl_As L + 5304) 7 + 3)); CB 136 j8; C8 (wz (Z.land (dl_As L + 5300) 7 + 3)); C8 (wz (Z.land (dl_As L + 3012) 7 + 3));
   C8 (wz (Fr + 32)); C8 (wz mc); C8 (wz Fr); C8 (wz (Z.shiftr Fr 3 + SHB)); C8 (wz (Z.shiftr (dsc + 8) 3 + SHB)); C8 (wz (dsc + 8)); C8 (wz (dl_As L + 2976))]
  ++ g216_slots Fr dsc ++ bt4_slots L T E ++ [CB 16 j352; C8 (wz Fr)].

Notation WFA L T N dsc x9 Fr lo :=
  [(Fr%Z, (Fr + 24)%Z); ((Z.shiftr Fr 3 + SHB)%Z, (Z.shiftr Fr 3 + SHB + 16)%Z); (lo%Z, bv_unsigned x9 + 376);
   ((dsc + 8)%Z, (dsc + 12)%Z); (T%Z, (T + 4 * N)%Z); (dl_As L + 3008, dl_As L + 5968)] (only parsing).

Definition btA_mid_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc Fr lo : Z) (hh : list byte)
    (x8 x9 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x12 x13 x16 x17 x23 x28 x29 x30 x31 : word)
                    (FC DL HP DP : arr) (HM mc OL SL node : Z) (h0 h1 h2 h3 h4 js4 j8 j352 : list byte) (m' : mem),
    ms' = MS (al4R L T 1 node x5 x6 x7 x8 x9 (wz (dl_As L + 5304)) (wz 1) x12 x13 x16 x17 x23 x28 x29 x30 x31 gp tp) F (wz ZA_BT_PARTB) fc None m' (seg_rom bosegs)
    /\ munch (WFA L T N dsc x9 Fr lo) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m' /\ stk bosegs m' lo (bv_unsigned x9)
    /\ rw_cells bosegs m' (bv_unsigned x9) (btA_slots L T (sd_elems t) Fr dsc mc j8 j352)
    /\ rw_cells bosegs m' Fr btF_hdr /\ rw_cells bosegs m' (Z.shiftr Fr 3 + SHB) (btF_sh0 js4)
    /\ u8arr bosegs m' T (u16s (avct FC DL N)) /\ u32arr bosegs m' (dl_As L + 3008) (av32 HP 573) /\ u8arr bosegs m' (dl_As L + 5308) (av8 DP 573)
    /\ rw_cells bosegs m' (dl_As L + 5300) [C4 (wz 1); C4 (wz HM)] /\ rw_cells bosegs m' (dl_As L + 5881) (bD_cells L s OL SL h0 h1 h2 h3 h4)
    /\ rw_cells bosegs m' dsc [C8 (wz T); C4 (wz mc); CB 4 hh; C8 (wz (SDA_A t))]
    /\ arr_len FC = N /\ arr_len DL = N /\ arr_len HP = 573 /\ arr_len DP = 573
    /\ 1 <= HM <= 571 /\ 0 <= arr_get HP 1 < N /\ -1 <= mc < sd_elems t
    /\ (forall k, HM - 1 + 1 <= k < 573 -> 0 <= arr_get (arr_set HP (HM - 1) (arr_get HP 1)) k < N)
    /\ (forall i, 0 <= i < N -> 0 <= arr_get DL i < 65536) /\ (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get DP i < 256)
    /\ 0 <= OL < 2^64 /\ 0 <= SL < 2^64
    /\ gb1_ok t mc 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc) (HM - 1 + 1) 0
    /\ (forall X10 ovf,
          gen_bitlen_loop1 573 (bt_upd s t FC (arr_set DL (arr_get HP 1) (wrap16 0)) (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (arr_fill (ds_bl_count s) 0 16 0) OL SL mc)
             t mc (sd_extra_base t) (sd_max_length t) (HM - 1 + 1) 0 = (X10, ovf) -> ovf <> 0 ->
          gb2_ok (sd_max_length t) 573 X10 ovf /\ gb3_ok t mc (Z.to_nat (sd_max_length t)) (gen_bitlen_loop2 573 X10 (sd_max_length t) ovf) (sd_max_length t) 573)
    /\ (forall i, 0 <= i <= mc -> 0 <= Len (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t i <= 15)
    /\ build_tree s t = gen_codes (gen_bitlen (bt_upd s t FC DL (arr_set HP (HM - 1) (arr_get HP 1)) 1 (HM - 1) DP (ds_bl_count s) OL SL mc) t) t mc.
