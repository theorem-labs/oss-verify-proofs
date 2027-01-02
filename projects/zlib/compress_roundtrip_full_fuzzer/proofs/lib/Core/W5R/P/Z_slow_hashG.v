(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*         geometry unit g-Z_slow_hashG: prove each frozen W5R/P/ZGS_slow.v statement below (mmap-port template r2; the old
   script of W5R/P/Z_slow_hash.v is in in/guide/). Keep every Lemma name and type exactly as here. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_slow_hash.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 662e09497482af1554c4ec01bf62a28e *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_slow_frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_slow_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_slow_frameG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefFlushBlk13
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow2
  ubsan_halts.Z.RefDeflSlow3 ubsan_halts.Z.RefDeflSlow5 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeW
  ubsan_halts.Z.LmatchModel ubsan_halts.Z.ZCorollaries.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.ZGS_slow.

Local Ltac open_u16GG H :=
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.

Local Lemma zl_ranges : forall L WS HS LB, dlay_okG L WS HS LB ->
  (0 < dl_As L /\ dl_As L + 5968 < 2^62) /\ (0 < dl_Aw L /\ dl_Aw L + 2 * WS < 2^62)
  /\ (0 < dl_Ap L /\ dl_Ap L + 2 * WS < 2^62) /\ (0 < dl_Ah L /\ dl_Ah L + 2 * HS < 2^62)
  /\ (0 < dl_Ab L /\ dl_Ab L + 4 * LB < 2^62) /\ (0 < dl_S L /\ dl_S L + 112 < 2^63).
Proof.
  intros L WS HS LB H.
  destruct (lgo_s _ _ _ _ H) as (a1 & _ & a2 & _). destruct (lgo_w _ _ _ _ H) as (b1 & _ & b2 & _).
  destruct (lgo_p _ _ _ _ H) as (c1 & _ & c2 & _). destruct (lgo_h _ _ _ _ H) as (d1 & _ & d2 & _).
  destruct (lgo_b _ _ _ _ H) as (e1 & _ & e2 & _). destruct (lgo_S _ _ _ _ H) as (f1 & _ & f2).
  repeat split; lia.
Qed.

Local Ltac lay_openGG LAY :=
  let R := fresh "LAYR" in
  pose proof (zl_ranges _ _ _ _ LAY) as R;
  let a := fresh "Rs" in let b := fresh "Rw" in let c := fresh "Rp" in let d := fresh "Rh" in let e := fresh "Rb" in let f := fresh "RS" in
  destruct R as (a & b & c & d & e & f);
  let LK := fresh "LAYk" in pose proof LAY as LK; unfold apart, blk_ok in LK; destruct LK.
Local Ltac below_openGG BEL :=
  unfold dlay_belowG in BEL;
  let a := fresh "Bimg" in let b := fresh "Bs" in let c := fresh "Bw" in let d := fresh "Bp" in let e := fresh "Bh" in let f := fresh "Bb" in let g := fresh "BS" in
  destruct BEL as (a & b & c & d & e & f & g).
Local Ltac io_openGG IO :=
  let a := fresh "IOi" in let b := fresh "IOo" in
  pose proof (iog_ni _ _ _ _ _ _ _ IO) as a; pose proof (iog_no _ _ _ _ _ _ _ IO) as b.

Local Ltac close_lensGG LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; dsred; rewrite ?arr_len_set;
  [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| exact l13].

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_lmatch_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Definition Z_LONGEST_MATCHG : Z := (symaddr Symbols.Plain.s_longest_match).

Definition lm_post_genG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (dF : deflate_state) (res lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ DSTG m' L dF.

Section LMG.
Variables (WS HS LB : Z) (L : dlay) (d : deflate_state) (lo : Z).
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Let W := ds_window d.
Let ss := ds_strstart d.
Let la := ds_lookahead d.
Variable Hwb : forall i, 0 <= i < 2 * WS -> 0 <= arr_get (ds_window d) i < 256.
Variable Hpb : forall i, 0 <= i < WS -> 0 <= arr_get (ds_prev d) i < 65536.
Variable Hss : 0 <= ds_strstart d /\ ds_strstart d + 258 < 2 * WS.
Variable Hla : 0 <= ds_lookahead d < 2^31.
Variable HREST : forall m' ms, munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m' -> wmono psegs me m' ->
  dsA m' L (set_match_start d ms) -> DSTG m' L (set_match_start d ms).
Variable LOsp : lo <= bv_unsigned sp + -64.
Variable Bs : dl_As L + 5968 <= lo.
Variable Rs : 0 < dl_As L.
Variable HWS : 512 <= WS <= 32768.
Variable HPW : exists k, 0 <= k /\ WS = 2 ^ k.

Lemma lm_exitG : forall (msF bF : Z) (x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x28 x29 x30 x31 : word) (m : mem)
    (j8 h1 h2 h3 h4 h5 : list byte),
  rw_cells psegs m (dl_As L) (dsA_cells L (set_match_start d msF) h1 h2 h3 h4 h5) ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0] ->
  stk psegs m lo (bv_unsigned sp + -64) ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m -> wmono psegs me m -> mem_inv psegs m ->
  0 <= bF <= 258 ->
  evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (set_match_start d msF) (if bF <=? ds_lookahead d then bF else ds_lookahead d) lo me)
    (MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp x5 x6 x7 x8 x9 (wz (dl_As L)) x11 (wz bF) (wz (ds_lookahead d)) x14 x15 x16 x17 x18 x19 x20 x21 x22
             s7 s8 s9 s10 s11 x28 x29 x30 x31) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x220)%Z)) fc None m (seg_rom psegs)).
Proof using HREST Hla Hss LOsp.
  intros until h5. intros GA FR STK MU WM MI HB.
  unfold dsA_cells in GA.
  do 8 zs.
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { zs. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (wz bF) with (wz (if bF <=? ds_lookahead d then bF else ds_lookahead d))
        by (f_equal; destruct (Z.leb_spec bF (ds_lookahead d)); lia).
      apply evt_done. reflexivity.
    - zs. apply evt_done. repeat f_equal. destruct (Z.leb_spec bF (ds_lookahead d)); lia. }
  intros ms' ->.
  do 2 zs.
  release_frame FR STK (bv_unsigned sp).
  apply evt_done. unfold lm_post_genG. do 14 eexists. exists m.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  apply HREST; [exact MU| exact WM|]. exists h1, h2, h3, h4, h5. exact GA.
Qed.

Variables (nice limit : Z).
Definition lmRG (x8 x9 x11 x12 x18 x19 x20 x21 x22 x28 x31 : word) : bvmap 5 word :=
  mkR ra (wz (bv_unsigned sp + -64)) gp tp (wz (ds_w_mask d)) (wz (dl_Ap L)) (wz (dl_Aw L + ds_strstart d + 258)) x8 x9 (wz (dl_As L)) x11 x12
      (wz (ds_lookahead d)) (wz (dl_Aw L)) (wz (dl_Aw L + ds_strstart d)) (wz nice) (wz limit) x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 x28
      (wz (dl_Aw L + 5)) (wz 250) x31.

Variable RAw : 0 < dl_Aw L /\ dl_Aw L + 2 * WS < 2^62.

Ltac lm_cmpG Gwin i cur k :=
  pose proof (Hwb (ds_strstart d + i + k) ltac:(lia)); pose proof (Hwb (cur + i + k) ltac:(lia));
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + i + k) ltac:(assumption);
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (cur + i + k) ltac:(assumption).

Ltac lm_misG HN HU LEN ptr lenv flip :=
  rewrite ?swrap32_mod64 by lia;
  replace (wz (ptr - (dl_Aw L + ds_strstart d + 258) + 258)) with (wz lenv) by (f_equal; lia);
  replace (wz (ptr - (dl_Aw L + ds_strstart d + 258))) with (wz (lenv - 258)) by (f_equal; lia);
  rewrite <- LEN;
  zs; let KB := fresh "KB" in if_cases KB;
  [ zify_cond KB; rewrite ?signed_wz in KB by lia;
    lazymatch flip with false => apply HU; lia | true => apply HN; lia end
  | zify_cond KB; rewrite ?signed_wz in KB by lia;
    lazymatch flip with false => zs; apply HN; lia | true => apply HU; lia end ].

Lemma lm_innerG : forall (Q : machine_state -> Prop) (cur best : Z) (x8 x28 x31 : word) (m : mem),
  u8arr psegs m (dl_Aw L) (av8 (ds_window d) (2 * WS)) -> 0 <= cur < ds_strstart d -> 0 <= best <= 258 ->
  (forall v9 v18 v19 v20 v21 v22, ~ best < lm_len (ds_window d) (ds_strstart d) cur ->
     evt psegs Q (MS (lmRG x8 v9 (wz cur) (wz best) v18 v19 v20 v21 v22 x28 x31) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x204)%Z)) fc None m (seg_rom psegs))) ->
  (forall v19 v20 v21 v22, best < lm_len (ds_window d) (ds_strstart d) cur ->
     evt psegs Q (MS (lmRG x8 (wz (lm_len (ds_window d) (ds_strstart d) cur)) (wz cur) (wz best) (wz (lm_len (ds_window d) (ds_strstart d) cur - 258)) v19 v20 v21 v22 x28 x31)
                     F (wz (symaddr (Symbols.Plain.s_longest_match + 0x1e4)%Z)) fc None m (seg_rom psegs))) ->
  forall (n : nat) (i : Z) (v19 v20 v21 v22 : word), (1 <= n <= 32)%nat -> i = 8 * (32 - Z.of_nat n) ->
  lm_cmp_loop (S n) (ds_window d) (ds_strstart d + 2 + i) (cur + 2 + i) (ds_strstart d + 258) = lm_len (ds_window d) (ds_strstart d) cur + ds_strstart d ->
  evt psegs Q (MS (lmRG x8 (wz (dl_Aw L + 5 + cur)) (wz cur) (wz best) (wz i) v19 v20 v21 v22 x28 x31) F (wz (symaddr (Symbols.Plain.s_longest_match + 0xcc)%Z)) fc None m (seg_rom psegs)).
Proof using Hla Hss Hwb RAw.
  intros Q cur best x8 x28 x31 m Gwin Hcur Hbest HN HU.
  induction n as [|n IH]; intros i v19 v20 v21 v22 Hn Hi RES; [lia|].
  pose proof (lm_len_bound (ds_window d) (ds_strstart d) cur) as LBnd.
  unfold lmRG in *.
  do 2 zs.
  lm_cmpG Gwin i cur 3. zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 3).
    { rewrite (cmp_round_mis _ _ _ _ _ 1%nat) in RES; [change (Z.of_nat 1) with 1 in RES; lia| lia| change (Z.of_nat 1) with 1; intros t Ht; lia|].
      change (Z.of_nat 1) with 1. replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia. replace (cur + 2 + i + 1) with (cur + i + 3) by lia. exact K1. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 3) (i + 3) false. }
  assert (E1 : arr_get (ds_window d) (ds_strstart d + 2 + i + 1) = arr_get (ds_window d) (cur + 2 + i + 1))
    by (replace (ds_strstart d + 2 + i + 1) with (ds_strstart d + i + 3) by lia; replace (cur + 2 + i + 1) with (cur + i + 3) by lia; exact K1).
  lm_cmpG Gwin i cur 4. zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 4).
    { rewrite (cmp_round_mis _ _ _ _ _ 2%nat) in RES; [change (Z.of_nat 2) with 2 in RES; lia| lia| change (Z.of_nat 2) with 2; intros t Ht; assert (C : t = 1) by lia; subst t; assumption|].
      change (Z.of_nat 2) with 2. replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia. replace (cur + 2 + i + 2) with (cur + i + 4) by lia. exact K2. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 4) (i + 4) false. }
  assert (E2 : arr_get (ds_window d) (ds_strstart d + 2 + i + 2) = arr_get (ds_window d) (cur + 2 + i + 2))
    by (replace (ds_strstart d + 2 + i + 2) with (ds_strstart d + i + 4) by lia; replace (cur + 2 + i + 2) with (cur + i + 4) by lia; exact K2).
  lm_cmpG Gwin i cur 5. zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 5).
    { rewrite (cmp_round_mis _ _ _ _ _ 3%nat) in RES; [change (Z.of_nat 3) with 3 in RES; lia| lia| change (Z.of_nat 3) with 3; intros t Ht; assert (C : t = 1 \/ t = 2) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 3) with 3. replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia. replace (cur + 2 + i + 3) with (cur + i + 5) by lia. exact K3. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 5) (i + 5) false. }
  assert (E3 : arr_get (ds_window d) (ds_strstart d + 2 + i + 3) = arr_get (ds_window d) (cur + 2 + i + 3))
    by (replace (ds_strstart d + 2 + i + 3) with (ds_strstart d + i + 5) by lia; replace (cur + 2 + i + 3) with (cur + i + 5) by lia; exact K3).
  lm_cmpG Gwin i cur 6. zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 6).
    { rewrite (cmp_round_mis _ _ _ _ _ 4%nat) in RES; [change (Z.of_nat 4) with 4 in RES; lia| lia| change (Z.of_nat 4) with 4; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 4) with 4. replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia. replace (cur + 2 + i + 4) with (cur + i + 6) by lia. exact K4. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 6) (i + 6) false. }
  assert (E4 : arr_get (ds_window d) (ds_strstart d + 2 + i + 4) = arr_get (ds_window d) (cur + 2 + i + 4))
    by (replace (ds_strstart d + 2 + i + 4) with (ds_strstart d + i + 6) by lia; replace (cur + 2 + i + 4) with (cur + i + 6) by lia; exact K4).
  lm_cmpG Gwin i cur 7. zs. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 7).
    { rewrite (cmp_round_mis _ _ _ _ _ 5%nat) in RES; [change (Z.of_nat 5) with 5 in RES; lia| lia| change (Z.of_nat 5) with 5; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 5) with 5. replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia. replace (cur + 2 + i + 5) with (cur + i + 7) by lia. exact K5. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 7) (i + 7) false. }
  assert (E5 : arr_get (ds_window d) (ds_strstart d + 2 + i + 5) = arr_get (ds_window d) (cur + 2 + i + 5))
    by (replace (ds_strstart d + 2 + i + 5) with (ds_strstart d + i + 7) by lia; replace (cur + 2 + i + 5) with (cur + i + 7) by lia; exact K5).
  lm_cmpG Gwin i cur 8. zs. if_cases K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 8).
    { rewrite (cmp_round_mis _ _ _ _ _ 6%nat) in RES; [change (Z.of_nat 6) with 6 in RES; lia| lia| change (Z.of_nat 6) with 6; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 6) with 6. replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia. replace (cur + 2 + i + 6) with (cur + i + 8) by lia. exact K6. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 8) (i + 8) false. }
  assert (E6 : arr_get (ds_window d) (ds_strstart d + 2 + i + 6) = arr_get (ds_window d) (cur + 2 + i + 6))
    by (replace (ds_strstart d + 2 + i + 6) with (ds_strstart d + i + 8) by lia; replace (cur + 2 + i + 6) with (cur + i + 8) by lia; exact K6).
  lm_cmpG Gwin i cur 9. zs. if_cases K7; zify_cond K7; rewrite ?unsigned_lit in K7 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 9).
    { rewrite (cmp_round_mis _ _ _ _ _ 7%nat) in RES; [change (Z.of_nat 7) with 7 in RES; lia| lia| change (Z.of_nat 7) with 7; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 7) with 7. replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia. replace (cur + 2 + i + 7) with (cur + i + 9) by lia. exact K7. }
    do 3 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + i + 9) (i + 9) true. }
  assert (E7 : arr_get (ds_window d) (ds_strstart d + 2 + i + 7) = arr_get (ds_window d) (cur + 2 + i + 7))
    by (replace (ds_strstart d + 2 + i + 7) with (ds_strstart d + i + 9) by lia; replace (cur + 2 + i + 7) with (cur + i + 9) by lia; exact K7).
  lm_cmpG Gwin i cur 10. do 2 zs. if_cases K8; zify_cond K8; rewrite ?unsigned_lit in K8 by lia.
  { assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10).
    { rewrite (cmp_round_mis _ _ _ _ _ 8%nat) in RES; [change (Z.of_nat 8) with 8 in RES; lia| lia| change (Z.of_nat 8) with 8; intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption|].
      change (Z.of_nat 8) with 8. replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia. replace (cur + 2 + i + 8) with (cur + i + 10) by lia. exact K8. }
    do 4 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + (i + 8) + 2) (i + 10) false. }
  assert (E8 : arr_get (ds_window d) (ds_strstart d + 2 + i + 8) = arr_get (ds_window d) (cur + 2 + i + 8))
    by (replace (ds_strstart d + 2 + i + 8) with (ds_strstart d + i + 10) by lia; replace (cur + 2 + i + 8) with (cur + i + 10) by lia; exact K8).
  rewrite cmp_round_all in RES
    by (intros t Ht; assert (C : t = 1 \/ t = 2 \/ t = 3 \/ t = 4 \/ t = 5 \/ t = 6 \/ t = 7 \/ t = 8) by lia; repeat (destruct C as [C|C]; [subst t; assumption|]); subst t; assumption).
  do 3 zs. if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  -
    replace (i + 10 <? 258) with true in RES by (symmetry; apply Z.ltb_lt; lia).
    apply (IH (i + 8)); [lia| lia| exact RES].
  -
    replace (i + 10 <? 258) with false in RES by (symmetry; apply Z.ltb_ge; lia).
    assert (LEN : lm_len (ds_window d) (ds_strstart d) cur = i + 10) by lia.
    do 4 zs. lm_misG HN HU LEN (dl_Aw L + ds_strstart d + (i + 8) + 2) (i + 10) false.
Qed.

Variable Hnice : 0 <= nice <= 258.
Variable Hlimit : 0 <= limit < 65536.
Variable Hwm : ds_w_mask d = WS - 1.
Variable LAY : dlay_okG L WS HS LB.
Variable LW : Z.of_nat (length (av8 (ds_window d) (2 * WS))) = 2 * WS.
Variable L16 : Z.of_nat (length (u16s (av16 (ds_prev d) WS))) = 2 * WS.

Notation Kloop := (fun s' c ch b e1 e => longest_match_loop _ s' c ch b nice limit e1 e).

Lemma lm_loopG : forall (f : nat) (msk cur chain best se1 se : Z) (v9 v18 v19 v20 v21 v22 : word) (m : mem) (j8 h1 h2 h3 h4 h5 : list byte),
  rw_cells psegs m (dl_As L) (dsA_cells L (set_match_start d msk) h1 h2 h3 h4 h5) ->
  rw_cells psegs m (bv_unsigned sp + -64) [CB 8 j8; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0] ->
  stk psegs m lo (bv_unsigned sp + -64) ->
  munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m -> wmono psegs me m -> mem_inv psegs m ->
  u8arr psegs m (dl_Aw L) (av8 (ds_window d) (2 * WS)) -> u8arr psegs m (dl_Ap L) (u16s (av16 (ds_prev d) WS)) ->
  f = Z.to_nat chain -> 1 <= chain < 2^31 -> 0 <= best <= 258 -> 1 <= cur + best -> 0 <= se1 < 256 -> 0 <= se < 256 ->
  Forall (fun c => 0 <= c < ds_strstart d) (lm_curs f (set_match_start d msk) cur chain best nice limit se1 se) ->
  evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L
               (fst (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se))
               (if snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) <=? ds_lookahead d
                then snd (longest_match_loop f (set_match_start d msk) cur chain best nice limit se1 se) else ds_lookahead d) lo me)
    (MS (lmRG (wz se) v9 (wz cur) (wz best) v18 v19 v20 v21 v22 (wz chain) (wz se1)) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x94)%Z)) fc None m (seg_rom psegs)).
Proof.
  induction f as [|f IH]; intros until h5; intros GA FR STK MU WM MI Gwin Gprev Hf Hchain Hbest Hcb Hse1 Hse VIS; [lia|].
  rewrite lm_loop_S. rewrite lm_curs_S in VIS. apply Forall_cons_iff in VIS. destruct VIS as [Hcur VIS].
  remember (lm_tripG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                     (set_match_start d msk) cur chain best nice limit se1 se) as R eqn:ER.
  unfold lm_tripG in ER, VIS. cbv zeta in ER, VIS.
  change (ds_window (set_match_start d msk)) with (ds_window d) in *. change (ds_strstart (set_match_start d msk)) with (ds_strstart d) in *.
  change (ds_prev (set_match_start d msk)) with (ds_prev d) in *. change (ds_w_mask (set_match_start d msk)) with (ds_w_mask d) in *.
  change (set_match_start (set_match_start d msk) cur) with (set_match_start d cur) in *.

  assert (HNEXT : forall (msk' best' se1' se' : Z) (w9 w18 w19 w20 w21 w22 : word) (m' : mem) (k1 k2 k3 k4 k5 : list byte),
    rw_cells psegs m' (dl_As L) (dsA_cells L (set_match_start d msk') k1 k2 k3 k4 k5) ->
    rw_cells psegs m' (bv_unsigned sp + -64) [CB 8 j8; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0] ->
    stk psegs m' lo (bv_unsigned sp + -64) ->
    munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] me m' -> wmono psegs me m' -> mem_inv psegs m' ->
    u8arr psegs m' (dl_Aw L) (av8 (ds_window d) (2 * WS)) -> u8arr psegs m' (dl_Ap L) (u16s (av16 (ds_prev d) WS)) ->
    0 <= best' <= 258 -> 0 <= se1' < 256 -> 0 <= se' < 256 ->
    R = lm_restG (fun s' c ch b e1 e => longest_match_loop f s' c ch b nice limit e1 e) (fun s' b => (s', b))
                 (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se' ->
    Forall (fun c => 0 <= c < ds_strstart d)
      (lm_restG (fun s' c ch b e1 e => lm_curs f s' c ch b nice limit e1 e) (fun _ _ => []) (ds_prev d) (ds_w_mask d) limit (set_match_start d msk') cur chain best' se1' se') ->
    evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRG (wz se') w9 (wz cur) (wz best') w18 w19 w20 w21 w22 (wz chain) (wz se1')) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x204)%Z)) fc None m' (seg_rom psegs))).
  { intros until k5. intros GA' FR' STK' MU' WM' MI' Gwin' Gprev' Hb' He1' He' ER' VIS'.
    unfold lmRG.
    assert (RL : 0 <= Z.land cur (ds_w_mask d) < WS).
    { rewrite Hwm. destruct HPW as (k & Hk & Ek). assert (EO : WS - 1 = Z.ones k) by (rewrite Z.ones_equiv; lia).
      rewrite EO, Z.land_ones by lia. rewrite Ek. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia. }
    pose proof (Hpb (Z.land cur (ds_w_mask d)) RL) as RPV.
    assert (RWM : 0 <= ds_w_mask d < 2^31) by (rewrite Hwm; lia).
    do 3 zs. rewrite ?Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
    ld16 Gprev' (ds_prev d) WS (dl_Ap L) (Z.land cur (ds_w_mask d)) ltac:(assumption).
    unfold lm_restG in ER', VIS'. cbv zeta in ER', VIS'.
    zs. if_cases KX; zify_cond KX; rewrite ?unsigned_lit in KX by lia.
    -
      replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with false in ER' by (symmetry; apply Z.ltb_ge; lia).
      rewrite ER'. cbn [fst snd].
      eapply lm_exitG; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia].
    - replace (limit <? arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) with true in ER', VIS' by (symmetry; apply Z.ltb_lt; lia).
      rewrite wrap32_id in ER', VIS' by lia.
      do 2 zs. if_cases KC; zify_cond KC; rewrite ?unsigned_lit in KC by lia.
      +
        replace (chain - 1 =? 0) with false in ER', VIS' by (symmetry; apply Z.eqb_neq; lia). cbn [negb] in ER', VIS'.
        rewrite ER'. replace (wz (chain + -1)) with (wz (chain - 1)) by (f_equal; lia).
        eapply (IH msk' (arr_get (ds_prev d) (Z.land cur (ds_w_mask d))) (chain - 1) best' se1' se');
          [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| exact Gwin'| exact Gprev'| lia| lia| lia| lia| lia| lia| exact VIS'].
      + replace (chain - 1 =? 0) with true in ER' by (symmetry; apply Z.eqb_eq; lia). cbn [negb] in ER'.
        rewrite ER'. cbn [fst snd].
        eapply lm_exitG; [exact GA'| exact FR'| exact STK'| exact MU'| exact WM'| exact MI'| lia]. }
  assert (LBnd := lm_len_bound (ds_window d) (ds_strstart d) cur).

  assert (HUPD : forall w19 w20 w21 w22 : word, lm_early (ds_window d) (ds_strstart d) cur best se1 se = false ->
    best < lm_len (ds_window d) (ds_strstart d) cur ->
    evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRG (wz se) (wz (lm_len (ds_window d) (ds_strstart d) cur)) (wz cur) (wz best) (wz (lm_len (ds_window d) (ds_strstart d) cur - 258)) w19 w20 w21 w22 (wz chain) (wz se1))
          F (wz (symaddr (Symbols.Plain.s_longest_match + 0x1e4)%Z)) fc None m (seg_rom psegs))).
  { intros w19 w20 w21 w22 HEARLY HLT. unfold lmRG. unfold dsA_cells in GA.
    rewrite HEARLY in ER, VIS.
    remember (lm_len (ds_window d) (ds_strstart d) cur) as len eqn:Elen.
    replace (best <? len) with true in ER, VIS by (symmetry; apply Z.ltb_lt; lia).
    zs. zs. if_cases KN; zify_cond KN; rewrite ?signed_wz in KN by lia.
    -
      do 2 zs.
      replace (nice <=? len) with true in ER by (symmetry; apply Z.leb_le; lia).
      rewrite ER. cbn [fst snd].
      eapply (lm_exitG cur len); [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| lia].
    - replace (nice <=? len) with false in ER, VIS by (symmetry; apply Z.leb_gt; lia).
      pose proof (Hwb (ds_strstart d + len - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + len) ltac:(lia)).
      do 3 zs. rewrite swrap32_mod64 by lia.
      ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + len - 1) ltac:(assumption).
      ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + len) ltac:(assumption).
      zs.
      eapply (HNEXT cur len (arr_get (ds_window d) (ds_strstart d + len - 1)) (arr_get (ds_window d) (ds_strstart d + len)));
        [exact GA| exact FR| exact STK| exact MU| exact WM| eassumption| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }

  assert (HREJ : forall w9 w18 w19 w20 w21 w22 : word, lm_early (ds_window d) (ds_strstart d) cur best se1 se = true ->
    evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRG (wz se) w9 (wz cur) (wz best) w18 w19 w20 w21 w22 (wz chain) (wz se1)) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x204)%Z)) fc None m (seg_rom psegs))).
  { intros w9 w18 w19 w20 w21 w22 HE. rewrite HE in ER, VIS.
    eapply (HNEXT msk best se1 se); [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }
  assert (HNOLEN : forall w9 w18 w19 w20 w21 w22 : word, lm_early (ds_window d) (ds_strstart d) cur best se1 se = false ->
    ~ best < lm_len (ds_window d) (ds_strstart d) cur ->
    evt psegs (lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L R.1 (if R.2 <=? ds_lookahead d then R.2 else ds_lookahead d) lo me)
      (MS (lmRG (wz se) w9 (wz cur) (wz best) w18 w19 w20 w21 w22 (wz chain) (wz se1)) F (wz (symaddr (Symbols.Plain.s_longest_match + 0x204)%Z)) fc None m (seg_rom psegs))).
  { intros w9 w18 w19 w20 w21 w22 HE HL. rewrite HE in ER, VIS.
    replace (best <? lm_len (ds_window d) (ds_strstart d) cur) with false in ER, VIS by (symmetry; apply Z.ltb_ge; lia).
    eapply (HNEXT msk best se1 se); [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| lia| lia| lia| exact ER| exact VIS]. }
  clear HNEXT ER VIS IH.
  pose proof (Hwb (cur + best) ltac:(lia)). pose proof (Hwb (cur + best - 1) ltac:(lia)).
  pose proof (Hwb (ds_strstart d) ltac:(lia)). pose proof (Hwb cur ltac:(lia)).
  pose proof (Hwb (ds_strstart d + 1) ltac:(lia)). pose proof (Hwb (cur + 1) ltac:(lia)).
  unfold lmRG. do 2 zs.
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (cur + best) ltac:(assumption).
  zs. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best) =? se) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (cur + best - 1) ltac:(assumption).
  zs. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + best - 1) =? se1) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d) ltac:(assumption).
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) cur ltac:(assumption).
  zs. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) cur =? arr_get (ds_window d) (ds_strstart d)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + 1) ltac:(assumption).
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (cur + 1) ltac:(assumption).
  zs. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { eapply HREJ. unfold lm_early. replace (arr_get (ds_window d) (cur + 1) =? arr_get (ds_window d) (ds_strstart d + 1)) with false by (symmetry; apply Z.eqb_neq; lia).
    rewrite orb_true_r. reflexivity. }
  assert (HE : lm_early (ds_window d) (ds_strstart d) cur best se1 se = false).
  { unfold lm_early. rewrite !(proj2 (Z.eqb_eq _ _)) by lia. reflexivity. }
  do 2 zs.
  replace (wz 0) with (wz (8 * (32 - Z.of_nat 32))) by reflexivity.
  eapply (lm_innerG _ cur best (wz se) (wz chain) (wz se1) m Gwin ltac:(lia) Hbest) with (n := 32%nat) (i := 8 * (32 - Z.of_nat 32)).
  - intros. eapply HNOLEN; assumption.
  - intros. eapply HUPD; assumption.
  - lia.
  - reflexivity.
  - change (8 * (32 - Z.of_nat 32)) with 0. rewrite !Z.add_0_r. unfold lm_len. lia.
Qed.

End LMG.

(** gzio K1: the chain starts at cur *)
Lemma lm_curs_hdG : forall (P : Z -> Prop) f s c ch b n l e1 e, Forall P (lm_curs f s c ch b n l e1 e) -> P c.
Proof. intros P f s c ch b n l e1 e H. destruct f; cbn [lm_curs] in H; inversion H; assumption. Qed.

Definition lm_postG (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (d : deflate_state) (cur lo : Z) (m : mem) : machine_state -> Prop :=
  lm_post_genG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L (fst (longest_match d cur)) (snd (longest_match d cur)) lo m.

Lemma longest_match_specG : forall (WS HS LB : Z) (L : dlay) (d : deflate_state) (cur lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DSTG m L d -> mem_inv psegs m ->
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> dlay_belowG L WS HS LB lo (bv_unsigned sp) ->
  lm_ok d cur -> dszG d WS HS LB ->
  a0 = wz (dl_As L) -> a1 = wz cur ->
  evt psegs (lm_postG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L d cur lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_LONGEST_MATCHG) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros ST MI STK LO BEL LMOK DSZ -> ->. unfold Z_LONGEST_MATCHG.
  destruct DSZ as (ZSW & ZSH & ZSL).
  destruct LMOK as (Hwb & Hpb & Hs0 & Hs258 & Hwm & Hpl & Hnice & Hlook & Hgood & Hmc & Hch & Hcur & Hvis & Hres).
  assert (Hss1 : 1 <= ds_strstart d).
  { pose proof Hvis as Hv. unfold lm_visited in Hv. cbv zeta in Hv.
    pose proof (lm_curs_hdG _ _ _ _ _ _ _ _ _ _ Hv) as H1. cbv beta in H1. lia. }
  rewrite ZSW in Hwb, Hpb, Hs258, Hwm.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY GEO].
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). rewrite ZSW in Rgw. rewrite ZSH in Rgh. rewrite ZSL in Rgl.
  assert (HPW : exists k, 0 <= k /\ WS = 2 ^ k).
  { destruct GEO as (Wb & Ew & _). exists (ds_w_bits d). split; [lia|]. rewrite <- ZSW. exact Ew. }
  rewrite ZSW, ZSH, ZSL in LAY.
  pose proof LAY as LAYc. lay_openGG LAYc. below_openGG BEL.
  assert (HREST : forall m' ms, munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m m' -> wmono psegs m m' ->
            dsA m' L (set_match_start d ms) -> DSTG m' L (set_match_start d ms)).
  { intros m' ms MUx WMx GAx.
    pose proof (dwinG_munch m m' L d _ Gwin MUx WMx (ltac:(lia)) (ltac:(cbn [disjoint_from]; rewrite ?ZSW; slia))) as Gwin2.
    pose proof (dprevG_munch m m' L d _ Gprev MUx WMx (ltac:(lia)) (ltac:(cbn [disjoint_from]; rewrite ?ZSW; slia))) as Gprev2.
    pose proof (dheadG_munch m m' L d _ Ghead MUx WMx (ltac:(lia)) (ltac:(cbn [disjoint_from]; rewrite ?ZSH; slia))) as Ghead2.
    pose proof (dpendG_munch m m' L d _ Gpend MUx WMx (ltac:(lia)) (ltac:(cbn [disjoint_from]; rewrite ?ZSL; slia))) as Gpend2.
    clear GA. tr_groups MUx WMx.
    constructor; [exact GAx| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin2| exact Gprev2| exact Ghead2| exact Gpend2| close_lensGG LENS | (cbn; rewrite ZSW, ZSH, ZSL; exact LAY) | exact GEO]. }
  assert (HWS : 512 <= WS <= 32768) by lia.
  unfold dwinG in Gwin. unfold dprevG, u16arr in Gprev. rewrite ZSW in Gwin, Gprev.
  open_A GA. open_u16GG Gprev.
  pose proof (lng_win _ LENS) as Lwin.
  pose proof (av8_zlength (ds_window d) (2 * WS) ltac:(lia)) as LW.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (RWS : 0 <= ds_w_size d < 2^31) by lia.
  do 8 zs. do 9 zs. rewrite limit_mask by lia. do 2 zs.
  replace (Z.lxor (Z.b2z (ds_prev_length d <? ds_good_match d)) 1 ≪ 1) with (if ds_good_match d <=? ds_prev_length d then 2 else 0)
    by (destruct (Z.ltb_spec (ds_prev_length d) (ds_good_match d)); destruct (Z.leb_spec (ds_good_match d) (ds_prev_length d)); try lia; reflexivity).
  zs.
  eapply (evt_cut psegs (fun ms' => ms' = _)).
  { if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (wz (ds_nice_match d)) with (wz (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d))
        by (f_equal; destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
      apply evt_done. reflexivity.
    - zs. apply evt_done. repeat f_equal. destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia. }
  intros ms' ->.
  carve_frame 64%nat STK.
  do 8 zs. do 3 zs.
  pose proof (Hwb (ds_strstart d + ds_prev_length d - 1) ltac:(lia)). pose proof (Hwb (ds_strstart d + ds_prev_length d) ltac:(lia)).
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + ds_prev_length d - 1) ltac:(assumption).
  ld8 Gwin (ds_window d) (2 * WS) (dl_Aw L) (ds_strstart d + ds_prev_length d) ltac:(assumption).
  do 3 zs.
  set (chain0 := if ds_good_match d <=? ds_prev_length d then ds_max_chain_length d ≫ 2 else ds_max_chain_length d) in *.
  replace (wz (bv_swrap 32 (bv_wrap 32 (ds_max_chain_length d) ≫ ((if ds_good_match d <=? ds_prev_length d then 2 else 0) mod 32)))) with (wz chain0).
  2:{ f_equal. subst chain0. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. change (2 ^ 32) with 4294967296. rewrite (Z.mod_small (ds_max_chain_length d)) by lia.
      assert (SHh : 0 <= ds_max_chain_length d ≫ 2 <= ds_max_chain_length d).
      { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]. }
      destruct (ds_good_match d <=? ds_prev_length d).
      - change (2 mod 32) with 2. rewrite bv_swrap32_id by lia. reflexivity.
      - change (0 mod 32) with 0. rewrite Z.shiftr_0_r, bv_swrap32_id by lia. reflexivity. }
  assert (RCH : 1 <= chain0 < 2^31).
  { subst chain0. split; [exact Hch|]. destruct (ds_good_match d <=? ds_prev_length d); [|lia].
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. apply Z.div_lt_upper_bound; lia. }
  assert (VIS0 : Forall (fun c => 0 <= c < ds_strstart d)
            (lm_curs (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d)
               (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
               (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
               (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)))).
  { rewrite set_ms_self. exact Hvis. }
  assert (EQ : longest_match d cur =
               (let r := longest_match_loop (Z.to_nat chain0) (set_match_start d (ds_match_start d)) cur chain0 (ds_prev_length d)
                           (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
                           (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
                           (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)) in
                (fst r, if snd r <=? ds_lookahead d then snd r else ds_lookahead d))).
  { rewrite set_ms_self. unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta. fold chain0.
    replace (ds_w_size d - (258 + 3 + 1)) with (ds_w_size d - 262) by lia.
    match goal with |- context [longest_match_loop ?f ?s ?c ?ch ?b ?n ?l ?e1 ?e] =>
      destruct (longest_match_loop_ms f s c ch b n l e1 e) as [msF EF]; destruct (longest_match_loop f s c ch b n l e1 e) as [sF bF] end.
    cbn [fst snd] in *. subst sF. change (ds_lookahead (set_match_start d msF)) with (ds_lookahead d).
    destruct (bF <=? ds_lookahead d); reflexivity. }
  clearbody chain0.
  unfold lm_postG. rewrite EQ. cbv zeta. cbn [fst snd].
  assert (T1 : ds_w_mask d = WS - 1) by lia.
  assert (T2 : 0 < dl_Ap L /\ dl_Ap L + 2 * WS < 2^62) by lia.
  assert (T3 : 0 < dl_Aw L /\ dl_Aw L + 2 * WS < 2^62) by lia.
  assert (T4 : 0 <= (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d) <= 258) by (destruct (Z.ltb_spec (ds_lookahead d) (ds_nice_match d)); lia).
  assert (T5 : 0 <= (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0) < 65536) by (destruct (Z.ltb_spec (ds_w_size d - 262) (ds_strstart d)); lia).
  assert (T6 : 0 <= ds_strstart d /\ ds_strstart d + 258 < 2 * WS) by lia.
  assert (T7 : lo <= bv_unsigned sp + -64) by lia.
  assert (T8 : dl_As L + 5968 <= lo) by lia.
  assert (T9 : 0 < dl_As L) by lia.
  eapply (lm_loopG WS HS LB L d lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m Hwb Hpb T6 Hlook HREST T7 T8 T9 HWS HPW
            (if ds_lookahead d <? ds_nice_match d then ds_lookahead d else ds_nice_match d)
            (if ds_w_size d - 262 <? ds_strstart d then ds_strstart d - (ds_w_size d - 262) else 0)
            T3 T4 T5 T1 LAY LW L16
            (Z.to_nat chain0) (ds_match_start d) cur chain0 (ds_prev_length d)
            (arr_get (ds_window d) (ds_strstart d + ds_prev_length d - 1)) (arr_get (ds_window d) (ds_strstart d + ds_prev_length d)));
    [exact GA| exact FR| exact STK| exact MU| exact WM| exact MI| exact Gwin| exact Gprev| reflexivity| lia| lia| lia| lia| lia| exact VIS0].
Qed.

Local Ltac rwsz :=
  repeat (match goal with
    | H : ds_w_size ?s = ?x |- context [ds_w_size ?s] => rewrite H
    | H : ds_hash_size ?s = ?x |- context [ds_hash_size ?s] => rewrite H
    | H : ds_lit_bufsize ?s = ?x |- context [ds_lit_bufsize ?s] => rewrite H
  end).
Local Ltac unfap := repeat (match goal with H : apart _ _ _ _ |- _ => unfold apart in H end).
Local Ltac trG1 MU WM m1 m2 W :=
  repeat (match goal with
  | H : dwinG m1 ?L ?s |- _ =>
      let H2 := fresh "Hn" in
      pose proof (dwinG_munch m1 m2 L s W H MU WM ltac:(try dsred; rwsz; lia) ltac:(cbn [disjoint_from]; try dsred; rwsz; unfap; slia)) as H2; clear H; rename H2 into H
  | H : dprevG m1 ?L ?s |- _ =>
      let H2 := fresh "Hn" in
      pose proof (dprevG_munch m1 m2 L s W H MU WM ltac:(try dsred; rwsz; lia) ltac:(cbn [disjoint_from]; try dsred; rwsz; unfap; slia)) as H2; clear H; rename H2 into H
  | H : dheadG m1 ?L ?s |- _ =>
      let H2 := fresh "Hn" in
      pose proof (dheadG_munch m1 m2 L s W H MU WM ltac:(try dsred; rwsz; lia) ltac:(cbn [disjoint_from]; try dsred; rwsz; unfap; slia)) as H2; clear H; rename H2 into H
  | H : dpendG m1 ?L ?s |- _ =>
      let H2 := fresh "Hn" in
      pose proof (dpendG_munch m1 m2 L s W H MU WM ltac:(try dsred; rwsz; lia) ltac:(cbn [disjoint_from]; try dsred; rwsz; unfap; slia)) as H2; clear H; rename H2 into H
  end).
Local Ltac tr_groupsGG MU WM :=
  tr_groups MU WM;
  lazymatch type of MU with munch ?W ?m1 ?m2 => trG1 MU WM m1 m2 W end.

Lemma slow_hashG : slow_hash_stmtG.
Proof.
  unfold slow_hash_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q X SV LA3 HK.
  unfold KHG. intros until m'. intros (DR & DSZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI) E13.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  destruct DSZ as (SW & SH & SL).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO].
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). pose proof Gpend as GPc.
  rewrite SW in Rsl, Rwm, Rwb, Rpb. rewrite SH in Rhm, Rhb.
  open_A GA.
  unfold dprevG, u16arr in Gprev. rewrite SW in Gprev. unfold dheadG, u16arr in Ghead. rewrite SH in Ghead.
  unfold dpendG in Gpend. rewrite SL in Gpend.
  open_u16GG Gprev. open_u16GG Ghead.
  pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
  lay_openGG LAY. below_openGG BEL. pose proof IO as I0. io_openGG I0.
  unfold apart in lgo_pb.
  unfold slowR, Z_SLOW_HASH. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf.
  pose proof (wmono_refl psegs mA) as WMf.
  do 9 zs. rewrite ?Z.mod_small by lia.
  zs.
  ld8 Gwin (ds_window X) (2 * ds_w_size X) (dl_Aw L) (ds_strstart X + 2) ltac:(apply Rwb; lia).
  zs. zs. zs. zs. zs.
  rewrite (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia.
  pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2)) ltac:(lia)) as Rhv.
  remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) as h eqn:Eh.
  zs. zs. rewrite (shl32_shr31 h) by lia. zs.
  ld16 Ghead (ds_head X) HS (dl_Ah L) h ltac:(apply Rhb; lia).
  zs. zs. zs.
  rewrite (Z.land_comm (ds_w_mask X) (ds_strstart X)), Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  pose proof (LmatchModel.land_upper_both (ds_strstart X) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart X) (ds_w_mask X)) as pi eqn:Epi.
  st16 Gprev (ds_prev X) WS (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).
  zs.
  st16 Ghead (ds_head X) HS (dl_Ah L) h (wrap16 (ds_strstart X)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  do 4 zs. name_mem mB.
  tr_groups MUf WMf.
  pose proof (dwinG_munch mA mB L X _ Gwin MUf WMf (ltac:(lia)) (ltac:(cbn [disjoint_from]; slia))) as Gwin2.
  pose proof (dpendG_munch mA mB L X _ GPc MUf WMf (ltac:(lia)) (ltac:(cbn [disjoint_from]; slia))) as Gpend2.
  subst h pi. unfold KLMG in HK.
  eapply HK.
  split; [split|].
  - exact ZS.
  - unfold hash_st, ins_str. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac; exact E13]
      | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin2| (unfold dprevG, u16arr; simpl; rewrite <- SW in Gprev; exact Gprev)| (unfold dheadG, u16arr; simpl; rewrite <- SH in Ghead; exact Ghead)| exact Gpend2| close_lensGG LENS | exact LAY1 | exact GEO].
  - split; [unfold dszG, hash_st, ins_str; cbn; exact (conj SW (conj SH SL))|].
    split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|].
    split; [exact ROOM|].
    split; [exists j0; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma slow_lmG : slow_lm_stmtG.
Proof.
  unfold slow_lm_stmtG. intros L WS HS LB flush inp rest0 lo r F fc me CTX Q s hh Rpl Rlazy Rss ML2 Rhh Rstrat LMOK SVF HK.
  unfold KLMG. intros until m'. intros SI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  lay_openGG LAY. below_openGG BEL. pose proof IO as I0. io_openGG I0.
  unfold KDG in HK. unfold slowR in *. unfold Z_SLOW_DECIDE in HK.
  assert (C578 : forall (a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31 : word) (mm : mem),
    SINVG L WS HS LB flush rest0 lo r me (st_lm s hh) mm ->
    evt psegs Q (MS (mkR a1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) a5 a6 a7 (wz (dl_As L)) (wz flush) (wz (ds_match_length (st_lm s hh))) a11 a12 a13 a14 a15 a16 a17 a18 a19
      (wz 65535) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) a25 (wz 3) (wz (dl_As L + 2504)) a28 a29 a30 a31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x1d4)%Z)) fc None mm (seg_rom psegs))).
  { intros until mm. intros SIF. pose proof SIF as (DR & _). destruct DR as [_ ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    open_A GA.
    pose proof (si_pl _ SVF) as Rplf.
    zs. eapply HK. exact SIF. }
  pose proof SI as (DR & DSZ & DOUT & ROOM & (j0 & FR) & STK & MU & WM & MI).
  destruct DSZ as (SW & SH & SL).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. open_A GA.
  pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl). rewrite SW in Rgw.
  unfold slow_frame in FR. unfold slow_WG in MU.
  zstep. if_cases KH0; zify_cond KH0; rewrite ?unsigned_lit in KH0 by lia.
  -
    assert (EST : st_lm s hh = s) by (apply st_lm_false; unfold sl_lm_cond; replace (hh =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    rewrite EST in HK. rewrite ML2 in HK. eapply HK. exact SI.
  - zs. zs. zstep. if_cases KLZ; zify_cond KLZ; rewrite ?unsigned_lit in KLZ by lia.
    +
      assert (EST : st_lm s hh = s).
      { apply st_lm_false. unfold sl_lm_cond. replace (ds_prev_length s <? ds_max_lazy_match s) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity. }
      rewrite EST in C578. rewrite ML2 in C578. eapply C578. exact SI.
    + zs. zs. zs. zstep.
      if_cases KD0; zify_cond KD0; rewrite ?SW in KD0. rewrite ?sx32_wz, ?bv_swrap32_id in KD0 by lia.
      *
        assert (EST : st_lm s hh = s).
        { apply st_lm_false. unfold sl_lm_cond. rewrite SW.
          replace (wrap32 (ds_strstart s - hh) <=? WS - 262) with false; [rewrite andb_false_r; reflexivity|].
          symmetry. apply Z.leb_gt. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        rewrite EST in C578. try rewrite ML2 in C578. eapply C578. exact SI.
      * assert (CND : sl_lm_cond s hh = true).
        { unfold sl_lm_cond. rewrite SW.
          replace (hh =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (ds_prev_length s <? ds_max_lazy_match s) with true by (symmetry; apply Z.ltb_lt; lia).
          replace (wrap32 (ds_strstart s - hh) <=? WS - 262) with true; [reflexivity|].
          symmetry. apply Z.leb_le. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        pose proof (LMOK CND) as LM.
        assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
        pose proof SI as (DR0 & DSZ0 & _). destruct DR0 as [_ ST0].
        pose proof DSZ0 as (ZW0 & ZH0 & ZL0). pose proof (geoG_ranges _ (stg_geo _ _ _ _ ST0)) as (Rgw0 & Rgh0 & Rgl0). rewrite ZW0 in Rgw0. rewrite ZH0 in Rgh0. rewrite ZL0 in Rgl0.
        name_mem mA.
        pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -128); (dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl psegs mA) as WMf.
        clear GA.
        zs. zs.
        call (longest_match_specG WS HS LB L s hh lo).
        1:{ exact ST0. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ unfold dlay_belowG. rewrite ESP. lia. }
        1:{ exact LM. } 1:{ exact DSZ0. } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem mB. rewrite ESP in PC.
        assert (Rrl : 0 <= snd (longest_match s hh) <= 258) by (unfold lm_ok in LM; decompose [and] LM; lia).
        destruct (longest_match_ms s hh) as (ms & Ems).
        pose proof (st_lm_true s hh CND) as EST. cbv zeta in EST. rewrite Ems in EST, POST.
        remember (snd (longest_match s hh)) as rl eqn:Erl. clear Erl Ems.
        rewrite sl_filter_eq in EST.
        assert (Rms : 0 <= ms < 2^32) by (pose proof (si_ms _ SVF) as R0; rewrite EST in R0; destruct (_ && _) in R0; exact R0).
        destruct POST as [GA' GB' GC' GD' Glt' Gdt' Gbt' Gblc' Gheap' Gdep' Gwin' Gprev' Ghead' Gpend' LENS' LAY' GEO'].
        clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend ST0 LENS LAY1.
        tr_groupsGG MUf WMf.
        assert (DOUTB : dout mB L rest0 (ds_strm s)) by (apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
        clear MUf WMf DOUT.
        open_A GA'. dsred in GA'.
        pose proof (munch_refl [(dl_As L, dl_As L + 212)] mB) as MUf. pose proof (wmono_refl psegs mB) as WMf.
        zs. name_mem mC.
        tr_groupsGG MUf WMf.
        assert (DOUTC : dout mC L rest0 (ds_strm s)) by (apply (dout_munch _ mB mC L rest0 _ DOUTB ROOM MUf WMf); cbn [disjoint_from]; slia).
        clear MUf WMf DOUTB.
        remember (set_match_length (set_match_start s ms) rl) as s1 eqn:Es1.
        assert (SI1 : SINVG L WS HS LB flush rest0 lo r me s1 mC).
        { rewrite Es1. split; [split|].
          - exact ZS.
          - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
              | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
              | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensGG LENS' | exact LAY' | exact GEO'].
          - split; [unfold dszG; dsred; exact (conj ZW0 (conj ZH0 ZL0))|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
        assert (C550 : (rl <=? 5) && ((ds_strategy s =? 1) || (rl =? 3) && (4096 <? wrap32 (ds_strstart s - ms))) = true ->
          forall (a1 a5 a6 a7 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a25 a28 a29 a30 a31 : word),
          evt psegs Q (MS (mkR a1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) a5 a6 a7 (wz (dl_As L)) (wz flush) a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
            (wz 65535) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) a25 (wz 3) (wz (dl_As L + 2504)) a28 a29 a30 a31) F (wz (symaddr (Symbols.Plain.s_deflate_slow + 0x1ac)%Z)) fc None mC (seg_rom psegs))).
        { intros CT. intros. rewrite CT in EST.
          pose proof (munch_refl [(dl_As L, dl_As L + 212)] mC) as MUf. pose proof (wmono_refl psegs mC) as WMf.
          zs. zs. name_mem mD. zs.
          tr_groupsGG MUf WMf.
          assert (DOUTD : dout mD L rest0 (ds_strm s)) by (apply (dout_munch _ mC mD L rest0 _ DOUTC ROOM MUf WMf); cbn [disjoint_from]; slia).
          rewrite EST in C578. eapply C578.
          rewrite Es1. split; [split|].
          - exact ZS.
          - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
              | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
              | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensGG LENS' | exact LAY' | exact GEO'].
          - split; [unfold dszG; dsred; exact (conj ZW0 (conj ZH0 ZL0))|]. split; [exact DOUTD|]. split; [exact ROOM|]. split; [exists j0; exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
        pose proof (si_strat _ SVF) as Rst0.
        zs. zstep. if_cases KF1; zify_cond KF1; rewrite ?unsigned_lit in KF1 by lia.
        --
           replace (rl <=? 5) with false in EST by (symmetry; apply Z.leb_gt; lia). cbn [andb] in EST.
           rewrite EST in C578. rewrite Es1 in C578. eapply C578. rewrite <- Es1. exact SI1.
        -- zs. zs. zstep. if_cases KF2; zify_cond KF2; rewrite ?unsigned_lit in KF2 by lia.
           ++
              zstep. if_cases KF3; zify_cond KF3; rewrite ?unsigned_lit in KF3 by lia.
              **
                 replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                 replace (rl =? 3) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                 cbn [andb orb] in EST. rewrite andb_false_r in EST.
                 rewrite EST in C578. rewrite Es1 in C578. eapply C578. rewrite <- Es1. exact SI1.
              **
                 zs. zs. zs. zs. zstep.
                 if_cases KF4; zify_cond KF4.
                 ---
                     eapply C550. replace (rl <=? 5) with true by (symmetry; apply Z.leb_le; lia).
                     replace (rl =? 3) with true by (symmetry; apply Z.eqb_eq; lia).
                     replace (4096 <? wrap32 (ds_strstart s - ms)) with true; [rewrite orb_true_r; reflexivity|].
                     symmetry. apply Z.ltb_lt. pose proof (toofar_mach (ds_strstart s) ms Rms) as TF. lia.
                 --- zs.
                     replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
                     replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                     replace (4096 <? wrap32 (ds_strstart s - ms)) with false in EST.
                     2:{ symmetry. apply Z.ltb_ge. pose proof (toofar_mach (ds_strstart s) ms Rms) as TF. lia. }
                     rewrite andb_false_r in EST. cbn [andb orb] in EST.
                     assert (E3 : rl = 3) by lia. subst rl.
                     rewrite EST in C578. rewrite Es1 in C578.
                     eapply C578. rewrite <- Es1. exact SI1.
           ++
              eapply C550. replace (rl <=? 5) with true by (symmetry; apply Z.leb_le; lia).
              replace (ds_strategy s =? 1) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
Qed.
