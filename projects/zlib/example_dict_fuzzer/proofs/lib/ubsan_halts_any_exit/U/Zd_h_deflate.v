(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; the faster step tactics of
   asan_agrees_alloc_forced_only/Lib/WalkMem.v are loaded; a comment that says nothing about the proof is taken
   out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Zd_stderr Zd_h_iface Zd_h_ikit Zd_h_arith Zd_h_dkit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac nm n t := first [t | fail 100 "premise" n].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Section TD.
  Variable R : zreps.
  Hypothesis TL : tdlib R.
  Variable X : tdcx.
  Hypothesis HX : tdhyp X.
  Local Notation ra := (td_ra X). Local Notation sp := (td_sp X). Local Notation gp := (td_gp X). Local Notation tp := (td_tp X).
  Local Notation S0 := (td_S0 X). Local Notation S1 := (td_S1 X). Local Notation S2 := (td_S2 X). Local Notation S3 := (td_S3 X).
  Local Notation S4 := (td_S4 X). Local Notation S5 := (td_S5 X). Local Notation S6 := (td_S6 X). Local Notation S7 := (td_S7 X).
  Local Notation S8 := (td_S8 X). Local Notation S9 := (td_S9 X). Local Notation S10 := (td_S10 X). Local Notation S11 := (td_S11 X).
  Local Notation LB := (td_LB X). Local Notation PC := (td_PC X). Local Notation D := (td_D X). Local Notation jd := (td_jd X).
  Local Notation d := (td_d X). Local Notation jc := (td_jc X). Local Notation jl := (td_jl X).
  Local Notation lo := (td_lo X). Local Notation B := (td_B X). Local Notation canary := (td_canary X).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -144).
  Notation n := (zlength d).
  Notation p := (pbyte d).
  Notation dict := (dictD d).

  Local Ltac tdctx :=
    pose proof (tl_DINIT R TL) as DINIT; pose proof (tl_DSETD R TL) as DSETD; pose proof (tl_DBOUND R TL) as DBOUND; pose proof (tl_DEFL R TL) as DEFL;
    pose proof (tl_DEND R TL) as DEND; pose proof (tl_DPRIV R TL) as DPRIV; pose proof (tl_RCALLOC R TL) as RCALLOC; pose proof (tl_CHK R TL) as CHK;
    pose proof (tl_FWR R TL) as FWR; pose proof (tl_HFRAME R TL) as HFRAME; pose proof (tl_HBR R TL) as HBR; pose proof (tl_HND R TL) as HND;
    pose proof (tl_HBD R TL) as HBD; pose proof (tl_MFSD R TL) as MFSD; pose proof (tl_MFW R TL) as MFW; pose proof (tl_MFRC R TL) as MFRC;
    pose proof (th_DLEN X HX) as DLEN; pose proof (th_DR X HX) as DR; pose proof (th_SPB X HX) as SPB;
    pose proof (th_B63 X HX) as B63; pose proof (th_LOC X HX) as LOC; pose proof (th_LOG X HX) as LOG; pose proof (th_LOSP X HX) as LOSP;
    pose proof (th_TP X HX) as TP; pose proof (th_SP16 X HX) as SP16; pose proof (th_D0 X HX) as D0; pose proof (th_D63 X HX) as D63;
    pose proof (th_PCLO X HX) as PCLO; pose proof (th_PCHI X HX) as PCHI; pose proof (th_PC8 X HX) as PC8;
    pose proof (th_DBLK X HX) as DBLK; pose proof (th_LBR X HX) as LBR.

  Lemma frame_split_d : forall m (jni jai p1 jti jno jao p2 jto jm js jr : list byte),
    rw_cells usegs m (usp + -144) [CB 8 jni; CB 4 jai; CB 4 p1; CB 8 jti; CB 8 jno; CB 4 jao; CB 4 p2; CB 8 jto;
                                   CB 8 jm; CB 8 js; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr;
                                   C8 S2; C8 S1; C8 S0; C8 ra] ->
    FRHI X m
    /\ exists ni ai ti no ao to (jmsg jstate : word),
         rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr]).
  Proof using TL HX.
    intros m jni jai p1 jti jno jao p2 jto jm js jr FR.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    apply (proj1 (rw_cells_app usegs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in FR. destruct FR as [FRS FRH].
    cbn [cells_size csize Nat.add] in FRH.
    replace (usp + -144 + Z.of_nat 112) with (usp + -32) in FRH by lia.
    split; [exact FRH|].
    pose proof FRS as [[WFS _] _]. cbn [cells_wf cell_wf] in WFS. destruct WFS as (L0 & L1 & Lp1 & L2 & L2b & L3 & Lp2 & L5 & L6 & L7 & _ & _ & _ & L8 & _).
    destruct (le8_of_bytes _ L0) as (ni & _ & Eni). destruct (le4_of_bytes _ L1) as (ai & _ & Eai).
    destruct (le8_of_bytes _ L2) as (ti & _ & Eti). destruct (le8_of_bytes _ L2b) as (no & _ & Eno). destruct (le4_of_bytes _ L3) as (ao & _ & Eao).
    destruct (le8_of_bytes _ L5) as (to & _ & Eto).
    destruct (le8_of_bytes _ L6) as (zmsg & _ & Emsg). destruct (le8_of_bytes _ L7) as (zst & _ & Est).
    exists ni, ai, ti, no, ao, to, (Z_to_bv 64 zmsg), (Z_to_bv 64 zst).
    eapply rw_cells_recast; [exact FRS| |].
    - unfold zs_pub. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - unfold zs_pub, wz. cbn [app cells_bytes cbytes]. rewrite Eni, Eai, Eti, Eno, Eao, Eto, Emsg, Est. reflexivity.
  Qed.

  Notation POST0 s m0 := (rtest_dict_deflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s LB PC D d lo B canary m0).

  Lemma outside_app : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
  Proof. induction W1 as [|[l h] W1 IH]; intros W2 x; cbn [app outside]; [tauto|]. rewrite IH. tauto. Qed.

  Lemma zl_statics_zh : forall (P : Z -> Prop) m m' (v1 v2 : word), zl_statics m -> agree_on P m m' ->
    (forall a, (ZL_RELRO_LO <= a < ZL_RELRO_HI) \/ (ZL_GOT_LO <= a < ZL_GOT_HI) \/ (ZL_MREPL <= a < ZL_MREPL + 4) -> P a) ->
    rw_cells usegs m' ZH_STATICS [C8 v1; C8 v2] -> zl_statics m'.
  Proof.
    intros P m m' v1 v2 (N1 & N2 & _ & MRP) AG HP ZH. unfold zl_statics.
    assert (TR : forall a : word, P (bv_unsigned a) -> m a = None -> m' a = None).
    { intros a Pa E. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2^64) in Ra.
      destruct (AG (bv_unsigned a) Ra Pa) as [E' _]. unfold wa in E'. rewrite Z_to_bv_bv_unsigned in E'. congruence. }
    split; [intros a Ha; apply TR; [apply HP; left; exact Ha| apply N1; exact Ha]|].
    split; [intros a Ha; apply TR; [apply HP; right; left; exact Ha| apply N2; exact Ha]|].
    split; [exists v1, v2; exact ZH|].
    eapply rw_cells_agree; [exact AG| exact MRP|]. intros a Ha. apply HP. right; right. unfold ZL_MREPL in *. cbn in Ha. lia.
  Qed.

  Lemma outside_blocks : forall (L : list block) a,
    (forall b, In b L -> a < blk_addr b \/ blk_addr b + blk_size b <= a) -> outside (map (fun b => (blk_addr b, blk_addr b + blk_size b)) L) a.
  Proof.
    induction L as [|b L IH]; intros a H; cbn [map outside]; [exact I|]. split.
    - pose proof (H b (or_introl eq_refl)). lia.
    - apply IH. intros b' Hb'. apply H. right. exact Hb'.
  Qed.

  Lemma land7_mod8 : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
  Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

  Theorem td_main : forall (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (s : PState) (errv : word),
    lx_env m0 s [] LB sp tp B lo errv canary -> zd_statics m0 D d jd -> bytes_at usegs m0 D (to_bytes d) ->
    rw_cells usegs m0 PC [C8 jc; C8 jl] -> frm0 fc ->
    implM usegs (test_dict_deflateD lops zd d) s (POST0 s m0)
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz PC) (wz (PC + 8)) a2 a3 a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz ZDH_TEST_DEFLATE) fc None m0 (seg_rom usegs)).
  Proof using TL HX.
    tdctx.
    intros until errv. intros ENV0 ZST0 DBY0 PCC0 FRM.
    pose proof ENV0 as (HP0 & _ & ZLS0 & _ & _ & AUX0 & _ & _ & ST0 & _ & _ & ERR0 & _ & MI0).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct DBLK as (bd & INBD & BD1 & BD2). pose proof (LBR bd INBD) as (_ & _ & _ & BDC & BDI).
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG. unfold ZDH_MAX in DLEN.
    pose proof (pbyte_range d DR) as PB.
    assert (DICL : 0 <= zlength dict <= 255 /\ zlength dict <= n).
    { unfold dictD, dictlen. generalize PB. generalize p. intros q Hq.
      unfold Prelim.ztake, Prelim.zlength, ZIface.zlength in *. rewrite length_firstn. destruct (Z.ltb_spec (Z.of_nat (length d)) q); lia. }
    assert (DICB : Forall (fun c => 0 <= c < 256) dict) by (unfold dictD, Prelim.ztake; apply Forall_firstn; exact DR).

    unfold test_dict_deflateD. cbn [bind ret lops Target.ops lib_malloc lib_free out_stderr out_stderr_fw unreachable must_malloc].
    fold lops. change (@Prelim.zlength Z) with (@ZIface.zlength Z). change (Prelim.zrepeat) with (@ZIface.zrepeat Z).
    unfold ZDH_TEST_DEFLATE. pose proof ZST0 as ZST0'. unfold zd_statics, ZDH_STATICS in ZST0. cbv beta delta [MallocRep.wz] in ZST0 |- *.
    assert (LD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; reflexivity).
    pose proof (munch_refl [(usp + -144, usp)] m0) as MU. pose proof (wmono_refl usegs m0) as WM.
    unfold implM. iprefix.
    zstep. carve_frame 144%nat ST0.
    apply (rw_cells_split_CB usegs _ _ [] 144 junk [] [8; 4; 4; 8; 8; 4; 4; 8; 8; 8; 8; 8; 8; 24; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 4 zstep.

    do 4 zstep.
    zstep. if_cases KN; zify_cond KN; [exfalso; rewrite ?unsigned_lit in KN by lia; lia|].
    zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (PBY : ov_read_bytes usegs mx (Z_to_bv 64 D) 1 = Some [Z_to_bv 8 p])
        by (eapply (u8ro_read usegs mx D (to_bytes d) 0); [exact DBY0| destruct d as [|b t]; [unfold zlength in DLEN; cbn in DLEN; lia| reflexivity]| lia| f_equal; lia])
    end.
    zstep. do 4 zstep.

    zs. zs. zs.
    try rename m1 into m1_old.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    destruct (frame_split_d m1 _ _ _ _ _ _ _ _ _ _ _ FR) as (FRH1 & (ni & ai & ti & no & ao & to & jmsg & jstate & FRS1)). clear FR.

    apply (param_block p); [exact PB|]. intros x10' x16'.

    do 6 zstep.
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (Z_to_bv 64 (usp + -144)) tp B lo errv canary).
    { eapply (lx_env_munch [(usp + -144, usp)] m0 m1); [exact HFRAME| exact ENV0| exact MU| exact WM| | rewrite E144| rewrite E144; lia| |].
      - lazymatch goal with |- mem_inv _ ?mm => idtac end. assumption.
      - assumption.
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    assert (PRES1 : lx_pres LB usp [(PC, PC + 16); LXW_ZD; LXW_STDERR] m0 m1).
    { eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HXc [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside]; [lia| |lia].
      destruct (LBR b Hb) as (_ & _ & _ & BC & _). lia. }

    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s (POST0 s m0) msx) end.
    set (POST := POST0 s m0).
    eapply implM_bind.
    { eapply (DINIT p PB) with (S := SS) (lo := lo) (B := B) (errv := errv) (canary := canary);
        [ exact PB | exact ENV1 | exact FRS1
        | unfold strm_in_frame, ZS_SIZEOF; rewrite E144; repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia
        | rewrite E144; unfold Z_DEFLATEINIT_STACK, RMALLOC_STACK; lia | rewrite E144; exact SPM | exact FRM
        | f_equal; lia | reflexivity | reflexivity
        | unfold wint, dwbits_arg; rewrite (Z.mod_small (8 + p mod 8)) by (clear; pose proof (Z.mod_pos_bound p 8 ltac:(lia)); lia); reflexivity
        | unfold wint, dmem; rewrite (Z.mod_small (1 + p mod 9)) by (clear; pose proof (Z.mod_pos_bound p 9 ltac:(lia)); lia); reflexivity
        | unfold wint, dstrat; rewrite (Z.mod_small (p mod 5)) by (clear; pose proof (Z.mod_pos_bound p 5 ltac:(lia)); lia); reflexivity
        | reflexivity | reflexivity ]. }
    cbv beta. intros r s2 ms2 PO. unfold deflateInit2_postD in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & PO).
    replace (ret_pc (Z_to_bv 64 0x160f8)) with (Z_to_bv 64 0x160f8) by (symmetry; rpc).
    destruct PO as (As & Aw & Ap & Ah & Ab & ((errv2 & ENV2) & FRM2 & LXP2 & ESO2 & EFA2) & -> & PUB2 & TI0 & TO0 & ZR2).
    rewrite E144 in LXP2. pose proof (agree_of_lx_pres _ _ _ _ _ LXP2) as AG2.
    set (LBz := blk5D p r As Aw Ap Ah Ab) in *.
    pose proof ENV2 as (HP2 & _ & ZLS2 & _ & _ & AUX2 & _ & _ & ST2 & _ & _ & ERR2 & _ & MI2). rewrite E144 in ST2.
    pose proof ZLS2 as (ZN1 & ZN2 & _ & MRP2). unfold ZL_MREPL in MRP2.

    destruct (dd_setdict zd (dd_init zd p) dict) as [ds1 rc1] eqn:ESD.
    destruct (rc1 =? ZApi.Z_OK) eqn:G1; cbn [negb]; [| apply implM_unr]. apply Z.eqb_eq in G1. subst rc1.
    set (bound := dd_bound zd ds1 n) in *.
    destruct ((0 <=? bound) && (bound <=? ZDB_MAX)) eqn:G2; cbn [negb]; [| apply implM_unr].
    apply andb_true_iff in G2. destruct G2 as [G2a G2b]. apply Z.leb_le in G2a, G2b. unfold ZDB_MAX in G2b.
    set (cl := 100 + 2 * bound) in *.
    pose proof (MFSD p dict PB DICB ltac:(lia)) as MF1. rewrite ESD in MF1. cbn [fst] in MF1. destruct MF1 as [TIN1 TOUT1].

    assert (FRH2 : Zd_h_dkit.FRHI X m2).
    { unfold Zd_h_dkit.FRHI in *. eapply rw_cells_agree; [exact AG2| exact FRH1|]. intros a Ha. cbn in Ha. apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    assert (ZST2 : rw_cells usegs m2 252608 [C8 (Z_to_bv 64 D); C4 (Z_to_bv 64 (zlength (dictD (norm8 d)))); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 jd)]).
    { eapply rw_cells_agree; [exact AG2| exact ZST0|]. intros a Ha. cbn in Ha. split.
      - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. lia.
      - right; right. unfold ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia. }
    assert (DBY2 : bytes_at usegs m2 D (to_bytes d)).
    { eapply bytes_at_agree; [exact AG2| exact DBY0|]. intros a Ha. rewrite to_bytes_len in Ha.
      eapply block_client; [exact INBD| unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
    assert (PCC2 : rw_cells usegs m2 PC [C8 jc; C8 jl]).
    { eapply rw_cells_agree; [exact AG2| exact PCC0|]. intros a Ha. cbn in Ha. apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    assert (PRES2 : lx_pres LB usp [(PC, PC + 16); LXW_ZD; LXW_STDERR] m0 m2).
    { eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_sub; [exact LXP2|]. intros a [HXc Hc]. split.
      - cbn [rin_ivs fst snd]. intros [Hi|[]]. unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |lia].
        destruct (LBR b Hb) as (_ & _ & _ & BC & _). lia.
      - destruct Hc as [Hc|[Hc|Hc]]; [left; lia| right; left; exact Hc| right; right; exact Hc]. }
    assert (LBZR : forall b, In b LBz -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP2). apply in_or_app. left. exact Hb. }
    assert (LBZD : forall b, In b LBz -> blk_addr b + blk_size b <= D \/ D + n <= blk_addr b).
    { intros b Hb. pose proof (heap_sep _ _ _ _ b bd HND HBD HP2 Hb INBD) as XX. lia. }
    rewrite (norm8_id d DR) in ZST2.

    change (wint ZApi.Z_OK) with (Z_to_bv 64 0).
    unfold implM. iprefix.
    zstep. if_false. zstep. zstep. zstep. zstep.

    assert (DICN : 0 <= dictlen p n <= n) by (clear - PB DLEN; unfold dictlen; destruct (Z.ltb_spec n p); lia).
    eapply evt_cut.
    { eapply DSETD with (S := SS) (DD := D) (LBz := LBz) (dict := dict) (ds := dd_init zd p) (lo := lo) (B := B)
                       (ni := ni) (ai := ai) (no := no) (ao := ao);
        rewrite ?TI0, ?TO0; unfold strm_in_frame, Z_DEFLATE_STACK, ZS_SIZEOF; rewrite ?E144;
        [ nm 1 ltac:(exact PUB2) | nm 2 ltac:(exact ZR2) | nm 25 ltac:(exact (MFW p PB))
        | nm 3 ltac:(unfold dictD; apply bytes_at_prefix; [exact DBY2| exact DICN]) | nm 4 ltac:(exact DICB) | nm 5 ltac:(exact D0) | nm 6 ltac:(lia) | nm 7 ltac:(lia)
        | nm 8 ltac:(lia) | nm 9 ltac:(lia)
        | nm 10 ltac:(lia) | nm 11 ltac:(intros b Hb; pose proof (LBZD b Hb); lia)
        | nm 12 ltac:(exact ZLS2)
        | nm 13 ltac:(repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia)
        | nm 14 ltac:(exact ST2) | nm 15 ltac:(exact LOC) | nm 16 ltac:(unfold GLOBALS_TOP; lia) | nm 17 ltac:(lia) | nm 18 ltac:(exact SPM)
        | nm 19 ltac:(lia) | nm 20 ltac:(exact B63) | nm 21 ltac:(exact MI2)
        | nm 22 ltac:(f_equal; lia) | nm 23 ltac:(reflexivity)
        | nm 24 ltac:(unfold sx32; f_equal; rewrite unsigned_lit by (clear - DICL; lia); apply swrap32_small; clear - DICL; lia) ]. }
    cbv beta. intros ms3 PO. unfold deflateSetDictionary_postD in PO. rewrite ESD in PO.
    destruct PO as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & p1' & p2' & -> & MU3 & WM3 & MI3 & ST3 & -> & PUB3 & ZR3).
    rewrite ?E144 in MU3, ST3.
    replace (ret_pc (Z_to_bv 64 0x1610c)) with (Z_to_bv 64 0x1610c) by (symmetry; rpc).
    pose proof (agree_on_of_munch _ _ _ MU3 WM3) as AG3.

    assert (OUT3 : forall a, (usp + -144 <= a /\ ~ (SS <= a < SS + ZS_SIZEOF)) \/ (0x10000 <= a < 0x5f000) ->
                   outside ([(lo, usp + -144); (SS, SS + ZS_SIZEOF)] ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) a).
    { intros a Ha. apply outside_app. split; [cbn [outside]; unfold ZS_SIZEOF in *; lia|].
      apply outside_blocks. intros b Hb. destruct (LBZR b Hb) as (_ & _ & _ & BC & BI). unfold ZS_SIZEOF in Ha. lia. }
    assert (FRH3 : Zd_h_dkit.FRHI X m3).
    { unfold Zd_h_dkit.FRHI in *. eapply rw_cells_agree; [exact AG3| exact FRH2|]. intros a Ha. cbn in Ha. apply OUT3. left. unfold ZS_SIZEOF. lia. }
    lazymatch type of ZST2 with rw_cells _ _ _ ?stc =>
      assert (ZST3 : rw_cells usegs m3 252608 stc) by (eapply rw_cells_agree; [exact AG3| exact ZST2|]; intros a Ha; cbn in Ha; apply OUT3; right; lia) end.
    assert (DBY3 : bytes_at usegs m3 D (to_bytes d)).
    { eapply bytes_at_agree; [exact AG3| exact DBY2|]. intros a Ha. rewrite to_bytes_len in Ha. apply outside_app. split.
      - cbn [outside]. unfold ZS_SIZEOF, zlength in *. lia.
      - apply outside_blocks. intros b Hb. pose proof (LBZD b Hb). unfold zlength in *. lia. }
    assert (PCC3 : rw_cells usegs m3 PC [C8 jc; C8 jl]).
    { eapply rw_cells_agree; [exact AG3| exact PCC2|]. intros a Ha. cbn in Ha. apply OUT3. left. unfold ZS_SIZEOF. lia. }
    assert (ENV3 : lx_env m3 s2 LBz LB (Z_to_bv 64 (usp + -144)) tp B lo errv2 canary).
    { eapply (lx_env_munch _ m2 m3); [exact HFRAME| exact ENV2| exact MU3| exact WM3| exact MI3| rewrite E144; exact ST3| rewrite E144; lia| |].
      - apply Forall_app. split; [| apply blocks_write_ok]. constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia| constructor].
      - intros a [Ha|Ha]; apply OUT3; [left; unfold ZS_SIZEOF; lia| right; lia]. }
    assert (PRES3 : lx_pres LB usp [(PC, PC + 16); LXW_ZD; LXW_STDERR] m0 m3).
    { eapply lx_pres_trans; [exact PRES2|]. eapply lx_pres_of_munch; [exact MU3| exact WM3|].
      intros a [HXc [Ha|[(b & Hb & Hr)|[Ha _]]]]; [apply OUT3; left; unfold ZS_SIZEOF; lia| | apply OUT3; right; lia].
      destruct (LBR b Hb) as (_ & _ & _ & BC & _).
      apply outside_app. split; [cbn [outside]; unfold ZS_SIZEOF; lia|].
      apply outside_blocks. intros b' Hb'. pose proof (heap_sep _ _ _ _ b' b HND HBD HP2 Hb' Hb). lia. }

    clear AG2 OUT3 AG3 FRH2 ZST2 DBY2 PCC2 PUB2 ZR2 MU3 WM3.
    unfold zs_pub in PUB3. cbv beta delta [MallocRep.wz] in PUB3.
    change (wint ZApi.Z_OK) with (Z_to_bv 64 0).
    zstep. if_false. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply DBOUND with (S := SS) (LBz := LBz) (ds := ds1) (n := n); unfold ZS_SIZEOF;
        [ exact ZR3 | lia | lia | lia | exact MI3 | f_equal; lia | reflexivity ]. }
    cbv beta. intros ms4 PO. unfold deflateBound_postD in PO. fold bound in PO.
    destruct PO as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & -> & ->).
    replace (ret_pc (Z_to_bv 64 0x1611c)) with (Z_to_bv 64 0x1611c) by (symmetry; rpc).

    pose proof (munch_refl [(PC, PC + 16)] m3) as MUp. pose proof (wmono_refl usegs m3) as WMp.
    zstep. if_cases KN1; zify_cond KN1; [exfalso; rewrite ?unsigned_lit in KN1 by lia; lia|].
    zstep. rewrite (land7_mod8 (PC + 8)) by (clear - PC8; Z.div_mod_to_equations; lia).
    zstep. if_false.
    zstep. zstep.
    replace (Z.shiftl bound 1 + 100) with cl by (rewrite Z.shiftl_mul_pow2, Z.pow_1_r by lia; lia).
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m4 end.
    assert (ENV4 : lx_env m4 s2 LBz LB (Z_to_bv 64 (usp + -144)) tp B lo errv2 canary).
    { eapply (lx_env_munch [(PC, PC + 16)] m3 m4); [exact HFRAME| exact ENV3| exact MUp| exact WMp| | rewrite E144| rewrite E144; lia| |].
      - lazymatch goal with |- mem_inv _ ?mm => idtac end. assumption.
      - assumption.
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MUp WMp) as AG4.
    pose proof ENV4 as (HP4 & _ & ZLS4 & _ & _ & AUX4 & _ & _ & ST4 & _ & _ & ERR4 & _ & MI4). rewrite ?E144 in ST4.
    pose proof ZLS4 as (_ & _ & _ & MRP4). unfold ZL_MREPL in MRP4.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s2 POST msx) end.
    apply implM_bind_assoc. eapply implM_bind.
    { eapply (RCALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 m4 s2 (LBz ++ LB) cl lo B errv2);
        rewrite ?E144; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP4 | exact AUX4 | lia | exact ST4 | exact LOC | lia | exact ERR4 | exact MRP4 | exact MI4 | exact TP | reflexivity | reflexivity | lia ]. }
    cbv beta. intros rr s5 ms5 PO. unfold rcalloc_post in PO.
    destruct PO as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m5 & errv5 & -> & MI5 & ST5 & ERR5 & AUX5 & HPR5 & EFA5 & ESO5 & RES).
    replace (ret_pc (Z_to_bv 64 0x1613c)) with (Z_to_bv 64 0x1613c) by (symmetry; rpc).
    rewrite ?E144 in ST5, HPR5.
    destruct rr as [cp|].
    2:{   unfold implM. rewrite mbind_munr. apply impl_ret_unr. }
    destruct RES as (U & -> & UR & HP5 & UZ5). pose proof UR as (U0 & _ & _ & UC & UI).
    apply implM_ret_bind. cbv beta.

    assert (HP5' : RHEAP s5 (LBz ++ (cp, U, cl) :: LB) m5).
    { eapply RHEAP_perm; [exact HP5|]. apply Permutation_middle. }
    assert (HPR5' : rheap_pres LB (usp + -144) m4 m5) by (eapply rheap_pres_weaken; [exact HPR5| lia| intros b Hb; apply in_or_app; right; exact Hb]).
    assert (ENV5 : lx_env m5 s5 LBz ((cp, U, cl) :: LB) (Z_to_bv 64 (usp + -144)) tp B lo errv5 canary).
    { eapply lx_env_blocks; [eapply (lx_env_heap m4 m5 s2 s5 _ (LBz ++ [(cp, U, cl)]) LB); rewrite ?E144;
        [exact ENV4| exact HPR5'| rewrite <- app_assoc; exact HP5'| exact MI5| exact ST5| exact ERR5| exact AUX5]| exact HP5']. }
    assert (SEPU : forall b, In b LB -> blk_addr b + blk_size b <= U \/ U + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep s5 [(cp, U, cl)] (LBz ++ LB) m5 (cp, U, cl) b HND HBD HP5 ltac:(left; reflexivity) ltac:(apply in_or_app; right; exact Hb)) as XX.
      cbn [blk_addr blk_size fst snd] in XX. lia. }
    assert (SEPUz : forall b, In b LBz -> blk_addr b + blk_size b <= U \/ U + cl <= blk_addr b).
    { intros b Hb. pose proof (heap_sep s5 [(cp, U, cl)] (LBz ++ LB) m5 (cp, U, cl) b HND HBD HP5 ltac:(left; reflexivity) ltac:(apply in_or_app; left; exact Hb)) as XX.
      cbn [blk_addr blk_size fst snd] in XX. lia. }
    pose proof (SEPU bd INBD) as BDU.
    pose proof (agree_of_heap_pres _ _ _ _ HPR5) as AG5.
    assert (FRH5 : Zd_h_dkit.FRHI X m5).
    { unfold Zd_h_dkit.FRHI in *. eapply rw_cells_agree; [exact AG5| eapply rw_cells_agree; [exact AG4| exact FRH3| intros a Ha; cbn in Ha; cbn [outside]; lia]|]. intros a Ha. cbn in Ha. left. lia. }

    lazymatch type of ZST3 with rw_cells _ _ _ ?stc =>
      assert (ZST5 : rw_cells usegs m5 252608 stc)
        by (eapply rw_cells_agree; [exact AG5| exact ZST3|];
            intros a Ha; cbn in Ha; right; left; split; [lia|];
            unfold ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP; lia) end.
    assert (DBY5 : bytes_at usegs m5 D (to_bytes d)).
    { first [ eapply bytes_at_agree; [exact AG5| exact DBY3|]
            | eapply bytes_at_agree; [exact AG5| eapply bytes_at_agree; [exact AG4| exact DBY3| intros a Ha; rewrite to_bytes_len in Ha; cbn [outside]; unfold zlength in *; lia]|] ].
      intros a Ha. rewrite to_bytes_len in Ha. right; right. exists bd. split; [apply in_or_app; right; exact INBD| unfold zlength in *; lia]. }
    lazymatch goal with H : rw_cells usegs m4 PC ?pcc |- _ =>
      assert (PCC5 : rw_cells usegs m5 PC pcc) by (eapply rw_cells_agree; [exact AG5| exact H|]; intros a Ha; cbn in Ha; left; lia); clear H end.
    lazymatch type of PUB3 with rw_cells _ _ _ ?pubc =>
      assert (PUB5 : rw_cells usegs m5 SS pubc)
        by (eapply rw_cells_agree; [exact AG5| exact PUB3|]; intros a Ha; cbn in Ha; left; lia) end.
    assert (ZR5 : zr_d R m5 SS LBz ds1).
    { refine (Private.keep SS (in_block LBz) (Private.direct in_block (zr_d R) usegs (zr_d_frame R) SS LBz ds1) m4 m5 (fun _ H => H)
        (Private.keep SS (in_block LBz) (Private.direct in_block (zr_d R) usegs (zr_d_frame R) SS LBz ds1) m3 m4 (fun _ H => H) ZR3 _) _).
      - intros a Ha Hin. refine (proj1 (AG4 a Ha _)). cbn [outside].
        destruct Hin as [Hin|(b & Hb & Hr)]; [change (SS + 48 <= a < SS + 112) in Hin; lia|]. destruct (LBZR b Hb) as (_ & _ & _ & BC & _). lia.
      - intros a Ha Hin. refine (proj1 (AG5 a Ha _)).
        destruct Hin as [Hin|(b & Hb & Hr)]; [left; change (SS + 48 <= a < SS + 112) in Hin; lia| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]]. }
    assert (PRES5 : lx_pres LB usp [(PC, PC + 16); LXW_ZD; LXW_STDERR] m0 m5).
    { eapply lx_pres_trans; [exact PRES3|]. eapply lx_pres_trans.
      - eapply lx_pres_of_munch; [exact MUp| exact WMp|]. intros a [HXc _]. cbn [outside]. cbn [rin_ivs fst snd] in HXc. lia.
      - eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres LB _ [(PC, PC + 16); LXW_ZD; LXW_STDERR]); exact HPR5'| lia| auto| auto]. }
    clear AG4 AG5 HPR5 HPR5' FRH3 ZST3 DBY3 PUB3 ZR3 ENV3 ENV4 HP4 ZLS4 AUX4 ST4 ERR4 MI4 MRP4 MUp WMp MI3 HP5. try clear ST3.

    destruct (DPRIV m5 SS LBz ds1 ZR5) as ((q0 & q1 & q2 & q3 & q4 & dt & p3 & resv & PRIV5) & ADR).
    replace (SS + 48) with (usp + -96) in PRIV5 by lia.

    pose proof (MFRC p dict d cl PB DICB ltac:(lia) DR ltac:(lia) ltac:(lia)) as RCR. rewrite ESD in RCR. cbn [fst] in RCR.
    destruct (dd_deflate zd d ds1 cl ZApi.Z_FINISH) as [[[ds2 consumed] bs] rc] eqn:EDD. cbv beta iota in RCR.
    destruct ((0 <=? consumed) && (consumed <=? n) && (zlength bs <=? cl)) eqn:G3; cbn [negb]; [| apply implM_unr].
    rewrite !andb_true_iff in G3. destruct G3 as [[G3a G3b] G3c]. apply Z.leb_le in G3a, G3b, G3c.
    assert (BS0 : 0 <= zlength bs) by (unfold zlength; lia).

    pose proof (munch_refl [(SS, SS + 48); (PC, PC + 16); (252608 + 24, 252608 + 32)] m5) as MUs. pose proof (wmono_refl usegs m5) as WMs.
    unfold implM. iprefix.
    zstep. if_cases KN2; zify_cond KN2; [exfalso; rewrite ?unsigned_lit in KN2 by lia; lia|].
    zstep. rewrite (land7_mod8 PC) by (clear - PC8; Z.div_mod_to_equations; lia).
    zstep. if_false.
    do 13 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m6 end.
    pose proof (agree_on_of_munch _ _ _ MUs WMs) as AG6.
    assert (UZ6 : u8arr usegs m6 U (to_bytes (zrepeat 0 cl))) by (rewrite to_bytes_zrepeat0; apply (u8arr_of_rw_cells usegs _ _ (Z.to_nat cl)); exact UZ5).
    assert (LUZ : zlength (zrepeat 0 cl) = cl) by (apply zlength_zrepeat; lia).
    pose proof ZST5 as ZH6. apply (proj1 (rw_cells_app usegs _ _ [_;_;_] _)) in ZH6. destruct ZH6 as [_ ZH6]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add] in ZH6.
    pose proof ENV5 as (_ & _ & ZLS5 & SEW5 & _).
    assert (ENV6 : lx_env m6 s5 LBz ((cp, U, cl) :: LB) (Z_to_bv 64 (usp + -144)) tp B lo errv5 canary).
    { eapply (lx_env_munch_gen _ m5 m6); [exact HFRAME| exact ENV5| exact MUs| exact WMs| exact MI5| rewrite E144; exact ST5| rewrite E144; lia| | | |].
      - constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia.
      - intros a Ha. cbn [outside]. unfold ZH_STATICS, stderr_addr in Ha. lia.
      - eapply stderr_wfile0_agree; [exact AG6| | exact SEW5]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia.
      - eexists. eexists. unfold ZH_STATICS. exact ZH6. }
    assert (ZLS6 : zl_statics m6).
    { eapply (zl_statics_zh _ m5 m6); [exact ZLS5| exact AG6| | unfold ZH_STATICS; exact ZH6].
      intros a Ha. cbn [outside]. unfold ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZL_MREPL in Ha. lia. }
    assert (ZR6 : zr_d R m6 SS LBz ds1).
    { refine (Private.keep SS (in_block LBz) (Private.direct in_block (zr_d R) usegs (zr_d_frame R) SS LBz ds1) m5 m6 (fun _ H => H) ZR5 _).
      intros a Ha Hin. refine (proj1 (AG6 a Ha _)). cbn [outside].
      destruct Hin as [Hin|(b & Hb & Hr)]; [change (SS + 48 <= a < SS + 112) in Hin; lia|]. destruct (LBZR b Hb) as (_ & _ & _ & BC & BI). lia. }
    pose proof ENV6 as (HP6 & _ & _ & _ & _ & _ & _ & _ & ST6 & _ & _ & _ & _ & MI6). rewrite ?E144 in ST6.

    eapply evt_cut.
    { eapply DEFL with (S := SS) (NI := D) (NO := U) (LBz := LBz) (inp := d) (oldc := zrepeat 0 cl) (ds := ds1) (ao := cl) (flush := ZApi.Z_FINISH) (lo := lo) (B := B);
        rewrite ?EDD; unfold strm_in_frame, Z_DEFLATE_STACK, ZS_SIZEOF; rewrite ?E144;
        [ nm 1 ltac:(unfold zs_pub; cbv beta delta [MallocRep.wz]; exact PUB5)
        | nm 2 ltac:(exact ZR6) | nm 3 ltac:(exact DBY5) | nm 4 ltac:(exact DR) | nm 5 ltac:(exact D0) | nm 6 ltac:(exact D63)
        | nm 7 ltac:(exact UZ6) | nm 8 ltac:(exact LUZ) | nm 9 ltac:(exact U0) | nm 10 ltac:(lia)
        | nm 11 ltac:(lia) | nm 12 ltac:(lia)
        | nm 13 ltac:(lia) | nm 14 ltac:(lia) | nm 15 ltac:(lia) | nm 16 ltac:(lia)
        | nm 17 ltac:(right; reflexivity)
        | nm 18 ltac:(lia)
        | nm 19 ltac:(lia) | nm 20 ltac:(lia) | nm 21 ltac:(exact UI)
        | nm 22 ltac:(exact SEPUz) | nm 23 ltac:(exact LBZD) | nm 24 ltac:(clear - BDU BD1 BD2; lia)
        | nm 25 ltac:(exact ZLS6)
        | nm 26 ltac:(repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia)
        | nm 27 ltac:(exact ST6) | nm 28 ltac:(exact LOC) | nm 29 ltac:(unfold GLOBALS_TOP; lia) | nm 30 ltac:(lia) | nm 31 ltac:(exact SPM)
        | nm 32 ltac:(lia) | nm 33 ltac:(exact B63) | nm 34 ltac:(exact MI6)
        | nm 35 ltac:(f_equal; lia) | nm 36 ltac:(reflexivity) ]. }
    cbv beta. intros ms7 PO. unfold deflate_postD in PO. rewrite EDD in PO.
    destruct PO as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & m7 & p1'' & p2'' & -> & MU7 & WM7 & MI7 & ST7 & -> & PUB7 & ZR7 & CARR7).
    rewrite ?E144 in MU7, ST7.
    replace (ret_pc (Z_to_bv 64 0x1617c)) with (Z_to_bv 64 0x1617c) by (symmetry; rpc).

    set (W7 := [(lo, usp + -144); (SS, SS + ZS_SIZEOF); (U, U + zlength bs)] ++ map (fun b => (blk_addr b, blk_addr b + blk_size b)) LBz) in MU7.
    assert (OUT7 : forall a, (usp + -144 <= a /\ ~ (SS <= a < SS + ZS_SIZEOF)) \/ (0x10000 <= a < 0x5f000)
                             \/ (a < lo /\ ~ (U <= a < U + cl) /\ (forall b, In b LBz -> ~ (blk_addr b <= a < blk_addr b + blk_size b))) -> outside W7 a).
    { intros a Ha. unfold W7. apply outside_app. split.
      - cbn [outside]. unfold ZS_SIZEOF in *. destruct Ha as [Ha|[Ha|(Ha & Hu & _)]]; [lia| lia|]. lia.
      - apply outside_blocks. intros b Hb. destruct (LBZR b Hb) as (_ & _ & BS0' & BC & BI).
        destruct Ha as [Ha|[Ha|(Ha & Hu & Hbz)]]; [unfold ZS_SIZEOF in Ha; lia| lia|]. pose proof (Hbz b Hb). lia. }
    pose proof (agree_on_of_munch _ _ _ MU7 WM7) as AG7.
    set (V := mkTdv m0 s r As Aw Ap Ah Ab cp U cl (bs ++ zrepeat 0 (cl - zlength bs)) (dd_adler zd ds1)).
    assert (HV : tdvh X V).
    { constructor; unfold V; cbn [dv_U dv_cl dv_cc dv_dictId dv_r dv_As dv_Aw dv_Ap dv_Ah dv_Ab].
      - exact UR.
      - cbv beta delta [ZIface.zlength ZIface.zrepeat Prelim.zlength Prelim.zrepeat] in G3c, BS0 |- *. rewrite length_app, repeat_length, Nat2Z.inj_add, Z2Nat.id by lia. lia.
      - unfold ZDB_MAX. lia.
      - exact ADR.
      - exact SEPU.
      - exact LBZR. }
    assert (DI7 : Zd_h_dkit.DENV X V m7 s5 fc2 LBz).
    { unfold Zd_h_dkit.DENV, V. cbn [dv_m0 dv_s0 dv_cp dv_U dv_cl dv_cc dv_dictId].
      split. { exists errv5. eapply (lx_env_munch W7 m6 m7); [exact HFRAME| exact ENV6| exact MU7| exact WM7| exact MI7| rewrite E144; exact ST7| rewrite E144; lia| |].
               - unfold W7. apply Forall_app. split; [| apply blocks_write_ok].
                 constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia|]. constructor; [| constructor].
                 right; right. exists (cp, U, cl). split; [apply in_or_app; right; left; reflexivity| cbn [fst snd blk_addr blk_size]; lia].
               - intros a [Ha|Ha]; apply OUT7; [| right; left; lia]. left. unfold ZS_SIZEOF. lia. }
      split. { unfold Zd_h_dkit.FRHI in *. eapply rw_cells_agree; [exact AG7| eapply rw_cells_agree; [exact AG6| exact FRH5| intros a Ha; cbn in Ha; cbn [outside]; lia]|].
               intros a Ha. cbn in Ha. apply OUT7. left. unfold ZS_SIZEOF. lia. }
      split. { unfold zd_statics, ZDH_STATICS. cbv beta delta [MallocRep.wz]. rewrite (norm8_id d DR).
               eapply rw_cells_agree; [exact AG7| exact ZST5|]. intros a Ha. cbn in Ha. apply OUT7. right; left. lia. }
      split. { eapply rw_cells_agree; [exact AG7| exact PCC5|]. intros a Ha. cbn in Ha. apply OUT7. left. unfold ZS_SIZEOF. lia. }
      split. { rewrite <- (zstore_zrepeat0 bs cl G3c). exact CARR7. }
      split. { eapply lx_pres_trans; [exact PRES5|]. eapply lx_pres_trans.
               - eapply (Zd_h_dkit.pres_munch R TL X HX V HV); [exact MUs| exact WMs|]. unfold V. cbn [dv_U dv_cl]. intros a Ha. cbn [outside]. unfold ZDH_STATICS, stderr_addr in Ha. lia.
               - eapply (Zd_h_dkit.pres_munch R TL X HX V HV); [exact MU7| exact WM7|]. unfold V. cbn [dv_U dv_cl]. intros a [Ha|[Ha|Ha]]; apply OUT7.
                 + left. unfold ZS_SIZEOF. lia.
                 + right; left. lia.
                 + right; right. destruct Ha as (Ha1 & Ha2 & Ha3 & (b0 & Hb0 & Hr0)). split; [exact Ha1|]. split; [exact Ha3|].
                   intros b Hb Hin. pose proof (heap_sep _ _ _ _ b b0 HND HBD HP6 Hb ltac:(right; exact Hb0)). lia. }
      split; [rewrite ESO5; exact ESO2|]. split; [rewrite EFA5; exact EFA2| exact FRM2]. }
    assert (PUBX : exists ni' ai' ti' no' ao' to' q1' q2', rw_cells usegs m7 SS (zs_pub ni' ai' ti' no' ao' to' q1' q2')) by (do 8 eexists; exact PUB7).
    clear OUT7 AG7 AG6 PRES5 FRH5 ZST5 PCC5 CARR7 PUB7 ENV6 ENV5 HP6 MUs WMs MU7 WM7 ZH6 UZ5 UZ6 PRIV5 PUB5 ZR6 ZR5 DBY5.

    zstep.
    destruct (Z.eq_dec rc ZApi.Z_STREAM_END) as [RC1|RC1].
    - subst rc. change (ZApi.Z_STREAM_END =? ZApi.Z_STREAM_END) with true. cbn [negb]. change (wint ZApi.Z_STREAM_END) with (Z_to_bv 64 1).
      zstep. if_false. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s5 POST msx) end.
      eapply (td_fin R TL X HX V HV); [exact DI7| exact ZR7| exact PUBX].
    - replace (rc =? ZApi.Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; exact RC1). cbn [negb].
      unfold ZApi.Z_STREAM_END in RC1.
      zstep. if_cases KA; zify_cond KA.
      2:{ exfalso. destruct (wint_cases rc RCR) as [[RC0 ERC]|[RC0 ERC]]; rewrite ?ERC in KA; rewrite ?unsigned_lit in KA by (clear; lia); lia. }
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s5 POST msx) end.
      eapply (td_msg3 R TL X HX V HV); [exact DI7| exact ZR7| exact PUBX].
  Qed.
End TD.

Theorem rtest_dict_deflate_proof : forall R : zreps, tdlib R -> rtest_dict_deflate_stmt.
Proof.
  intros R TL. unfold rtest_dict_deflate_stmt. intros until canary.
  intros ENV ZST POK DLEN PCC PCLO PCHI PC8 LOSP SP16 FRM -> ->.
  pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _ & TP & _). cbn [app] in HP.
  destruct POK as (DBY & DR & D0 & D63 & _ & PIN).
  destruct PIN as [EP|DBLK]; [exfalso; rewrite EP in DLEN; unfold zlength in DLEN; cbn in DLEN; lia|].
  assert (LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (tl_HBR R TL _ _ _ _ HP Hb)).
  set (X := mkTdcx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB PC D jd d jc jl lo B canary).
  assert (HX : tdhyp X) by (constructor; cbn; assumption).
  rewrite (norm8_id d DR).
  pose proof (td_main R TL X HX t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m s errv) as M.
  unfold X in M. cbn [td_ra td_sp td_gp td_tp td_S0 td_S1 td_S2 td_S3 td_S4 td_S5 td_S6 td_S7 td_S8 td_S9 td_S10 td_S11 td_LB td_PC td_D td_jd td_d td_jc td_jl td_lo td_B td_canary] in M.
  eapply M; [exact ENV| exact ZST| exact DBY| exact PCC| exact FRM].
Qed.
End WithCeiling0.
