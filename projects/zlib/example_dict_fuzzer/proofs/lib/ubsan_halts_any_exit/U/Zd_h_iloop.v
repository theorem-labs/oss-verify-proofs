(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit F_memcmp Zh_kit Zg_zlib_iface Zg_zlib_ifaceN Zg_inflate_mem Zd_iface_infl Z_irep Zd_iglue Zd_stderr Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zd_h_ikit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD ZInflDict ZInflCheck RefInflateEqS RefInflateEqU InflateCallsD ZApiOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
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

Lemma zlength_zskipn' : forall (l : list Z) (j : Z), 0 <= j <= ZIface.zlength l -> ZIface.zlength (ZIface.zskipn j l) = ZIface.zlength l - j.
Proof. intros l j Hj. unfold ZIface.zlength, ZIface.zskipn in *. rewrite length_skipn. lia. Qed.

Lemma zfirstn_all' : forall (l : list Z) (j : Z), ZIface.zlength l <= j -> ZIface.zfirstn j l = l.
Proof. intros l j Hj. unfold ZIface.zlength, ZIface.zfirstn in *. apply firstn_all2. lia. Qed.

Lemma zskipn_zskipn' : forall (l : list Z) (a b : Z), 0 <= a -> 0 <= b -> ZIface.zskipn a (ZIface.zskipn b l) = ZIface.zskipn (b + a) l.
Proof. intros l a b Ha Hb. unfold ZIface.zskipn. rewrite skipn_skipn. f_equal. lia. Qed.

Lemma Forall_zskipn' : forall (P : Z -> Prop) (l : list Z) (j : Z), Forall P l -> Forall P (ZIface.zskipn j l).
Proof.
  intros P l j H. unfold ZIface.zskipn. generalize (Z.to_nat j) as q. intros q. revert l H. induction q as [|q IH]; intros l H; [exact H|].
  destruct H as [|a l' Ha Hl]; cbn; [constructor| apply IH; exact Hl].
Qed.

Lemma skipn_repeat' : forall {A} (a : A) (q m : nat), skipn q (repeat a m) = repeat a (m - q).
Proof. intros A a q. induction q as [|q IH]; intros [|m]; cbn; try reflexivity. apply IH. Qed.

Lemma uncomprD_step : forall (n : Z) (out bs : list Z), Prelim.zlength out + Prelim.zlength bs <= n ->
  zstore (out ++ Prelim.zrepeat 0 (n - Prelim.zlength out)) (Prelim.zlength out) bs = (out ++ bs) ++ Prelim.zrepeat 0 (n - Prelim.zlength (out ++ bs)).
Proof.
  intros n out bs Hle. unfold Prelim.zlength, Prelim.zrepeat in *. rewrite length_app.
  rewrite zstore_split' by (rewrite repeat_length; lia). rewrite skipn_repeat', <- app_assoc. do 3 f_equal. lia.
Qed.

Lemma zi_setdict_rc_range : forall x dict ok, - 2 ^ 31 <= snd (zi_setdict x dict ok) < 2 ^ 31.
Proof.
  intros x dict ok. unfold zi_setdict. pose proof (isetdict_p_rc_range (wans ok) (iz_s x) (iz_z x) dict) as H.
  destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[s' zr] b]. cbn [fst snd] in *. exact H.
Qed.
Lemma zi_setdict_strm : forall x dict ok, iz_z (fst (zi_setdict x dict ok)) = iz_z x.
Proof.
  intros x dict ok. unfold zi_setdict. pose proof (isetdict_p_strm (wans ok) (iz_s x) (iz_z x) dict) as H.
  destruct (isetdict_p (wans ok) (iz_s x) (iz_z x) dict) as [[s' zr] b]. cbn [fst snd iz_z] in *. exact H.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Section TI.
  Variable R : zreps.
  Hypothesis TL : tilib R.
  Variable X : ticx.
  Hypothesis HX : tihyp X.
  Variable V : tiv.
  Local Notation ra := (ti_ra X). Local Notation sp := (ti_sp X). Local Notation gp := (ti_gp X). Local Notation tp := (ti_tp X).
  Local Notation S0 := (ti_S0 X). Local Notation S1 := (ti_S1 X). Local Notation S2 := (ti_S2 X). Local Notation S3 := (ti_S3 X).
  Local Notation S4 := (ti_S4 X). Local Notation S5 := (ti_S5 X). Local Notation S6 := (ti_S6 X). Local Notation S7 := (ti_S7 X).
  Local Notation S8 := (ti_S8 X). Local Notation S9 := (ti_S9 X). Local Notation S10 := (ti_S10 X). Local Notation S11 := (ti_S11 X).
  Local Notation LB := (ti_LB X). Local Notation D := (ti_D X). Local Notation C := (ti_C X). Local Notation cl := (ti_cl X).
  Local Notation d := (ti_d X). Local Notation cc := (ti_cc X). Local Notation cp := (ti_cp X). Local Notation dictId := (ti_dictId X).
  Local Notation lo := (ti_lo X). Local Notation B := (ti_B X). Local Notation canary := (ti_canary X).
  Local Notation m0 := (iv_m0 V). Local Notation s0 := (iv_s0 V). Local Notation pst := (iv_pst V). Local Notation As := (iv_As V).
  Local Notation up := (iv_up V). Local Notation U := (iv_U V).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -152).
  Notation n := (zlength d).
  Notation dict := (dictD d).
  Local Notation EINV := (EINV X V). Local Notation IINV := (IINV R X V). Local Notation IEXIT := (IEXIT R X V).
  Local Notation FRLO := (FRLO X). Local Notation FRHI := (FRHI X).

  Local Ltac tictx :=
    pose proof (tl_ER R TL) as ER; pose proof (tl_IINIT R TL) as IINIT; pose proof (tl_INFL R TL) as INFL; pose proof (tl_ISETD R TL) as ISETD;
    pose proof (tl_IEND R TL) as IEND; pose proof (tl_RCALLOC R TL) as RCALLOC; pose proof (tl_RFREE R TL) as RFREE; pose proof (tl_CHK R TL) as CHK;
    pose proof (tl_FWR R TL) as FWR; pose proof (tl_HFRAME R TL) as HFRAME; pose proof (tl_HBR R TL) as HBR; pose proof (tl_HND R TL) as HND;
    pose proof (tl_HBD R TL) as HBD;
    pose proof (th_INC X HX) as INC; pose proof (th_DLEN X HX) as DLEN; pose proof (th_DR X HX) as DR; pose proof (th_CCR X HX) as CCR;
    pose proof (th_CCL X HX) as CCL; pose proof (th_CL31 X HX) as CL31; pose proof (th_DID X HX) as DID; pose proof (th_SPB X HX) as SPB;
    pose proof (th_B63 X HX) as B63; pose proof (th_LOC X HX) as LOC; pose proof (th_LOG X HX) as LOG; pose proof (th_LOSP X HX) as LOSP;
    pose proof (th_TP X HX) as TP; pose proof (th_SP16 X HX) as SP16; pose proof (th_D0 X HX) as D0; pose proof (th_D63 X HX) as D63;
    pose proof (th_CR X HX) as CR; pose proof (th_DC X HX) as DC; pose proof (th_DBLK X HX) as DBLK; pose proof (th_LBR X HX) as LBR.

  Notation TIST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
    (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz U) (wz ZDH_STATICS) a0 a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz 2) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom usegs)).

  Lemma ti_loop : forall (A : Type) (K : idlres zd -> M PState A) (POSTQ : A -> PState -> machine_state -> Prop),
    (forall x w Aw s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw ->
       implM usegs (K (ILDdone x w)) s POSTQ (TIST 0x16318 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)) ->
    (forall x w Aw s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw ->
       implM usegs (K (ILDbaddict w)) s POSTQ (TIST 0x16368 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m)) ->
    (forall rc x w Aw s (x1 t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw -> - 2^31 <= rc < 2^31 ->
       implM usegs (K (ILDerr rc w)) s POSTQ (TIST 0x162f8 x1 t0 t1 t2 a0 a1 a2 (wint rc) a4 a5 a6 a7 t3 t4 t5 t6 F fc m)) ->
    forall (fuel : nat) x w Aw s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    IINV m s fc x w Aw ->
    implM usegs (mbind (iloopD lops zd fuel dict dictId x w) K) s POSTQ
          (TIST 0x162b4 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX V.
    tictx.
    intros A K POSTQ KDONE KBAD KERR. induction fuel as [|f IH]; intros until m; intros INV.
    { cbn [iloopD unreachable lops Target.ops]. unfold implM. rewrite mbind_munr. apply impl_ret_unr. }
    cbn [iloopD]. cbn [bind ret unreachable lib_malloc lops Target.ops id_wants_window id_inflate id_adler id_setdict_asks id_setdict zd zinstD].
    pose proof INV as (EI & (p1 & p2 & k & TIK & KCL & PUB & EINP) & NOA & AO0 & TOUT & ZR & UARR & JXx).
    pose proof EI as ((errv & ENV) & (j0 & FRL) & FRH & ZST & DBY & CARR & PRES & ESO & EFA & FRM & UR & SEPU).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & CL0 & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG. unfold ZDH_MAX in DLEN.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    pose proof (SEPU _ INC) as SEPC. cbn [blk_addr blk_size fst snd] in SEPC.
    set (is := ids_is x) in *. set (ao := ids_ao x) in *. set (out := ids_out x) in *.
    assert (NO0 : 0 <= zlength out) by (unfold zlength; lia).

    set (ck := ZIface.zskipn (k - zs_total_in (iz_z is)) cc).
    assert (CKL : ZIface.zlength ck = cl - (k - zs_total_in (iz_z is))) by (unfold ck; rewrite zlength_zskipn'; [lia| rewrite CCL; lia]).
    assert (INPEQ : ZIface.zfirstn (cl - k) (ZIface.zskipn (zs_total_in (iz_z is)) ck) = ids_inp x).
    { unfold ck. rewrite zskipn_zskipn' by lia. replace (k - zs_total_in (iz_z is) + zs_total_in (iz_z is)) with k by lia. rewrite EINP. apply zfirstn_all'.
      rewrite zlength_zskipn'; [lia| rewrite CCL; lia]. }
    assert (CKR : Forall (fun c => 0 <= c < 256) ck) by (unfold ck; apply Forall_zskipn'; exact CCR).
    assert (CKA : u8arr usegs m (C + (k - zs_total_in (iz_z is))) (to_bytes ck)) by (unfold ck; apply u8arr_suffix; [exact CARR| rewrite CCL; lia]).
    assert (LOUT : Z.of_nat (length (uncomprD zd n x)) = n).
    { clear - NOA AO0. unfold uncomprD. subst ao out. cbv beta delta [Prelim.zrepeat ZIface.zrepeat Prelim.zlength ZIface.zlength] in *. rewrite length_app, repeat_length. lia. }
    assert (WEQ : i_wantsG ck is (cl - k) ao w = (zid_wants_window (ids_inp x) is ao && match w with None => true | Some _ => false end)).
    { unfold i_wantsG. rewrite zi_wantsG_of_zid, INPEQ. reflexivity. }

    unfold implM. iprefix. cbv beta delta [MallocRep.wz ZDH_STATICS].
    zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POSTQ msx) end.
    apply implM_bind_assoc. rewrite <- WEQ.
    eapply implM_bind.
    { eapply INFL with (S := SS) (C := C + (k - zs_total_in (iz_z is))) (U := U) (cl := cl - (k - zs_total_in (iz_z is))) (size := n) (comprc := ck)
                       (uc := uncomprD zd n x) (is := is) (ain := cl - k) (no := zlength out) (aout := ao) (w := w) (Aw := Aw) (sp_ := pst) (As := As)
                       (p1 := p1) (p2 := p2) (lo := lo) (B := B) (errv := errv) (canary := canary);
        unfold strm_in_frame, Z_INFLATE_STACK, RMALLOC_STACK, ZS_SIZEOF; cbn [i_total_in i_total_out the_zapi zinst]; rewrite ?E160;
        [ nm 1 ltac:(exact ENV)
        | nm 2 ltac:(replace (C + (k - zs_total_in (iz_z is)) + zs_total_in (iz_z is)) with (C + k) by lia; unfold zs_pub; cbv beta delta [MallocRep.wz]; unfold zs_pub in PUB; cbv beta delta [MallocRep.wz] in PUB; exact PUB)
        | nm 3 ltac:(exact ZR)
        | nm 4 ltac:(exists (cp, C, cl); split; [right; exact INC| cbn [blk_addr blk_size fst snd]; lia])
        | nm 5 ltac:(exact CKA) | nm 6 ltac:(exact CKL) | nm 7 ltac:(exact CKR)
        | nm 8 ltac:(exists (up, U, n); split; [left; reflexivity| split; reflexivity])
        | nm 9 ltac:(exact UARR) | nm 10 ltac:(cbv beta delta [ZIface.zlength Prelim.zlength] in LOUT |- *; exact LOUT)
        | nm 11 ltac:(lia) | nm 12 ltac:(lia) | nm 13 ltac:(lia) | nm 14 ltac:(lia)
        | nm 15 ltac:(lia) | nm 16 ltac:(lia) | nm 17 ltac:(lia) | nm 18 ltac:(lia) | nm 19 ltac:(lia) | nm 20 ltac:(lia)
        | nm 21 ltac:(lia)
        | nm 22 ltac:(repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia)
        | nm 23 ltac:(lia) | nm 24 ltac:(exact SPM) | nm 25 ltac:(exact FRM) | nm 26 ltac:(f_equal; lia) | nm 27 ltac:(reflexivity) ]. }
    cbv beta. intros r1 s' ms' PO. unfold inflate_postGN in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & p1' & p2' & Aw' & ni' & PO).
    change (i_inflate za) with zi_inflate in PO. rewrite zi_inflate_of_zid in PO. cbv zeta in PO.
    unfold i_okG, i_windowG in PO. rewrite INPEQ in PO. cbn [i_total_in i_total_out the_zapi zinst] in PO.
    set (WN := i_wantsG ck is (cl - k) ao w) in *.
    set (OKW := if WN then match r1 with Some _ => true | None => false end else true) in *.
    set (w1 := if WN then r1 else w) in *.

    assert (HZC : ZC (mkZCall (ids_inp x) ao (iz_z is))).
    { unfold ZC. cbn [zc_avail_out zc_input]. split; [lia|]. split; [rewrite EINP, zlength_zskipn'; rewrite ?CCL; lia|]. rewrite EINP. apply Forall_zskipn'. exact CCR. }
    pose proof (JX_facts is JXx) as (HINV & _ & _ & HICK).
    pose proof (id_call_facts is (ids_inp x) ao OKW JXx HZC) as CF.
    pose proof (zid_inflate_facts (ids_inp x) is ao OKW HINV HZC) as RF.
    assert (LINP : zlength (ids_inp x) = cl - k) by (rewrite EINP, zlength_zskipn'; rewrite ?CCL; lia).
    revert PO CF RF.
    destruct (zid_inflate (ids_inp x) is ao OKW) as [[[is' consumed] bs] rc] eqn:EZ.
    intros (-> & LPE & AWE & -> & PUB' & NIE & ZR' & UARR' & NI' & TO' & TI') (JX' & BSR & FOK & FND & _ & _ & FNN) (_ & _ & RCR & _).
    rewrite LINP in PUB', NI', TI'.
    replace (ret_pc (Z_to_bv 64 0x162c0)) with (Z_to_bv 64 0x162c0) by (symmetry; rpc).

    pose proof (einv_step R TL X HX V _ _ _ _ _ _ _ _ (zlength out) ao EI NO0 AO0 ltac:(lia) LPE) as EI'.
    pose proof LPE as (_ & FRM' & LXP & ESO' & EFA').
    rewrite E160 in LXP.

    set (x' := @mkIDS zd is' (zdrop consumed (ids_inp x)) (ao - zlength bs) (out ++ bs)).
    assert (UNC : zstore (uncomprD zd n x) (zlength out) bs = uncomprD zd n x').
    { unfold uncomprD. subst out ao x'. cbn [ids_out ids_ao].
      cbv beta delta [ZIface.zlength Prelim.zlength] in BSR, NOA |- *. apply uncomprD_step. unfold Prelim.zlength. lia. }
    rewrite UNC in UARR'.
    assert (LOUT' : Z.of_nat (length (uncomprD zd n x')) = n).
    { clear - NOA AO0 BSR. unfold uncomprD. subst ao out x'. cbn [ids_out ids_ao]. cbv beta delta [Prelim.zrepeat ZIface.zrepeat Prelim.zlength ZIface.zlength] in *.
      rewrite !length_app, repeat_length. lia. }
    assert (XIT : IEXIT m' s' fc' x' w1 Aw').
    { split; [exact EI'|]. split; [do 8 eexists; exact PUB'|]. split; [exact ZR'|]. split; [exact UARR'|].
      split; [subst x' out ao; cbn [ids_out]; cbv beta delta [ZIface.zlength Prelim.zlength] in BSR, NOA |- *; rewrite length_app; lia| exact JX']. }

    destruct (wint_cases rc RCR) as [[RC0 ERC]|[RC0 ERC]].
    2:{
      assert (RC1 : (rc =? ZApiD.Z_NEED_DICT) = false) by (apply Z.eqb_neq; unfold ZApiD.Z_NEED_DICT; lia).
      rewrite RC1. cbn [andb]. apply implM_bind_assoc. apply implM_ret_bind. cbv beta.
      unfold idl_step. cbn [id_inflate id_adler id_setdict the_zapiD zinstD]. fold zd. rewrite EZ.
      destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
      assert (RC2 : (rc =? Z_STREAM_END) = false) by (apply Z.eqb_neq; unfold Z_STREAM_END; lia).
      assert (RC3 : (rc =? Z_OK) = false) by (apply Z.eqb_neq; unfold Z_OK; lia).
      rewrite RC2, RC1, RC3. cbn [orb]. apply implM_ret_bind.
      clear - KERR XIT RCR RC0 ERC.
      unfold implM. iprefix. cbv beta delta [MallocRep.wz].
      zstep. if_cases KA; zify_cond KA; [exfalso; rewrite ?ERC in KA; rewrite ?unsigned_lit in KA by (clear; lia); lia|].
      zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite ?ERC in KB; rewrite ?unsigned_lit in KB by (clear; lia); lia|].
      zstep. if_cases KC; zify_cond KC; [exfalso; rewrite ?ERC in KC; lia|].
      zstep. apply evt_done. apply (KERR rc x' w1 Aw'); [exact XIT| exact RCR]. }
    destruct (Z.eq_dec rc Z_NEED_DICT) as [RCN|RCN].
    -
      subst rc. change (Z_NEED_DICT =? ZApiD.Z_NEED_DICT) with true. cbn [andb].
      destruct (FND eq_refl) as (CONS & HD0 & MD & HD0').
      destruct (JX_adler is' JX' MD) as [_ ADR].
      destruct (zri_adler R TL X HX m' _ _ ZR') as (c0 & c1 & c2 & c3 & dt & p3 & resv & PRIV).
      replace (usp + -152 + 48) with (usp + -104) in PRIV by lia.
      pose proof EI' as (_ & _ & _ & ZST' & DBY' & _). unfold zd_statics, ZDH_STATICS in ZST'. cbv beta delta [MallocRep.wz] in ZST'.
      destruct (Z.eq_dec (zs_adler (iz_z is')) dictId) as [ADQ|ADQ].
      +
        replace (zs_adler (iz_z is') =? dictId) with true by (symmetry; apply Z.eqb_eq; exact ADQ). cbn [andb].
        apply implM_bind_assoc.
        pose proof EI' as ((errv' & ENV') & _). pose proof (dict_len R TL X HX) as [DL1 DL2]. pose proof (dict_bytes R TL X HX) as DBYT.
        destruct DBLK as (bd & INBD & BD1 & BD2).
        assert (DBYD : bytes_at usegs m' D (to_bytes dict)).
        { apply bytes_at_prefix; [exact DBY'|]. pose proof (pbyte_range d DR) as PB. clear - PB. unfold dictlen.
          destruct (Z.ltb_spec (Prelim.zlength d) (pbyte d)); cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia. }
        pose proof JX' as [_ [ICK' _]].
        rewrite (norm8_d R TL X HX) in ZST'.
        unfold implM. iprefix. cbv beta delta [MallocRep.wz]. change (wint Z_NEED_DICT) with (Z_to_bv 64 2).
        zstep. if_cases KA; zify_cond KA; [| exfalso; rewrite ?unsigned_lit in KA by (clear; lia); clear - KA; lia].

        zstep. zstep. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by (clear - ADR DID; lia); [exfalso; exact (KB ADQ)|].

        zstep. zstep. zstep. zstep.
        apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s' POSTQ msx) end.
        eapply implM_bind.
        { eapply ISETD with (S := SS) (D := D) (dict := dict) (is := is') (w := w1) (Aw := Aw') (sp_ := pst) (As := As) (lo := lo) (B := B) (errv := errv') (canary := canary);
            unfold strm_in_frame, Z_ISETDICT_STACK, RMALLOC_STACK, ZS_SIZEOF; rewrite ?E160;
            [ nm 1 ltac:(exact ENV') | nm 2 ltac:(exact PUB') | nm 3 ltac:(exact ZR') | nm 4 ltac:(exact ICK')
            | nm 5 ltac:(exact DBYD) | nm 6 ltac:(exact DBYT) | nm 7 ltac:(lia) | nm 8 ltac:(lia)
            | nm 9 ltac:(exists bd; split; [right; exact INBD| lia])
            | nm 10 ltac:(repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia)
            | nm 11 ltac:(lia) | nm 12 ltac:(exact SPM) | nm 13 ltac:(exact FRM') | nm 14 ltac:(f_equal; lia) | nm 15 ltac:(reflexivity) | nm 16 ltac:(unfold sx32; f_equal; rewrite unsigned_lit by (clear - DL1; lia); apply swrap32_small; clear - DL1; lia) ]. }
        cbv beta. intros r2 s'' ms'' PO2. unfold inflateSetDictionary_post in PO2.
        destruct PO2 as (v0 & v1 & v2 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & v3 & v4 & v5 & v6 & F'' & fc'' & m'' & Aw'' & PO2).
        unfold isd_ok, isd_window, isd_wants in PO2.
        set (WN2 := zi_setdict_asks is' dict && match w1 with Some _ => false | None => true end) in *.
        set (OKS := if WN2 then match r2 with Some _ => true | None => false end else true) in *.
        set (w2 := if WN2 then r2 else w1) in *.
        pose proof (id_setdict_facts is' dict OKS JX') as SF.
        pose proof (zi_setdict_rc_range is' dict OKS) as RCR2. pose proof (zi_setdict_strm is' dict OKS) as STRM2.
        revert PO2 SF RCR2 STRM2.
        destruct (zi_setdict is' dict OKS) as [is2 rc2] eqn:ES. cbn [fst snd].
        intros (-> & LPE2 & AWE2 & -> & PUB'' & ZR'') [JX2 HD2] RCR2 STRM2.
        replace (ret_pc (Z_to_bv 64 0x162f0)) with (Z_to_bv 64 0x162f0) by (symmetry; rpc).

        pose proof LPE2 as ((errv'' & ENV'') & FRM'' & LXP2 & ESO'' & EFA'').
        assert (LPE2' : lx_post_env m' m'' s' s'' (iblocks w2 Aw'' pst As) ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo canary [(SS, SS + ZS_SIZEOF); (U + 0, U + 0 + 0)] fc'').
        { split; [exists errv''; exact ENV''|]. split; [exact FRM''|]. split; [| split; [exact ESO''| exact EFA'']].
          eapply lx_pres_weaken; [exact LXP2| lia| auto|]. intros a Ha. cbn [rin_ivs] in *. tauto. }
        pose proof (einv_step R TL X HX V _ _ _ _ _ _ _ _ 0 0 EI' ltac:(lia) ltac:(lia) ltac:(lia) LPE2') as EI''.
        rewrite E160 in LXP2.
        assert (UARR'' : u8arr usegs m'' U (to_bytes (uncomprD zd n x'))).
        { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP2)| exact UARR'|]. intros a Ha. rewrite to_bytes_len, LOUT' in Ha.
          eapply block_client; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia| cbn [rin_ivs fst snd]; tauto]. }
        set (x2 := @mkIDS zd is2 (ids_inp x') (ids_ao x') (ids_out x')).
        assert (XIT2 : IEXIT m'' s'' fc'' x2 w2 Aw'').
        { split; [exact EI''|]. split; [do 8 eexists; exact PUB''|]. split; [exact ZR''|]. split; [exact UARR''|].
          split; [subst x2 x' out ao; cbn [ids_out]; cbv beta delta [ZIface.zlength Prelim.zlength] in BSR, NOA |- *; rewrite length_app; lia| exact JX2]. }

        unfold idl_step. cbn [id_inflate id_adler id_setdict the_zapiD zinstD]. fold zd. rewrite EZ.
        destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
        change (Z_NEED_DICT =? Z_STREAM_END) with false. change (Z_NEED_DICT =? ZApiD.Z_NEED_DICT) with true. cbn [orb].
        destruct (i_in_okD zd x consumed) eqn:GI; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
        change (Z_NEED_DICT =? Z_OK) with false. cbv iota.
        replace (zs_adler (iz_z is') =? dictId) with true by (symmetry; apply Z.eqb_eq; exact ADQ). cbn [negb]. rewrite ES.

        destruct (Z.eq_dec rc2 Z_OK) as [RO2|RO2].
        *
          subst rc2. change (Z_OK =? Z_OK) with true. cbv iota.
          unfold implM. iprefix. cbv beta delta [MallocRep.wz]. change (wint Z_OK) with (Z_to_bv 64 0).
          zstep. zstep. if_cases KC; zify_cond KC; [| exfalso; rewrite ?unsigned_lit in KC by (clear; lia); clear - KC; lia].
          apply evt_done. apply (IH x2 w2 Aw'').
          split; [exact EI''|]. split.
          { exists p1', p2', (k + consumed).
            split; [subst x2 x'; cbn [ids_is]; rewrite STRM2; clear - TI' TIK CONS; lia|]. split; [clear - KCL CONS LINP; lia|]. split.
            - replace (C + (k + consumed)) with ni' by (clear - NI'; lia). replace (cl - (k + consumed)) with (cl - k - consumed) by lia.
              subst x2 x'. cbn [ids_out ids_ao ids_is]. rewrite STRM2. cbv beta delta [ZIface.zlength Prelim.zlength] in PUB'' |- *. rewrite length_app.
              replace (U + Z.of_nat (length out + length bs)%nat) with (U + Z.of_nat (length out) + Z.of_nat (length bs)) by lia. exact PUB''.
            - subst x2 x'. cbn [ids_inp]. rewrite EINP, zdrop_zskipn, zskipn_zskipn' by lia. reflexivity. }
          subst x2 x'. cbn [ids_out ids_ao ids_is]. rewrite STRM2. cbv beta delta [ZIface.zlength Prelim.zlength] in BSR, NOA, TOUT, TO' |- *. rewrite length_app.
          split; [lia|]. split; [lia|]. split; [lia|]. split; [exact ZR''|]. split; [exact UARR''| exact JX2].
        *
          replace (rc2 =? Z_OK) with false by (symmetry; apply Z.eqb_neq; exact RO2). cbv iota. apply implM_ret_bind.
          clear - KERR XIT2 RCR2 RO2.
          destruct (wint_cases rc2 RCR2) as [[RC20 ERC2]|[RC20 ERC2]].
          -- rewrite (wint_small rc2) by lia. cbv delta [MallocRep.wz]. unfold Z_OK in RO2.
             unfold implM. iprefix. cbv beta delta [MallocRep.wz].
             zstep. zstep. if_cases KC; zify_cond KC; [exfalso; rewrite ?unsigned_lit in KC by (clear; lia); lia|].
             replace (Z_to_bv 64 rc2) with (wint rc2) by (exact (wint_small rc2 ltac:(lia))).
             apply evt_done. apply (KERR rc2 x2 w2 Aw''); [exact XIT2| exact RCR2].
          -- unfold implM. iprefix. cbv beta delta [MallocRep.wz].
             zstep. zstep. if_cases KC; zify_cond KC; [exfalso; rewrite ?ERC2 in KC; lia|].
             apply evt_done. apply (KERR rc2 x2 w2 Aw''); [exact XIT2| exact RCR2].
      +
        replace (zs_adler (iz_z is') =? dictId) with false by (symmetry; apply Z.eqb_neq; exact ADQ). cbn [andb].
        apply implM_bind_assoc. apply implM_ret_bind. cbv beta.
        unfold idl_step. cbn [id_inflate id_adler id_setdict the_zapiD zinstD]. fold zd. rewrite EZ.
        destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
        change (Z_NEED_DICT =? Z_STREAM_END) with false. change (Z_NEED_DICT =? ZApiD.Z_NEED_DICT) with true. cbn [orb].
        destruct (i_in_okD zd x consumed) eqn:GI; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
        change (Z_NEED_DICT =? Z_OK) with false. cbv iota.
        replace (zs_adler (iz_z is') =? dictId) with false by (symmetry; apply Z.eqb_neq; exact ADQ). cbn [negb].
        apply implM_ret_bind.
        clear - KBAD XIT PRIV ZST' ADR DID ADQ.
        unfold implM. iprefix. cbv beta delta [MallocRep.wz]. change (wint Z_NEED_DICT) with (Z_to_bv 64 2).
        zstep. if_cases KA; zify_cond KA; [| exfalso; rewrite ?unsigned_lit in KA by (clear; lia); lia].

        zstep. zstep. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by (clear - ADR DID; lia); [| exfalso; exact (ADQ KB)].
        apply evt_done. apply (KBAD x' w1 Aw'). exact XIT.
    -
      assert (RC1 : (rc =? ZApiD.Z_NEED_DICT) = false) by (apply Z.eqb_neq; exact RCN).
      rewrite RC1. cbn [andb]. apply implM_bind_assoc. apply implM_ret_bind. cbv beta.
      unfold idl_step. cbn [id_inflate id_adler id_setdict the_zapiD zinstD]. fold zd. rewrite EZ.
      destruct (Z.eq_dec rc Z_STREAM_END) as [RCE|RCE].
      +
        subst rc.
        destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
        change (Z_STREAM_END =? Z_STREAM_END) with true. cbv iota. apply implM_ret_bind.
        clear - KDONE XIT.
        unfold implM. iprefix. cbv beta delta [MallocRep.wz]. change (wint Z_STREAM_END) with (Z_to_bv 64 1).
        zstep. if_cases KA; zify_cond KA; [exfalso; rewrite ?unsigned_lit in KA by (clear; lia); lia|].
        zstep. zstep. if_cases KB; zify_cond KB; [| exfalso; rewrite ?unsigned_lit in KB by (clear; lia); lia].
        apply evt_done. apply (KDONE _ w1 Aw').
        destruct XIT as (X1 & X2 & X3 & X4 & X5 & X6). split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [exact X5| exact X6].
      + destruct (Z.eq_dec rc Z_OK) as [RCO|RCO].
        *
          subst rc.
          destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
          change (Z_OK =? Z_STREAM_END) with false. change (Z_OK =? ZApiD.Z_NEED_DICT) with false. change (Z_OK =? Z_OK) with true. cbn [orb].
          destruct (i_in_okD zd x consumed) eqn:GI; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
          cbv iota.
          destruct (FOK eq_refl) as [CONS _].
          unfold implM. iprefix. cbv beta delta [MallocRep.wz]. change (wint Z_OK) with (Z_to_bv 64 0).
          zstep. if_cases KA; zify_cond KA; [exfalso; rewrite ?unsigned_lit in KA by (clear; lia); clear - KA; lia|].
          zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite ?unsigned_lit in KB by (clear; lia); clear - KB; lia|].
          zstep. if_cases KC; zify_cond KC; [| exfalso; rewrite ?unsigned_lit in KC by (clear; lia); clear - KC; lia].
          apply evt_done. apply (IH x' w1 Aw').

          split; [exact EI'|]. split.
          { exists p1', p2', (k + consumed).
            split; [subst x'; cbn [ids_is]; clear - TI' TIK CONS; lia|]. split; [clear - KCL CONS LINP; lia|]. split.
            - replace (C + (k + consumed)) with ni' by (clear - NI'; lia). replace (cl - (k + consumed)) with (cl - k - consumed) by lia.
              subst x'. cbn [ids_out ids_ao ids_is]. cbv beta delta [ZIface.zlength Prelim.zlength] in PUB' |- *. rewrite length_app.
              replace (U + Z.of_nat (length out + length bs)%nat) with (U + Z.of_nat (length out) + Z.of_nat (length bs)) by lia. exact PUB'.
            - subst x'. cbn [ids_inp]. rewrite EINP, zdrop_zskipn, zskipn_zskipn' by lia. reflexivity. }
          subst x'. cbn [ids_out ids_ao ids_is]. cbv beta delta [ZIface.zlength Prelim.zlength] in BSR, NOA, TOUT, TO' |- *. rewrite length_app.
          split; [lia|]. split; [lia|]. split; [lia|]. split; [exact ZR'|]. split; [exact UARR'| exact JX'].
        *
          destruct (i_out_okD zd x bs) eqn:GO; cbn [negb]; [| unfold implM; rewrite mbind_munr; apply impl_ret_unr].
          assert (RC2 : (rc =? Z_STREAM_END) = false) by (apply Z.eqb_neq; exact RCE).
          assert (RC3 : (rc =? Z_OK) = false) by (apply Z.eqb_neq; exact RCO).
          rewrite RC2, RC1, RC3. cbn [orb]. apply implM_ret_bind.
          clear - KERR XIT RCR RC0 RCN RCE RCO.
          rewrite (wint_small rc) by lia. cbv delta [MallocRep.wz]. unfold Z_NEED_DICT, Z_STREAM_END, Z_OK in *.
          unfold implM. iprefix. cbv beta delta [MallocRep.wz].
          zstep. if_cases KA; zify_cond KA; [exfalso; rewrite ?unsigned_lit in KA by (clear; lia); lia|].
          zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite ?unsigned_lit in KB by (clear; lia); lia|].
          zstep. if_cases KC; zify_cond KC; [exfalso; rewrite ?unsigned_lit in KC by (clear; lia); lia|].
          replace (Z_to_bv 64 rc) with (wint rc) by (exact (wint_small rc ltac:(lia))).
          zstep. apply evt_done. apply (KERR rc x' w1 Aw'); [exact XIT| exact RCR].
  Qed.
End TI.
End WithCeiling0.
