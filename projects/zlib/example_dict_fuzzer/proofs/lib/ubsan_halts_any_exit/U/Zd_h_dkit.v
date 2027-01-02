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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Zh_kit Zd_stderr Zd_h_iface Zd_h_ikit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD.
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

Lemma upd_nat_mid : forall (pre rest : list Z) (x b : Z), upd_nat (pre ++ x :: rest) (length pre) b = pre ++ b :: rest.
Proof. induction pre as [|a pre IH]; intros rest x b; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma zstore_mid : forall (bs pre rest : list Z), (length bs <= length rest)%nat ->
  zstore (pre ++ rest) (zlength pre) bs = pre ++ bs ++ skipn (length bs) rest.
Proof.
  induction bs as [|b bs IH]; intros pre rest HL; cbn [zstore app skipn]; [reflexivity|].
  destruct rest as [|x rest]; [cbn in HL; lia|]. cbn in HL.
  unfold zupd. destruct (Z.ltb_spec (zlength pre) 0) as [H|H]; [unfold zlength in H; lia|].
  unfold zlength at 1. rewrite Nat2Z.id, upd_nat_mid.
  replace (pre ++ b :: rest) with ((pre ++ [b]) ++ rest) by (rewrite <- app_assoc; reflexivity).
  replace (zlength pre + 1) with (zlength (pre ++ [b])) by (unfold zlength; rewrite length_app; cbn; lia).
  rewrite (IH (pre ++ [b]) rest) by lia. rewrite <- app_assoc. reflexivity.
Qed.

Lemma skipn_repeat0 : forall (k c : nat), skipn k (repeat 0 c) = repeat 0 (c - k).
Proof. induction k as [|k IH]; intros [|c]; cbn; try reflexivity. apply IH. Qed.

Lemma zstore_zrepeat0 : forall (bs : list Z) (cl : Z), zlength bs <= cl ->
  zstore (zrepeat 0 cl) 0 bs = bs ++ zrepeat 0 (cl - zlength bs).
Proof.
  intros bs cl H. unfold zlength, zrepeat in *.
  pose proof (zstore_mid bs [] (repeat 0 (Z.to_nat cl)) ltac:(rewrite repeat_length; lia)) as E. cbn [app] in E.
  change (zlength (@nil Z)) with 0 in E. rewrite E. f_equal. rewrite skipn_repeat0. f_equal. lia.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Lemma dd_end_range : forall ds : DSD zd, - 2^31 <= dd_end zd ds < 2^31.
Proof.
  intros ds. cbn [dd_end the_zapiD zinstD]. unfold dend_rc.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbv; split; congruence.
Qed.

Definition td_MFSD : Prop :=
  forall p dict, 0 <= p < 256 -> Forall (fun c => 0 <= c < 256) dict -> zlength dict < 256 ->
    let ds1 := fst (dd_setdict zd (dd_init zd p) dict) in
    0 <= dsd_tin ds1 < 2^32 /\ 0 <= dsd_tout ds1 < 2^32.

Definition td_MFW : Prop := forall p, 0 <= p < 256 -> ds_wrap (dz_s (dd_init zd p)) = 1.

Definition td_MFRC : Prop :=
  forall p dict inp ao, 0 <= p < 256 -> Forall (fun c => 0 <= c < 256) dict -> zlength dict < 256 ->
    Forall (fun c => 0 <= c < 256) inp -> zlength inp < 2^32 -> 0 <= ao < 2^32 ->
    let '(_, _, _, rc) := dd_deflate zd inp (fst (dd_setdict zd (dd_init zd p) dict)) ao ZApi.Z_FINISH in
    - 2^31 <= rc < 2^31.

Record tdcx : Type := mkTdcx {
  td_ra : word; td_sp : word; td_gp : word; td_tp : word;
  td_S0 : word; td_S1 : word; td_S2 : word; td_S3 : word; td_S4 : word; td_S5 : word; td_S6 : word; td_S7 : word;
  td_S8 : word; td_S9 : word; td_S10 : word; td_S11 : word;
  td_LB : list block; td_PC : Z; td_D : Z; td_jd : Z; td_d : list Z; td_jc : word; td_jl : word;
  td_lo : Z; td_B : Z; td_canary : word }.

Record tdv : Type := mkTdv {
  dv_m0 : mem; dv_s0 : PState; dv_r : bptr * bptr * bptr * bptr * bptr;
  dv_As : Z; dv_Aw : Z; dv_Ap : Z; dv_Ah : Z; dv_Ab : Z;
  dv_cp : bptr; dv_U : Z; dv_cl : Z; dv_cc : list Z; dv_dictId : Z }.

Record tdhyp (X : tdcx) : Prop := mkTdhyp {
  th_DLEN : 1 <= zlength (td_d X) <= ZDH_MAX;
  th_DR : Forall (fun c => 0 <= c < 256) (td_d X);
  th_SPB : bv_unsigned (td_sp X) <= td_B X;
  th_B63 : td_B X < 2^63;
  th_LOC : alloc_ceiling <= td_lo X;
  th_LOG : GLOBALS_TOP <= td_lo X;
  th_LOSP : td_lo X <= bv_unsigned (td_sp X) - ZDH_TEST_STACK;
  th_TP : td_tp X = wz RATP;
  th_SP16 : bv_unsigned (td_sp X) mod 16 = 0;
  th_D0 : 0 < td_D X;
  th_D63 : td_D X + zlength (td_d X) < 2^63;
  th_PCLO : bv_unsigned (td_sp X) <= td_PC X;
  th_PCHI : td_PC X + 16 <= td_B X;
  th_PC8 : td_PC X mod 8 = 0;
  th_DBLK : exists bd, In bd (td_LB X) /\ blk_addr bd <= td_D X /\ td_D X + zlength (td_d X) <= blk_addr bd + blk_size bd;
  th_LBR : forall b, In b (td_LB X) -> rblock_range (blk_addr b) (blk_size b) }.

Record tdlib (R : zreps) : Prop := mkTdlib {
  tl_DINIT : forall p, 0 <= p < 256 -> deflateInit2_stmtD R p;
  tl_DSETD : deflateSetDictionary_stmtD R;
  tl_DBOUND : deflateBound_stmtD R;
  tl_DEFL : deflate_stmtD R;
  tl_DEND : deflateEnd_stmtD R;
  tl_DPRIV : zr_d_priv_stmt R;
  tl_RCALLOC : rcalloc_stmt;
  tl_CHK : @check_err_stmtD PState;
  tl_FWR : @fwrite_diag_stmt PState;
  tl_HFRAME : RHEAP_frame_stmt;
  tl_HBR : RHEAP_block_range_stmt;
  tl_HND : RHEAP_blocks_nodup_stmt;
  tl_HBD : RHEAP_blocks_disjoint_stmt;
  tl_MFSD : td_MFSD;
  tl_MFW : td_MFW;
  tl_MFRC : td_MFRC }.

Record tdvh (X : tdcx) (V : tdv) : Prop := mkTdvh {
  vh_UR : rblock_range (dv_U V) (dv_cl V);
  vh_CCL : zlength (dv_cc V) = dv_cl V;
  vh_CL : 100 <= dv_cl V <= 100 + 2 * ZDB_MAX;
  vh_DID : 0 <= dv_dictId V < 2^64;
  vh_SEPU : forall b, In b (td_LB X) -> blk_addr b + blk_size b <= dv_U V \/ dv_U V + dv_cl V <= blk_addr b;
  vh_LBZR : forall b, In b (blk5D (pbyte (td_d X)) (dv_r V) (dv_As V) (dv_Aw V) (dv_Ap V) (dv_Ah V) (dv_Ab V)) -> rblock_range (blk_addr b) (blk_size b) }.

Section TD.
  Variable R : zreps.
  Hypothesis TL : tdlib R.
  Variable X : tdcx.
  Hypothesis HX : tdhyp X.
  Variable V : tdv.
  Hypothesis HV : tdvh X V.

  Local Notation ra := (td_ra X). Local Notation sp := (td_sp X). Local Notation gp := (td_gp X). Local Notation tp := (td_tp X).
  Local Notation S0 := (td_S0 X). Local Notation S1 := (td_S1 X). Local Notation S2 := (td_S2 X). Local Notation S3 := (td_S3 X).
  Local Notation S4 := (td_S4 X). Local Notation S5 := (td_S5 X). Local Notation S6 := (td_S6 X). Local Notation S7 := (td_S7 X).
  Local Notation S8 := (td_S8 X). Local Notation S9 := (td_S9 X). Local Notation S10 := (td_S10 X). Local Notation S11 := (td_S11 X).
  Local Notation LB := (td_LB X). Local Notation PC := (td_PC X). Local Notation D := (td_D X). Local Notation jd := (td_jd X).
  Local Notation d := (td_d X). Local Notation jc := (td_jc X). Local Notation jl := (td_jl X).
  Local Notation lo := (td_lo X). Local Notation B := (td_B X). Local Notation canary := (td_canary X).
  Local Notation m0 := (dv_m0 V). Local Notation s0 := (dv_s0 V). Local Notation r := (dv_r V).
  Local Notation As := (dv_As V). Local Notation Aw := (dv_Aw V). Local Notation Ap := (dv_Ap V). Local Notation Ah := (dv_Ah V). Local Notation Ab := (dv_Ab V).
  Local Notation cp := (dv_cp V). Local Notation U := (dv_U V). Local Notation cl := (dv_cl V). Local Notation cc := (dv_cc V).
  Local Notation dictId := (dv_dictId V).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -144).
  Notation n := (zlength d).
  Notation p := (pbyte d).
  Notation dict := (dictD d).
  Notation LBZ := (blk5D p r As Aw Ap Ah Ab).

  Local Ltac tdctx :=
    pose proof (tl_DINIT R TL) as DINIT; pose proof (tl_DSETD R TL) as DSETD; pose proof (tl_DBOUND R TL) as DBOUND; pose proof (tl_DEFL R TL) as DEFL;
    pose proof (tl_DEND R TL) as DEND; pose proof (tl_DPRIV R TL) as DPRIV; pose proof (tl_RCALLOC R TL) as RCALLOC; pose proof (tl_CHK R TL) as CHK;
    pose proof (tl_FWR R TL) as FWR; pose proof (tl_HFRAME R TL) as HFRAME; pose proof (tl_HBR R TL) as HBR; pose proof (tl_HND R TL) as HND;
    pose proof (tl_HBD R TL) as HBD; pose proof (tl_MFSD R TL) as MFSD; pose proof (tl_MFW R TL) as MFW; pose proof (tl_MFRC R TL) as MFRC;
    pose proof (th_DLEN X HX) as DLEN; pose proof (th_DR X HX) as DR; pose proof (th_SPB X HX) as SPB;
    pose proof (th_B63 X HX) as B63; pose proof (th_LOC X HX) as LOC; pose proof (th_LOG X HX) as LOG; pose proof (th_LOSP X HX) as LOSP;
    pose proof (th_TP X HX) as TP; pose proof (th_SP16 X HX) as SP16; pose proof (th_D0 X HX) as D0; pose proof (th_D63 X HX) as D63;
    pose proof (th_PCLO X HX) as PCLO; pose proof (th_PCHI X HX) as PCHI; pose proof (th_PC8 X HX) as PC8;
    pose proof (th_DBLK X HX) as DBLK; pose proof (th_LBR X HX) as LBR;
    pose proof (vh_UR X V HV) as UR; pose proof (vh_CCL X V HV) as CCL; pose proof (vh_CL X V HV) as CLR; pose proof (vh_DID X V HV) as DID;
    pose proof (vh_SEPU X V HV) as SEPU; pose proof (vh_LBZR X V HV) as LBZR.

  Notation XX := [(PC, PC + 16); LXW_ZD; LXW_STDERR].

  Definition FRHI (mm : mem) : Prop := rw_cells usegs mm (usp + -32) [C8 S2; C8 S1; C8 S0; C8 ra].

  Lemma client_inner : forall a, lx_client LB usp XX a -> lx_client ((cp, U, cl) :: LB) (usp + -144) [(SS, SS + ZS_SIZEOF)] a.
  Proof using TL HX HV.
      tdctx.
    intros a [HXc Hc]. split.
    - cbn [rin_ivs fst snd]. intros [Hi|[]]. unfold ZS_SIZEOF in Hi. destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; [lia| |].
      + destruct (LBR b Hb) as (_ & _ & _ & BC & _). unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK in *. lia.
      + unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *. lia.
    - destruct Hc as [Hc|[(b & Hb & Hr)|Hc]]; [left; lia| right; left; exists b; split; [right; exact Hb| exact Hr]| right; right; exact Hc].
  Qed.

  Lemma pres_munch : forall W m m', munch W m m' -> wmono usegs m m' ->
    (forall a, (usp <= a /\ ~ (PC <= a < PC + 16)) \/ (0x2c000 <= a < 0x5f000 /\ ~ stderr_addr a /\ ~ (ZDH_STATICS <= a < ZDH_STATICS + 32))
               \/ (a < lo /\ (a < 0x10000 \/ 0x5f000 <= a) /\ ~ (U <= a < U + cl) /\ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b)) ->
               outside W a) ->
    lx_pres LB usp XX m m'.
  Proof using TL HX HV.
      tdctx.
    intros W m m' MU WM HW. eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HXc [Ha|[(b & Hb & Hr)|[Ha _]]]]; apply HW.
    - left. split; [exact Ha|]. intros Hpc. apply HXc. cbn [rin_ivs fst snd]. left. exact Hpc.
    - right; right. destruct (LBR b Hb) as (_ & _ & _ & BC & BI). pose proof (SEPU b Hb). split; [lia|]. split; [lia|]. split; [lia|]. exists b. split; [exact Hb| exact Hr].
    - right; left. split; [exact Ha|]. split.
      + intros Hs. apply HXc. cbn [rin_ivs]. right; right; left. unfold LXW_STDERR, LX_STDERR_FILE, stderr_addr in *. cbn [fst snd]. lia.
      + intros Hs. apply HXc. cbn [rin_ivs]. right; left. unfold LXW_ZD in *. cbn [fst snd] in *. lia.
  Qed.

  Definition DENV (m : mem) (s : PState) (fc : bv 32) (OW : list block) : Prop :=
    (exists errv, lx_env m s OW ((cp, U, cl) :: LB) (Z_to_bv 64 (usp + -144)) tp B lo errv canary)
    /\ FRHI m /\ zd_statics m D d dictId
    /\ rw_cells usegs m PC [C8 (wz U); C8 (wz cl)]
    /\ u8arr usegs m U (to_bytes cc)
    /\ lx_pres LB usp XX m0 m /\ ps_so s = ps_so s0 /\ ps_fa s = ps_fa s0 /\ frm0 fc.

  Ltac stackc := apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia].

  Lemma denv_step : forall m m' s s' fc fc' OW OW',
    DENV m s fc OW ->
    lx_post_env m m' s s' OW' ((cp, U, cl) :: LB) (Z_to_bv 64 (usp + -144)) tp B lo canary [(SS, SS + ZS_SIZEOF)] fc' ->
    DENV m' s' fc' OW'.
  Proof using TL HX HV.
      tdctx.
    intros m m' s s' fc fc' OW OW' ((errv & ENV) & FRH & ZST & PCC & CARR & PRES & ESO & EFA & FRM) (ENV' & FRM' & LXP & ESO' & EFA').
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    rewrite unsigned_lit in LXP by lia.
    pose proof UR as (U0 & _ & _ & UC & UI).
    pose proof (agree_of_lx_pres _ _ _ _ _ LXP) as AG.
    unfold DENV. split; [exact ENV'|].
    split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. stackc. }
    split. { unfold zd_statics in *. eapply rw_cells_agree; [exact AG| exact ZST|]. intros a Ha. cbn in Ha. split.
             - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF, ZDH_STATICS in *. lia.
             - right; right. unfold ZDH_STATICS, ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP in *. lia. }
    split. { eapply rw_cells_agree; [exact AG| exact PCC|]. intros a Ha. cbn in Ha. stackc. }
    split. { eapply u8arr_agree; [exact AG| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha.
             eapply block_client; [left; reflexivity| cbn [blk_addr blk_size fst snd]; unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
    split. { eapply lx_pres_trans; [exact PRES|]. eapply lx_pres_sub; [exact LXP|]. apply client_inner. }
    split; [rewrite ESO'; exact ESO|]. split; [rewrite EFA'; exact EFA|]. exact FRM'.
  Qed.

  Lemma denv_print : forall m m' s fc fc' OW,
    DENV m s fc OW -> munch [(lo, usp + -144); (RSTDERR, RSTDERR + 232)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
    stk usegs m' lo (usp + -144) -> stderr_wfile0 m' -> frm0 fc' -> DENV m' s fc' OW.
  Proof using TL HX HV.
      tdctx.
    intros m m' s fc fc' OW ((errv & ENV) & FRH & ZST & PCC & CARR & PRES & ESO & EFA & FRM) MU WM MI' ST' SEW' FRM'.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    pose proof UR as (U0 & _ & _ & UC & UI).
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
    unfold DENV. split.
    { exists errv. eapply (lx_env_munch_se _ m m'); [exact HFRAME| exact ENV| exact MU| exact WM| exact MI'| rewrite E144; exact ST'| rewrite E144; lia| | | exact SEW'].
      - constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia.
      - intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
    split. { unfold FRHI in *. eapply rw_cells_agree; [exact AG| exact FRH|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
    split. { unfold zd_statics, ZDH_STATICS in *. eapply rw_cells_agree; [exact AG| exact ZST|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
    split. { eapply rw_cells_agree; [exact AG| exact PCC|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
    split. { eapply u8arr_agree; [exact AG| exact CARR|]. intros a Ha. rewrite to_bytes_len in Ha. cbn [outside]. unfold zlength in *. lia. }
    split. { eapply lx_pres_trans; [exact PRES|]. eapply pres_munch; [exact MU| exact WM|]. intros a Ha. cbn [outside]. unfold stderr_addr in Ha. lia. }
    split; [exact ESO|]. split; [exact EFA|]. exact FRM'.
  Qed.

  Notation POST := (rtest_dict_deflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB PC D d lo B canary m0).
  Notation RESV := (mkTDD cp cl cc dictId).

  Notation TDST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
    (MS (mkR x1 (wz (usp + -144)) gp tp t0 t1 t2 (wz (PC + 8)) (wz PC) a0 a1 a2 a3 a4 a5 a6 a7 (wz ZDH_STATICS) S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom usegs)).

  Lemma td_tail : forall s LK OW (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m (scs : list cell) errv,
    DENV m s fc OW ->
    lx_env m s LK ((cp, U, cl) :: LB) (Z_to_bv 64 (usp + -144)) tp B lo errv canary ->
    rw_cells usegs m SS scs -> cells_size scs = 112%nat -> (length LK <= 5)%nat ->
    evt usegs (POST RESV s) (TDST 0x16190 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX HV.
      tdctx.
    intros until errv. intros (_ & FRH & ZST & PCC & CARR & PRES & ESO & EFA & FRM) ENV STR SZ LKL.
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia). rewrite E144 in ST.
    unfold FRHI in FRH. cbv beta delta [MallocRep.wz].
    do 5 zstep.
    assert (FALL : rw_cells usegs m (usp + -144) (scs ++ [C8 S2; C8 S1; C8 S0; C8 ra])).
    { apply (proj2 (rw_cells_app usegs _ _ _ _)). cbn [cells_size csize Nat.add]. rewrite SZ. split; [exact STR| eapply rw_cells_addr_eq; [exact FRH| lia]]. }
    eapply stk_release in FALL; [| exact ST| lia]. rewrite !cells_size_app, SZ in FALL. cbn [cells_size csize Nat.add] in FALL.
    replace (usp + -144 + Z.of_nat (112 + 32)) with usp in FALL by lia.
    zstep. zstep.
    apply evt_done. unfold rtest_dict_deflate_post.
    do 15 eexists. exists F, fc, m, U, LK. split; [reflexivity|].
    split.
    { unfold lx_post_env. split; [| split; [exact FRM| split; [exact PRES| split; [exact ESO| exact EFA]]]].
      exists errv. eapply lx_env_sp; [| exact FALL| exact SPB]. destruct ENV as [HP' REST]. split; [| exact REST].
      rewrite <- app_assoc. exact HP'. }
    split; [exact LKL|]. split; [exact PCC|]. split; [exact CARR|]. split; [exact CCL|]. split; [exact CLR|]. split; [exact ZST| exact DID].
  Qed.

  Lemma stream_cells : forall m LBz ds, zr_d R m SS LBz ds ->
    (exists ni ai ti no ao to p1 p2, rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
    exists scs, rw_cells usegs m SS scs /\ cells_size scs = 112%nat.
  Proof.
    intros m LBz ds ZR (ni & ai & ti & no & ao & to & p1 & p2 & PUB). destruct (zr_d_stream R _ _ _ _ ZR) as [j PRIV].
    exists (zs_pub ni ai ti no ao to p1 p2 ++ [CB 64 j]). split; [| reflexivity].
    apply (proj2 (rw_cells_app usegs _ _ _ _)). split; [exact PUB|]. eapply rw_cells_addr_eq; [exact PRIV|]. unfold ZS_PUB. cbn. lia.
  Qed.

  Lemma blk5D_len : (length LBZ <= 5)%nat.
  Proof. destruct r as [[[[q1 q2] q3] q4] q5]. cbn. lia. Qed.

  Lemma td_msg3 : forall s ds (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    DENV m s fc LBZ -> zr_d R m SS LBZ ds ->
    (exists ni ai ti no ao to p1 p2, rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
    implM usegs (mbind (stderr_fwrite MSG_DEFL_END) (fun _ => mret RESV)) s POST
          (TDST 0x161f4 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX HV.
      tdctx.
    intros until m. intros DI ZR PUB.
    destruct (stream_cells m _ _ ZR PUB) as (scs & STR & SZ).
    pose proof DI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & FRM).
    pose proof ENV as (_ & (GS1 & GS2) & _ & SEW & SSP & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
    assert (LEN40 : length MSG_DEFL_END = 40%nat) by (vm_compute; reflexivity).
    unfold implM. iprefix.
    do 7 zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
    eapply implM_bind.
    { eapply (FWR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m s lo canary MSG_DEFL_END);
        rewrite ?unsigned_lit by lia;
        [ exact SEW
        | apply (fmt_bytes_at m A_MSG_DEFL_END MSG_DEFL_END MI defl_end_bytes); cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite ?LEN40; unfold A_MSG_DEFL_END; lia
        | apply forall_range_b; vm_compute; reflexivity | cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite ?LEN40; lia
        | cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite ?LEN40; reflexivity | reflexivity | reflexivity
        | first [exact ST | pose proof ST as ST'; rewrite E144 in ST'; exact ST'] | rewrite ?E144; unfold FWRITE_DEPTH; lia | unfold GLOBALS_TOP; lia
        | left; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite ?LEN40; lia | left; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite ?LEN40; lia
        | exact SSP | exact MI ]. }
    cbv beta. intros [] s8 ms8 PO8.
    destruct PO8 as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SEW8 & SSP8 & ->).
    rewrite ?E144 in MU8, ST8.
    replace (ret_pc (Z_to_bv 64 0x16214)) with (Z_to_bv 64 0x16214) by (symmetry; rpc).
    pose proof (denv_print _ _ _ _ fc _ DI MU8 WM8 MI8 ST8 SEW8 FRM) as DI8.
    assert (STR8 : rw_cells usegs m8 SS scs).
    { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU8 WM8)| exact STR|]. intros a Ha. rewrite SZ in Ha. cbn [outside]. lia. }
    pose proof DI8 as ((errv8 & ENV8) & _).
    apply implM_ret. zstep.
    eapply (td_tail _ LBZ LBZ); [exact DI8| exact ENV8| exact STR8| exact SZ| apply blk5D_len].
  Qed.

  Lemma td_fin : forall s ds (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m,
    DENV m s fc LBZ -> zr_d R m SS LBZ ds ->
    (exists ni ai ti no ao to p1 p2, rw_cells usegs m SS (zs_pub ni ai ti no ao to p1 p2)) ->
    implM usegs (mbind (deflate_endD lops r)
                       (fun _ => mbind (if dd_end zd ds =? ZApi.Z_OK then mret tt else stderr_fprintf [msg_err N_deflateEndD (dd_end zd ds)])
                                       (fun _ => mret RESV))) s POST
          (TDST 0x16184 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX HV.
      tdctx.
    intros until m. intros DI ZR (ni & ai & ti & no & ao & to & p1 & p2 & PUB).
    pose proof DI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & FRM).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    assert (E144 : bv_unsigned (Z_to_bv 64 (usp + -144)) = usp + -144) by (apply unsigned_lit; lia).
    assert (SPM : (usp + -144) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    pose proof (dd_end_range ds) as RCR.
    unfold implM. iprefix. cbv beta delta [MallocRep.wz].
    zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
    eapply implM_bind.
    { destruct r as [[[[q1 q2] q3] q4] q5].
      eapply DEND with (S := SS) (ds := ds) (lo := lo) (B := B) (errv := errv) (canary := canary) (p := p);
        unfold strm_in_frame, Z_DEFLATEEND_STACK, RFREE_STACK, ZS_SIZEOF; rewrite ?E144;
        [ exact ENV | exact PUB | exact ZR
        | repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia
        | lia | exact SPM | exact FRM | reflexivity ]. }
    cbv beta. intros [] s6 ms6 PO6. unfold deflateEnd_postD in PO6.
    destruct PO6 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 & -> & LPE6 & -> & (js & STR6)).
    pose proof LPE6 as ((errv6 & ENV6) & FRM6 & LXP6 & ESO6 & EFA6).
    replace (ret_pc (Z_to_bv 64 0x1618c)) with (Z_to_bv 64 0x1618c) by (symmetry; rpc).
    pose proof (denv_step _ _ _ _ _ _ _ _ DI LPE6) as DI6.
    assert (LJS : Z.of_nat (length js) = 112) by (destruct STR6 as [[[LL _] _] _]; cbn in LL; lia).
    destruct (Z.eq_dec (dd_end zd ds) ZApi.Z_OK) as [EOK|ENOK].
    -
      rewrite EOK. change (ZApi.Z_OK =? ZApi.Z_OK) with true. apply implM_ret. change (wint ZApi.Z_OK) with (Z_to_bv 64 0).
      zstep. if_false.
      eapply (td_tail _ [] []); [exact DI6| exact ENV6| exact STR6| cbn; lia| cbn; lia].
    -
      replace (dd_end zd ds =? ZApi.Z_OK) with false by (symmetry; apply Z.eqb_neq; exact ENOK).
      pose proof DI6 as ((errv7 & ENV7) & _ & _ & _ & _ & _ & _ & _ & _).
      pose proof ENV7 as (_ & (GS1 & GS2) & _ & SEW7 & SSP7 & _ & _ & _ & ST7 & _ & _ & _ & _ & MI7).
      unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2.
      revert RCR ENOK. generalize (dd_end zd ds). intros rc RCR ENOK.
      clear PUB ZR DI ST MI HP ENV LPE6.
      unfold implM. iprefix.
      zstep. if_cases KA; zify_cond KA.
      2:{ exfalso. unfold ZApi.Z_OK in ENOK. destruct (wint_cases rc RCR) as [[RC0 ERC]|[RC0 ERC]]; rewrite ?ERC in KA; lia. }
      do 8 zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s6 POST msx) end.
      eapply implM_bind.
      { eapply (CHK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F6 fc6 m6 s6 lo canary 0x1030b N_deflateEndD rc);
          [ exact SEW7 | reflexivity | reflexivity | reflexivity
          | exists [105; 110; 118; 97]; unfold harness_namesD; cbn [In]; do 2 right; left; reflexivity
          | exact RCR | apply wint_mod32; exact RCR
          | first [exact ST7 | pose proof ST7 as ST'; rewrite E144 in ST'; exact ST'] | rewrite ?E144; unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | rewrite ?E144; lia
          | exact SSP7 | exact MI7 | exact FRM6 ]. }
      cbv beta. intros [] s7 ms7 PO7.
      destruct PO7 as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F7 & fc7 & m7 & -> & MU7 & WM7 & MI7' & FRM7 & FREG7 & ST7' & SEW7' & SSP7' & ->).
      rewrite ?E144 in MU7, ST7'.
      replace (ret_pc (Z_to_bv 64 0x1623c)) with (Z_to_bv 64 0x1623c) by (symmetry; rpc).
      pose proof (denv_print _ _ _ _ fc7 _ DI6 MU7 WM7 MI7' ST7' SEW7' FRM7) as DI7.
      assert (STR7 : rw_cells usegs m7 SS [CB 112 js]).
      { eapply rw_cells_agree; [exact (agree_on_of_munch _ _ _ MU7 WM7)| exact STR6|]. intros a Ha. cbn in Ha. cbn [outside]. lia. }
      pose proof DI7 as ((errv8 & ENV8) & _).
      apply implM_ret. zstep.
      eapply (td_tail _ [] []); [exact DI7| exact ENV8| exact STR7| cbn; lia| cbn; lia].
  Qed.
End TD.
End WithCeiling0.
