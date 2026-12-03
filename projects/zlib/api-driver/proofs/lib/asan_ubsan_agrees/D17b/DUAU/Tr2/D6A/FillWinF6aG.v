From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aSr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FillWinF6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_true_InA : forall (r : reg) l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseA : forall (r : reg) l1 l2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

Definition fw_clobA : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Hypothesis Hret : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra.
Hypothesis HFW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.fw_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK mem S sp p zp ds.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aK.FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p.
Hypothesis PV2 : 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.SHW S p zp ds sp mem.
Hypothesis HAM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FWAM S p zp ds sp.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Hypothesis AMEMSET : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HINP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)) = 0.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.

Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation LF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges LF x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False.
Local Abbreviation RI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.LREGSP S sp).
Local Abbreviation BSI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI.
Local Abbreviation moreof := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aB.moreof ds).
Local Abbreviation ILINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aE.ILINV ds).

Local Ltac secp L H :=
  pose proof (L mem S sp p zp ds ra regs0 ROM RNG) as H;
  repeat lazymatch type of H with ?P -> ?Q => specialize (H ltac:(assumption)) end.

Local Ltac open_fw := open_fwpre HFW; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.FW_STK in *.

Lemma read_buf_bsA : forall s off more,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) more)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window off) more)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsA : forall n s str,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert n s str) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_insert n s str) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  lazymatch goal with |- context [fill_window_insert n ?s2 (str + 1)] =>
    destruct (IH s2 (str + 1)) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsA n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fill_window_body_BSIA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_body s ws in BSI s'.
Proof using HFW.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    {
      subst s7. unfold fw_slide. cbv zeta. unfold slide_hash, set_slid. dsred. destruct (_ <? _); dsred; lia. }
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bsA s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bsA s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

Lemma fill_window_high_wfA : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s).
Proof using .
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bsA : forall s,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_block_start s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_high s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s.
Proof using .
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

Lemma tail_runA : forall regs m s more,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSP regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw more ->
  0 <= more -> more = 2 * ws - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s) <> 0 ->
  let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.read_buf s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.RB_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s)) more in
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_insert (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead (fst r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead (fst r) + snd r)) in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x404)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ LREGSP R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s')
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s more HRI HW HK HL H15 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  secp FillWinF6aR.rb_runA RR.
  destruct (RR regs m s more HRI HW HK HL H15 ltac:(lia) Hai) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & Hfr1).
  clear RR.
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - secp FillWinF6aD.lk_bigA LB.
    destruct (LB R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & HIL2 & Hfr2).
    clear LB.
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWinF6aE.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    secp FillWinF6aE.il_loopA IL.
    destruct (IL (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & B12 & Hfr3).
    clear IL.
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|].
    split; [rewrite B12, EL3; subst s3; dsred; reflexivity | fw_chain].
  - secp FillWinF6aD.lk_smallA LKS.
    destruct (LKS R1 m1 s2 n HRI1 HW2 HK1 HL1 A10 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HL2 & B12 & Hfr2).
    clear LKS.
    rewrite EL2 in *.
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HL2|].
    split; [rewrite B12; dsred; reflexivity | fw_chain].
Qed.

Lemma body_runA : forall regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD ->
  let '(s', brk) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_body s ws in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if brk then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word)
                          else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x774)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s'
    /\ LREGSP R /\ (if brk then True else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s'))
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using AMEMCPY HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  intros regs m s HRI HW HK HL HBS Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aB.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  secp FillWinF6aC.rb_exitA RBX.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  -
    secp FillWinF6aSr.slide_runA SRN.
    destruct (SRN regs m s HRI HW HK HL ltac:(lia) ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in HBS; lia))
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & A15 & Hfr1).
    clear SRN HX1.
    cbv zeta in HRI1, HK1.
    set (s7 := slide_hash (FillWin6aA.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWinF6aB.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6aA.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + destruct (RBX R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A15 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [exact I | fw_chain].
    + destruct (tail_runA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A15
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C12 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [exact C12 | fw_chain].
  - secp FillWinF6aB.h_noslideA HNS.
    destruct (HNS regs m s HRI HW HK HL ltac:(lia)) as (R1 & Hms1 & HL1 & A15 & Hfr1).
    clear HNS.
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + destruct (RBX R1 m s (moreof s) HRI HW HK HL1 A15 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [exact I | fw_chain].
    + destruct (tail_runA R1 m s (moreof s) HRI HW HK HL1 A15
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HL3 & C12 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HL3|]. split; [exact C12 | fw_chain].
Qed.

Lemma loop_runA : forall f regs m s,
  RI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.MIN_LOOKAHEAD - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s <= Z.of_nat f ->
  let s' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window_loop f s ws in
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x14c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window + 0x914)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s' /\ BSI s' /\ LREGSP R
    /\ (forall x : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in x OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWinF6aC.fwk = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs x).
Proof using AMEMCPY HAM HD2 HF HFW HINP HLFimg HSHW HUB HUBT PV2 RBUF ROM_local.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runA regs m s HRI HW HK HL HBS Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIA s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A12 & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HL1 | exact Hfr1].
  - specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws.
    pose proof (wf_look _ _ _ HW1) as Vlook1. pose proof (wf_sl _ _ _ HW1) as Vsl1.
    pose proof (wf_ins _ _ _ HW1) as Vins1.
    secp FillWinF6aE.condA CND.
    destruct (CND R1 m1 s1 HRI1 HK1 HL1 A12 Vai1 ltac:(lia)) as (R2 & Hms2 & HL2 & Hfr2).
    clear CND.
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 (proj1 HL2) HBB El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|].
      split; [exact HL3 | fw_chain].
    + exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|].
      split; [exact HL2 | fw_chain].
Qed.

Theorem fill_window_correctA :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> BSI ds ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs0 ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r fw_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FillWin6aA.zstR m' S p zp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) /\ CSTL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds) /\ BSI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.fill_window ds)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof using Hret HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg.
  intros H1 H2 H10 HBS. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. pose proof (fp_look _ _ _ _ _ _ _ _ _ _ _ HFW) as Hlook.
  pose proof (wf_look _ _ _ HW) as Vlook.
  secp FillWinF6aP.pro_runA PRO.
  destruct PRO as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hfr1).
  destruct (loop_runA 263%nat R1 m1 ds HRI1 HW HK1 HL1 HBS Hlook
              ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HW2 & HB2 & HL2 & Hfr2).
  secp FillWinF6aF.hw_runA HWR.
  destruct (HWR R2 m2 _ HRI2 HW2 HK2 HL2) as (R3 & m3 & Hms3 & HRI3 & B2 & Hfr3). clear HWR.
  secp FillWinF6aF.epiA EPI.
  destruct (EPI R3 m3 _ HRI3 B2)
    as (R4 & Hms4 & C2 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & Hfr4).
  exists R4, m3.
  split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [exact C2|].
  split.
  { intros r Hr.
    destruct (reg_in r FillWinF6aF.restoredA) eqn:E.
    - apply reg_in_true_InA in E. cbn [In FillWinF6aF.restoredA] in E.
      destruct E as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]];
        first [ rewrite C1; symmetry; exact H1 | rewrite C2; symmetry; exact H2 | assumption ].
    - pose proof (reg_in_app_falseA r fw_clobA FillWinF6aF.restoredA Hr E) as Hbig.
      rewrite (Hfr4 r E).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hbig]; reflexivity. }
  destruct HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & _ & _ & Hag3 & Hgr3 & Hrom3).
  unfold fill_window. cbv zeta.
  split; [exact Hz3|].
  split; [apply fill_window_high_wfA; exact HW2|].
  split.
  { revert HK2. unfold FillWin6aA.CSTL, fill_window_high. cbv zeta.
    destruct (_ <? _); [|tauto]. destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto|].
    destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto | tauto]. }
  split.
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.BSI in *. destruct (fill_window_high_bsA (fill_window_loop 263 ds ws)) as [E1 E2].
    rewrite E1, E2. exact HB2. }
  split; [exact Hag3|]. split; [exact Hgr3 | exact Hrom3].
Qed.

End Walk.
End FXG.
