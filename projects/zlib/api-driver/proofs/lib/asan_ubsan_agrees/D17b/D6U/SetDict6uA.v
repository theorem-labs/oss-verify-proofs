(*         (ZD2_U, deflateSetDictionary,           ): deflateSetDictionary's window fills and insert loop on the dsl
   ubsan image (D6U, msteps over s6u_segs), part A: the representation SRI between fill_window calls and the call
   itself (FillWin6uD.fill_window_correct, its fw_pre rebuilt at each call from the first call's). setdict sets
   wrap = 0 before the first fill, so every fill reads the dictionary without a checksum (rb_wrap 0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uD.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SD.
(* the memory, the frame's sp (setdict's, after its 64-byte prologue) and the state at the first fill_window call *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.

(** what stays put across setdict's fills and inserts (FillWin6uA.CSTL at the first call's state) *)
Definition SC (s : deflate_state) : Prop := FillWin6uA.CSTL ds s.

(** the representation between the calls: the state's cells, only fill_window's write set changed since [mem] *)
Definition SRI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ agree_out LFW mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Lemma SRI_init : SRI mem ds.
Proof.
  split; [exact (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW)|]. split; [apply agree_out_refl|].
  split; [intros x Hx; exact Hx | exact HROM].
Qed.

Lemma SC_init : SC ds.
Proof.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  unfold SC, FillWin6uA.CSTL. split; [exact (wf_wl _ _ _ W)|]. split; [exact (wf_pl _ _ _ W)|].
  split; [exact (wf_hl _ _ _ W)|]. repeat split; reflexivity.
Qed.

(** fill_window's precondition at a later state, from the first call's *)
Lemma fw_pre_of : forall m s, SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 m S sp p zp s.
Proof.
  intros m s (Hz & Hag & Hgr & Hrom) HC HW HL.
  destruct HFW as [Z0 W0 L0 M1 M2 M3 M4 M5 M6 B1 B2 B3 B4 B5 B6 B7 AP].
  pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  constructor.
  - exact Hz.
  - rewrite Cws, Chs. exact HW.
  - exact HL.
  - intros x Hx. apply Hgr. apply M1. exact Hx.
  - intros x Hx. apply Hgr. apply M2. exact Hx.
  - rewrite Cws. intros x Hx. apply Hgr. apply M3. exact Hx.
  - rewrite Cws. intros x Hx. apply Hgr. apply M4. exact Hx.
  - rewrite Chs. intros x Hx. apply Hgr. apply M5. exact Hx.
  - intros x Hx. apply Hgr. apply M6. exact Hx.
  - exact B1.
  - exact B2.
  - rewrite Cws. exact B3.
  - rewrite Cws. exact B4.
  - rewrite Chs. exact B5.
  - exact B6.
  - rewrite Cin. exact B7.
  - unfold fw_regions in *. rewrite Cws, Chs, Cin. exact AP.
Qed.

(** fill_window from its entry, at a state the setdict walk reaches *)
Lemma sd_fw : forall regs m s (ra : word),
  SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s -> ret_ok ra ->
  getr regs 1 = ra -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrU.f_fill_window) : word) m s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ SRI m' (fill_window s) /\ SC (fill_window s) /\ fw_wf ws hs (fill_window s) /\ BSI (fill_window s).
Proof.
  intros regs m s ra HRI HC HW HL HBS Hret H1 H2 H10.
  pose proof (fw_pre_of m s HRI HC HW HL) as HFWs.
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
  pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  assert (HLFs : FillWin6uA.LF S sp p s = LFW) by (unfold FillWin6uA.LF; rewrite Cws, Chs; reflexivity).
  destruct (fill_window_correct m S sp p zp s ra regs ROM Hret HFWs
              ltac:(unfold rb_wrap; rewrite Cwr, Hwrap0; left; reflexivity) HD2 PV2 Hrom ROM_local MEMCPY MEMSET ADLER HUB
              ltac:(rewrite Cin; exact HINP) ltac:(rewrite HLFs; exact HLFimg) H1 H2 H10 HBS)
    as (R & m' & Hms & A2 & Hfr & Hz' & HW' & HK' & HB' & Hag' & Hgr' & Hrom').
  rewrite HLFs in Hag'.
  exists R, m'. split; [exact Hms|]. split; [exact A2|]. split; [exact Hfr|].
  split.
  { split; [exact Hz'|]. split; [eapply agree_out_trans; [exact Hag | exact Hag']|].
    split; [intros x Hx; apply Hgr', Hgr, Hx | exact Hrom']. }
  split.
  { unfold SC, FillWin6uA.CSTL in *. destruct HK' as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
    rewrite K6, K7 in *. rewrite Cws, Chs in *. repeat split; congruence. }
  split; [rewrite Cws, Chs in HW'; exact HW' | exact HB'].
Qed.

(* ===================================================================== *)
(** ** SRI across the loop's own writes (FillWin6uA's RI_transport / RI_upd* without fill_window's frame) *)

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac in_LF := unfold FillWin6uA.LF; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

Lemma SRI_transport : forall m m' s s' (G : franges),
  SRI m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges LFW x) ->
  (forall x, m x <> None -> m' x <> None) ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6u_segs m' p s' -> dsl_prevA s6u_segs m' p s' -> dsl_headA s6u_segs m' p s' ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s') -> zsl_input s6u_segs m' zp (ds_strm s') ->
  SRI m' s'.
Proof.
  intros m m' s s' G (Hz & Hag & Hgr & Hrom) HagG HGLF Hgr' Hsc' Hw' Hp' Hh' Hzs' Hin'.
  split; [unfold zst; split; [exact Hsc'|]; split; [exact Hw'|]; split; [exact Hp'|]; split; [exact Hh'|];
          split; [exact Hzs'|exact Hin']|].
  split; [intros x Hx; rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))); exact (Hag x Hx)|].
  split; [intros x Hx; apply Hgr', Hgr, Hx|].
  apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (HLFimg _ (HGLF _ HG) Hx).
Qed.

Lemma szst_keep_S : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p s.
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6u_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma szst_keep_W : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma szst_keep_PV : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma szst_keep_HD : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6u_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma szst_keep_Z : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6u_segs m' strm zp S (ds_strm s).
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6u_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma szst_keep_IN : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6u_segs m' zp (ds_strm s).
Proof.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6u_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(** a store into one of the state's scalar fields fill_window also writes *)
Lemma SRI_updS : forall m s (off : Z) (w : nat) v s',
  SRI m s -> SC s ->
  dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LFW (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  SRI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof.
  intros m s off w v s' HRI HC Hsc' Ew Ep Eh Est Hsub Ho1 Ho2. open_fw.
  assert (Hag : agree_out [(S + off, Z.of_nat w)] m (wbytes m (zw (S + off)) (Z_to_le_bytes w v))).
  { apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; lia. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw (S + off)) (Z_to_le_bytes w v) x <> None).
  { intros x Hx. apply wbytes_grows. exact Hx. }
  apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 1%nat 5%nat. apart 1%nat 6%nat.
  eapply (SRI_transport m _ s s' [(S + off, Z.of_nat w)] HRI Hag); try assumption.
  - intros x Hx. apply Hsub. cbn in Hx. lia.
  - unfold dsl_windowA. rewrite Ew. apply (szst_keep_W m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. rewrite Ep. apply (szst_keep_PV m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. rewrite Eh. apply (szst_keep_HD m _ s _ HRI HC Hag).
    apply disj_franges_cons; [lia | apply disj_franges_nil].
  - rewrite Est. apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - rewrite Est. apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Local Ltac sri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply SRI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma SRI_strstart : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. sri_field (dsl_upd_strstart s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma SRI_lookahead : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. sri_field (dsl_upd_lookahead s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma SRI_ins_h : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. sri_field (dsl_upd_ins_h s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

(** the head and prev arrays rewritten in place *)
Lemma SRI_updHD : forall m m' s h',
  SRI m s -> SC s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6u_segs m' HD 2 2 hs (arr_get h') ->
  SRI m' (set_head s h').
Proof.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (SRI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. do 8 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_PV m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_headA. cbn [ds_head set_head]. rewrite Hlen. exact Hc.
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

Lemma SRI_updPV : forall m m' s pv',
  SRI m s -> SC s ->
  agree_out [(PV, 2 * ws)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len pv' = ws -> cells s6u_segs m' PV 2 2 ws (arr_get pv') ->
  SRI m' (set_prev s pv').
Proof.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (SRI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold FillWin6uA.LF. cbn [in_franges]. do 7 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(* (proved without touching the section's hypotheses, so they take only [ds]) *)
Lemma SC_set_head : forall s h', SC s -> arr_len h' = hs -> SC (set_head s h').
Proof. intros s h' HC Hl. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_set_prev : forall s pv', SC s -> arr_len pv' = ws -> SC (set_prev s pv').
Proof. intros s pv' HC Hl. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_ins_h : forall s v, SC s -> SC (set_ins_h s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_strstart : forall s v, SC s -> SC (set_strstart s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.
Lemma SC_lookahead : forall s v, SC s -> SC (set_lookahead s v).
Proof. intros s v HC. unfold SC, FillWin6uA.CSTL in HC |- *. dsred. tauto. Qed.

End SD.
End FXG.
