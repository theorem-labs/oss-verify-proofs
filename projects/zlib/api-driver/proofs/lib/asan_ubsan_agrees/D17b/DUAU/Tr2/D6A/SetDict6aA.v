(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*                  , the BOTH (ASan + UBSan) edition, on       's converter twin          of the ASan text (imports moved to
   the Both tree). TWO changes of mine: (1) the frame numbers are the BOTH function's (both-patched.dis e786d02d, deflateSetDictionary
          , l.96549: frame 288, the body's slots 0 .. 183, the saved registers at 184 .. 287); (2) the SPLIT ruled by           
   (         ): the fill_window call sd_fw and the hypotheses only it used (Hwrap0, HUB, AMEMCPY, AMEMSET, ADLERF, CRCF, HINP)
   live in Both/D6A/SetDict6aAfw.v, and this text no longer Requires FillWinF6aG. *)
(*              (ASan deflate, deflateSetDictionary part 2,                            ): deflateSetDictionary's window
   fills and insert loop on the dsl ASan image (D6A, mstepsF over s6a_segs), part A: the twin of        's
   D6U/SetDict6uA, in the footprint form. The representation SRI between fill_window calls, and the call itself
   (       's FillWinF6aG.fill_window_correctA, its Section hypotheses rebuilt at each call from the first call's). What
   differs from U: setdict's ASan body spills to its own frame (zlib 1.4: slots 8 .. 40 and 88 .. 184; 1.3.1: 0 .. 32 and 72 .. 168; above
   fill_window's stack window), so SRI lets those bytes change too (LFF); fill_window_correctA also takes the shadow facts SHW, the bands
   FWAM and the footprint FWF, which a later call gets from the first call's (SHW_agree; FWAM and FWF by CSTL). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SD.
(* the memory, the frame's sp (setdict's, after its 288-byte prologue on the both image: both-patched.dis l.96550; the ASan 1.4 frame is 304) and the state at the first fill_window call *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.

Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
(** fill_window's write set and the frame slots setdict's body writes. zlib 1.4 (a14.dis, deflateSetDictionary
           , frame 304): 8 .. 40 and 88 .. 184 (0, 48 .. 80 and 192, saved by the head, stay). BOTH (both-patched.dis,
    deflateSetDictionary        , frame 288): after the first fill_window call (       ) the body stores to the slots 40, 64, 152
    (l.96823-     ), 144 (l.96842), 8 (l.96847), 128 (l.96848), 136 (l.96857), 0 (l.96859), 120 (l.96861), 24 (l.96864) and 16
    (l.96867), and to no other slot; 32, 48, 56, 72 .. 112 and 160 .. 176, written by the head, stay. ASan 1.3.1: 0 .. 32 and
    72 .. 168 *)
Definition LFF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := (sp, 32) :: (sp + 40, 8) :: (sp + 64, 8) :: (sp + 120, 40) :: LFW.
Hypothesis HFRimg : forall x, sp <= x < sp + 184 -> IMG6A_LO <= x < IMG6A_HI -> False.

(** what stays put across setdict's fills and inserts (FillWin6aA.CSTL at the first call's state) *)
Definition SC (s : deflate_state) : Prop := FillWin6aA.CSTL ds s.

(** the representation between the calls: the state's cells, only LFF changed since [mem] *)
Definition SRI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ agree_out LFF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Lemma SRI_init : SRI mem ds.
Proof.
  split; [exact (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW)|]. split; [apply agree_out_refl|].
  split; [intros x Hx; exact Hx | exact HROM].
Qed.

Lemma SC_init : SC ds.
Proof.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  unfold SC, FillWin6aA.CSTL. split; [exact (wf_wl _ _ _ W)|]. split; [exact (wf_pl _ _ _ W)|].
  split; [exact (wf_hl _ _ _ W)|]. repeat split; reflexivity.
Qed.

Lemma in_LFF_l : forall x, in_franges LFW x -> in_franges LFF x.
Proof. intros x Hx. unfold LFF. cbn [in_franges]. right. right. right. right. exact Hx. Qed.

(** LFF lies in LowMem / HighMem, outside the image *)
Lemma LFF_band : forall x, in_franges LFF x -> x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros x Hx. pose proof HAM as (A1 & A2 & A3 & A4 & A5 & _ & A7 & A8).
  unfold LFF, FillWin6aA.LF in Hx. cbn [in_franges] in Hx.
  (* both: FW_STK is a sum of named frames (FillWin6aA l.56), so its value comes by FW_STK_val, not by unfolding *)
  pose proof FW_STK_val as HSTK.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in *. lia.
Qed.
Lemma LFF_img : forall x, in_franges LFF x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof.
  intros x Hx Hi. unfold LFF in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[Hx|[Hx|Hx]]]].
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HLFimg x Hx Hi).
Qed.

(** fill_window's bands, footprint and shadow facts at a later state of the walk, from the first call's *)
Lemma FWAM_of : forall s, SC s -> FWAM S p zp s sp.
Proof.
  intros s HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  unfold FWAM in *. rewrite Cws, Chs, Cin. exact HAM.
Qed.

Lemma FWF_of : forall s, SC s -> FWF RNG S sp p zp s.
Proof.
  intros s HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  unfold FWF in *. rewrite Cws, Chs, Cin. exact HF.
Qed.

Lemma SHW_of : forall m s, SRI m s -> SC s -> SHW S p zp s sp m.
Proof.
  intros m s (Hz & Hag & Hgr & Hrom) HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  assert (E : SHW S p zp s sp mem) by (unfold SHW in *; rewrite Cws, Chs, Cin; exact HSHW).
  eapply (SHW_agree S p zp s sp LFF mem m E (FWAM_of s HC)); [rewrite Cws; pose proof (wf_wsr _ _ _ W); lia
                                                          | rewrite Chs; pose proof (wf_hsr _ _ _ W); lia
                                                          | exact Hag | exact LFF_band | exact LFF_img].
Qed.

(** the shadow facts at the first call's sizes, on any memory SRI relates to mem *)
Lemma SHW_SRI : forall m s, SRI m s -> SHW S p zp ds sp m.
Proof.
  intros m s (_ & Hag & _). pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  pose proof (wf_wsr _ _ _ W). pose proof (wf_hsr _ _ _ W).
  exact (SHW_agree S p zp ds sp LFF mem m HSHW HAM ltac:(lia) ltac:(lia) Hag LFF_band LFF_img).
Qed.

(** fill_window's precondition at a later state, from the first call's *)
Lemma fw_pre_of : forall m s, SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK m S sp p zp s.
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

(* ===================================================================== *)
(** ** SRI across the loop's own writes (U's SRI_transport / SRI_upd*, over LFF), and the frame *)

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
(* both: FW_STK unfolds to a sum of named frames (FillWin6aA l.56), not to a numeral; FW_STK_val, unfolded with the
   rest, gives lia that sum's value (4464) *)
Local Ltac open_fw := open_fwpre HFW; pose proof FW_STK_val; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac in_LF := unfold LFF, FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

(** the regions the state's cells live in; setdict's frame lies apart from them and below 2^47 *)
Definition RGS : franges := [(S, dsl_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, zsl_SIZE); (INP, ILEN)].
Hypothesis HFRap : disj_franges RGS sp 184.
Hypothesis HFRb : sp + 288 <= 2 ^ 47.

Lemma SRI_transport : forall m m' s s' (G : franges),
  SRI m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges LFF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6a_segs m' p s' -> dsl_prevA s6a_segs m' p s' -> dsl_headA s6a_segs m' p s' ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s') -> zsl_input s6a_segs m' zp (ds_strm s') ->
  SRI m' s'.
Proof.
  intros m m' s s' G (Hz & Hag & Hgr & Hrom) HagG HGLF Hgr' Hsc' Hw' Hp' Hh' Hzs' Hin'.
  split; [unfold zst; split; [exact Hsc'|]; split; [exact Hw'|]; split; [exact Hp'|]; split; [exact Hh'|];
          split; [exact Hzs'|exact Hin']|].
  split; [intros x Hx; rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))); exact (Hag x Hx)|].
  split; [intros x Hx; apply Hgr', Hgr, Hx|].
  apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (LFF_img _ (HGLF _ HG) Hx).
Qed.

Lemma szst_keep_S : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s.
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6a_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma szst_keep_W : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma szst_keep_PV : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma szst_keep_HD : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma szst_keep_Z : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s).
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6a_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma szst_keep_IN : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6a_segs m' zp (ds_strm s).
Proof.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(** a store into one of the state's scalar fields fill_window also writes *)
Lemma SRI_updS : forall m s (off : Z) (w : nat) v s',
  SRI m s -> SC s ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LFF (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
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
Proof. sri_field (dsl_upd_strstart s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma SRI_lookahead : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. sri_field (dsl_upd_lookahead s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma SRI_ins_h : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. sri_field (dsl_upd_ins_h s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(** the head and prev arrays rewritten in place *)
Lemma SRI_updHD : forall m m' s h',
  SRI m s -> SC s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6a_segs m' HD 2 2 hs (arr_get h') ->
  SRI m' (set_head s h').
Proof.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (SRI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF, FillWin6aA.LF. cbn [in_franges]. do 12 right. left. lia.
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
  arr_len pv' = ws -> cells s6a_segs m' PV 2 2 ws (arr_get pv') ->
  SRI m' (set_prev s pv').
Proof.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (SRI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF, FillWin6aA.LF. cbn [in_franges]. do 11 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(** a store into the slots setdict's body writes after the first fill_window call (both: 0 .. 24, 40, 64, 120 .. 152): the state's cells stay *)
Lemma frame_disj : forall b n X len, sp <= b -> b + n <= sp + 184 ->
  (forall x, X <= x < X + len -> in_franges RGS x) -> disj_franges [(b, n)] X len.
Proof.
  intros b n X len H1 H2 HX x Hx [Hb|[]]. exact (HFRap x ltac:(lia) (HX x Hx)).
Qed.

Lemma SRI_frame : forall m s (b : Z) bs,
  SRI m s -> SC s ->
  (sp <= b /\ b + Z.of_nat (length bs) <= sp + 32) \/ (sp + 40 <= b /\ b + Z.of_nat (length bs) <= sp + 48) \/ (sp + 64 <= b /\ b + Z.of_nat (length bs) <= sp + 72) \/ (sp + 120 <= b /\ b + Z.of_nat (length bs) <= sp + 160) ->
  SRI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs) s.
Proof.
  intros m s b bs HRI HC Hb. open_fw. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  assert (B : sp <= b /\ b + Z.of_nat (length bs) <= sp + 184) by lia.
  assert (Hag : agree_out [(b, Z.of_nat (length bs))] m (wbytes m (zw b) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw b) bs x <> None) by (intros x Hx; apply wbytes_grows; exact Hx).
  eapply (SRI_transport m _ s s [(b, Z.of_nat (length bs))] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF. cbn [in_franges]. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_PV m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
Qed.

(** setdict's frame slots: 8-byte cells at sp + c, 0 <= c <= 176 (both: the body's slots end at 184, where the saved registers begin) *)
Fixpoint sslots (m : word -> option byte) (l : list (Z * Z)) : Prop :=
  match l with [] => True | (c, v) :: l' => cell s6a_segs m (sp + c) 8 v /\ sslots m l' end.

Definition sslots_in (l : list (Z * Z)) : bool := forallb (fun cv => (0 <=? fst cv) && (fst cv + 8 <=? 184)) l.

Lemma sslots_agree : forall l (F : franges) m m',
  sslots m l -> sslots_in l = true -> agree_out F m m' -> disj_franges F sp 184 -> sslots m' l.
Proof.
  induction l as [|[c v] l IH]; intros F m m' Hs Hin Hag Hd; [exact I|]. open_fw.
  destruct Hs as [Hc Hs]. cbn [sslots_in forallb fst] in Hin. apply andb_prop in Hin as [Hc1 Hin].
  apply andb_prop in Hc1 as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [|exact (IH F m m' Hs Hin Hag Hd)].
  eapply (cell_agree_out s6a_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | exact Hc].
Qed.

(** fill_window's write set misses the frame *)
Lemma LFW_frame : disj_franges LFW sp 184.
Proof.
  intros x Hx HL. open_fw. unfold FillWin6aA.LF, FW_STK in HL. cbn [in_franges] in HL.
  apply (HFRap x Hx). unfold RGS, dsl_SIZE, zsl_SIZE. cbn [in_franges]. lia.
Qed.

(** a store inside the state's regions misses the frame *)
Lemma sslots_rgs : forall l m (b : Z) bs,
  sslots m l -> sslots_in l = true -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x, b <= x < b + Z.of_nat (length bs) -> in_franges RGS x) -> sslots (wbytes m (zw b) bs) l.
Proof.
  intros l m b bs Hs Hin H0 H1 HR. eapply (sslots_agree l [(b, Z.of_nat (length bs))] m); [exact Hs | exact Hin | |].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x Hx [Hb|[]]. exact (HFRap x Hx (HR x ltac:(lia))).
Qed.

End SD.

(** a frame slot through a store to another slot, and its own store; the offsets are numerals, checked by computation
    (FillWin6aA.cell_wo_sp / cell_ws_sp over setdict's frame above sp) *)
Lemma cell_wo_spp : forall (m : word -> option byte) (sp c d : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 184 <= 2 ^ 64 -> length bs = 8%nat ->
  (0 <=? c) && (c + 8 <=? 184) && (0 <=? d) && (d + 8 <=? 184) && ((c + 8 <=? d) || (d + 8 <=? c)) = true ->
  cell s6a_segs (wbytes m (zw (sp + d)) bs) (sp + c) 8 v.
Proof.
  intros m sp c d v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

Lemma cell_ws_spp : forall (m : word -> option byte) (sp c : Z) v,
  0 <= sp -> sp + 184 <= 2 ^ 64 -> (0 <=? c) && (c + 8 <=? 184) = true ->
  cell s6a_segs (wbytes m (zw (sp + c)) (Z_to_le_bytes 8 v)) (sp + c) 8 v.
Proof.
  intros m sp c v Hsp0 Hsp Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb. apply cell_write_same; cbn; lia.
Qed.

End FXG.

(* a slot of setdict's frame through a tower of frame stores, decided syntactically on the offsets *)
Ltac frame_towerP H0 H1 :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (cell_ws_spp m s c v); [exact H0 | exact H1 | reflexivity])
      else (apply (cell_wo_spp m s c d v bs); [frame_towerP H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity])
  | _ => assumption
  end.
