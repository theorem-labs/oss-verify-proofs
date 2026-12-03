(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aG.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aG. *)
(*                            's D6A/FillWinF6aG replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, composed: the read and the insert of one
   pass (the twin of FillWin6uD.tail_run), one pass of the loop (body_run's), the loop (loop_run's), and
   fill_window_correctA, the twin of FillWin6uD.fill_window_correct. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aP FillWinF6aB FillWinF6aS FillWinF6aR FillWinF6aD FillWinF6aE FillWinF6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_true_InA : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseA : forall (r : reg) l1 l2,
  reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

(** read_buf of 0 bytes: nothing (avail_in > 0) *)
Lemma read_buf_zeroA : forall s off, 0 < cs_avail_in (ds_strm s) -> read_buf s (RB_window off) 0 = (s, 0).
Proof.
  intros s off Ha. unfold read_buf. cbv zeta. destruct (Z.ltb_spec 0 (cs_avail_in (ds_strm s))); [|lia].
  reflexivity.
Qed.

(** fill_window's callee clobbers: the temporaries and the arguments (the rest is kept or restored) *)
Definition fw_clobA : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSB := (FillWinF6aD.LREGSB S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation BSI := FillWin6uA.BSI.
Local Abbreviation moreof := (FillWinF6aB.moreof ds).
Local Abbreviation ILINV := (FillWinF6aE.ILINV ds).

Local Abbreviation pro_runA :=
  (FillWinF6aP.pro_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM HLFimg).
Local Abbreviation h_noslideA :=
  (FillWinF6aB.h_noslideA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM HLFimg).
Local Abbreviation slide_runA :=
  (FillWinF6aS.slide_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY HLFimg).
Local Abbreviation rb_exitA := (FillWinF6aC.rb_exitA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg).
Local Abbreviation rb_zeroA := (FillWinF6aC.rb_zeroA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg).
Local Abbreviation rb_runA :=
  (FillWinF6aR.rb_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY ADLERF CRCF HINP
     HLFimg).
Local Abbreviation lk_smallA :=
  (FillWinF6aD.lk_smallA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg).
Local Abbreviation lk_bigA :=
  (FillWinF6aD.lk_bigA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg).
Local Abbreviation il_loopA := (FillWinF6aE.il_loopA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg).
Local Abbreviation condA := (FillWinF6aE.condA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HLFimg).
Local Abbreviation hw_runA :=
  (FillWinF6aF.hw_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMSET HLFimg).
Local Abbreviation epiA := (FillWinF6aF.epiA mem S sp p zp ds ra regs0 ROM RNG Hret HFW HF HD2 PV2 HAM).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.

(** * The model's facts (FillWin6uD's, for the twin's own section) *)

Lemma read_buf_bsA : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsA : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  lazymatch goal with |- context [fill_window_insert n ?s2 (str + 1)] =>
    destruct (IH s2 (str + 1)) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsA : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsA n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fill_window_body_BSIA : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold FillWin6uA.BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    { (* zlib 1.4 (mmap-port           ): slide_hash ends with set_slid, which dsred does not list *)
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

Lemma fill_window_high_wfA : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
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
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

(** * One pass *)

(** the read (avail_in <> 0) and the insert: from f + 0x370 to the loop test (U's tail_run) *)
Lemma tail_runA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSA regs -> getr regs 8 = zw more ->
  0 <= more -> more = 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  let s' := fw_insert (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ FWX m' /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s')
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  intros regs m s more HRI HW HK HX HL H8 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  assert (Hrw : rb_wrap (ds_wrap s)) by (rewrite Kwr; exact Hwrap).
  assert (HRB : exists R1 m1, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                                (mkst R1 ((waddr! (AddrA.f_fill_window + 0x538)) : word) m1 s6a_rom)
                  /\ RI m1 (fst r) /\ CSTL (fst r) /\ FWX m1 /\ FillWinF6aC.LREGSN S sp R1 (snd r)
                  /\ (forall x : reg, reg_in x fwk = false -> getr R1 x = getr regs x)).
  { destruct (Z.eq_dec more 0) as [M0|M0].
    - destruct (rb_zeroA regs m s more HRI HW HK HL H8 M0 Hai) as (R1 & Hms1 & HL1 & Hfr1).
      subst r. rewrite M0. rewrite read_buf_zeroA by lia. cbn [fst snd].
      exists R1, m. split; [exact Hms1|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HX|].
      split; [exact HL1 | fr_weak Hfr1].
    - destruct (rb_runA regs m s more HRI HW HK HX HL H8 ltac:(lia) Hai Hrw)
        as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
      exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|].
      split; [exact HL1 | exact Hfr1]. }
  destruct HRB as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - destruct (lk_bigA R1 m1 s2 n HRI1 HW2 HK1 HX1 HL1 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & HIL2 & Hfr2).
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
    destruct (il_loopA (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HX2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & B12 & Hfr3).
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
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [exact HL3|].
    split; [rewrite B12, EL3; subst s3; dsred; reflexivity | fw_chain].
  - destruct (lk_smallA R1 m1 s2 n HRI1 HW2 HK1 HX1 HL1 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & B12 & Hfr2).
    rewrite EL2 in *.
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HX2|]. split; [exact HL2|].
    split; [rewrite B12; dsred; reflexivity | fw_chain].
Qed.

(** one pass of the loop, from its head (f + 0x144) to the loop test, or out with avail_in = 0 (U's body_run) *)
Lemma body_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R (if brk then ((waddr! (AddrA.f_fill_window + 0x920)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x77c)) : word)) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ FWX m'
    /\ (if brk then LREGSA R else LREGSB R /\ getr R 12 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aB.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - destruct (slide_runA regs m s HRI HW HK HL ltac:(lia))
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & A8 & A22 & Hfr1).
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
    + destruct (rb_exitA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A8 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + destruct (tail_runA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HX1 HL1 A8
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & C12 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [split; [exact HL3 | exact C12] | fw_chain].
  - destruct (h_noslideA regs m s HRI HW HK HL ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HX1 & HL1 & A8 & A22 & Hfr1).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + destruct (rb_exitA R1 m1 s (moreof s) HRI1 HW HK HL1 A8 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + destruct (tail_runA R1 m1 s (moreof s) HRI1 HW HK HX1 HL1 A8
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & C12 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [split; [exact HL3 | exact C12] | fw_chain].
Qed.

(** * The loop *)

Lemma loop_runA : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x920)) : word) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ BSI s' /\ FWX m' /\ LREGSA R
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runA regs m s HRI HW HK HL HBS Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIA s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HX1|]. split; [exact HL1 | exact Hfr1].
  - destruct HL1 as (HL1 & A12). specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws.
    pose proof (wf_look _ _ _ HW1) as Vlook1. pose proof (wf_sl _ _ _ HW1) as Vsl1.
    pose proof (wf_ins _ _ _ HW1) as Vins1.
    destruct (condA R1 m1 s1 HRI1 HK1 HL1 A12 Vai1 ltac:(lia)) as (R2 & Hms2 & HL2 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 HBB El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HX3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|]. split; [exact HX3|].
      split; [exact HL3 | fw_chain].
    + exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|]. split; [exact HX1|].
      split; [exact HL2 | fw_chain].
Qed.

(** * fill_window *)

Theorem fill_window_correctA :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', mstepsF s6a_segs RNG (mkst regs0 ((waddr! AddrA.f_fill_window) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r fw_clobA = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  intros H1 H2 H10 HBS. pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. pose proof (fp_look _ _ _ _ _ _ _ _ _ _ _ HFW) as Hlook.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (pro_runA H1 H2 H10) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hfr1).
  destruct (loop_runA 263%nat R1 m1 ds HRI1 HW HK1 HL1 HBS Hlook
              ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HW2 & HB2 & HX2 & HL2 & Hfr2).
  destruct (hw_runA R2 m2 _ HRI2 HW2 HK2 HX2 HL2) as (R3 & m3 & Hms3 & HRI3 & B2 & Hfr3).
  destruct (epiA R3 m3 _ HRI3 B2)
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
  { unfold FillWin6uA.BSI in *. destruct (fill_window_high_bsA (fill_window_loop 263 ds ws)) as [E1 E2].
    rewrite E1, E2. exact HB2. }
  split; [exact Hag3|]. split; [exact Hgr3 | exact Hrom3].
Qed.

End Walk.
End FXG.
