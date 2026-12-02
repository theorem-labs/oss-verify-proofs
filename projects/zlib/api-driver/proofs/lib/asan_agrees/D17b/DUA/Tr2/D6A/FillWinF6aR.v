(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aR.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aR. *)
(*                            's D6A/FillWinF6aR replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, read_buf's second half (after
   D6A/FillWinF6aC's head): __asan_memcpy's copy into the window (back at f + 0x41c), the checksum by wrap (adler32 at 1,
   crc32 at 2 through the proved AUB21 contracts, nothing at 0), strm->adler's store, next_in and total_in += len (to
   f + 0x514), and rb_runA composing read_buf from f + 0x370. *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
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
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (FillWin6aA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold mapped, FW_STK, dsl_SIZE, zsl_SIZE in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold FillWin6aA.fl_list1, FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Abbreviation RBREGS := (FillWinF6aC.RBREGS S sp p).
Local Abbreviation LREGSN := (FillWinF6aC.LREGSN S sp).
Local Abbreviation RI_updW := (FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (FillWin6aA.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
Local Ltac regval := lazymatch goal with |- getr ?R ?r = _ => match goal with H : getr R r = _ |- _ => rewrite H end end.

(* RI and FWX across a callee whose effect is a write inside LF (or none) and changes inside the runtime window below
   the frame (its shadow zero before and after) *)
(* a callee's change inside its window (usp - N, usp) below the frame, its shadow zero before and after, is a change
   inside the runtime window *)
(*                   (proof only): side-goal shapes that cost 5-8 s each in the closer sweeps (fwa_lia's div/mod tries
   over every hidden fact), proved once from HAM's band (LayoutA.amem_rng: LowMem or HighMem below 2^47) *)
Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  end.

Lemma win_tight : forall mw m' (usp N : Z),
  agree_out (stk_out usp N) mw m' -> stk_shz0 s6a_segs mw usp N -> stk_shz0 s6a_segs m' usp N ->
  sp - 4416 <= usp - N -> usp <= sp - 320 -> 0 < N ->
  agree_out [(sp - 4416, 4096)] mw m'.
Proof.
  intros mw m' usp N Hag HZ0 HZ1 H1 H2 HN. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  eapply agree_out_weaken; [apply (stk_out_tighten _ _ usp N Hag HZ0 HZ1); lia|].
  intros x [Hx|[]]. cbn [in_franges]. left. lia.
Qed.

(* and every byte mapped before stays mapped *)
Lemma grows_win : forall m mw m',
  agree_out [(sp - 4416, 4096)] mw m' -> (forall x, m x <> None -> m' x <> None) -> mapped m (sp - 4416) 4096 ->
  forall x, mw x <> None -> m' x <> None.
Proof.
  intros m mw m' Hag Hgr MF x Hx. unfold mapped in MF.
  destruct (Z_lt_dec (bv_unsigned x) (sp - 4416)) as [L|L];
    [| destruct (Z_lt_dec (bv_unsigned x) (sp - 320)) as [L2|L2]].
  - rewrite (Hag x) by (cbn; lia). exact Hx.
  - destruct (Z_lt_dec (bv_unsigned x) (sp - 4416 + 4096)) as [L3|L3].
    + apply Hgr. apply MF. lia.
    + rewrite (Hag x) by (cbn; lia). exact Hx.
  - rewrite (Hag x) by (cbn; lia). exact Hx.
Qed.

Lemma RI_callee : forall mw m' s',
  RI mw s' -> FillWin6aA.CSTL ds s' -> FWX mw -> agree_out [(sp - 4416, 4096)] mw m' ->
  (forall x, mw x <> None -> m' x <> None) ->
  RI m' s' /\ FWX m'.
Proof.
  intros mw m' s' HRI HK HXw Hag' Hgw. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  split.
  - apply (RI_below mw m' s' HRI HK); [unfold FW_STK; replace (4416 - 320) with 4096 by lia; exact Hag' | exact Hgw].
  - eapply (FillWin6aA.FWX_agree S sp _ _ _ HXw Hag'); [intros x Hx [Hin|[]]; lia | lia].
Qed.

(** __asan_memcpy(window + strstart + lookahead, next_in, len), read_buf's copy *)
Lemma rb_copyA : forall regs m s len,
  RI m s -> fw_wf ws hs s -> FillWin6aA.CSTL ds s -> FWX m -> RBREGS regs len (W + (ds_strstart s + ds_lookahead s)) ->
  getr regs 9 = zw (S + 180) -> getr regs 21 = zw 2 ->
  getr regs 1 = zw (addr! (AddrA.f_fill_window + 0x440)) -> getr regs 10 = zw (W + (ds_strstart s + ds_lookahead s)) ->
  getr regs 11 = zw (INP + cs_next_in (ds_strm s)) -> getr regs 12 = zw len ->
  0 < len -> cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) ->
  len <= 2 * ws - ds_strstart s - ds_lookahead s ->
  let off := ds_strstart s + ds_lookahead s in
  let bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len in
  let bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len) in
  let w' := arr_upd (ds_window s) off bytes in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x440)) : word) m' s6a_rom)
    /\ RI m' (set_window s w') /\ FillWin6aA.CSTL ds (set_window s w') /\ FWX m'
    /\ RBREGS R len (W + off) /\ getr R 9 = zw (S + 180) /\ getr R 21 = zw 2
    /\ rdn s6a_segs m' (zw (W + off)) (Z.to_nat len) = Some bs
    /\ bZ bs = bytes /\ length bs = Z.to_nat len
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s len HRI HW HK HX HQ H9 H21 H1 H10 H11 H12 Hlen0 Hlen1 Hlen2 off bytes bs w'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM). unfold mapped, FW_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & SIN & SSK & WW & WIN). unfold FW_STK in SSK.
  assert (IL0 : 0 < ILEN) by lia. specialize (WIN IL0).
  destruct Hz as (_ & Hwin & _ & _ & _ & Hin).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold zsl_input in Hin.
  apart 0%nat 2%nat. apart 0%nat 6%nat. apart 2%nat 6%nat.
  assert (Hrd : rdn s6a_segs m (zw (INP + cs_next_in (ds_strm s))) (Z.to_nat len) = Some bs).
  { subst bs. apply (cells_rdn s6a_segs m INP (arr_len (cs_input (ds_strm s)))); try lia. exact Hin. }
  assert (Hlen : length bs = Z.to_nat len) by (subst bs; apply fbytes_length).
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof HQ as (Q2 & _).
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & FN & _ & FWw & _ & _ & _ & FNw & _).
  specialize (FN IL0). specialize (FNw IL0).
  destruct (AMEMCPY RNG m regs (W + off) (INP + cs_next_in (ds_strm s)) (Z.to_nat len) bs
              (zw (addr! (AddrA.f_fill_window + 0x440))) (sp - 320) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MW; lia)
              ltac:(intros Hp; split;
                      [ apply SIN; lia
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]|];
                        split;
                        [ apply (asan_win_rwin m INP ILEN); [exact WIN | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) ltac:(unfold AM_STK; exact HSW)
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia)
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite Q2; f_equal; lia) H10 H11
              ltac:(rewrite Z2Nat.id by lia; exact H12)
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FN | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hp; split; eapply fwf_wsr_sub; [exact FNw | lia | lia | lia | exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memcpy) with ((waddr! AddrA.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (AGW : agree_out [(W + off, Z.of_nat (length bs))] m (wbytes m (zw (W + off)) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (W + off)) bs) (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. pose proof HAM as (_ & AMW & _). unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_upd; exact Kwl).
  assert (Hib : forall i, cs_next_in (ds_strm s) <= i < cs_next_in (ds_strm s) + Z.of_nat (Z.to_nat len) ->
                0 <= arr_get (cs_input (ds_strm s)) i < 256).
  { intros i Hi. apply (wf_ib _ _ _ HW). lia. }
  assert (HRIW : RI (wbytes m (zw (W + off)) bs) (set_window s w')).
  { eapply (RI_updW m _ s w' off (off + len) HRI HK).
    - replace (off + len - off) with (Z.of_nat (length bs)) by lia. exact AGW.
    - intros x Hx. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_wbytes_bytes s6a_segs m W (2 * ws) (arr_get (ds_window s)) off bs Hwin
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w' bytes.
      rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Kwl, Hlen, arr_slice_length.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat len))), (Z.ltb_spec i (off + Z.max 0 len)),
        (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
      subst bs. rewrite fbytes_nth by (try lia; exact Hib).
      unfold arr_slice. rewrite arr_slice_nat_nth by lia. all: try (f_equal; lia). }
  assert (HKW : FillWin6aA.CSTL ds (set_window s w')) by (apply FillWin6aA.CSTL_set_window; [exact HK | exact Hl']).
  assert (HXW : FWX (wbytes m (zw (W + off)) bs)) by (apply FWX_write_other; [exact HX | lia | lia | lia]).
  pose proof (win_tight _ m' (sp - 320) 4096 ltac:(unfold AM_STK in Hag; exact Hag) HSW0
                ltac:(unfold AM_STK in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  destruct (RI_callee (wbytes m (zw (W + off)) bs) m' (set_window s w') HRIW HKW HXW Hag'
              (grows_win m _ m' Hag' HGR' ltac:(intros x Hx; apply MF; lia)))
    as (HRI' & HX').
  split; [exact HRI'|]. split; [exact HKW|]. split; [exact HX'|].
  split; [eapply FillWinF6aC.RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split; [rewrite (Hfr 9%bv eq_refl); exact H9|]. split; [rewrite (Hfr 21%bv eq_refl); exact H21|].
  split.
  { rewrite (rdn_agree_out s6a_segs _ _ _ _ _ Hag'); [| intros x Hx [Hin2|[]]; lia | lia | lia].
    rewrite <- Hlen. apply rdn_wbytes_hit. rewrite u_zw_small by lia. lia. }
  split; [|split; [exact Hlen | fr_weak Hfr]].
  subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. exact Hib.
Qed.

(* read_buf's registers as symex pins: EVar 41 = len, EVar 42 = dst *)
Definition RBP : list (Z * expr) :=
  [(2, EAdd (EVar 33) (ELit (-320))); (18, ELit 2147450880); (20, EAdd (EVar 32) (ELit 5932));
   (26, EAdd (EVar 32) (ELit 88)); (27, EAdd (EVar 32) (ELit 128)); (19, EVar 41); (22, EVar 37);
   (23, EAdd (EVar 32) (ELit 172)); (24, EVar 41); (25, EAdd (EShr (EVar 37) 3) (ELit 2147450880)); (8, EVar 42)].

(* the wrap check's reads: strm->state's shadow and value (S), wrap's shadow and value, t5 / t6 / ra from the frame;
   then on wrap 1 / 2 the adler field's shadow and value *)
Definition RCK0 : list (option expr) :=
  [RVal (ELit 0); RVal (EVar 32); RVal (ELit 0); RVal (EVar 43); RVal (EAdd (EVar 32) (ELit 120));
   RVal (EAdd (EVar 32) (ELit 112)); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880))].
Definition RCK1 : list (option expr) := RCK0 ++ [RVal (ELit 0); RVal (EVar 44)].

(*                   (2) (proof only): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six
   side assertions are left open (first branch idtac) and closed by their own sentences `6: fo_acc. 5: fo_sok.
   4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.` (the branch tactics word for word); method after             *)
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac fo_acc_pre := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac run_ck s len dst adl dirs rds :=
  let pins := eval vm_compute in (RBP ++ [(9, EAdd (EVar 32) (ELit 180)); (21, ELit 2)]) in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 40%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63); (43%nat, 3);
       (44%nat, 2 ^ 64)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; len; dst; ds_wrap s; adl] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_ck HRI HK HQ :=
  open_fw;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HQ as (Q2 & Q18 & Q20 & Q26 & Q27 & Q19 & Q22 & Q23 & Q24 & Q25 & Q8);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C48 := fresh "C48" in cellS Hz dsl_wrap C48; unfold cell in C48;
    let Zs := fresh "Zs" in pose proof Hz as (_ & _ & _ & _ & Zs & _);
    let Z56 := fresh "Z56" in let Z96 := fresh "Z96" in
    pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as Z56; pose proof (zsl_adler s6a_segs _ _ _ _ _ Zs) as Z96;
    unfold cell in Z56, Z96
  end;
  apart 0%nat 1%nat; apart 0%nat 5%nat; apart 1%nat 5%nat.

Local Ltac ck_fin HQ :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [eapply FillWinF6aC.RBREGS_via; [exact HQ | exact Hfr | reflexivity]|];
    repeat match goal with |- _ /\ _ => split end;
    first [ regkeep Hfr; assumption
          | let A := fresh "A" in
            lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A end; rewrite A;
            rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia]
          | fr_weak Hfr ]
  end.

(** wrap 1: to adler32(strm->adler, dst, len), returning to f + 0x488 *)
Lemma rb_ck1A : forall regs m s len dst,
  RI m s -> FillWin6aA.CSTL ds s -> RBREGS regs len dst -> getr regs 9 = zw (S + 180) -> getr regs 21 = zw 2 ->
  ds_wrap s = 1 -> 0 <= len < 2 ^ 32 -> 0 <= dst < 2 ^ 63 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x440)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f_adler32) : word) m s6a_rom)
    /\ RBREGS R len dst /\ getr R 21 = zw (strm + 96) /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x4ac)) /\ getr R 10 = zw (cs_adler (ds_strm s))
    /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 21; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst HRI HK HQ H9 H21 Hw Hlen Hdst Had. open_ck HRI HK HQ. rewrite Hw in C48.
  clear HROM. fwa_hide.
  run_ck s len dst (cs_adler (ds_strm s)) [false; false; false; false; false] RCK1.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        9 accesses, 7 stack-region goals, 14 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
  10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
  7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto.
  10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto.
  6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto.
  2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide. ck_fin HQ.
Qed.

(** wrap 2: to crc32(strm->adler, dst, len), returning to f + 0x4b8 *)
Lemma rb_ck2A : forall regs m s len dst,
  RI m s -> FillWin6aA.CSTL ds s -> RBREGS regs len dst -> getr regs 9 = zw (S + 180) -> getr regs 21 = zw 2 ->
  ds_wrap s = 2 -> 0 <= len < 2 ^ 32 -> 0 <= dst < 2 ^ 63 -> 0 <= cs_adler (ds_strm s) < 2 ^ 64 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x440)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f_crc32) : word) m s6a_rom)
    /\ RBREGS R len dst /\ getr R 21 = zw (strm + 96) /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x4dc)) /\ getr R 10 = zw (cs_adler (ds_strm s))
    /\ getr R 11 = zw dst /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 21; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst HRI HK HQ H9 H21 Hw Hlen Hdst Had. open_ck HRI HK HQ. rewrite Hw in C48.
  clear HROM. fwa_hide.
  run_ck s len dst (cs_adler (ds_strm s)) [false; false; true; false] RCK1.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        9 accesses, 7 stack-region goals, 13 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
  10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
  7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto.
  9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto.
  5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto.
  1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide. ck_fin HQ.
Qed.

(** wrap 0: no checksum, on to the tail at f + 0x4d4 *)
Lemma rb_ck0A : forall regs m s len dst,
  RI m s -> FillWin6aA.CSTL ds s -> RBREGS regs len dst -> getr regs 9 = zw (S + 180) -> getr regs 21 = zw 2 ->
  ds_wrap s = 0 -> 0 <= len < 2 ^ 32 -> 0 <= dst < 2 ^ 63 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x440)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x4f8)) : word) m s6a_rom)
    /\ RBREGS R len dst /\ getr R 21 = zw 2 /\ getr R 9 = zw (S + 180)
    /\ getr R 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 30 = zw (S + 120) /\ getr R 31 = zw (S + 112)
    /\ (forall r : reg, reg_in r [1; 10; 11; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst HRI HK HQ H9 H21 Hw Hlen Hdst. open_ck HRI HK HQ. rewrite Hw in C48.
  clear HROM. fwa_hide.
  run_ck s len dst 0 [false; false; false; true] RCK0.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        7 accesses, 6 stack-region goals, 11 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc.
  8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
  6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto.
  7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (8 goals, the main goal included); the old sweep after them *)
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide. ck_fin HQ.
Qed.

(* the facts a checksum call needs on m, from RI *)
Local Ltac open_cs HRI HK :=
  open_fw;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let MF := fresh "MF" in let HRM := fresh "HRM" in
  pose proof HRI as (_ & _ & _ & MF & _ & _ & _ & _ & _ & _ & _ & HRM); unfold mapped, FW_STK in MF;
  let HMI := fresh "HMI" in pose proof (proj2 ROM_local _ HRM) as HMI;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSW := fresh "SSW" in let SSK := fresh "SSK" in
  pose proof (SHW_RI _ _ HRI) as (RTC & TB & _ & SSW & _ & _ & _ & _ & SSK & _); unfold FW_STK in SSK;
  let AMW := fresh "AMW" in pose proof HAM as (_ & AMW & _);
  apart 0%nat 2%nat.

(** adler32(adler, P, len) on the window bytes just copied: AUB21's adler32_run6a_ok; only the runtime window below
    the frame changes *)
Lemma rb_adlerA : forall regs m s P (d : list byte) adler len,
  RI m s -> FillWin6aA.CSTL ds s -> FWX m -> RBREGS regs len P ->
  getr regs 21 = zw (strm + 96) -> getr regs 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  rdn s6a_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) = len -> 0 < len -> adler_canon adler ->
  getr regs 1 = zw (addr! (AddrA.f_fill_window + 0x4ac)) -> getr regs 10 = zw adler -> getr regs 11 = zw P ->
  getr regs 12 = zw len ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_adler32) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x4ac)) : word) m' s6a_rom)
    /\ RI m' s /\ FWX m' /\ RBREGS R len P /\ getr R 21 = zw (strm + 96)
    /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s P d adler len HRI HK HX HQ H21 H9 Hrd HP1 HP2 Hdl Hl0 Hcan H1 H10 H11 H12. open_cs HRI HK.
  pose proof Hcan as ((Ha0 & Ha1) & _ & _). pose proof HQ as (Q2 & _).
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 160).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fp_W _ _ _ _ _ _ _ _ _ _ _ HFW) as LW0.
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (ADLERF RNG m regs adler P d (sp - 320) (zw (addr! (AddrA.f_fill_window + 0x4ac))) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia)
              ltac:(unfold HIGHMEM_LO, ADLER_FR6A; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6A; intros x Hx; apply MF; lia)
              ltac:(unfold amem_rng, SHB, HIGHMEM_LO in *; lia) ltac:(unfold ADLER_FR6A; lia)
              HMI (proj1 RTC) ltac:(unfold ADLER_FR6A; exact HSW)
              ltac:(intros Hp; apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite Q2; f_equal; lia) H10 H11
              ltac:(rewrite Hdl; exact H12)
              FI ltac:(eapply rng_sub; [exact FK | unfold ADLER_FR6A; lia | unfold ADLER_FR6A; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros _; eapply fwf_wsr_shz; [exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSW').
  replace (zw A6A_ADLER32) with ((waddr! AddrA.f_adler32) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  pose proof (win_tight m m' (sp - 320) 160 ltac:(unfold ADLER_FR6A in Hag; exact Hag) HSW
                ltac:(unfold ADLER_FR6A in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  destruct (RI_callee m m' s HRI HK HX Hag' HGR') as (HRI' & HX').
  exists R, m'. split; [exact Hms|]. split; [exact HRI'|]. split; [exact HX'|].
  split; [eapply FillWinF6aC.RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split; [rewrite (Hfr 21%bv eq_refl); exact H21|]. split; [rewrite (Hfr 9%bv eq_refl); exact H9|].
  split; [|fr_weak Hfr].
  change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite R10. unfold adler32_upd.
  rewrite (adler32_z_spec_canon adler P d Hcan) by lia. reflexivity.
Qed.

(** crc32(crc, P, len): AUB21's crc32_run6a_ok *)
Lemma rb_crcA : forall regs m s P (d : list byte) crc len,
  RI m s -> FillWin6aA.CSTL ds s -> FWX m -> RBREGS regs len P ->
  getr regs 21 = zw (strm + 96) -> getr regs 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) ->
  rdn s6a_segs m (zw P) (length d) = Some d -> W <= P -> P + Z.of_nat (length d) <= W + 2 * ws ->
  Z.of_nat (length d) = len -> 0 < len -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = zw (addr! (AddrA.f_fill_window + 0x4dc)) -> getr regs 10 = zw crc -> getr regs 11 = zw P ->
  getr regs 12 = zw len ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_crc32) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x4dc)) : word) m' s6a_rom)
    /\ RI m' s /\ FWX m' /\ RBREGS R len P /\ getr R 21 = zw (strm + 96)
    /\ getr R 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s P d crc len HRI HK HX HQ H21 H9 Hrd HP1 HP2 Hdl Hl0 Hc H1 H10 H11 H12. open_cs HRI HK.
  pose proof HQ as (Q2 & _).
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 144).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fp_W _ _ _ _ _ _ _ _ _ _ _ HFW) as LW0.
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & FIS & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (CRCF RNG m regs crc P d (sp - 320) (zw (addr! (AddrA.f_fill_window + 0x4dc))) Hrd
              Hc ltac:(lia) ltac:(lia)
              ltac:(unfold HIGHMEM_LO, CRC_FR6A; lia) ltac:(lia)
              ltac:(unfold CRC_FR6A; intros x Hx; apply MF; lia)
              ltac:(unfold amem_rng, SHB, HIGHMEM_LO in *; lia) ltac:(unfold CRC_FR6A; lia)
              HMI (proj1 RTC) TB ltac:(unfold CRC_FR6A; exact HSW)
              ltac:(intros Hp; apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]])
              ltac:(apply ret_ok_zw; [lia | reflexivity])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite Q2; f_equal; lia) H10 H11
              ltac:(rewrite Hdl; exact H12)
              FI FIS ltac:(eapply rng_sub; [exact FK | unfold CRC_FR6A; lia | unfold CRC_FR6A; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros _; eapply fwf_wsr_shz; [exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSW').
  replace (zw A6A_CRC32) with ((waddr! AddrA.f_crc32) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  pose proof (win_tight m m' (sp - 320) 144 ltac:(unfold CRC_FR6A in Hag; exact Hag) HSW
                ltac:(unfold CRC_FR6A in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  destruct (RI_callee m m' s HRI HK HX Hag' HGR') as (HRI' & HX').
  exists R, m'. split; [exact Hms|]. split; [exact HRI'|]. split; [exact HX'|].
  split; [eapply FillWinF6aC.RBREGS_via; [exact HQ | exact Hfr | reflexivity]|].
  split; [rewrite (Hfr 21%bv eq_refl); exact H21|]. split; [rewrite (Hfr 9%bv eq_refl); exact H9|].
  split; [exact R10 | fr_weak Hfr].
Qed.

Local Abbreviation RI_updZ' := (FillWin6aA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

(** after the checksum: strm->adler := the result; s1, t5, t6, ra back from the frame; on to f + 0x4d4 *)
Lemma rb_stA : forall (crc : bool) regs m s len dst A,
  RI m s -> FillWin6aA.CSTL ds s -> FWX m -> RBREGS regs len dst ->
  getr regs 21 = zw (strm + 96) -> getr regs 9 = zw ((strm + 96) / 2 ^ 3 + 2147450880) -> getr regs 10 = zw A ->
  0 <= A < 2 ^ 64 -> 0 <= len < 2 ^ 32 -> 0 <= dst < 2 ^ 63 ->
  exists R m', mstepsF s6a_segs RNG
                 (mkst regs (if crc then ((waddr! (AddrA.f_fill_window + 0x4dc)) : word)
                             else ((waddr! (AddrA.f_fill_window + 0x4ac)) : word)) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x4f8)) : word) m' s6a_rom)
    /\ RI m' (set_strm s (cset_adler (ds_strm s) A)) /\ FillWin6aA.CSTL ds (set_strm s (cset_adler (ds_strm s) A))
    /\ FWX m' /\ RBREGS R len dst /\ getr R 9 = zw (S + 180) /\ getr R 21 = zw (strm + 96)
    /\ getr R 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 30 = zw (S + 120) /\ getr R 31 = zw (S + 112)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros crc regs m s len dst A HRI HK HX HQ H21 H9 H10 HA Hlen Hdst. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HUB as UB. destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof HQ as (Q2 & Q18 & Q20 & Q26 & Q27 & Q19 & Q22 & Q23 & Q24 & Q25 & Q8).
  open_ri HRI.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    pose proof Hz as (_ & _ & _ & _ & Zs & _);
    pose proof (RI_updZ' m s 96 8%nat A (cset_adler (ds_strm s) A) HRI HK
                  ltac:(apply zsl_upd_adler; [exact Zs | lia | unfold zsl_SIZE; lia]) eq_refl
                  ltac:(unfold FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ])
                  ltac:(lia) ltac:(unfold zsl_SIZE; cbn; lia)) as HRIa
  end.
  apart 0%nat 5%nat.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in (RBP ++ [(21, EAdd (EVar 37) (ELit 96));
                                          (9, EAdd (EShr (EAdd (EVar 37) (ELit 96)) 3) (ELit 2147450880));
                                          (10, EVar 43)]) in
  let rdv := eval vm_compute in
    [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 180)); RVal (EAdd (EVar 32) (ELit 120));
     RVal (EAdd (EVar 32) (ELit 112)); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880))] in
  destruct crc;
  [ fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat [false] rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64)]
      NoRegions [S; sp; W; PV; HD; strm; INP; ws; hs; len; dst; A] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x4dc)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  | fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat [true] rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63); (43%nat, 2 ^ 64)]
      NoRegions [S; sp; W; PV; HD; strm; INP; ws; hs; len; dst; A] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x4ac)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end ].
  (*                   (2) (proof only): run branches one element per sentence, last first (count        6 accesses, 5 stack-region goals, 7 side conditions; 0 = one sentence) *)
  13: fo_acc_pre.
  18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
  14: try symexF_acc. 13: try symexF_acc.
  12: fo_sok_pre.
  16: fo_sok_one. 15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one.
  12: fo_sok_one.
  11: fo_fb. 10: fo_vb. 9: fo_pins.
  8: fo_sc_pre.
  14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto.
  10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        6 accesses, 5 stack-region goals, 7 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc.
  7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto.
  3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (16 goals, the main goal included); the old sweep after them *)
  16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  all: fwa_unhide.
  all: eexists R, _; split; [exact Hms|]; split; [exact HRIa|];
    split; [unfold FillWin6aA.CSTL in *; dsred; exact HK|];
    split; [apply FWX_write_other; [exact HX | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]|];
    split; [eapply FillWinF6aC.RBREGS_via; [exact HQ | exact Hfr | reflexivity]|];
    repeat match goal with |- _ /\ _ => split end;
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in
            lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end; rewrite Ax; first [reflexivity | f_equal; lia]
          | fr_weak Hfr ].
Qed.

(** next_in += len, total_in += len; s3, s7, s9 back; on to f + 0x514 (lookahead += n) *)
Lemma rb_tailA : forall regs m s len dst,
  RI m s -> FillWin6aA.CSTL ds s -> FWX m -> RBREGS regs len dst -> getr regs 9 = zw (S + 180) ->
  getr regs 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) -> getr regs 30 = zw (S + 120) -> getr regs 31 = zw (S + 112) ->
  0 < len < 2 ^ 32 -> 0 <= dst < 2 ^ 63 ->
  cs_next_in (ds_strm s) + len <= arr_len (cs_input (ds_strm s)) -> 0 <= cs_total_in (ds_strm s) < 2 ^ 64 ->
  0 <= cs_next_in (ds_strm s) ->
  let st2 := cset_next_in (ds_strm s) (cs_next_in (ds_strm s) + len) in
  let st3 := cset_total_in st2 (wrap64 (cs_total_in (ds_strm s) + len)) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x4f8)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x538)) : word) m' s6a_rom)
    /\ RI m' (set_strm s st3) /\ FillWin6aA.CSTL ds (set_strm s st3) /\ FWX m' /\ LREGSN R len
    /\ (forall r : reg, reg_in r [10; 11; 19; 23; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s len dst HRI HK HX HQ H9 H1 H30 H31 Hlen Hdst Hnl Hti Hni st2 st3. open_fw.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HUB as UB. destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof HQ as (Q2 & Q18 & Q20 & Q26 & Q27 & Q19 & Q22 & Q23 & Q24 & Q25 & Q8).
  assert (UINP1 : 0 < INP) by (destruct HINP as [UI|UI]; [exact UI | lia]).
  open_ri HRI.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ => pose proof Hz as (_ & _ & _ & _ & Zs & _) end.
  pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as ZN. rewrite Z.add_0_r in ZN.
  pose proof (zsl_total_in s6a_segs _ _ _ _ _ Zs) as Z16. unfold cell in ZN, Z16.
  assert (HRI2 : RI (wbytes m (zw strm) (Z_to_le_bytes 8 (INP + cs_next_in (ds_strm s) + len))) (set_strm s st2)).
  { replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (INP + cs_next_in (ds_strm s) + len) with (INP + (cs_next_in (ds_strm s) + len)) by lia.
    eapply RI_updZ'; [exact HRI | exact HK | | reflexivity
                     | unfold FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ]
                     | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_next_in; [exact Zs | lia | unfold zsl_SIZE; lia]. }
  assert (HK2 : FillWin6aA.CSTL ds (set_strm s st2)) by (unfold FillWin6aA.CSTL in *; dsred; exact HK).
  apart 0%nat 5%nat.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in (RBP ++ [(9, EAdd (EVar 32) (ELit 180));
                                          (1, EAdd (EShr (EAdd (EVar 32) (ELit 180)) 3) (ELit 2147450880));
                                          (30, EAdd (EVar 32) (ELit 120)); (31, EAdd (EVar 32) (ELit 112))]) in
  let rdv := eval vm_compute in
    [RVal (ELit 0); RVal (EAdd (EVar 38) (EVar 43)); RVal (ELit 0); RVal (EVar 32); RVal (EVar 44);
     RVal (EAdd (EVar 32) (ELit 80))] in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 30%nat [false; false] rdv pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63);
     (44%nat, 2 ^ 64)]
    NoRegions [S; sp; W; PV; HD; strm; INP; ws; hs; len; dst; cs_next_in (ds_strm s); cs_total_in (ds_strm s)] NoVals
    (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
    RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x4f8)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        8 accesses, 7 stack-region goals, 10 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc.
  9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
  7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto.
  6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto.
  2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [fwa_shape | fwaF_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide.
  eexists R, _. split; [exact Hms|].
  split.
  { rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm s) + len) (wrap64 (cs_total_in (ds_strm s) + len)))
      by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
    change (set_strm s st3) with (set_strm (set_strm s st2) st3).
    eapply RI_updZ'; [exact HRI2 | exact HK2 | | reflexivity
                     | unfold FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ]
                     | lia | unfold zsl_SIZE; cbn; lia].
    apply zsl_upd_total_in; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI2)))))) | lia | unfold zsl_SIZE; lia]. }
  split; [unfold FillWin6aA.CSTL in *; dsred; exact HK|].
  split; [repeat (apply FWX_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]);
          exact HX|].
  split; [|fr_weak Hfr].
  unfold FillWinF6aC.LREGSN. repeat split;
    first [ regkeep Hfr; assumption
          | let Ax := fresh "Ax" in
            lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end; rewrite Ax; first [reflexivity | f_equal; lia] ].
Qed.

Local Abbreviation rb_callA :=
  (FillWinF6aC.rb_callA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg).

(** read_buf with avail_in and more both nonzero, from f + 0x370 to f + 0x514 (U's rb_run) *)
Lemma rb_runA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> FillWin6aA.CSTL ds s -> FWX m -> LREGSA regs -> getr regs 8 = zw more ->
  0 < more <= 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 -> rb_wrap (ds_wrap s) ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x538)) : word) m' s6a_rom)
    /\ RI m' (fst r) /\ FillWin6aA.CSTL ds (fst r) /\ FWX m' /\ LREGSN R (snd r)
    /\ (forall r0 : reg, reg_in r0 fwk = false -> getr R r0 = getr regs r0).
Proof.
  intros regs m s more HRI HW HK HX HL H8 Hm Hai Hwr r. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (f_equal (@arr_len Z) Kin) as KIL. cbn beta in KIL.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  destruct (rb_callA regs m s more HRI HW HK HX HL H8 Hm Hai)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HQ1 & A9 & A21 & A1 & A10 & A11 & A12 & Hfr1).
  set (len := FillWinF6aC.rb_len s more) in *.
  assert (Hlen : 0 < len <= cs_avail_in (ds_strm s) /\ len <= more)
    by (subst len; unfold FillWinF6aC.rb_len; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
  set (sa := set_strm s (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))) in *.
  assert (HWa : fw_wf ws hs sa).
  { subst sa. destruct HW; constructor; dsred; try assumption; lia. }
  destruct (rb_copyA R1 m1 sa len HRI1 HWa HK1 HX1 ltac:(subst sa; dsred; exact HQ1) A9 A21 A1
              ltac:(subst sa; dsred; exact A10) ltac:(subst sa; dsred; exact A11) A12 ltac:(lia)
              ltac:(subst sa; dsred; lia) ltac:(subst sa; dsred; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HQ2 & B9 & B21 & Hrd2 & HbZ & Hlen2 & Hfr2).
  revert Hms2 HRI2 HK2 HX2 HQ2 Hrd2 HbZ Hlen2. subst sa. dsred. intros Hms2 HRI2 HK2 HX2 HQ2 Hrd2 HbZ Hlen2.
  set (bs := fbytes (arr_get (cs_input (ds_strm s))) (cs_next_in (ds_strm s)) (Z.to_nat len)) in *.
  set (bytes := arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) len) in *.
  set (w' := arr_upd (ds_window s) (ds_strstart s + ds_lookahead s) bytes) in *.
  set (s2 := set_window (set_strm s (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))) w') in *.
  set (dst := W + (ds_strstart s + ds_lookahead s)) in *.
  assert (Edl : r = (fst r, len)).
  { subst r len. unfold read_buf, FillWinF6aC.rb_len. cbv zeta.
    replace ((if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) =? 0) with false
      by (symmetry; apply Z.eqb_neq; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    reflexivity. }
  rewrite Edl. cbn [snd].
  assert (Hr : fst r = set_strm s2
                (cset_total_in
                   (cset_next_in
                      (if ds_wrap s =? 1 then cset_adler (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))
                                               (adler32_upd (cs_adler (ds_strm s)) bytes)
                       else if ds_wrap s =? 2 then cset_adler (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))
                                                    (crc32_upd (cs_adler (ds_strm s)) bytes)
                       else cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))
                      (cs_next_in (ds_strm s) + len))
                   (wrap64 (cs_total_in (ds_strm s) + len)))).
  { subst r s2 w' bytes len. unfold read_buf, FillWinF6aC.rb_len. cbv zeta.
    replace ((if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s)) =? 0) with false
      by (symmetry; apply Z.eqb_neq; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    cbn [fst]. dsred. destruct (ds_wrap s =? 1); [reflexivity|]. destruct (ds_wrap s =? 2); reflexivity. }
  rewrite Hr. clear Edl Hr.
  pose proof HQ2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  destruct (rb_wrap_cases _ Hwr) as [W0|[W1|W2]].
  - (* raw: no checksum *)
    destruct (rb_ck0A R2 m2 s2 len dst HRI2 HK2 HQ2 B9 B21 ltac:(subst s2; dsred; exact W0) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HQ3 & C21 & C9 & C1 & C30 & C31 & Hfr3).
    destruct (rb_tailA R3 m2 s2 len dst HRI2 HK2 HX2 HQ3 C9 C1 C30 C31 ltac:(lia) ltac:(lia)
                ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia))
      as (R4 & m4 & Hms4 & HRI4 & HK4 & HX4 & HL4 & Hfr4).
    exists R4, m4. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
                          eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    rewrite W0 in *. cbn [Z.eqb Pos.eqb].
    revert HRI4 HK4. subst s2. dsred. intros HRI4 HK4.
    split; [exact HRI4|]. split; [exact HK4|]. split; [exact HX4|]. split; [exact HL4 | fw_chain].
  - (* zlib: adler32 *)
    pose proof (wf_ad1 _ _ _ HW W1) as Hcan. pose proof Hcan as ((Hc0 & Hc1) & _ & _).
    destruct (rb_ck1A R2 m2 s2 len dst HRI2 HK2 HQ2 B9 B21 ltac:(subst s2; dsred; exact W1) ltac:(lia) ltac:(lia)
                ltac:(subst s2; dsred; lia))
      as (R3 & Hms3 & HQ3 & C21 & C9 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_adlerA R3 m2 s2 dst bs (cs_adler (ds_strm s)) len HRI2 HK2 HX2 HQ3 C21 C9
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                ltac:(lia) Hcan C1 C10 C11 C12)
      as (R4 & m4 & Hms4 & HRI4 & HX4 & HQ4 & D21 & D9 & D10 & Hfr4).
    rewrite HbZ in D10.
    pose proof (adler32_model_canon (cs_adler (ds_strm s)) bytes) as ((Hn0 & Hn1) & _ & _).
    destruct (rb_stA false R4 m4 s2 len dst (adler32_upd (cs_adler (ds_strm s)) bytes) HRI4 HK2 HX4 HQ4 D21 D9 D10
                ltac:(unfold adler32_upd; lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HX5 & HQ5 & E9 & E21 & E1 & E30 & E31 & Hfr5).
    destruct (rb_tailA R5 m5 _ len dst HRI5 HK5 HX5 HQ5 E9 E1 E30 E31 ltac:(lia) ltac:(lia)
                ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia))
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HX6 & HL6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
                          eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|];
                          eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    rewrite W1 in *. cbn [Z.eqb Pos.eqb].
    revert HRI6 HK6. subst s2. dsred. intros HRI6 HK6.
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HX6|]. split; [exact HL6 | fw_chain].
  - (* gzip: crc32 *)
    pose proof (wf_ad2 _ _ _ HW W2) as Hc2.
    destruct (rb_ck2A R2 m2 s2 len dst HRI2 HK2 HQ2 B9 B21 ltac:(subst s2; dsred; exact W2) ltac:(lia) ltac:(lia)
                ltac:(subst s2; dsred; lia))
      as (R3 & Hms3 & HQ3 & C21 & C9 & C1 & C10 & C11 & C12 & Hfr3).
    replace (cs_adler (ds_strm s2)) with (cs_adler (ds_strm s)) in C10 by (subst s2; dsred; reflexivity).
    destruct (rb_crcA R3 m2 s2 dst bs (cs_adler (ds_strm s)) len HRI2 HK2 HX2 HQ3 C21 C9
                ltac:(rewrite Hlen2; exact Hrd2) ltac:(lia) ltac:(rewrite Hlen2; lia) ltac:(rewrite Hlen2; lia)
                ltac:(lia) Hc2 C1 C10 C11 C12)
      as (R4 & m4 & Hms4 & HRI4 & HX4 & HQ4 & D21 & D9 & D10 & Hfr4).
    rewrite HbZ in D10.
    assert (Hcr : 0 <= crc32_upd (cs_adler (ds_strm s)) bytes < 2 ^ 32).
    { apply crc32_upd_range. intros b Hb. rewrite <- HbZ in Hb. unfold bZ in Hb.
      apply in_map_iff in Hb as (x & <- & _). pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx.
      cbn in Rx. lia. }
    destruct (rb_stA true R4 m4 s2 len dst (crc32_upd (cs_adler (ds_strm s)) bytes) HRI4 HK2 HX4 HQ4 D21 D9 D10
                ltac:(lia) ltac:(lia) ltac:(lia))
      as (R5 & m5 & Hms5 & HRI5 & HK5 & HX5 & HQ5 & E9 & E21 & E1 & E30 & E31 & Hfr5).
    destruct (rb_tailA R5 m5 _ len dst HRI5 HK5 HX5 HQ5 E9 E1 E30 E31 ltac:(lia) ltac:(lia)
                ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia) ltac:(subst s2; dsred; lia))
      as (R6 & m6 & Hms6 & HRI6 & HK6 & HX6 & HL6 & Hfr6).
    exists R6, m6. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
                          eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|];
                          eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    rewrite W2 in *. cbn [Z.eqb Pos.eqb].
    revert HRI6 HK6. subst s2. dsred. intros HRI6 HK6.
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HX6|]. split; [exact HL6 | fw_chain].
Qed.

End Walk.
End FXG.
