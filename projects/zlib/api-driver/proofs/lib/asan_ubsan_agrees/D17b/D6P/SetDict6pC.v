(*         (ZD2_P, deflateSetDictionary,           ): part C, setdict's fill and insert loops on the dsl plain image,
   from the first fill_window call (deflateSetDictionary + 0x1ac) to the final stores (+ 0x250):
     fill_window(s); while (s->lookahead >= MIN_MATCH) { <insert loop, SetDict6pB.is_loop>; s->strstart = str;
       s->lookahead = MIN_MATCH - 1; fill_window(s); }
   is Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). The P twin of                 P's code keeps
   the loop's fields in registers (loaded at + 0x1c0), tests lookahead against s5 = 2, and P's fill_window needs no
   block_start room, so the outer invariant is fill_window's precondition, a 16-bit ins_h and high_water. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap SetDict6pA SetDict6pB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma sdo_stay : forall f s, ds_lookahead s < MIN_MATCH -> setdict_outer f s = s.
Proof using .
  intros f s H. destruct f as [|f]; [reflexivity|]. cbn [setdict_outer].
  replace (MIN_MATCH <=? ds_lookahead s) with false by (symmetry; apply Z.leb_gt; exact H). reflexivity.
Qed.

Section SDC.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6p ROM.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6Ap.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6P_LO <= x < IMG6P_HI -> False.
Local Abbreviation SRI := (SetDict6pA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6pA.SC ds).
Local Abbreviation sd_fw :=
  (SetDict6pA.sd_fw mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 ROM_local MEMCPY MEMSET ADLER HLFimg).
Local Abbreviation SRI_strstart := (SetDict6pA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_lookahead := (SetDict6pA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation is_loop := (SetDict6pB.is_loop mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation IREGS := (SetDict6pB.IREGS S sp p).
Local Abbreviation IINV := (SetDict6pB.IINV ds).

Local Ltac open_fw := open_fwpre HFW.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [base] = the pinned registers: SetDict6pB.SP inside the loops (s6 = 2 at zlib 1.4), SP0 before them *)
Definition SP0 : list (Z * expr) := [(8, EVar 32); (2, EVar 33)].

Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6pB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs SetDict6pB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac prep HRI :=
  open_fw;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped _ S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0.

(** the model side of the outer loop: fill_window's precondition, a 16-bit ins_h, high_water in the window *)
Definition OI (s : deflate_state) : Prop :=
  fw_wf ws hs s /\ 0 <= ds_ins_h s < 2 ^ 16 /\ 0 <= ds_high_water s <= 2 * ws.

(** the outer loop's registers at + 0x16c (1.4): s0 = S, sp, s6 = 2, a0 = lookahead *)
Definition OREGS (regs : bvmap 5 word) (s : deflate_state) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 2 /\ getr regs 10 = zw (ds_lookahead s).

Definition oe_clob : list reg := [5; 10; 11; 12; 13; 14; 15; 16; 17]%bv.

(** + 0x1c0 .. + 0x1e8: ins_h, hash_mask, hash_shift, str = strstart, w_mask, window, prev, head, end *)
Lemma oh_entry : forall regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
              (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x194)) : word) m s6p_rom)
    /\ IREGS R s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)
    /\ IINV s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)
    /\ (forall r : reg, reg_in r oe_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HK (HW & Hih & _) (O8 & O2 & O21 & O10) H3. prep HRI. open_wf HW.
  assert (HIV : IINV s (ds_strstart s) (ds_strstart s + ds_lookahead s - 2)).
  { unfold SetDict6pB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [lia|]. split; [lia|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_ins_h C128. cellS Hz dsl_hash_mask C140. cellS Hz dsl_hash_shift C144. cellS Hz dsl_strstart C172.
  cellS Hz dsl_w_mask C88. cellS Hz dsl_window C96. cellS Hz dsl_prev C112. cellS Hz dsl_head C120.
  run SetDict6pB.SP 14%nat (@nil bool)
      [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 34); RVal (EVar 35);
       RVal (EVar 36)]
      [(10, EVar 46)]
      [(41%nat, 65536); (42%nat, 65536); (43%nat, 32); (44%nat, 65537); (45%nat, 32768); (46%nat, 65537)]
      [ds_ins_h s; ds_hash_mask s; ds_hash_shift s; ds_strstart s; ds_w_mask s; ds_lookahead s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  exists R. split; [exact Hms|].
  symex_reg HR (5%bv : reg) as A5. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
  symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14.
  symex_reg HR (15%bv : reg) as A15. symex_reg HR (16%bv : reg) as A16. symex_reg HR (17%bv : reg) as A17.
  split.
  { unfold SetDict6pB.IREGS.
    split; [rewrite (Hfr 8%bv eq_refl); exact O8|]. split; [rewrite (Hfr 2%bv eq_refl); exact O2|].
    split; [rewrite (Hfr 22%bv eq_refl); exact O21|].
    split; [exact A16|]. split; [exact A17|]. split; [exact A5|].
    split; [rewrite A10; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A11; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A12; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A15; rewrite ?szwrap32_small by lia; reflexivity|].
    rewrite A14; rewrite ?szwrap32_small by lia; reflexivity. }
  split; [exact HIV | fr_weak Hfr].
Qed.

(** + 0x238 .. fill_window: strstart = str, lookahead = 2, a0 = s, the call (ra = + 0x248) *)
Lemma oh_tail : forall regs m s v,
  SRI m s -> SC s -> getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 2 ->
  getr regs 12 = zw v -> 0 <= v <= 65536 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x1e4)) : word) m s6p_rom)
                 (mkst R ((waddr! AddrP.f_fill_window) : word) m' s6p_rom)
    /\ SRI m' (set_lookahead (set_strstart s v) 2)
    /\ getr R 1 = ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) /\ getr R 10 = zw S
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s v HRI HK O8 O2 O21 O12 Hv. prep HRI.
  run SetDict6pB.SP 8%nat (@nil bool) NoReads [(12, EVar 41)] [(41%nat, 65537)] [v]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  split.
  { apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|].
    apply SetDict6pA.SC_strstart. exact HK. }
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(** + 0x248: a0 = lookahead; loop again (+ 0x1c0) while 2 < lookahead, else on to the final stores (+ 0x250) *)
Lemma oh_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 2 ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) m s6p_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                       else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m s6p_rom)
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HK HW O8 O2 O21. prep HRI. open_wf HW.
  cellS Hz dsl_lookahead C180.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [H3|H3].
  - run SetDict6pB.SP 6%nat [true] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    exists R. split; [exact Hms|].
    symex_reg HR (10%bv : reg) as A10. split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity | fr_weak Hfr].
  - run SetDict6pB.SP 6%nat [false] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    exists R. split; [exact Hms|].
    symex_reg HR (10%bv : reg) as A10. split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity | fr_weak Hfr].
Qed.

(** + 0x15c (1.4; after the first fill_window): a0 = lookahead; < 3 goes to the final stores, else s6 = 2 *)
Lemma first_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s -> getr regs 8 = zw S -> getr regs 2 = zw sp ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word) m s6p_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                       else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m s6p_rom)
    /\ getr R 10 = zw (ds_lookahead s)
    /\ (3 <= ds_lookahead s -> getr R 22 = zw 2)
    /\ (forall r : reg, reg_in r [10; 11; 22]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW PV2.
  intros regs m s HRI HK HW O8 O2. prep HRI. open_wf HW.
  cellS Hz dsl_lookahead C180.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [H3|H3].
  - run SP0 8%nat [false] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    exists R. split; [exact Hms|].
    symex_reg HR (10%bv : reg) as A10. symex_reg HR (22%bv : reg) as A21.
    split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [intros _; exact A21 | fr_weak Hfr].
  - run SP0 8%nat [true] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
    exists R. split; [exact Hms|].
    symex_reg HR (10%bv : reg) as A10.
    split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [intros; lia | fr_weak Hfr].
Qed.

Definition ol_clob : list reg := 1%bv :: c_clob.

(** the outer loop from + 0x1c0, fuel above avail_in *)
Lemma ol_loop : forall f regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word) m' s6p_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 10 = zw (ds_lookahead (setdict_outer f s))
    /\ (forall r : reg, reg_in r ol_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HOR H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hhw). pose proof HOR as (O8 & O2 & O21 & O10).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x1c0 .. + 0x1e8 *)
  destruct (oh_entry regs m s HRI HK HOI HOR H3) as (R1 & Hms1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  assert (En : str + ds_lookahead s - 2 - str = n) by (subst str n; lia).
  destruct (is_loop (Z.to_nat n) R1 m s str (str + ds_lookahead s - 2) ltac:(rewrite En; lia) ltac:(lia)
              HRI HK HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
  rewrite En in HRI2, HK2, Hstr2, HIR2, HIV2.
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HIR2 as (B8 & B2 & B21 & B16 & B17 & B5 & B10 & B11 & B13 & B12 & B15 & B14).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  set (e := str + ds_lookahead s - 2) in *.
  (* + 0x238 .. fill_window *)
  destruct (oh_tail R2 m2 s1 e HRI2 HK2 B8 B2 B21 B12 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3).
  set (s2 := set_lookahead (set_strstart s1 e) 2) in *.
  assert (HK3 : SC s2) by (subst s2; apply SetDict6pA.SC_lookahead, SetDict6pA.SC_strstart; exact HK2).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 e. replace (str + ds_lookahead s - 2) with (str + n) by (subst n; lia).
    subst str n. apply fw_wf_after_inner; try assumption; lia. }
  (* fill_window *)
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrP.f_deflateSetDictionary + 0x1f4)) : word) HRI3 HK3 HW3
              ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (Q8 : getr R4 8 = zw S) by (rewrite (Hfr4 8%bv eq_refl), (Hfr3 8%bv eq_refl); exact B8).
  assert (Q21 : getr R4 22 = zw 2) by (rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B21).
  (* + 0x248 *)
  destruct (oh_check R4 m4 s3 HRI4 HK4 HW4 Q8 A2 Q21) as (R5 & Hms5 & A10' & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3) by (unfold OI; split; [exact HW4|]; split; [exact C3 | exact Hhw3]).
  assert (Hms : msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word) m s6p_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                            else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m4 s6p_rom)).
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
  assert (Hfr : forall r : reg, reg_in r ol_clob = false -> getr R5 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr5 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr4 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s3)) as [L3|L3].
  - (* loop again *)
    assert (HOR3 : OREGS R5 s3).
    { unfold OREGS. rewrite (Hfr5 8%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr5 22%bv eq_refl).
      split; [exact Q8|]. split; [exact A2|]. split; [exact Q21 | exact A10']. }
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f).
    { rewrite Nat2Z.inj_succ in Hf. lia. }
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HOR3 L3 Hf3) as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & Hfr6).
    exists R6, m6. split; [eapply msteps_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    intros r Hr. rewrite (Hfr6 r Hr). exact (Hfr r Hr).
  - (* done: the final stores *)
    rewrite (sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A10' | exact Hfr].
Qed.

Definition sd_clob : list reg := 1%bv :: 22%bv :: c_clob.

(** + 0x1ac (a0 = s) .. + 0x250: fill_window, then the outer loop *)
Theorem sd_loops : forall regs,
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  ds_lookahead ds = 0 -> 0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word) m' s6p_rom)
    /\ SRI m' (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ getr R 10 = zw (ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
    /\ (forall r : reg, reg_in r sd_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg HROM Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs O8 O2 O10 L0 Hhw0.
  pose proof (SetDict6pA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  pose proof (SetDict6pA.SC_init mem S sp p zp ds HFW) as HK0.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  (* the jal *)
  assert (J : exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                          (mkst R ((waddr! AddrP.f_fill_window) : word) mem s6p_rom)
                /\ getr R 1 = ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word)
                /\ (forall r : reg, reg_in r [1]%bv = false -> getr R r = getr regs r)).
  { prep HRI0.
    run SP0 3%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) (@nil Z)
        (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))).
    exists R. split; [exact Hms|]. symex_reg HR (1%bv : reg) as A1.
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity | fr_weak Hfr]. }
  destruct J as (R0 & Hms0 & A1 & Hfr0).
  destruct (sd_fw R0 mem ds ((waddr! (AddrP.f_deflateSetDictionary + 0x15c)) : word) HRI0 HK0 HW0
              ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr0 2%bv eq_refl); exact O2)
              ltac:(rewrite (Hfr0 10%bv eq_refl); exact O10))
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1).
  set (s1 := fill_window ds) in *.
  assert (B8 : getr R1 8 = zw S) by (rewrite (Hfr1 8%bv eq_refl), (Hfr0 8%bv eq_refl); exact O8).
  destruct (first_check R1 m1 s1 HRI1 HK1 HW1 B8 A2) as (R2 & Hms2 & A10 & A21 & Hfr2).
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrP.f_deflateSetDictionary + 0x16c)) : word)
                            else ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word)) m1 s6p_rom)).
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
  assert (Hfr : forall r : reg, reg_in r sd_clob = false -> getr R2 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr0 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - assert (HOR1 : OREGS R2 s1).
    { unfold OREGS. rewrite (Hfr2 8%bv eq_refl), (Hfr2 2%bv eq_refl).
      split; [exact B8|]. split; [exact A2|]. split; [exact (A21 L3) | exact A10]. }
    assert (HOI1 : OI s1).
    { unfold OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      exact Hhw1. }
    destruct (ol_loop (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m1 s1 HRI1 HK1 HOI1 HOR1 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & Hfr3).
    exists R3, m3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 HOI3))|]. split; [exact L33|]. split; [exact A3|].
    intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)). exact (Hfr r Hr).
  - rewrite (sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m1. split; [exact Hms|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|].
    split; [lia|]. split; [exact A10 | exact Hfr].
Qed.

End SDC.
End FXG.
