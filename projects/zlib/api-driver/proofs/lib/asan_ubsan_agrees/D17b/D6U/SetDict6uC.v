(*         (ZD2_U, deflateSetDictionary,           ): part C, setdict's fill and insert loops from the first
   fill_window call (deflateSetDictionary + 0x1c8) to the final stores (+ 0x2c4):
     fill_window(s); while (s->lookahead >= MIN_MATCH) { <insert loop, SetDict6uB.is_loop>; s->strstart = str;
       s->lookahead = MIN_MATCH - 1; fill_window(s); }
   is Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds). Each pass that loops again read at least one
   byte (lookahead goes from 2 to >= 3), so the fuel lasts; SetDict6uM's facts keep fill_window's precondition. NEW. *)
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
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import SetDict6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uN.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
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

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.
Local Abbreviation SRI := (SetDict6uA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6uA.SC ds).
Local Abbreviation sd_fw :=
  (SetDict6uA.sd_fw mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 ROM_local MEMCPY MEMSET ADLER HUB HINP HLFimg).
Local Abbreviation SRI_strstart := (SetDict6uA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_lookahead := (SetDict6uA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation is_loop := (SetDict6uB.is_loop mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HUB HLFimg).
Local Abbreviation IREGS := (SetDict6uB.IREGS S sp p).
Local Abbreviation IINV := (SetDict6uB.IINV ds).

Local Ltac open_fw := open_fwpre HFW.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [base] = the pinned registers: SetDict6uB.SP inside the loops (s6 = 31, s7 = 2 at zlib 1.4), SP0 before them *)
Definition SP0 : list (Z * expr) := [(8, EVar 32); (2, EVar 33)].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := fail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs SetDict6uB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs SetDict6uB.sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac prep HRI :=
  open_fw; open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  assert (MS : mapped _ S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx); clear MS0.

(** the model side of the outer loop: fill_window's precondition, a 16-bit ins_h, and the room BSI needs:
    strstart - block_start + lookahead + avail_in only moves between its terms *)
Definition OI (s : deflate_state) : Prop :=
  fw_wf ws hs s /\ 0 <= ds_ins_h s < 2 ^ 16 /\ ds_block_start s < 2 ^ 62
  /\ ds_strstart s - ds_block_start s + ds_lookahead s + cs_avail_in (ds_strm s) <= 2 ^ 62
  /\ 0 <= ds_high_water s <= 2 * ws.

(** the outer loop's registers at + 0x204 (1.4): s0 = S, sp, s6 = 31, s7 = 2, a3 = lookahead *)
Definition OREGS (regs : bvmap 5 word) (s : deflate_state) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 31 /\ getr regs 23 = zw 2
  /\ getr regs 13 = zw (ds_lookahead s).

(** + 0x1e0 .. + 0x200: hash_shift <= 31, window != NULL, str = strstart, ins_h, n = lookahead - 2, ~window *)
Lemma oh_entry : forall regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x224)) : word) m s6u_rom)
    /\ IREGS R s (ds_strstart s) (ds_lookahead s - 2) /\ IINV s (ds_strstart s) (ds_lookahead s - 2)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK (HW & Hih & Hbs & Hq & _) (O8 & O2 & O21 & O22 & O13) H3. prep HRI. open_wf HW.
  assert (HIV : IINV s (ds_strstart s) (ds_lookahead s - 2)).
  { unfold SetDict6uB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [lia|]. split; [lia|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_hash_shift C144. cellS Hz dsl_window C96. cellS Hz dsl_strstart C172. cellS Hz dsl_ins_h C128.
  run_open SetDict6uB.SP 14%nat [false; false]
      [RVal (EVar 41); RVal (EVar 34); RVal (EVar 42); RVal (EVar 43)]
      [(13, EVar 44)]
      [(41%nat, 32); (42%nat, 65537); (43%nat, 65536); (44%nat, 65537)]
      [ds_hash_shift s; ds_strstart s; ds_ins_h s; ds_lookahead s]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  exists R. split; [exact Hms|].
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11. symex_reg HR (12%bv : reg) as A12.
  symex_reg HR (13%bv : reg) as A13. symex_reg HR (14%bv : reg) as A14. symex_reg HR (15%bv : reg) as A15.
  split.
  { unfold SetDict6uB.IREGS.
    split; [rewrite (Hfr 8%bv eq_refl); exact O8|]. split; [rewrite (Hfr 2%bv eq_refl); exact O2|].
    split; [rewrite (Hfr 22%bv eq_refl); exact O21|]. split; [rewrite (Hfr 23%bv eq_refl); exact O22|].
    split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [rewrite A11; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [exact A12|].
    split; [rewrite A13; rewrite ?szwrap32_small by lia; f_equal; lia|].
    split; [rewrite A14; apply zw_eqm; rewrite lxor_m1_mod64 by lia; rewrite Z.mod_small by lia; reflexivity|].
    rewrite A15; rewrite ?szwrap32_small by lia; reflexivity. }
  split; [exact HIV | fr_weak Hfr].
Qed.

(** + 0x2ac .. fill_window: strstart = str, lookahead = 2, a0 = s, the call (ra = + 0x2bc) *)
Lemma oh_tail : forall regs m s v,
  SRI m s -> SC s -> getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 31 -> getr regs 23 = zw 2 ->
  getr regs 11 = zw v -> 0 <= v <= 65536 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x2d0)) : word) m s6u_rom)
                 (mkst R ((waddr! AddrU.f_fill_window) : word) m' s6u_rom)
    /\ SRI m' (set_lookahead (set_strstart s v) 2)
    /\ getr R 1 = ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) /\ getr R 10 = zw S
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HINP HLFimg HUB PV2 ROM_local.
  intros regs m s v HRI HK O8 O2 O21 O22 O11 Hv. prep HRI.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  run_open SetDict6uB.SP 8%nat (@nil bool) NoReads [(11, EVar 41)] [(41%nat, 65537)] [v]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  eexists R, _. split; [exact Hms|].
  split.
  { apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|].
    unfold SetDict6uA.SC, FillWin6uA.CSTL in HK |- *. dsred. tauto. }
  symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10.
  split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]. split; [exact A10|]. fr_weak Hfr.
Qed.

(** + 0x2bc: a3 = lookahead; loop again (+ 0x1e0) while lookahead > 2, else on to the final stores (+ 0x2c4) *)
Lemma oh_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 22 = zw 31 -> getr regs 23 = zw 2 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) m s6u_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                       else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m s6u_rom)
    /\ getr R 13 = zw (ds_lookahead s)
    /\ (forall r : reg, reg_in r [13]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK HW O8 O2 O21 O22. prep HRI. open_wf HW.
  cellS Hz dsl_lookahead C180.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [H3|H3].
  - run_open SetDict6uB.SP 6%nat [true] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|].
    symex_reg HR (13%bv : reg) as A13. split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity | fr_weak Hfr].
  - run_open SetDict6uB.SP 6%nat [false] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|].
    symex_reg HR (13%bv : reg) as A13. split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity | fr_weak Hfr].
Qed.

(** + 0x1f0 (1.4; after the first fill_window): a3 = lookahead; < 3 goes to the final stores, else s6 = 31, s7 = 2 *)
Lemma first_check : forall regs m s,
  SRI m s -> SC s -> fw_wf ws hs s -> getr regs 8 = zw S -> getr regs 2 = zw sp ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word) m s6u_rom)
              (mkst R (if 3 <=? ds_lookahead s then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                       else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m s6u_rom)
    /\ getr R 13 = zw (ds_lookahead s)
    /\ (3 <= ds_lookahead s -> getr R 22 = zw 31 /\ getr R 23 = zw 2)
    /\ (forall r : reg, reg_in r [10; 13; 22; 23]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HK HW O8 O2. prep HRI. open_wf HW.
  cellS Hz dsl_lookahead C180.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [H3|H3].
  - run_open SP0 8%nat [false] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|].
    symex_reg HR (13%bv : reg) as A13. symex_reg HR (22%bv : reg) as A21. symex_reg HR (23%bv : reg) as A22.
    split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [intros _; split; [exact A21 | exact A22] | fr_weak Hfr].
  - run_open SP0 8%nat [true] [RVal (EVar 41)] (@nil (Z * expr)) [(41%nat, 65537)] [ds_lookahead s]
        (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|].
    symex_reg HR (13%bv : reg) as A13.
    split; [rewrite A13; rewrite ?szwrap32_small by lia; reflexivity|].
    split; [intros; lia | fr_weak Hfr].
Qed.

Definition ol_clob : list reg := 1%bv :: c_clob.

Lemma OI_hm : forall s, OI s -> 0 <= ds_hash_mask s < 2 ^ 16.
Proof using .
  intros s (HW & _). pose proof (wf_hmask _ _ _ HW). pose proof (wf_hsr _ _ _ HW). lia.
Qed.

(** the outer loop from + 0x1e0, fuel above avail_in *)
Lemma ol_loop : forall f regs m s,
  SRI m s -> SC s -> OI s -> OREGS regs s -> 3 <= ds_lookahead s -> cs_avail_in (ds_strm s) < Z.of_nat f ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word) m' s6u_rom)
    /\ SRI m' (setdict_outer f s) /\ SC (setdict_outer f s) /\ OI (setdict_outer f s)
    /\ ds_lookahead (setdict_outer f s) < 3 /\ getr R 13 = zw (ds_lookahead (setdict_outer f s))
    /\ (forall r : reg, reg_in r ol_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HINP HLFimg HUB Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  induction f as [|f IH]; intros regs m s HRI HK HOI HOR H3 Hf.
  { destruct HOI as (HW & _). pose proof (wf_ai _ _ _ HW). lia. }
  pose proof HOI as (HW & Hih & Hbs & Hq & Hhw). pose proof HOR as (O8 & O2 & O21 & O22 & O13).
  pose proof (wf_ai _ _ _ HW) as Vai. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_ins _ _ _ HW) as Vins.
  pose proof (wf_wsr _ _ _ HW) as Vwsr.
  (* + 0x1e0 .. + 0x200 *)
  destruct (oh_entry regs m s HRI HK HOI HOR H3) as (R1 & Hms1 & HIR1 & HIV1 & Hfr1).
  (* the insert loop *)
  set (str := ds_strstart s) in *. set (n := ds_lookahead s - 2) in *.
  destruct (is_loop (Z.to_nat n) R1 m s str n ltac:(lia) ltac:(lia) HRI HK HIR1 HIV1)
    as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
  cbn [setdict_outer]. replace (MIN_MATCH <=? ds_lookahead s) with true by (symmetry; apply Z.leb_le; exact H3).
  cbv zeta. change (MIN_MATCH - 1) with 2. fold str. fold n.
  destruct (setdict_inner (Z.to_nat n) s str n) as [s1 str1] eqn:E. cbn [fst snd] in *. subst str1.
  pose proof (z3_inner (Z.to_nat n) s str n) as Z3. rewrite E in Z3. cbn [fst] in Z3.
  destruct (z3_fields s s1 Z3) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  destruct HIR2 as (B8 & B2 & B21 & B22 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct HIV2 as (Vsh & Vhm & Vwm & Vstr & Vsl2 & Vih2 & Hwb2 & Hpb2 & Hhb2).
  pose proof HK2 as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  (* + 0x2ac .. fill_window *)
  destruct (oh_tail R2 m2 s1 (str + n) HRI2 HK2 B8 B2 B21 B22 B11 ltac:(lia))
    as (R3 & m3 & Hms3 & HRI3 & A1 & A10 & Hfr3).
  set (s2 := set_lookahead (set_strstart s1 (str + n)) 2) in *.
  assert (HK3 : SC s2) by (subst s2; unfold SetDict6uA.SC, FillWin6uA.CSTL in HK2 |- *; dsred; tauto).
  assert (HW3 : fw_wf ws hs s2).
  { subst s2 str n. apply fw_wf_after_inner; try assumption; lia. }
  assert (HB3 : BSI s2) by (unfold BSI; subst s2; dsred; lia).
  (* fill_window *)
  destruct (sd_fw R3 m3 s2 ((waddr! (AddrU.f_deflateSetDictionary + 0x2e0)) : word) HRI3 HK3 HW3 ltac:(subst s2; dsred; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB3
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact B2) A10)
    as (R4 & m4 & Hms4 & A2 & Hfr4 & HRI4 & HK4 & HW4 & HB4).
  set (s3 := fill_window s2) in *.
  destruct (fw_props s2 ltac:(rewrite (wf_ws _ _ _ HW3); lia) ltac:(exact (proj1 (wf_ins _ _ _ HW3)))
              ltac:(rewrite (wf_hmask _ _ _ HW3); pose proof (wf_hsr _ _ _ HW3); lia))
    as (C1 & C2 & _ & C4).
  fold s3 in C1, C2, C4.
  assert (C3 : 0 <= ds_ins_h s3 < 2 ^ 16) by (apply C4; exact Vih2).
  assert (Q8 : getr R4 8 = zw S) by (rewrite (Hfr4 8%bv eq_refl), (Hfr3 8%bv eq_refl); exact B8).
  assert (Q21 : getr R4 22 = zw 31) by (rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B21).
  assert (Q22 : getr R4 23 = zw 2) by (rewrite (Hfr4 23%bv eq_refl), (Hfr3 23%bv eq_refl); exact B22).
  (* + 0x2bc *)
  destruct (oh_check R4 m4 s3 HRI4 HK4 HW4 Q8 A2 Q21 Q22) as (R5 & Hms5 & A13 & Hfr5).
  assert (Ls2 : ds_lookahead s2 = 2) by reflexivity.
  assert (Ss2 : ds_strstart s2 = str + n) by reflexivity.
  assert (Bs2 : ds_block_start s2 = ds_block_start s) by exact E15.
  assert (As2 : cs_avail_in (ds_strm s2) = cs_avail_in (ds_strm s)) by exact (f_equal cs_avail_in E13).
  rewrite Ls2, As2 in C1. rewrite Ss2, Bs2 in C2.
  assert (Hhw3 : 0 <= ds_high_water s3 <= 2 * ws).
  { assert (Hh2 : ds_high_water s2 = ds_high_water s) by exact E12.
    assert (Hw2 : ds_window_size s2 = ds_window_size s) by exact E3.
    pose proof (wf_wsz _ _ _ HW) as Vw. pose proof (wf_wsz _ _ _ HW4) as Vw4.
    pose proof (hw_fw ws hs s2 HW4 ltac:(rewrite Hh2, Hw2, Vw; lia)) as H. fold s3 in H. rewrite Vw4 in H. exact H. }
  assert (HOI3 : OI s3).
  { unfold OI. split; [exact HW4|]. split; [exact C3|]. unfold BSI in HB4. split; [lia|].
    split; [subst str n; lia | exact Hhw3]. }
  assert (Hms : msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word) m s6u_rom)
                  (mkst R5 (if 3 <=? ds_lookahead s3 then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                            else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m4 s6u_rom)).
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
    { unfold OREGS. rewrite (Hfr5 8%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr5 22%bv eq_refl), (Hfr5 23%bv eq_refl).
      split; [exact Q8|]. split; [exact A2|]. split; [exact Q21|]. split; [exact Q22 | exact A13]. }
    assert (Hf3 : cs_avail_in (ds_strm s3) < Z.of_nat f).
    { rewrite Nat2Z.inj_succ in Hf. lia. }
    destruct (IH R5 m4 s3 HRI4 HK4 HOI3 HOR3 L3 Hf3) as (R6 & m6 & Hms6 & HRI6 & HK6 & HOI6 & L6 & A6 & Hfr6).
    exists R6, m6. split; [eapply msteps_trans; [exact Hms | exact Hms6]|].
    split; [exact HRI6|]. split; [exact HK6|]. split; [exact HOI6|]. split; [exact L6|]. split; [exact A6|].
    intros r Hr. rewrite (Hfr6 r Hr). exact (Hfr r Hr).
  - (* done: the final stores *)
    rewrite (sdo_stay f s3) by (unfold MIN_MATCH; lia).
    exists R5, m4. split; [exact Hms|]. split; [exact HRI4|]. split; [exact HK4|]. split; [exact HOI3|].
    split; [lia|]. split; [exact A13 | exact Hfr].
Qed.

Definition sd_clob : list reg := 1%bv :: 22%bv :: 23%bv :: c_clob.

(** + 0x1c8 (a0 = s) .. + 0x2c4: fill_window, then the outer loop *)
Theorem sd_loops : forall regs,
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S ->
  ds_lookahead ds = 0 -> BSI ds ->
  ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62 ->
  0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word) m' s6u_rom)
    /\ SRI m' (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ getr R 13 = zw (ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
    /\ (forall r : reg, reg_in r sd_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HINP HLFimg HROM HUB Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs O8 O2 O10 L0 HB0 Hq0 Hhw0.
  pose proof (SetDict6uA.SRI_init mem S sp p zp ds ROM HFW HROM) as HRI0.
  assert (HK0 : SC ds).
  { pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W0.
    unfold SetDict6uA.SC, FillWin6uA.CSTL. split; [exact (wf_wl _ _ _ W0)|]. split; [exact (wf_pl _ _ _ W0)|].
    split; [exact (wf_hl _ _ _ W0)|]. repeat split; reflexivity. }
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as HW0.
  pose proof (wf_ai _ _ _ HW0) as Vai.
  (* the jal *)
  assert (J : exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                          (mkst R ((waddr! AddrU.f_fill_window) : word) mem s6u_rom)
                /\ getr R 1 = ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word)
                /\ (forall r : reg, reg_in r [1]%bv = false -> getr R r = getr regs r)).
  { prep HRI0.
    run_open SP0 3%nat (@nil bool) NoReads (@nil (Z * expr)) (@nil (nat * Z)) (@nil Z)
        (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R. split; [exact Hms|]. symex_reg HR (1%bv : reg) as A1.
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity | fr_weak Hfr]. }
  destruct J as (R0 & Hms0 & A1 & Hfr0).
  destruct (sd_fw R0 mem ds ((waddr! (AddrU.f_deflateSetDictionary + 0x1f0)) : word) HRI0 HK0 HW0 ltac:(rewrite L0; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia) HB0
              ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite (Hfr0 2%bv eq_refl); exact O2)
              ltac:(rewrite (Hfr0 10%bv eq_refl); exact O10))
    as (R1 & m1 & Hms1 & A2 & Hfr1 & HRI1 & HK1 & HW1 & HB1).
  set (s1 := fill_window ds) in *.
  assert (B8 : getr R1 8 = zw S) by (rewrite (Hfr1 8%bv eq_refl), (Hfr0 8%bv eq_refl); exact O8).
  destruct (first_check R1 m1 s1 HRI1 HK1 HW1 B8 A2) as (R2 & Hms2 & A13 & A2122 & Hfr2).
  destruct (fw_props ds ltac:(pose proof (wf_wsr _ _ _ HW0); lia)
              ltac:(exact (proj1 (wf_ins _ _ _ HW0)))
              ltac:(pose proof (wf_hmask _ _ _ HW0); pose proof (wf_hsr _ _ _ HW0); lia))
    as (C1 & C2 & C3 & _).
  fold s1 in C1, C2, C3.
  assert (Hhw1 : 0 <= ds_high_water s1 <= 2 * ws).
  { pose proof (wf_wsz _ _ _ HW0) as Vw. pose proof (wf_wsz _ _ _ HW1) as Vw1.
    pose proof (hw_fw ws hs ds HW1 ltac:(rewrite Vw; lia)) as H. fold s1 in H. rewrite Vw1 in H. exact H. }
  assert (Hms : msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                  (mkst R2 (if 3 <=? ds_lookahead s1 then ((waddr! (AddrU.f_deflateSetDictionary + 0x204)) : word)
                            else ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word)) m1 s6u_rom)).
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1 | exact Hms2]. }
  assert (Hfr : forall r : reg, reg_in r sd_clob = false -> getr R2 r = getr regs r).
  { intros r Hr.
    rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
            (Hfr0 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
    reflexivity. }
  destruct (Z.leb_spec 3 (ds_lookahead s1)) as [L3|L3].
  - destruct (A2122 L3) as (A21 & A22).
    assert (HOR1 : OREGS R2 s1).
    { unfold OREGS. rewrite (Hfr2 8%bv eq_refl), (Hfr2 2%bv eq_refl).
      split; [exact B8|]. split; [exact A2|]. split; [exact A21|]. split; [exact A22 | exact A13]. }
    assert (HOI1 : OI s1).
    { unfold OI. split; [exact HW1|].
      split; [destruct (C3 ltac:(left; rewrite L0; unfold MIN_MATCH; lia)) as [C|C]; [unfold MIN_MATCH in C; lia | exact C]|].
      unfold BSI in HB1. split; [lia|]. split; [lia | exact Hhw1]. }
    destruct (ol_loop (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) R2 m1 s1 HRI1 HK1 HOI1 HOR1 L3
                ltac:(rewrite Z2Nat.id by lia; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HOI3 & L33 & A3 & Hfr3).
    exists R3, m3. split; [eapply msteps_trans; [exact Hms | exact Hms3]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact (proj1 HOI3)|].
    split; [exact (proj2 (proj2 (proj2 (proj2 HOI3))))|]. split; [exact L33|]. split; [exact A3|].
    intros r Hr. rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)). exact (Hfr r Hr).
  - rewrite (sdo_stay _ s1) by (unfold MIN_MATCH; lia).
    exists R2, m1. split; [exact Hms|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact Hhw1|].
    split; [lia|]. split; [exact A13 | exact Hfr].
Qed.

End SDC.
End FXG.
