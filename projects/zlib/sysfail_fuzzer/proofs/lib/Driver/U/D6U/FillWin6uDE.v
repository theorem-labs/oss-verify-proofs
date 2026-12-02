(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FillWin6uDE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/FillWin6uD.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA FillWin6uAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uB FillWin6uBE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uC FillWin6uCE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
 
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uD.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_preE s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation RIE := (FillWin6uAE.RIE mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTLE := (FillWin6uAE.CSTLE ds).
Local Abbreviation LREGSE := (FillWin6uAE.LREGSE S sp ds).
Local Abbreviation LFE := (FillWin6uAE.LFE S sp p ds).
Local Abbreviation moreofE := (FillWin6uAE.moreofE ds).
Hypothesis HLFimg : forall x, in_franges LFE x -> IMG6U_LO <= x < IMG6U_HI -> False.

 
Local Abbreviation RI_updWE := (FillWin6uAE.RI_updWE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_updZE := (FillWin6uAE.RI_updZE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_transportE := (FillWin6uAE.RI_transportE mem S sp p zp ds ra regs0 ROM HFW ROM_local HLFimg).
Local Abbreviation RI_lookaheadE := (FillWin6uAE.RI_lookaheadE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_ins_hE := (FillWin6uAE.RI_ins_hE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_insertE := (FillWin6uAE.RI_insertE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_waterE := (FillWin6uAE.RI_high_waterE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation zst_keep_SE := (FillWin6uAE.zst_keep_SE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_WE := (FillWin6uAE.zst_keep_WE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PVE := (FillWin6uAE.zst_keep_PVE mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HDE := (FillWin6uAE.zst_keep_HDE mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_ZE := (FillWin6uAE.zst_keep_ZE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_INE := (FillWin6uAE.zst_keep_INE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_windowE := (FillWin6uAE.CSTL_set_windowE ds).
Local Abbreviation RI_updPVE := (FillWin6uAE.RI_updPVE mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation RI_updHDE := (FillWin6uAE.RI_updHDE mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation CSTL_lookaheadE := (FillWin6uAE.CSTL_lookaheadE ds).
Local Abbreviation CSTL_ins_hE := (FillWin6uAE.CSTL_ins_hE ds).
Local Abbreviation CSTL_insertE := (FillWin6uAE.CSTL_insertE ds).
Local Abbreviation CSTL_set_headE := (FillWin6uAE.CSTL_set_headE ds).
Local Abbreviation CSTL_set_prevE := (FillWin6uAE.CSTL_set_prevE ds).
Local Abbreviation LREGS_viaE := (FillWin6uAE.LREGS_viaE S sp ds).

Local Ltac open_fw := open_fwpreE HFW.
Local Ltac apart i j := apart_ofE HFW i j.
Local Ltac open_lregs H :=
  let H' := fresh "HL'" in pose proof H as H';
  destruct H' as (P8 & P2 & P18 & P19 & P20 & P21 & P22 & P23 & P24 & P25).
Local Ltac open_cstl HK :=
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL.
Local Ltac in_LF := unfold FillWin6uAE.LFE; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].
Local Ltac trim := clear MEMCPY MEMSET ADLER HROM.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].



Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.StepTac.vm_eval (bv_unsigned pcw) end in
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
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LPE ++ pinsx) in
  let vb := eval vm_compute in (LBE ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs FillWin6uAE.fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (LPE ++ pinsx) in
  let vb := eval vm_compute in (LBE ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs FillWin6uAE.fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
 
Local Ltac cellZ HRI acc name :=
  pose proof (acc s6u_segs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

Local Abbreviation cond_runE := (FillWin6uCE.cond_runE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).
Local Abbreviation h_noslideE := (FillWin6uAE.h_noslideE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2).
Local Abbreviation slide_runE := (FillWin6uAE.slide_runE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local MEMCPY HUB HLFimg).
Local Abbreviation ns_runE := (FillWin6uBE.ns_runE mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 HUB).

 
 
 

Lemma read_buf_bsE : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsE : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  destruct (IH (set_insert
       (set_head
          (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
             (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
          (arr_set
             (ds_head
                (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                   (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                      (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
             (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str)))
       (ds_insert
          (set_head
             (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                   (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                   (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                      (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
             (arr_set
                (ds_head
                   (set_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))
                      (arr_set (ds_prev (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                         (Z.land str (ds_w_mask (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))))))
                         (arr_get (ds_head (set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))
                            (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))))))))
                (update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1)))) (wrap16 str))) - 1)) (str + 1)) as [E1 E2].
  rewrite E1, E2. dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsE : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsE n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.



Lemma fw_slide_ss_bsE : forall s w more,
  ds_strstart (fw_slide s w more) = ds_strstart s - w /\ ds_block_start (fw_slide s w more) = ds_block_start s - w.
Proof.
  intros s w more. rewrite fw_slide_eq. unfold fw_slide0. cbv zeta.
  assert (T : forall X H P v, ds_strstart (set_slid (set_prev (set_head X H) P) v) = ds_strstart X
                            /\ ds_block_start (set_slid (set_prev (set_head X H) P) v) = ds_block_start X)
    by (intros; split; reflexivity).
  assert (A : forall (c : bool) X v, ds_strstart (if c then set_insert X v else X) = ds_strstart X
                                   /\ ds_block_start (if c then set_insert X v else X) = ds_block_start X)
    by (intros [|] X v; split; reflexivity).
  match goal with |- context [set_slid (set_prev (set_head ?X ?H) ?P) 1] =>
    destruct (T X H P 1) as [T1 T2]; rewrite T1, T2; clear T1 T2 end.
  match goal with |- context [if ?c then set_insert ?X ?v else ?X] =>
    destruct (A c X v) as [A1 A2]; rewrite A1, A2; clear A1 A2 end.
  split; reflexivity.
Qed.

Lemma fill_window_body_BSIE : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    { subst s7. destruct (fw_slide_ss_bsE s ws (fw_more s)) as [T1 T2]. rewrite T1, T2. lia. }    
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bsE s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsE sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bsE s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsE sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

 
 
 

Definition body_clobE : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.


 
 
 

Lemma body_runE : forall regs m s,
  RIE m s -> fw_wf ws hs s -> CSTLE s -> LREGSE regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x68)) : word) m s6u_rom)
                 (mkst R (if brk then ((waddr! (AddrUS.f_fill_window + 0x364)) : word) else ((waddr! (AddrUS.f_fill_window + 0x348)) : word)) m' s6u_rom)
    /\ RIE m' s' /\ CSTLE s' /\ LREGSE R
    /\ (brk = false -> getr R 10 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x body_clobE = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS H10 Hlook. open_fw. open_wf HW. open_cstl HK.
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreofE s).
  { unfold fw_more, FillWin6uAE.moreofE. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  -  
    destruct (slide_runE regs m s HRI HW HK HL HBS H10 ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A9 & A11 & Hfr1).
    cbv zeta in HRI1, HK1, A11.
    set (s7 := slide_hash (FillWin6uAE.slide_fieldsE ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreofE s) HW ltac:(lia) ltac:(unfold FillWin6uAE.moreofE; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreofE s) = s7).
    { subst s7. unfold fw_slide, FillWin6uAE.slide_fieldsE. cbv zeta.
      replace (wrap32 (ws - moreofE s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWin6uAE.moreofE; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreofE s + ws)) with (ws + moreofE s) by (unfold FillWin6uAE.moreofE; rewrite wrap32_id by lia; lia).
    destruct HC7 as (KI7 & KW7 & _).
    destruct (ns_runE R1 m1 s7 HRI1 HW7 HK1 HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    +  
      exfalso. pose proof (wf_ni _ _ _ HW7) as Q1. pose proof (wf_ai _ _ _ HW7) as Q4. pose proof (wf_inlen _ _ _ HW7) as Q2.
      pose proof HK1 as (_ & _ & _ & Q3 & _). rewrite Q3 in Q2. lia.
  -  
    destruct (h_noslideE regs m s HRI HW HK HL H10 ltac:(lia)) as (R1 & Hms1 & HL1 & A9 & A11 & Hfr1).
    destruct (ns_runE R1 m s HRI HW HK HL1) as (R2 & Hms2 & HL2 & B10 & B12 & Hfr2).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + exists R2, m. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI|]. split; [exact HK|]. split; [exact HL2|]. split; [intros; discriminate|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hx]; reflexivity.
    +  
      exfalso. pose proof (wf_ni _ _ _ HW) as Q1. pose proof (wf_ai _ _ _ HW) as Q4. pose proof (wf_inlen _ _ _ HW) as Q2.
      pose proof HK as (_ & _ & _ & Q3 & _). rewrite Q3 in Q2. lia.
Qed.

 
 
 

Lemma loop_runE : forall f regs m s,
  RIE m s -> fw_wf ws hs s -> CSTLE s -> LREGSE regs -> BSI s ->
  getr regs 10 = zw (ds_lookahead s) ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x68)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_fill_window + 0x364)) : word) m' s6u_rom)
    /\ RIE m' s' /\ CSTLE s' /\ fw_wf ws hs s' /\ BSI s' /\ LREGSE R
    /\ (forall x : reg, reg_in x body_clobE = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS H10 Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runE regs m s HRI HW HK HL HBS H10 Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIE s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & Hlk & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HL1 | exact Hfr1].
  - pose proof (Hlk eq_refl) as A10. specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws. pose proof (wf_look _ _ _ HW) as Vlook.
    destruct (cond_runE R1 m1 s1 HRI1 HK1 HL1 Vai1 ltac:(lia) A10) as (R2 & Hms2 & HL2 & B10 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 HBB B10 El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|]. split; [exact HL3|].
      intros x Hx. rewrite (Hfr3 x Hx). rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity).
      exact (Hfr1 x Hx).
    + exists R2, m1. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|]. split; [exact HL2|].
      intros x Hx. rewrite (Hfr2 x) by (eapply reg_in_sub; [|exact Hx]; reflexivity). exact (Hfr1 x Hx).
Qed.

 
 
 

 
Lemma wfill_runE : forall regs m s off n (raw : Z),
  RIE m s -> CSTLE s -> (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256) ->
  getr regs 1 = zw raw -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 -> getr regs 12 = zw n ->
  0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memset) : word) m s6u_rom) (mkst R (zw raw) m' s6u_rom)
    /\ RIE m' (set_window s w') /\ CSTLE (set_window s w')
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s off n raw HRI HK Hwb H1 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & _ & MW & _). destruct Hz as (_ & Hwin & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  destruct (MEMSET m regs (W + off) 0 n (zw raw) ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(eapply mapped_sub; [exact MW | lia | lia]) ltac:(apply ret_ok_zwE; [lia | exact Hraw2])
              H1 H10 H11 H12)
    as (R & m' & Hms & A10 & Hfr & Hfill & Hsame & Hgr).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  split.
  { eapply (RI_updWE m m' s w' off (off + n) HRI HK).
    - apply (same_outside_agree_out m m' (W + off) (W + off + n)); [exact Hsame|]. intros x Hx. cbn. lia.
    - exact Hgr.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 s6u_segs m m' W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfill Hsame
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws));
        cbn [andb]; try reflexivity; lia. }
  split; [apply CSTL_set_windowE; [exact HK | exact Hl']|]. exact Hfr.
Qed.

Definition x_clobE : list reg := [1; 5; 6; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

 
Lemma xfin1E : forall regs m s init curr,
  RIE m s -> CSTLE s -> getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) ->
  getr regs 8 = zw init -> getr regs 9 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x3b0)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrUS.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6u_rom)
    /\ RIE (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init curr HRI HK H2 H18 H8 H9 Hinit Hcurr. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. trim.
  symex s6u_segs FillWin6uAE.fwCE 10%nat NoDirs NoReads [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41); (9, EVar 42)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 65537)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; curr] NoVals F0 F0' (mkst regs ((waddr! (AddrUS.f_fill_window + 0x3b0)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. replace (curr + init) with (init + curr) by lia.
  split; [exact Hms|]. split; [apply RI_high_waterE; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

 
Lemma xfin2E : forall regs m s init,
  RIE m s -> CSTLE s -> 0 <= ds_high_water s < 2 ^ 63 ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> 0 <= init <= 258 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x3fc)) : word) m s6u_rom)
              (mkst R ((waddr! (AddrUS.f_fill_window + 0x408)) : word) (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6u_rom)
    /\ RIE (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r [8; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HK Hhw H2 H18 H8 Hinit. open_fw.
  pose proof HRI as (Hz & _ & _ & MS & _). unfold mapped, dsl_SIZE in MS. cellS Hz dsl_high_water C5944. trim.
  symex s6u_segs FillWin6uAE.fwCE 10%nat NoDirs [RVal (EVar 42)] [(2, EVar 33); (18, EAdd (EVar 32) (ELit 5932)); (8, EVar 41)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (41%nat, 259); (42%nat, 2 ^ 63)] NoRegions
    [S; sp - 96; 0; 0; 0; 0; 0; 0; 0; init; ds_high_water s] NoVals F0 F0' (mkst regs ((waddr! (AddrUS.f_fill_window + 0x3fc)) : word) m s6u_rom) R HR Hfr Hms.
  all: try solve [intros; unfold F0; lia].
  all: try solve [rewrite H18; f_equal; lia].
  exists R. split; [exact Hms|]. split; [apply RI_high_waterE; [exact HRI | exact HK]|].
  split; [rewrite (Hfr 2%bv eq_refl); exact H2|]. fr_weak Hfr.
Qed.

 
Lemma xmem1E : forall regs m s init,
  RIE m s -> fw_wf ws hs s -> CSTLE s ->
  let curr := ds_strstart s + ds_lookahead s in
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init -> getr regs 9 = zw curr ->
  getr regs 1 = zw (addr! (AddrUS.f_fill_window + 0x3b0)) -> getr regs 10 = zw (W + curr) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> curr + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) curr init 0)) (curr + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RIE m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clobE = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK curr H2 H18 H8 H9 H1 H10 H11 H12 Hinit Hci s'. open_fw. open_wf HW.
  destruct (wfill_runE regs m s curr init (addr! (AddrUS.f_fill_window + 0x3b0)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(subst curr; lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin1E R1 m1 _ init curr HRI1 HK1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact H9)
              Hinit ltac:(subst curr; lia))
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma xmem2E : forall regs m s init,
  RIE m s -> fw_wf ws hs s -> CSTLE s ->
  getr regs 2 = zw (sp - 96) -> getr regs 18 = zw (S + 5932) -> getr regs 8 = zw init ->
  getr regs 1 = zw (addr! (AddrUS.f_fill_window + 0x3fc)) -> getr regs 10 = zw (W + ds_high_water s) -> getr regs 11 = zw 0 -> getr regs 12 = zw init ->
  0 <= init <= 258 -> ds_high_water s + init <= 2 * ws ->
  let s' := set_high_water (set_window s (arr_fill (ds_window s) (ds_high_water s) init 0)) (ds_high_water s + init) in
  exists R m', msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RIE m' s' /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clobE = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HW HK H2 H18 H8 H1 H10 H11 H12 Hinit Hhi s'. open_fw. open_wf HW.
  destruct (wfill_runE regs m s (ds_high_water s) init (addr! (AddrUS.f_fill_window + 0x3fc)) HRI HK (wf_wb _ _ _ HW) H1 H10 H11 H12
              ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HRI1 & HK1 & Hfr1).
  symex_pc_lit_in Hms1.
  destruct (xfin2E R1 m1 _ init HRI1 HK1 ltac:(dsred; lia)
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact H2) ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18)
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact H8) Hinit)
    as (R2 & Hms2 & HRI2 & A2 & Hfr2).
  eexists R2, _. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HRI2|]. split; [exact A2|].
  intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Local Ltac xrun dirs s :=
  run 40%nat dirs [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)]
      NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)]
      [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).

Lemma exit_runE : forall regs m s,
  RIE m s -> fw_wf ws hs s -> CSTLE s -> LREGSE regs ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x364)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_fill_window + 0x408)) : word) m' s6u_rom)
    /\ RIE m' (fill_window_high s) /\ getr R 2 = zw (sp - 96)
    /\ (forall r : reg, reg_in r x_clobE = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL. open_fw. open_wf HW. open_lregs HL. open_cstl HK.
  pose proof HRI as (Hz & _ & _ & MS & _).
  cellS Hz dsl_high_water C5944. cellS Hz dsl_window_size C104. rewrite Vwsz in C104.
  cellS Hz dsl_strstart C172. cellS Hz dsl_lookahead C180. cellS Hz dsl_window C96.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)) as [Hlt|Hge].
  2: {  
    trim.
    run_open 10%nat [true] [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39))] NoPins [(41%nat, 2 ^ 64)]
        [ds_high_water s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [rewrite (Hfr 2%bv eq_refl); exact P2|]. fr_weak Hfr. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  -  
    destruct (Z.ltb_spec (2 * ws - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with (2 * ws - (ds_strstart s + ds_lookahead s))
        by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id (2 * ws - (ds_strstart s + ds_lookahead s))) by lia.
      clear MEMCPY ADLER HROM.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; false; false; false; true] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
      destruct (xmem1E R m s (2 * ws - (ds_strstart s + ds_lookahead s)) HRI HW HK
                  ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                  ltac:(rewrite A8; f_equal; lia) ltac:(rewrite A9; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 ltac:(rewrite A12; f_equal; lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact B2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + replace (if 258 <? 2 * ws - (ds_strstart s + ds_lookahead s) then 258 else 2 * ws - (ds_strstart s + ds_lookahead s))
        with 258 by (destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia).
      rewrite (wrap32_id 258) by lia.
      clear MEMCPY ADLER HROM.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; false; false; false; false; false] s end.
      symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
      symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
      destruct (xmem1E R m s 258 HRI HW HK
                  ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                  A8 ltac:(rewrite A9; f_equal; lia) A1
                  ltac:(rewrite A10; f_equal; lia) A11 A12 ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
      exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
      split; [exact HRI2|]. split; [exact B2|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    +  
      destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (2 * ws - ds_high_water s)) as [I1|I1].
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)) by lia.
        clear MEMCPY ADLER HROM.
        run_open 40%nat [false; true; false; false; false; true] [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)] NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)] [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8.
        destruct (xmem2E R m s (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) HRI HW HK
                    ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                    ltac:(rewrite A8; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact B2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * replace (if 2 * ws - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                 then 2 * ws - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
          with (2 * ws - ds_high_water s)
          by (destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia).
        rewrite (wrap32_id (2 * ws - ds_high_water s)) by lia.
        clear MEMCPY ADLER HROM.
        run_open 40%nat [false; true; false; false; false; false] [RVal (EVar 41); RVal (EAdd (EVar 39) (EVar 39)); RVal (EVar 42); RVal (EVar 43); RVal (EVar 34)] NoPins [(41%nat, 2 ^ 64); (42%nat, 65537); (43%nat, 65537)] [ds_high_water s; ds_strstart s; ds_lookahead s] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
        symex_reg HR (1%bv : reg) as A1. symex_reg HR (10%bv : reg) as A10. symex_reg HR (11%bv : reg) as A11.
        symex_reg HR (12%bv : reg) as A12. symex_reg HR (8%bv : reg) as A8.
        destruct (xmem2E R m s (2 * ws - ds_high_water s) HRI HW HK
                    ltac:(rewrite (Hfr 2%bv eq_refl); exact P2) ltac:(rewrite (Hfr 18%bv eq_refl); exact P18)
                    ltac:(rewrite A8; f_equal; lia) A1 ltac:(rewrite A10; f_equal; lia) A11
                    ltac:(rewrite A12; rewrite ?Z.mod_small by lia; f_equal; lia) ltac:(lia) ltac:(lia))
          as (R2 & m2 & Hms2 & HRI2 & B2 & Hfr2).
        exists R2, m2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        split; [exact HRI2|]. split; [exact B2|].
        intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [|exact Hr]; reflexivity.
    +  
      trim.
      lazymatch goal with |- context [mkst ?regs _ _ _] => xrun [false; true; true] s end.
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [rewrite (Hfr 2%bv eq_refl); exact P2|]. fr_weak Hfr.
Qed.

 
 
 

Definition fwCEE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrUS.f_fill_window + 0x68))] [].

Definition restoredE : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

 
Lemma epi_runE : forall regs m s,
  RIE m s -> getr regs 2 = zw (sp - 96) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x408)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ (forall r : reg, reg_in r restoredE = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HF & MF & _). unfold FillWin6uAE.FRME in HF. unfold mapped in MF. trim.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 0 8 8%nat _ HF eq_refl eq_refl) as C8.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 1 16 8%nat _ HF eq_refl eq_refl) as C16.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 2 24 8%nat _ HF eq_refl eq_refl) as C24.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 3 32 8%nat _ HF eq_refl eq_refl) as C32.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 4 40 8%nat _ HF eq_refl eq_refl) as C40.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 5 48 8%nat _ HF eq_refl eq_refl) as C48.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 6 56 8%nat _ HF eq_refl eq_refl) as C56.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 7 64 8%nat _ HF eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 8 72 8%nat _ HF eq_refl eq_refl) as C72.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 9 80 8%nat _ HF eq_refl eq_refl) as C80.
  pose proof (fields_nth s6u_segs m (sp - 96) _ _ 10 88 8%nat _ HF eq_refl eq_refl) as C88.
  cbn [nth FillWin6uAE.fr_valsE] in C8, C16, C24, C32, C40, C48, C56, C64, C72, C80, C88.
  clear HF HRI.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  symex s6u_segs fwCEE 20%nat NoDirs
    [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38);
     RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)]
    [(2, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64)]
    NoRegions
    [sp - 96; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25)]
    NoVals F0 F0' (mkst regs ((waddr! (AddrUS.f_fill_window + 0x408)) : word) m s6u_rom) R HR Hfr Hms.
  exists R. split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2. symex_reg HR (8%bv : reg) as A8. symex_reg HR (9%bv : reg) as A9.
  symex_reg HR (18%bv : reg) as A18. symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20.
  symex_reg HR (21%bv : reg) as A21. symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23.
  symex_reg HR (24%bv : reg) as A24. symex_reg HR (25%bv : reg) as A25.
  split; [rewrite A2; f_equal; lia|].
  symex_reg HR (1%bv : reg) as A1. split; [exact A1|].
  split; [exact A8|]. split; [exact A9|]. split; [exact A18|]. split; [exact A19|]. split; [exact A20|].
  split; [exact A21|]. split; [exact A22|]. split; [exact A23|]. split; [exact A24|]. split; [exact A25|].
  fr_weak Hfr.
Qed.

 
 
 

Local Ltac cell_tower :=
  first [ apply cell_write_same; lia
        | apply cell_write_other; [cell_tower | lia | lia | lia | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia] ].

 
Local Ltac cell_tower_at :=
  match goal with
  | |- cell _ ?m ?a ?w ?v =>
      match m with context [wbytes _ (zw ?b) _] => replace a with b by lia end
  end; cell_tower.

Definition pro_clobE : list reg := [2; 8; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25]%bv.

Lemma pro_runE :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S ->
  exists R m1, msteps s6u_segs (mkst regs0 ((waddr! AddrUS.f_fill_window) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_fill_window + 0x68)) : word) m1 s6u_rom)
    /\ RIE m1 ds /\ CSTLE ds /\ LREGSE R
    /\ getr R 10 = zw (ds_lookahead ds)
    /\ (forall r : reg, reg_in r pro_clobE = false -> getr R r = getr regs0 r).
Proof.
  intros H1 H2 H10. open_fw. pose proof (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. open_wf HW. open_ub HUB.
  pose proof (fp_zstE _ _ _ _ _ _ _ _ _ _ _ HFW) as Hz.
  pose proof (fp_mapE _ _ _ _ _ _ _ _ _ _ _ HFW) as MF. unfold mapped in MF.
  cellS Hz dsl_w_size C80. cellS Hz dsl_lookahead C180.
  apart 0%nat 1%nat. apart 0%nat 2%nat. apart 0%nat 3%nat. apart 0%nat 4%nat. apart 0%nat 5%nat.
  pose proof (u64_range ra) as U1.
  pose proof HROM as HROM0. trim.
  symex s6u_segs FillWin6uAE.fwCE 40%nat [false] [RVal (EVar 35); RVal (EVar 36)]
    [(1, EVar 33); (2, EVar 34); (10, EVar 32)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 32769); (36%nat, 65537)] NoRegions
    [S; bv_unsigned ra; sp; ws; ds_lookahead ds] NoVals (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))) F0'
    (mkst regs0 ((waddr! AddrUS.f_fill_window) : word) mem s6u_rom) R HR Hfr Hms.
  all: try solve [fam_bounds].
  all: try solve [rewrite H1; rewrite zw_u; reflexivity].
  eexists R, _. split; [exact Hms|].
  lazymatch type of Hms with msteps _ _ (mkst _ _ ?m1 _) =>
  assert (Hag : agree_out [(sp - 96, 96)] mem m1);
  [ repeat (apply agree_out_wbytes; [ | lia | rewrite length_Z_to_le_bytes; lia | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; lia]);
    apply agree_out_refl
  | assert (Hgr : forall x, mem x <> None -> m1 x <> None)
      by (intros x Hx; repeat apply wbytes_grows; exact Hx) ]
  end.
  pose proof (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW) as HW'.
  pose proof (f_equal (@arr_len Z) (eq_refl (cs_input (ds_strm ds)))) as KIL.
  split.
  { unfold FillWin6uAE.RIE. destruct Hz as (Hsc & Hw & Hp & Hh & Hzs & Hin).
    split.
    { unfold zst. split; [|split; [|split; [|split; [|split]]]].
      - eapply (dsl_scalars_agree s6u_segs _ _ _ [(sp - 96, 96)]); [exact Hsc | exact Hag | | lia | unfold dsl_SIZE; lia].
        apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
      - unfold dsl_windowA in *. rewrite Vwl in Hw |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hw].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_prevA in *. rewrite Vpl in Hp |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hp].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - unfold dsl_headA in *. rewrite Vhl in Hh |- *.
        eapply (cells_agree_out s6u_segs [(sp - 96, 96)]); [exact Hag | | cbn; lia | lia | lia | exact Hh].
        apply disj_franges_cons; [lia | apply disj_franges_nil].
      - eapply (zsl_scalars_agree s6u_segs [(sp - 96, 96)]); [exact Hzs | exact Hag | | lia | unfold zsl_SIZE; lia].
        apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
      - unfold zsl_input in *.
        intros i Hi.
        lia. }
    split.
    { unfold FillWin6uAE.FRME, FillWin6uAE.fr_layoutE, FillWin6uAE.fr_valsE. cbn [fields].
      clear - Lsp; repeat match goal with |- _ /\ _ => split end; try exact I; cell_tower_at. }
    split; [intros x Hx; repeat apply wbytes_grows; apply MF; lia|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapSE _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapWE _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapPE _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapHE _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split; [intros x Hx; repeat apply wbytes_grows; exact (fp_mapZE _ _ _ _ _ _ _ _ _ _ _ HFW x Hx)|].
    split.
    { eapply agree_out_weaken; [exact Hag|]. intros x Hx. cbn in Hx. unfold FillWin6uAE.LFE. cbn [in_franges]. clear - Hx; lia. }
    split; [exact Hgr|].
    apply (proj1 ROM_local mem _ HROM0). intros x Hx. apply Hag. intros HG. cbn in HG.
    apply (HLFimg (bv_unsigned x)); [|exact Hx]. unfold FillWin6uAE.LFE. cbn [in_franges]. clear - HG; lia. }
  split; [unfold FillWin6uAE.CSTLE; repeat split; assumption|].
  symex_reg HR (8%bv : reg) as A8. symex_reg HR (2%bv : reg) as A2. symex_reg HR (18%bv : reg) as A18.
  symex_reg HR (19%bv : reg) as A19. symex_reg HR (20%bv : reg) as A20. symex_reg HR (21%bv : reg) as A21.
  symex_reg HR (22%bv : reg) as A22. symex_reg HR (23%bv : reg) as A23. symex_reg HR (24%bv : reg) as A24.
  symex_reg HR (25%bv : reg) as A25. symex_reg HR (10%bv : reg) as A10.
  split.
  { unfold FillWin6uAE.LREGSE. split; [exact A8|]. split; [rewrite A2; f_equal; lia|]. split; [rewrite A18; f_equal; lia|].
    split; [rewrite A19; rewrite ?Z.mod_small by lia; f_equal; lia|]. split; [exact A20|].
    split; [exact A21|]. split; [exact A22|]. split; [exact A23|].
    split; [rewrite A24; rewrite ?Z.mod_small by lia; f_equal; lia|]. exact A25. }
  split; [rewrite A10; rewrite ?szwrap32_small by lia; reflexivity|]. fr_weak Hfr.
Qed.

 
 
 

Lemma fill_window_high_wfE : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bsE : forall s,
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

Lemma reg_in_true_InE : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseE : forall (r : reg) l1 l2, reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

 
Theorem fill_window_correctE :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', msteps s6u_segs (mkst regs0 ((waddr! AddrUS.f_fill_window) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTLE (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LFE mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  intros H1 H2 H10 HBS. pose proof (fp_wfE _ _ _ _ _ _ _ _ _ _ _ HFW) as HW. pose proof (fp_lookE _ _ _ _ _ _ _ _ _ _ _ HFW) as Hlook.
  pose proof (wf_look _ _ _ HW) as Vlook.
  destruct (pro_runE H1 H2 H10) as (R1 & m1 & Hms1 & HRI1 & HK1 & HL1 & A10 & Hfr1).
  destruct (loop_runE 263%nat R1 m1 ds HRI1 HW HK1 HL1 HBS A10 Hlook
              ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; change (Z.of_nat 263) with 263; lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HW2 & HB2 & HL2 & Hfr2).
  destruct (exit_runE R2 m2 _ HRI2 HW2 HK2 HL2) as (R3 & m3 & Hms3 & HRI3 & B2 & Hfr3).
  destruct (epi_runE R3 m3 _ HRI3 B2)
    as (R4 & Hms4 & C2 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & Hfr4).
  exists R4, m3.
  split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact C2|].
  split.
  { intros r Hr.
    destruct (reg_in r restoredE) eqn:E.
    - apply reg_in_true_InE in E. cbn [In] in E.
      destruct E as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]];
        first [ rewrite C1; symmetry; exact H1 | rewrite C2; symmetry; exact H2 | assumption ].
    - pose proof (reg_in_app_falseE r c_clob restoredE Hr E) as Hbig.
      rewrite (Hfr4 r E).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hbig]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hbig]; reflexivity. }
  destruct HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & _ & Hag3 & Hgr3 & Hrom3).
  unfold fill_window. cbv zeta.
  split; [exact Hz3|].
  split; [apply fill_window_high_wfE; exact HW2|].
  split.
  { revert HK2. unfold FillWin6uAE.CSTLE, fill_window_high. cbv zeta.
    destruct (_ <? _); [|tauto]. destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto|].
    destruct (_ <? _); [dsred; rewrite arr_len_fill; tauto | tauto]. }
  split.
  { unfold BSI in *. destruct (fill_window_high_bsE (fill_window_loop 263 ds ws)) as [E1 E2]. rewrite E1, E2. exact HB2. }
  split; [exact Hag3|]. split; [exact Hgr3 | exact Hrom3].
Qed.

End Walk.
End FXG.
