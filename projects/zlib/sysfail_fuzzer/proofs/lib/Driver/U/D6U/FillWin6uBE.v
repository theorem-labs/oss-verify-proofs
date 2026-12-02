(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate FillWin6uBE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/FillWin6B.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA FillWin6uAE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Crc6u.


Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uB.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Local Abbreviation zstR := (zst s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc).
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
Local Abbreviation zst_keep_SE := (FillWin6uAE.zst_keep_SE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_WE := (FillWin6uAE.zst_keep_WE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_PVE := (FillWin6uAE.zst_keep_PVE mem S sp p zp ds ra regs0 ROM HFW PV2).
Local Abbreviation zst_keep_HDE := (FillWin6uAE.zst_keep_HDE mem S sp p zp ds ra regs0 ROM HFW HD2).
Local Abbreviation zst_keep_ZE := (FillWin6uAE.zst_keep_ZE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation zst_keep_INE := (FillWin6uAE.zst_keep_INE mem S sp p zp ds ra regs0 ROM HFW).
Local Abbreviation CSTL_set_windowE := (FillWin6uAE.CSTL_set_windowE ds).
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
    symex s6u_segs fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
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
    symex_open s6u_segs fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
 
Local Ltac runx fuel dirs rds pins vbx pvx F1 :=
  let vb := eval vm_compute in (LBE ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac runx_open fuel dirs rds pins vbx pvx F1 :=
  let vb := eval vm_compute in (LBE ++ vbx) in
  let pv := constr:(S :: (sp - 96) :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs fwCE fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
 
Local Ltac cellZ HRI acc name :=
  pose proof (acc s6u_segs _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 HRI))))))) as name.

 
 
 

Lemma ns_runE : forall regs m s,
  RIE m s -> fw_wf ws hs s -> CSTLE s -> LREGSE regs ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_fill_window + 0x1b0)) : word) m s6u_rom)
              (mkst R (if cs_avail_in (ds_strm s) =? 0 then ((waddr! (AddrUS.f_fill_window + 0x364)) : word) else ((waddr! (AddrUS.f_fill_window + 0x1c8)) : word)) m s6u_rom)
    /\ LREGSE R /\ getr R 10 = zw strm /\ getr R 12 = zw (szwrap 32 (cs_avail_in (ds_strm s)))
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof using HD2 HFW HUB PV2.
  intros regs m s HRI HW HK HL. open_fw. open_wf HW. open_lregs HL.
  pose proof HRI as (Hz & _). cellS Hz dsl_strm C0. rewrite Z.add_0_r in C0. cellZ HRI zsl_avail_in Z8.
  pose proof (szwrap32_u64_zero (cs_avail_in (ds_strm s)) ltac:(lia)) as Hsw.
  open_ub HUB. trim.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [E0|N0].
  - run_open 10%nat [false; false; true] [RVal (EVar 37); RVal (EVar 41)] NoPins [(41%nat, 2 ^ 32)]
        [cs_avail_in (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try solve [apply (proj2 Hsw); exact E0].
    exists R. split; [exact Hms|]. split; [eapply LREGS_viaE; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (10%bv : reg) as A10. symex_reg HR (12%bv : reg) as A12.
    split; [exact A10|]. split; [exact A12|]. fr_weak Hfr.
  - run_open 10%nat [false; false; false] [RVal (EVar 37); RVal (EVar 41)] NoPins [(41%nat, 2 ^ 32)]
        [cs_avail_in (ds_strm s)] (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try solve [intros E; apply N0; apply (proj1 Hsw); exact E].
    exists R. split; [exact Hms|]. split; [eapply LREGS_viaE; [exact HL | exact Hfr | reflexivity]|].
    symex_reg HR (10%bv : reg) as A10. symex_reg HR (12%bv : reg) as A12.
    split; [exact A10|]. split; [exact A12|]. fr_weak Hfr.
Qed.

 
 
 

End Walk.
End FXG.
