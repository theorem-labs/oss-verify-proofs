(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflRle6p_3E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_5pE DeflSlow6_6pE.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p Lmatch6_runp FillWin6ApE FillWin6DpE DeflBlkApi6p DeflKit6pE DeflCall6pE DeflHuff6p_ME DeflRle6p_ME DeflRle6p_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6p DRLE_FR6p.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DRLE_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation HREGSs := (DeflRle6p_1E.HREGS S flush sp).
Local Abbreviation TREGSs := (DeflRle6p_1E.TREGS S sp).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflRle6p_1E.LOC S sp).
Local Abbreviation FPR := (DeflSlow6_6pE.FPR S p).
Local Abbreviation fp_tower := (DeflSlow6_6pE.fp_tower S p zp).
Local Abbreviation fb_bufp := (DeflSlow6_6pE.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6pE.fb_len.

Let HL : ZRH6p DRLE_FRAME6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (DeflRle6p_1E.HREGS_via S flush sp _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (DeflRle6p_1E.TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS drCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.



Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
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
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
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
          | assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.
Local Ltac run_genO base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPSImg.psegsS drCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac runO fuel dirs rds pinsx vbx pvx X := run_genO HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runTO fuel dirs rds pinsx vbx pvx X := run_genO HPINST fuel dirs rds pinsx vbx pvx X.
 
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runW fuel dirs rds pinsx vbx pvx X := run_gen TPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  unfold DRLE_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DRLE_FRAME6p, DRLE_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P21 & P22 & P23 & P24 & P25 & P27).
Local Ltac open_tregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in pose proof HRG as (P8 & P2).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 | rewrite sxm16 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6pE.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

 
 
 

Lemma lit0_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_sym_next X < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x168)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x16c)) : word) m s6p_rom)
    /\ HREGSs R /\ getr R 11 = zw (ds_sym_next X)
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hsn. open_di HDI. open_hregs HRG.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  runT 4%nat NoDirs [RVal (EVar 35)] [(21, EVar 37%nat); (23, EVar 36%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63)]
    [ds_sym_next X; S + 5888; S + 212] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Definition rlit_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrPS.f_deflate_rle + 0x1fc)) : word) else ((waddr! (AddrPS.f_deflate_rle + 0x90)) : word).

Lemma lit_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> getr regs 10 = zw (ds_strstart X) -> getr regs 11 = zw (ds_sym_next X) ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x16c)) : word) m s6p_rom) (mkst R (rlit_pc X) M s6p_rom)
    /\ DI m1 M (rlit_st X)
    /\ HREGSs R
    /\ getr R 10 = zw (ds_strstart X + 1)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Q11 Hs0 Hl1 Hsl Hsn0 Hsn3 Hse Hwb Hfc.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6p_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888. pose proof (ds6p_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _).
  unfold rlit_pc.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *. set (sn := ds_sym_next X) in *.
  set (c := wb (ds_window X) str).
  assert (Ec : c = arr_get (ds_window X) str) by (subst c; apply wb_get; [intros j Hj; apply Hwb; rewrite <- Lw; exact Hj | rewrite Lw; lia]).
  pose proof (wb_range (ds_window X) str) as Rc. fold c in Rc.
  assert (Ecc : wrap8 c = c) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  apartF 1%nat 2%nat A12. apartF 1%nat 5%nat A15. apartF 2%nat 5%nat A25.
  Local Ltac lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KSymNext; KPb (lbs + sn) 0; KSymNext; KPb (lbs + sn + 1) 0; KSymNext; KPb (lbs + sn + 2) c;
       KFc TL c (arr_get (ds_dyn_ltree_fc X) c + 1); KStrstart; KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split; [ eq_DI; unfold rlit_st, rlit0; rewrite Elbs; subst str sn; rewrite <- Ec; st_close ltac:(rewrite Ecc) |];
    split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (sn + 3) (ds_sym_end X)) as [Hbf|Hnbf].
  - runTO 40%nat [false]
      [RVal (EVar 40); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EApp1 0%nat (EVar 35));
       RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 35); RVal (EVar 36); RVal (EVar 41)]
      [(10, EVar 35%nat); (11, EVar 37%nat); (21, EVar 42%nat); (23, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X.
    5: ob_sok_a.
    16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
    13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    10: side_left. 9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
    lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
  - runTO 40%nat [true]
      [RVal (EVar 40); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EApp1 0%nat (EVar 35));
       RVal (EApp1 2%nat (EApp1 0%nat (EVar 35))); RVal (EVar 35); RVal (EVar 36); RVal (EVar 41)]
      [(10, EVar 35%nat); (11, EVar 37%nat); (21, EVar 42%nat); (23, EVar 43%nat)]
      [(35%nat, 65536); (36%nat, 65537); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63); (41%nat, 2 ^ 18); (42%nat, 2 ^ 63); (43%nat, 2 ^ 63)]
      [str; la; sn; PB; lbs; W; ds_sym_end X; S + 212; S + 5888]
      X.
    5: ob_sok_a.
    16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
    13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    10: side_left. 9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
    lit_fin HDI Hms HRG HR Hfr X str sn c Ec Ecc Elbs.
Qed.

 


 

Definition rdist_pc (X : deflate_state) : word :=
  if ds_sym_next X + 3 =? ds_sym_end X then ((waddr! (AddrPS.f_deflate_rle + 0x1fc)) : word) else ((waddr! (AddrPS.f_deflate_rle + 0x90)) : word).

Lemma mdist_blk : forall regs m1 m X v,
  DI m1 m X -> HREGSs regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflRle6p_3E.FXG.Walk.LOC m -> getr regs 12 = zw v ->
  3 <= v <= 258 -> v <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X ->
  ds_strstart X + ds_lookahead X <= 2 * ws ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom) (mkst R (rdist_pc X) M s6p_rom)
    /\ DI m1 M (rdist_st (set_match_length X v))
    /\ HREGSs R
    /\ getr R 10 = zw (ds_strstart X + v)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X v HDI HRG (L16 & L8) Q12 Hv Hlk Hs0 Hsl Hsn0 Hsn3 Hse Hfc Hfd.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6p_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _ & Cfd & _).
  unfold rdist_pc.
  set (str := ds_strstart X) in *. set (sn := ds_sym_next X) in *. set (lk := ds_lookahead X) in *.
  assert (Hlc : (v + -3) mod 2 ^ 8 = v - 3) by (rewrite Z.mod_small by lia; lia).
  assert (Elen : wrap8 (v - 3) = v - 3) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  pose proof (length_code_bound (v - 3)) as Hcode.
  assert (Edc : arr_get dist_code_a 0 = 0) by reflexivity.
  assert (Edc0 : d_code 0 = arr_get dist_code_a 0) by reflexivity.
  

  assert (RDL8 : exists bs, rdn DPSImg.psegsS m (zw (SP + 8)) 8 = Some bs /\ bytes_le_to_Z bs = AddrPS.d__length_code)
    by exact (cell_read_at DPSImg.psegsS m (SP + 8) 8 _ _ L8 eq_refl).
  assert (RDL16 : exists bs, rdn DPSImg.psegsS m (zw (SP + 16)) 8 = Some bs /\ bytes_le_to_Z bs = S + 2504).
  { destruct (cell_read_at DPSImg.psegsS m (SP + 16) 8 _ _ L16 eq_refl) as (bs & B1 & B2). exists bs. split; [exact B1|].
    rewrite B2. apply Z.mod_small. lia. }
  unhide RODS. unhide RODP.
  assert (RS2 : S + 5968 <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  assert (RP2 : PB + PBL <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= PB) by (destruct RODP as [RP _]; lia).
  clear RODS RODP.
  apply hide in RS2. apply hide in RP2.
  apartF 1%nat 5%nat A15. apply hide in A15.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apply hide in A01. apply hide in A05.
  Local Ltac rd_fin HDI Hms HRG HR Hfr X v str sn Elbs Elen Edc0 :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KMatchLength; KSymNext; KPb (lbs + sn) 1; KSymNext; KPb (lbs + sn + 1) 0; KSymNext; KPb (lbs + sn + 2) (wrap8 (v - 3));
       KFc TL (arr_get length_code_a (v - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (v - 3) + 257) + 1);
       KFc TD (arr_get dist_code_a 0) (arr_get (ds_dyn_dtree_fc X) (arr_get dist_code_a 0) + 1);
       KMatchLength; KStrstart; KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ eq_DI; unfold rdist_st, rdist0; dsred; rewrite Elbs, Edc0; subst str sn;
      st_close ltac:(first [rewrite Elen | rewrite wrap8_mod'; apply Z.mod_small; lia])
    | split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec (sn + 3) (ds_sym_end X)) as [Hbf|Hnbf].
  - run_genO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflRle6p_1E.HPINST 140%nat [false; false]
      [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (ELit AddrPS.d__length_code); RVal (EVar 40);
       RVal (EApp1 2%nat (EAdd (EVar 40) (ELit 257))); RVal (EVar 41);
       RVal (EVar 46); RVal (EApp1 3%nat (EVar 41)); RVal (EVar 35); RVal (EVar 43); RVal (EVar 44)]
      [(12, EVar 36%nat); (21, EVar 42%nat); (23, EVar 45%nat)]
      [(35%nat, 65536); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 29); (41%nat, 30);
       (42%nat, 2 ^ 63); (43%nat, 65537); (44%nat, 2 ^ 18); (45%nat, 2 ^ 63); (46%nat, 2 ^ 63)]
      [str; v; sn; PB; lbs; arr_get length_code_a (v - 3); arr_get dist_code_a 0; S + 212; lk; ds_sym_end X; S + 5888; S + 2504]
      X.
    5: ob_sok_a.
    21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
    34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    23: side_left. 22: side_left. 21: side_left. 20: side_left. 19: side_left. 18: side_left. 17: side_left. 16: side_left. 15: side_left. 14: side_left. 13: side_left. 12: side_left. 11: side_left. 10: side_left. 9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
    all: try (nf; eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p HRT 0); first [reflexivity | cbn [tr_dist_code R6p]; lia]).
    all: try (rewrite ?Hlc in *; nf; rod_read).
    all: try (rewrite ?Hlc in *; first [unhide A15; lia | unhide RP2; lia | unhide RS2; lia | unhide A01; lia | unhide A05; lia]).
    all: try (rewrite ?Hlc in *; nf; change (2 ^ 3) with 8 in *; zcond_close).
    rd_fin HDI Hms HRG HR Hfr X v str sn Elbs Elen Edc0.
  - run_genO OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflRle6p_1E.HPINST 140%nat [false; true]
      [RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (ELit AddrPS.d__length_code); RVal (EVar 40);
       RVal (EApp1 2%nat (EAdd (EVar 40) (ELit 257))); RVal (EVar 41);
       RVal (EVar 46); RVal (EApp1 3%nat (EVar 41)); RVal (EVar 35); RVal (EVar 43); RVal (EVar 44)]
      [(12, EVar 36%nat); (21, EVar 42%nat); (23, EVar 45%nat)]
      [(35%nat, 65536); (36%nat, 259); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 29); (41%nat, 30);
       (42%nat, 2 ^ 63); (43%nat, 65537); (44%nat, 2 ^ 18); (45%nat, 2 ^ 63); (46%nat, 2 ^ 63)]
      [str; v; sn; PB; lbs; arr_get length_code_a (v - 3); arr_get dist_code_a 0; S + 212; lk; ds_sym_end X; S + 5888; S + 2504]
      X.
    5: ob_sok_a.
    21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
    34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    23: side_left. 22: side_left. 21: side_left. 20: side_left. 19: side_left. 18: side_left. 17: side_left. 16: side_left. 15: side_left. 14: side_left. 13: side_left. 12: side_left. 11: side_left. 10: side_left. 9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
    all: try (nf; eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p HRT 0); first [reflexivity | cbn [tr_dist_code R6p]; lia]).
    all: try (rewrite ?Hlc in *; nf; rod_read).
    all: try (rewrite ?Hlc in *; first [unhide A15; lia | unhide RP2; lia | unhide RS2; lia | unhide A01; lia | unhide A05; lia]).
    all: try (rewrite ?Hlc in *; nf; change (2 ^ 3) with 8 in *; zcond_close).
    rd_fin HDI Hms HRG HR Hfr X v str sn Elbs Elen Edc0.
Qed.

 
 
 

Lemma fba_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> getr regs 10 = zw (ds_strstart X) ->
  0 <= ds_strstart X < 2 ^ 31 -> - 2 ^ 63 <= ds_block_start X < 2 ^ 63 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x1fc)) : word) m s6p_rom) (mkst R ((waddr! AddrPS.f__tr_flush_block) : word) m s6p_rom)
    /\ HREGSs R /\ getr R 10 = zw S /\ getr R 11 = zw (fb_bufp X) /\ getr R 12 = zw (fb_len X) /\ getr R 13 = zw 0
    /\ getr R 1 = ((waddr! (AddrPS.f_deflate_rle + 0x230)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Hstr Hbs. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  destruct (DeflSlow6_6pE.bs_facts (ds_block_start X) Hbs) as (Hsx & Hw32 & Hbsu).
  pose proof (DeflSlow6_6pE.len_fact (ds_strstart X) (ds_block_start X)) as Hlen.
  assert (RD152 : exists bs, rdn DPSImg.psegsS m (zw (S + 152)) 8 = Some bs /\ bytes_le_to_Z bs = ds_block_start X mod 2 ^ 64)
    by exact (cell_read_at DPSImg.psegsS m (S + 152) 8 _ _ C152 eq_refl).
  pose proof (DeflSlow6_6pE.wrap32_range' (ds_block_start X)) as Hw32r.
  unfold DeflSlow6_6pE.fb_bufp, DeflSlow6_6pE.fb_len.
  destruct (Z.ltb_spec (ds_block_start X) 0) as [Hneg|Hpos].
  - run 20%nat [true] [RVal (EVar 36)] [(10, EVar 35%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
  - run 20%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)] [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 63)]
      [ds_strstart X; ds_block_start X mod 2 ^ 64; W] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat split; reg1 HR Hfr.
Qed.

 


Lemma fbb_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_strstart X <= 2 * ws ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x230)) : word) m s6p_rom) (mkst R ((waddr! AddrPS.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_block_start X (ds_strstart X))
    /\ HREGSs R /\ FPR 26%bv 18%bv R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_rle + 0x248)) : word) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 18; 26]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (zsl_state DPSImg.psegsS _ _ _ _ _ Zs) as Z56.
  apartF 1%nat 6%nat A16.
  run 20%nat NoDirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 32)] NoPins [(35%nat, 2 ^ 63); (36%nat, 65537)] [strm; ds_strstart X] X.
  clear_aparts. rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms.
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KBlockStart].
  lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end.
  split; [exact Hms|]. split; [the_DI|].
  split; [hregs_via HRG Hfr|]. unfold DeflSlow6_6pE.FPR. repeat split; reg1 HR Hfr.
Qed.



Lemma fbc_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> FPR 26%bv 18%bv regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x248)) : word) m s6p_rom)
      (mkst R (DeflSlow6_6pE.fpa_pc X ((waddr! (AddrPS.f_deflate_rle + 0x84)) : word) ((waddr! AddrPS.f_memcpy) : word)) m s6p_rom)
    /\ HREGSs R /\ FPR 26%bv 18%bv R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate_rle + 0x26c)) : word) /\ getr R 2 = zw SP)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (F26 & F18) Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as Z24.
  destruct (DeflSlow6_6pE.fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold DeflSlow6_6pE.fpa_pc.
  Local Ltac fbc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [unfold DeflSlow6_6pE.FPR; split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run 30%nat [true; true] [RVal (EVar 36); RVal (EVar 37)]
        [(26, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [strm; ds_pending X; cs_avail_out (ds_strm X)] X.
      fbc_fin R Hms HRG HR Hfr.
    + run 30%nat [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(26, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fbc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run 30%nat [false; true] [RVal (EVar 36); RVal (EVar 37)]
        [(26, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [strm; ds_pending X; cs_avail_out (ds_strm X)] X.
      fbc_fin R Hms HRG HR Hfr.
    + run 30%nat [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(26, EVar 35%nat); (18, EVar 32%nat)]
        [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [strm; ds_pending X; cs_avail_out (ds_strm X); zp_out zp + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X] X.
      fbc_fin R Hms HRG HR Hfr.
Qed.



Lemma fbd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> HREGSs regs -> FPR 26%bv 18%bv regs -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x26c)) : word) M0 s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x84)) : word) (fp_tower M0 X len) s6p_rom)
    /\ HREGSs R /\ FPR 26%bv 18%bv R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 M0 X len HDI HRG (F26 & F18) Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_pending _ _ _ _ Hsc) as C40. pose proof (ds6p_pending_out _ _ _ _ Hsc) as C32. pose proof (ds6p_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out DPSImg.psegsS _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out DPSImg.psegsS _ _ _ _ _ Zs) as Z40.
  apartF 1%nat 6%nat A16.
  unfold DeflSlow6_6pE.fp_tower.
  Local Ltac fbd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [unfold DeflSlow6_6pE.FPR; split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run 30%nat [false] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(26, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fbd_fin R Hms HRG HR Hfr.
  - run 30%nat [true] [RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 38); RVal (EVar 41); RVal (EVar 42)]
      [(26, EVar 35%nat); (18, EVar 32%nat); (19, EVar 36%nat)]
      [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [strm; len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB] X.
    fbd_fin R Hms HRG HR Hfr.
Qed.

 
Lemma fbe_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x84)) : word) m s6p_rom)
           (mkst R (DeflSlow6_6pE.avail_pc X ((waddr! (AddrPS.f_deflate_rle + 0x5cc)) : word) ((waddr! (AddrPS.f_deflate_rle + 0x90)) : word)) m s6p_rom)
    /\ HREGSs R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hav. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32.
  unfold DeflSlow6_6pE.avail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run 8%nat [true] [RVal (EVar 35); RVal (ELit 0)] NoPins [(35%nat, 2 ^ 63)] [strm] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 8%nat [false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 2 ^ 63); (36%nat, 2 ^ 32)] [strm; cs_avail_out (ds_strm X)] X.
    exists R. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [intros Hc; exfalso; lia | fr_weak Hfr].
Qed.

End Walk.
End FXG.
