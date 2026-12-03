(* SPDX-License-Identifier: MIT *)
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
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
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
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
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
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.



 

Definition it_res (X : deflate_state) (prev k : Z) : Z * bool :=
  rle_cmpk 8%nat (ds_window X) prev (ds_strstart X + 2 + 8 * k).

 
Definition mlc (X : deflate_state) (sc : Z) : Z :=
  if ds_lookahead X <? sc - ds_strstart X then ds_lookahead X else sc - ds_strstart X.



Local Abbreviation RB j := (RVal (EApp1 0%nat (EAdd (EAdd (EVar 35) (EVar 38)) (ELit j)))).
Definition IT_PINS : list (Z * expr) :=
  [(13, EAdd (EVar 36%nat) (EVar 35%nat)); (12, EAdd (EAdd (EVar 36%nat) (EVar 35%nat)) (ELit 258)); (14, EVar 37%nat);
   (15, EVar 38%nat); (11, EVar 39%nat)].
Definition IT_VB : bounds := [(35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 256); (38%nat, 249); (39%nat, 65537)].

 
Local Ltac it_side E3 E4 E5 E6 E7 E8 E9 E10 :=
    try (nf; rewrite ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9, ?E10; first [lia | zcond_close]).
Local Ltac it_fin Hms HRG HR Hfr :=
    ex1; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [fr_weak Hfr|];
    cbn [fst snd andb]; split; [exact Hms|];
    first [ repeat split; reg1 HR Hfr
          | let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; nf;
            first [ rewrite (proj2 (Z.ltb_lt _ _)) by lia | rewrite (proj2 (Z.ltb_ge _ _)) by lia
                  | lazymatch goal with Heq : ?a = ?b |- context [?a <? ?b] => rewrite (proj2 (Z.ltb_ge a b)) by lia end
                   
                  | lazymatch goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end ];
            first [ reflexivity | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia ] ].

 
Lemma it_ex3 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 3 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 3 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 3) - str)) as [Hcap|Hcap].
  { runO 60%nat [true; true] [RB 3] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [true; false] [RB 3] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex4 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 4 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 4 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 4) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; true; true] [RB 3; RB 4] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; true; false] [RB 3; RB 4] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex5 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 5 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 5 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 5) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; true; true] [RB 3; RB 4; RB 5] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; true; false] [RB 3; RB 4; RB 5] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex6 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 6 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 6 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 6) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; true; true] [RB 3; RB 4; RB 5; RB 6] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; true; false] [RB 3; RB 4; RB 5; RB 6] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex7 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 7 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 7 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 7) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; false; true; true] [RB 3; RB 4; RB 5; RB 6; RB 7] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; false; true; false] [RB 3; RB 4; RB 5; RB 6; RB 7] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex8 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 8) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 8 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 8 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 8) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; false; false; true; false] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; false; false; true; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex9 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 9) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 9 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 9 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 9) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; false; false; false; true; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; false; false; false; true; false] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_ex10 : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) ->
  prev <> arr_get (ds_window X) (ds_strstart X + 8 * k + 10) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 10 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 10 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 10) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; false; false; false; false; true; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    17: ob_sc_b.
    16: ob_sc_b.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    20: side_left.
    19: side_left.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; false; false; false; false; true; false] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    17: ob_sc_b.
    16: ob_sc_b.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    20: side_left.
    19: side_left.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

 
Lemma it_turn : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10) ->
  ds_strstart X + 8 * k + 10 < ds_strstart X + 258 ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom)
      /\ getr R 13 = zw (W + ds_strstart X) /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 15 = zw (8 * (k + 1))).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hlt.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  runO 60%nat [false; false; false; false; false; false; false; false; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
  5: ob_sok.
  4: ob_fb.
  3: ob_vb.
  2: ob_pins.
  1: ob_sc_a.
  17: ob_sc_b.
  16: ob_sc_b.
  15: ob_sc_b.
  14: ob_sc_b.
  13: ob_sc_b.
  12: ob_sc_b.
  11: ob_sc_b.
  10: ob_sc_b.
  9: ob_sc_b.
  8: ob_sc_b.
  7: ob_sc_b.
  6: ob_sc_b.
  5: ob_sc_b.
  4: ob_sc_b.
  3: ob_sc_b.
  2: ob_sc_b.
  1: ob_sc_b.
  20: side_left.
  19: side_left.
  18: side_left.
  17: side_left.
  16: side_left.
  15: side_left.
  14: side_left.
  13: side_left.
  12: side_left.
  11: side_left.
  10: side_left.
  9: side_left.
  8: side_left.
  7: side_left.
  6: side_left.
  5: side_left.
  4: side_left.
  3: side_left.
  2: side_left.
  1: side_left.
  all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
  it_fin Hms HRG HR Hfr.
Qed.

 
Lemma it_exE : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 3) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 4) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 5) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 6) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 7) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 8) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 9) ->
  prev = arr_get (ds_window X) (ds_strstart X + 8 * k + 10) ->
  ds_strstart X + 258 <= ds_strstart X + 8 * k + 10 ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
  /\ (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
      /\ getr R 12 = zw (if ds_lookahead X <? ds_strstart X + 8 * k + 10 - ds_strstart X then ds_lookahead X
                         else ds_strstart X + 8 * k + 10 - ds_strstart X)).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hge.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E3 : wb (ds_window X) (str + 8 * k + 3) = arr_get (ds_window X) (str + 8 * k + 3)) by (apply Ewb; lia).
  assert (E4 : wb (ds_window X) (str + 8 * k + 4) = arr_get (ds_window X) (str + 8 * k + 4)) by (apply Ewb; lia).
  assert (E5 : wb (ds_window X) (str + 8 * k + 5) = arr_get (ds_window X) (str + 8 * k + 5)) by (apply Ewb; lia).
  assert (E6 : wb (ds_window X) (str + 8 * k + 6) = arr_get (ds_window X) (str + 8 * k + 6)) by (apply Ewb; lia).
  assert (E7 : wb (ds_window X) (str + 8 * k + 7) = arr_get (ds_window X) (str + 8 * k + 7)) by (apply Ewb; lia).
  assert (E8 : wb (ds_window X) (str + 8 * k + 8) = arr_get (ds_window X) (str + 8 * k + 8)) by (apply Ewb; lia).
  assert (E9 : wb (ds_window X) (str + 8 * k + 9) = arr_get (ds_window X) (str + 8 * k + 9)) by (apply Ewb; lia).
  assert (E10 : wb (ds_window X) (str + 8 * k + 10) = arr_get (ds_window X) (str + 8 * k + 10)) by (apply Ewb; lia).
  destruct (Z.leb_spec la ((str + 8 * k + 10) - str)) as [Hcap|Hcap].
  { runO 60%nat [false; false; false; false; false; false; false; false; false; true] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    18: ob_sc_b.
    17: ob_sc_b.
    16: ob_sc_b.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    20: side_left.
    19: side_left.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
  { runO 60%nat [false; false; false; false; false; false; false; false; false; false] [RB 3; RB 4; RB 5; RB 6; RB 7; RB 8; RB 9; RB 10] IT_PINS IT_VB [str; W; prev; 8 * k; la] X.
    5: ob_sok.
    4: ob_fb.
    3: ob_vb.
    2: ob_pins.
    1: ob_sc_a.
    18: ob_sc_b.
    17: ob_sc_b.
    16: ob_sc_b.
    15: ob_sc_b.
    14: ob_sc_b.
    13: ob_sc_b.
    12: ob_sc_b.
    11: ob_sc_b.
    10: ob_sc_b.
    9: ob_sc_b.
    8: ob_sc_b.
    7: ob_sc_b.
    6: ob_sc_b.
    5: ob_sc_b.
    4: ob_sc_b.
    3: ob_sc_b.
    2: ob_sc_b.
    1: ob_sc_b.
    20: side_left.
    19: side_left.
    18: side_left.
    17: side_left.
    16: side_left.
    15: side_left.
    14: side_left.
    13: side_left.
    12: side_left.
    11: side_left.
    10: side_left.
    9: side_left.
    8: side_left.
    7: side_left.
    6: side_left.
    5: side_left.
    4: side_left.
    3: side_left.
    2: side_left.
    1: side_left.
    all: it_side E3 E4 E5 E6 E7 E8 E9 E10.
    it_fin Hms HRG HR Hfr. }
Qed.

Lemma it_blk : forall regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> 0 <= k < 32 -> 1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 ->
  3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  exists R,
    HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r)
    /\ (if snd (it_res X prev k) && (fst (it_res X prev k) <? ds_strstart X + 258)
        then msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom)
             /\ getr R 13 = zw (W + ds_strstart X) /\ getr R 12 = zw (W + ds_strstart X + 258) /\ getr R 15 = zw (8 * (k + 1))
        else msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
             /\ getr R 12 = zw (mlc X (fst (it_res X prev k)))).
Proof.
  intros regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11.
  set (str := ds_strstart X) in *. set (la := ds_lookahead X) in *.
  unfold it_res, mlc. fold str la. cbn [rle_cmpk].
  replace (str + 2 + 8 * k + 1) with (str + 8 * k + 3) by lia.
  replace (str + 8 * k + 3 + 1) with (str + 8 * k + 4) by lia.
  replace (str + 8 * k + 4 + 1) with (str + 8 * k + 5) by lia.
  replace (str + 8 * k + 5 + 1) with (str + 8 * k + 6) by lia.
  replace (str + 8 * k + 6 + 1) with (str + 8 * k + 7) by lia.
  replace (str + 8 * k + 7 + 1) with (str + 8 * k + 8) by lia.
  replace (str + 8 * k + 8 + 1) with (str + 8 * k + 9) by lia.
  replace (str + 8 * k + 9 + 1) with (str + 8 * k + 10) by lia.
   
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 3))) as [Q3|Q3].
  2: { cbn [fst snd andb]. exact (it_ex3 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 4))) as [Q4|Q4].
  2: { cbn [fst snd andb]. exact (it_ex4 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 5))) as [Q5|Q5].
  2: { cbn [fst snd andb]. exact (it_ex5 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 6))) as [Q6|Q6].
  2: { cbn [fst snd andb]. exact (it_ex6 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 7))) as [Q7|Q7].
  2: { cbn [fst snd andb]. exact (it_ex7 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 8))) as [Q8|Q8].
  2: { cbn [fst snd andb]. exact (it_ex8 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 9))) as [Q9|Q9].
  2: { cbn [fst snd andb]. exact (it_ex9 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9). }
  destruct (Z.eqb_spec prev (arr_get (ds_window X) (str + 8 * k + 10))) as [Q10|Q10].
  2: { cbn [fst snd andb]. exact (it_ex10 regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10). }
  cbn [fst snd andb].
  destruct (Z.ltb_spec (str + 8 * k + 10) (str + 258)) as [Hlt|Hge].
  - exact (it_turn regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hlt).
  - cbn [fst snd andb]. exact (it_exE regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Hge).
Qed.

 
 
 

Lemma rle_cmpk_ok : forall n w prev scan sc, rle_cmpk n w prev scan = (sc, true) -> sc = scan + Z.of_nat n.
Proof.
  induction n as [|n IH]; intros w prev scan sc H; cbn [rle_cmpk] in H.
  - injection H as <-. lia.
  - destruct (Z.eqb prev (arr_get w (scan + 1))); [| discriminate H].
    apply IH in H. lia.
Qed.

Lemma rle_cmp_loop_S : forall f w prev scan strend,
  rle_cmp_loop (Datatypes.S f) w prev scan strend
  = let '(sc, ok) := rle_cmpk 8%nat w prev scan in
    if ok && (sc <? strend) then rle_cmp_loop f w prev sc strend else sc.
Proof. reflexivity. Qed.

Lemma scan_loop : forall (n : nat) regs m1 m X prev k,
  DI m1 m X -> HREGSs regs -> k = 32 - Z.of_nat n -> 0 <= k < 32 ->
  1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws -> 0 <= prev < 256 -> 3 <= ds_lookahead X <= 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  getr regs 13 = zw (W + ds_strstart X) -> getr regs 12 = zw (W + ds_strstart X + 258) -> getr regs 14 = zw prev ->
  getr regs 15 = zw (8 * k) -> getr regs 11 = zw (ds_lookahead X) ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_rle + 0x330)) : word) m s6p_rom)
    /\ HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ getr R 12 = zw (mlc X (rle_cmp_loop (Datatypes.S n) (ds_window X) prev (ds_strstart X + 2 + 8 * k) (ds_strstart X + MAX_MATCH)))
    /\ (forall r : reg, reg_in r [12; 13; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m X prev k HDI HRG Ek Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11; [lia|].
  destruct (it_blk regs m1 m X prev k HDI HRG Hk Hs1 Hs258 Hpv Hlk Hwb Q13 Q12 Q14 Q15 Q11) as (R1 & HRG1 & B11 & Hfr1 & HIF).
  rewrite rle_cmp_loop_S. unfold it_res in HIF. unfold MAX_MATCH in *.
  revert HIF. destruct (rle_cmpk 8 (ds_window X) prev (ds_strstart X + 2 + 8 * k)) as [sc ok] eqn:Ers. intros HIF.
  cbn [fst snd] in HIF.
  revert HIF. destruct (ok && (sc <? ds_strstart X + 258))%bool eqn:Econt; intros HIF.
  - destruct HIF as (Hms1 & B13 & B12 & B15).
    apply andb_prop in Econt. destruct Econt as [Eok Elt]. subst ok. apply Z.ltb_lt in Elt.
    pose proof (rle_cmpk_ok 8 _ _ _ _ Ers) as Esc. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Esc.
    assert (B14 : getr R1 14 = zw prev) by (rewrite (Hfr1 (14%bv : reg) eq_refl); exact Q14).
    destruct (IH R1 m1 m X prev (k + 1) HDI HRG1 ltac:(lia) ltac:(lia) Hs1 Hs258 Hpv Hlk Hwb B13 B12 B14 B15 B11)
      as (R & Hms & HRG' & C11 & C12 & Hfr).
    exists R. split; [eapply msteps_trans; [exact Hms1 | exact Hms]|]. split; [exact HRG'|]. split; [exact C11|].
    split; [rewrite C12; replace sc with (ds_strstart X + 2 + 8 * (k + 1)) by lia; reflexivity|].
    intros r Hr. rewrite (Hfr r Hr). exact (Hfr1 r Hr).
  - destruct HIF as (Hms1 & B12).
    exists R1. split; [exact Hms1|]. split; [exact HRG1|]. split; [exact B11|]. split; [exact B12 | exact Hfr1].
Qed.

End Walk.
End FXG.
