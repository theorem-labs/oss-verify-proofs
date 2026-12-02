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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_5p DeflSlow6_6p.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p Lmatch6_runp FillWin6Ap FillWin6Dp DeflBlkApi6p DeflKit6p DeflCall6p DeflFast6p_M DeflFast6p_1 DeflFast6p_2.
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
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6p DFAST_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DFAST_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DFAST_FRAME6p DFAST_FR6p).
Local Abbreviation HREGSs := (DeflFast6p_1.HREGS S sp).
Local Abbreviation LREGSs := (DeflFast6p_1.LREGS S sp).
Local Abbreviation TREGSs := (DeflFast6p_1.TREGS S sp).
Local Abbreviation LOC := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflFast6p_1.LOC flush sp).
Local Abbreviation FPR := (DeflSlow6_6p.FPR S p).
Local Abbreviation fp_tower := (DeflSlow6_6p.fp_tower S p zp).
Local Abbreviation fb_bufp := (DeflSlow6_6p.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6p.fb_len.

Let HL : ZRH6p DFAST_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (DeflFast6p_1.HREGS_via S sp _ _ _ HRG Hfr); reflexivity.
Local Ltac lregs_via HRG Hfr := apply (DeflFast6p_1.LREGS_via S sp _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (DeflFast6p_1.TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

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
    symex DPSImg.psegsS dfCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac runL fuel dirs rds pinsx vbx pvx X := run_gen LPINS fuel dirs rds pinsx vbx pvx X.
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
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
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
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  unfold DFAST_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DFAST_FRAME6p, DFAST_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
Local Ltac open_lregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P20 & P21 & P22 & P23 & P24 & P25 & P26 & P27).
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
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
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
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Lemma dist_blk_far : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflFast6p_2b.FXG.Walk.LOC m -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 -> 256 <= fdist_D X < 32768 ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 -> 0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x148)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_fast + 0x218)) : word) M s6p_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGSs R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ getr R 13 = zw (ds_lookahead X - ds_match_length X) /\ getr R 16 = zw (ds_max_lazy_match X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG (L8 & L16) Q10 Hml Hlk Hs0 Hms0 Hfar Hsn0 Hsn3 Hse Hlz Hfc Hfd.
  pose proof (fdist_b0 X) as Eb0. pose proof (fdist_b1 X) as Eb1.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6p_sym_buf _ _ _ _ Hsc) as C5888. rewrite Elbs in C5888.
  pose proof (ds6p_sym_next _ _ _ _ Hsc) as C5900. pose proof (ds6p_sym_end _ _ _ _ Hsc) as C5904.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160. pose proof (ds6p_match_start _ _ _ _ Hsc) as C176.
  pose proof (ds6p_max_lazy_match _ _ _ _ Hsc) as C192.
  replace (S + 5904) with (S + 5888 + 16) in C5904 by lia. replace (S + 5900) with (S + 5888 + 12) in C5900 by lia.
  pose proof Har as (Cfc & _ & Cfd & _).
  pose proof (Z.mod_pos_bound (ds_strstart X - ds_match_start X + -1) (2 ^ 16) ltac:(lia)) as HDr.
  set (str := ds_strstart X) in *. set (ml := ds_match_length X) in *. set (sn := ds_sym_next X) in *.
  set (lk := ds_lookahead X) in *. set (ms := ds_match_start X) in *. set (lz := ds_max_lazy_match X) in *.
  assert (ED : (str - ms + -1) mod 2 ^ 16 = fdist_D X) by reflexivity.
  rewrite ED in HDr.
  assert (Hlc : (ml + -3) mod 2 ^ 8 = ml - 3) by (rewrite Z.mod_small by lia; lia).
  assert (Elen : wrap8 (ml - 3) = ml - 3) by (rewrite wrap8_mod'; apply Z.mod_small; lia).
  pose proof (length_code_bound (ml - 3)) as Hcode.
   
  unhide RODS. unhide RODP.
  assert (RS2 : S + 5968 <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= S) by (destruct RODS as [RS _]; lia).
  assert (RP2 : PB + PBL <= AddrPS.d__dist_code \/ (addr! (AddrPS.d_base_dist + AddrPS.dz_base_dist)) <= PB) by (destruct RODP as [RP _]; lia).
  clear RODS RODP.
  apply hide in RS2. apply hide in RP2.
  apartF 1%nat 5%nat A15. apply hide in A15.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apply hide in A01. apply hide in A05.
  assert (Eb2 : wrap8 (ml - 3) mod 2 ^ 8 = (ml + -3) mod 2 ^ 8) by (rewrite wrap8_mod', Z.mod_mod by lia; f_equal; lia).
  Local Ltac d_side ED Hlc rw A15 RP2 RS2 A01 A05 :=
    try (rewrite ?ED, ?Hlc in *; rw; nf; rod_read);
    try (rewrite ?ED in *; first [unhide A15; lia | unhide RP2; lia | unhide RS2; lia | unhide A01; lia | unhide A05; lia | lia]);
    try (rewrite ?ED in *; nf; change (2 ^ 3) with 8 in *; zcond_close).
  Local Ltac d_fin HDI Hms HRG HR Hfr X str ms ml sn lk lz dc Elbs Elen Edc Eb0 Eb1 :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KSymNext; KPb (lbs + sn) (fdist X); KSymNext; KPb (lbs + sn + 1) (Z.shiftr (fdist X) 8);
       KSymNext; KPb (lbs + sn + 2) (wrap8 (ml - 3));
       KFc TL (arr_get length_code_a (ml - 3) + 257) (arr_get (ds_dyn_ltree_fc X) (arr_get length_code_a (ml - 3) + 257) + 1);
       KFc TD dc (arr_get (ds_dyn_dtree_fc X) dc + 1);
       KLookahead];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ eq_DI; unfold fdist_st; cbv zeta; subst str ms ml sn lk lz; rewrite Elbs, Edc;
      st_close ltac:(first [rewrite Elen | rewrite wrap8_mod'; apply Z.mod_small; lia])
    | split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
      split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr] ].
  assert (Edc : d_code (fdist_D X) = arr_get dist_code_a (256 + Z.shiftr (fdist_D X) 7))
    by (unfold d_code; rewrite (proj2 (Z.ltb_ge _ _)) by lia; reflexivity).
  pose proof (dist_code_bound (256 + Z.shiftr (fdist_D X) 7)) as Hdc.
  assert (HD7 : 0 <= fdist_D X / 2 ^ 7 < 256) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Esh : Z.shiftr (fdist_D X) 7 = fdist_D X / 2 ^ 7) by (apply Z.shiftr_div_pow2; lia).
  run_gen OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflFast6p_1.HPINST 140%nat [false]
    [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EAdd (EVar 38%nat) (EVar 39%nat)); RVal (EVar 40);
    RVal (EApp1 2%nat (EAdd (EVar 40) (ELit 257))); RVal (EVar 41); RVal (EVar 43);
    RVal (EApp1 3%nat (EVar 41)); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48)]
    [(10, EVar 46%nat); (22, EVar 42%nat); (23, EVar 44%nat); (25, EVar 45%nat)]
    [(35%nat, 65537); (36%nat, 2 ^ 32); (37%nat, 2 ^ 18); (38%nat, 2 ^ 63); (39%nat, 2 ^ 16); (40%nat, 29); (41%nat, 30);
    (42%nat, 2 ^ 63); (43%nat, 2 ^ 18); (44%nat, 2 ^ 63); (45%nat, 2 ^ 63); (46%nat, 259); (47%nat, 65537); (48%nat, 2 ^ 31)]
    [str; ms; sn; PB; lbs; arr_get length_code_a (ml - 3); arr_get dist_code_a (256 + Z.shiftr (fdist_D X) 7); S + 212;
    ds_sym_end X; S + 5888; S + 2504; ml; lk; lz]
    X.
   
  12: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  11: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  10: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  9: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  8: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  7: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  6: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  5: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  4: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  3: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  2: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  1: d_side ED Hlc ltac:(rewrite ?Esh) A15 RP2 RS2 A01 A05.
  d_fin HDI Hms HRG HR Hfr X str ms ml sn lk lz (arr_get dist_code_a (256 + Z.shiftr (fdist_D X) 7)) Elbs Elen Edc Eb0 Eb1.
Qed.

Lemma dist_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflFast6p_2b.FXG.Walk.LOC m -> getr regs 10 = zw (ds_match_length X) ->
  3 <= ds_match_length X <= 258 -> ds_match_length X <= ds_lookahead X <= 2 * ws ->
  0 <= ds_strstart X <= 2 * ws -> 0 <= ds_match_start X < 2 ^ 32 -> fdist_D X < 32768 ->
  0 <= ds_sym_next X -> ds_sym_next X + 3 <= 3 * lbs -> 0 <= ds_sym_end X < 2 ^ 18 -> 0 <= ds_max_lazy_match X < 2 ^ 31 ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 65536) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 65536) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x148)) : word) m s6p_rom) (mkst R (fdist_pc X) M s6p_rom)
    /\ DI m1 M (fdist_st X)
    /\ HREGSs R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG HLC Q10 Hml Hlk Hs0 Hms0 HD Hsn0 Hsn3 Hse Hlz Hfc Hfd.
  pose proof (wf_wsz _ HWF) as Wws.
  assert (TALLY : exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_fast + 0x148)) : word) m s6p_rom)
      (mkst R ((waddr! (AddrPS.f_deflate_fast + 0x218)) : word) M s6p_rom)
    /\ DI m1 M (fdist_st X) /\ HREGSs R
    /\ getr R 10 = zw (ds_sym_next X + 3) /\ getr R 11 = zw (ds_sym_end X) /\ getr R 12 = zw (ds_match_length X)
    /\ getr R 13 = zw (ds_lookahead X - ds_match_length X) /\ getr R 16 = zw (ds_max_lazy_match X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r)).
  { destruct (Z.ltb_spec (fdist_D X) 256) as [Hnear|Hfar].
    - exact (DeflFast6p_2.dist_blk_near ROM mem S p zp ds flush ra sp HH regs m1 m X HDI HRG HLC Q10 Hml Hlk Hs0 Hms0 Hnear
               Hsn0 Hsn3 Hse Hlz Hfc Hfd).
    - exact (dist_blk_far regs m1 m X HDI HRG HLC Q10 Hml Hlk Hs0 Hms0 ltac:(lia) Hsn0 Hsn3 Hse Hlz Hfc Hfd). }
  destruct TALLY as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A11 & A12 & A13 & A16 & Hfr1).
  destruct (DeflFast6p_2.fdsp_blk ROM mem S p zp ds flush ra sp HH R1 M1 (ds_match_length X) (ds_lookahead X - ds_match_length X)
              (ds_max_lazy_match X) HRG1 A12 A13 A16 ltac:(lia) ltac:(lia) Hlz) as (R2 & Hms2 & HRG2 & Hfr2).
  exists R2, M1. unfold fdist_pc, ins_cond. rewrite fdist_ml, fdist_la, fdist_lz.
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
  split; [rewrite (Hfr2 10%bv eq_refl); exact A10|]. split; [rewrite (Hfr2 11%bv eq_refl); exact A11|].
  split; [rewrite (Hfr2 12%bv eq_refl); exact A12|].
  intros r Hr. rewrite (Hfr2 r eq_refl). exact (Hfr1 r Hr).
Qed.

End Walk.
End FXG.
