(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6u_4E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Defl6u_4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_1E Defl6u_2 Defl6u_2E Defl6u_3 Defl6u_3E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4.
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFHE ROM mem S p zp ds flush ra sp.
Let HH : DKHE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_KE _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_PE _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZE := (DeflKit6uE.RZE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqstE := (DeflKit6uE.DI_eqstE ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6uE DEFL_K6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_romlE _ _ _ _ _ _ _ _ _ _ _ HH.

 
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6uE ROM SSAFE.

 
Local Abbreviation HREGSE := (Defl6u_1E.HREGSE S p flush sp).
Local Abbreviation HREGS_viaE := (Defl6u_1E.HREGS_viaE S p flush sp).
Local Abbreviation HPINSE := Defl6u_1E.HPINSE.
Local Abbreviation dVBE := Defl6u_1E.dVBE.
Local Abbreviation FRME := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME sp).
Local Abbreviation FRM_keepE := (Defl6u_1E.FRM_keepE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DIE := (Defl6u_1E.img_DIE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_imgE := (Defl6u_1E.frame_imgE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flushE := (Defl6u_1E.DI_st_last_flushE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_statusE := (Defl6u_1E.DI_st_statusE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrapE := (Defl6u_1E.DI_st_wrapE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adlerE := (Defl6u_1E.DI_st_adlerE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_ioE := Defl6u_1E.cset_adler_ioE.
Local Abbreviation mask_cellE := Defl6u_1E.mask_cellE.
Local Abbreviation dstat_liveE := Defl6u_1E.dstat_liveE.
Local Abbreviation pro_aE := (Defl6u_1E.pro_aE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1E := Defl6u_1E.le_bytes4_m1E.
Local Abbreviation x64_blkE := (Defl6u_1E.x64_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blkE := (Defl6u_1E.x38_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blkE := (Defl6u_1E.xf0c_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_InE := Defl6u_1E.reg_in_true_InE.
Local Abbreviation epi_blkE := (Defl6u_1E.epi_blkE ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation prob_pcE := Defl6u_2E.prob_pcE.
Local Abbreviation prob_blkE := (Defl6u_2E.prob_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blkE := (Defl6u_2E.pend0_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blkE := (Defl6u_2E.fpret_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blkE := (Defl6u_2E.d42_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blkE := (Defl6u_2E.d113_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blkE := (Defl6u_2E.d666_blkE ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation DI_scratchE := (Defl6u_3E.DI_scratchE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_stE := Defl6u_3E.psm_stE.
Local Abbreviation psm_blkE := (Defl6u_3E.psm_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blkE := (Defl6u_3E.init_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blkE := (Defl6u_3E.hdr2_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adlE := (Defl6u_3E.call_adlE ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eqE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_3E.hdr_st_eqE.
Local Abbreviation adl_blkE := (Defl6u_3E.adl_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blkE := (Defl6u_3E.fpret2_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blkE := (Defl6u_3E.g_blkE ROM mem S p zp ds flush ra sp HF).
 
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_viaE _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

 
Local Ltac run_genE pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runE fuel dirs rds vbx pvx := run_genE HPINSE fuel dirs rds vbx pvx.

 
Local Ltac open_diE HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_imgE as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8E _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8E _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1E _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_OE _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregsE HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac mod_normE :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leafE := first [ reflexivity | lia | progress f_equal; mod_leafE ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_normE; mod_leafE ].

 
Local Ltac di_fwd_recE HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_recE HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6uE.DIE _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flushE m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_statusE m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrapE m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pendingE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOutE ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_outE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPbE ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pbE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adlerE m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frameE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwdE HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_recE HDI M ksr.

 
Local Ltac di_topE HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_topE HDI M1;
      lazymatch goal with
      | H1 : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_topE _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

 
Local Ltac reg1E HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

 
Local Ltac di_fwd_msE HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwdE HDI M ks end.
Local Ltac di_top_msE HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_topE HDI M end.

Local Ltac ex1E := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2E := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DIE := lazymatch goal with H : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

 
Local Ltac sc_cellE Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cellE Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

 
Local Ltac frame_cellsE :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

 
Local Ltac st_leafE extra := first [ reflexivity | lia | progress extra; st_leafE extra | rewrite (szwrap_small 32) by lia; st_leafE extra | progress f_equal; st_leafE extra ].
Local Ltac st_peelE extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peelE extra | st_leafE extra]
  end.
Local Ltac st_closeE extra := dsred; st_peelE extra.

 
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
 
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

 
Local Ltac clear_apartsE := repeat match goal with H : _ \/ _ |- _ => clear H end.

 
Local Ltac open_minE :=
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.

 

Local Abbreviation bc64_cond := (Defl6_5_free.bc64_cond flush).
Local Abbreviation bst_st := Defl6_5_free.bst_st.
Local Abbreviation trl_st := Defl6_6_free.trl_st.
Local Abbreviation t2_st := Defl6_6_free.t2_st.

 
 
 

Lemma bc74_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe2c)) : word) m s6u_rom)
           (mkst R (if cs_avail_in (ds_strm X) =? 0 then ((waddr! (AddrUS.f_deflate + 0xe3c)) : word) else ((waddr! (AddrUS.f_deflate + 0xe44)) : word)) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hai. open_diE HDI. open_hregsE HRG.
  zs_cellE Zs (@zsl_avail_in) C8z.
  Local Ltac bc_fin R Hms HRG HR Hfr := exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1E HR Hfr|]); fr_weak Hfr.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [Ea|Ea].
  - rewrite Ea in C8z.
    runE 8%nat [false] [RVal (ELit 0)] NoBounds (@nil Z).
    bc_fin R Hms HRG HR Hfr.
  - pose proof (sx32_u64_nz (cs_avail_in (ds_strm X)) ltac:(lia)) as Hsx.
    runE 8%nat [true] [RVal (EVar 36)] [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    bc_fin R Hms HRG HR Hfr.
Qed.

Definition b84_pcE (X : deflate_state) : word :=
  if bc64_cond X then ((waddr! (AddrUS.f_deflate + 0xe44)) : word) else if flush =? 0 then ((waddr! (AddrUS.f_deflate + 0xff4)) : word) else ((waddr! (AddrUS.f_deflate + 0xfec)) : word).

Lemma b84_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw flush ->
  0 <= ds_lookahead X < 2 ^ 31 -> 0 <= ds_status X < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe3c)) : word) m s6u_rom) (mkst R (b84_pcE X) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = getr regs 10 /\ getr R 11 = zw flush
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hlk Hst. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_lookahead C180. sc_cellE Hsc ds6u_status C8.
  unfold b84_pcE, Defl6_5_free.bc64_cond.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [El|El]; cbn [negb orb andb].
  - rewrite El in C180. destruct (Z.eqb_spec flush 0) as [Ef|Ef]; cbn [negb andb].
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat)] 12%nat
        [true; true] [RVal (ELit 0)] NoBounds (@nil Z).
      bc_fin R Hms HRG HR Hfr.
    + destruct (Z.eqb_spec (ds_status X) 666) as [Es|Es]; cbn [negb].
      * rewrite Es in C8.
        run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat)] 14%nat
          [true; false; false] [RVal (ELit 0); RVal (ELit 666)] NoBounds (@nil Z).
        bc_fin R Hms HRG HR Hfr.
      * run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat)] 14%nat
          [true; false; true] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 31)] [ds_status X].
        bc_fin R Hms HRG HR Hfr.
  - run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat)] 12%nat
      [false] [RVal (EVar 36)] [(36%nat, 2 ^ 31)] [ds_lookahead X].
    bc_fin R Hms HRG HR Hfr.
Qed.

 
 
 

 
Lemma cfg6u_func_cellE : forall m, rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 -> cell s6u_segs m (0 + (addr! (AddrUS.d_configuration_table + 0x68))) 8 AddrUS.f_deflate_slow.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + (addr! (AddrUS.d_configuration_table + 0x68))))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma call_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> ds_level X = 6 -> ds_strategy X = 0 ->
  rom_clear m1 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe44)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_deflate_slow) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw flush /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xec8)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hlv Hstr HR1. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_level C196. rewrite Hlv in C196. sc_cellE Hsc ds6u_strategy C200. rewrite Hstr in C200.
  pose proof (cfg6u_func_cellE m (img_DIE m1 m X _ _ HDI HR1 ltac:(lia) ltac:(lia))) as CF.
  runE 24%nat [false; false; true; false; false] [RVal (ELit 6); RVal (ELit 0); RVal (ELit AddrUS.f_deflate_slow)] NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
 
 

Lemma call_slowuE : forall regs m1 m X,
  DIE m1 m X -> SSAFE X flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw SP -> getr regs 1 = ((waddr! (AddrUS.f_deflate + 0xec8)) : word) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_slow) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m' s6u_rom)
    /\ DIE m1 m' (fst (deflate_slow X flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_slow X flush))) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HSAFE P10 P11 P2 P1.
  pose proof HDI as (HB & HR & HS3). pose proof HS3 as (Ews & Ehs & Elbs).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6u in Hsp.
  pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl. unfold DEFL_K6u, DEFL_FR6u in MF.
   
  assert (HL' : ZRH6uE DSLOW_FRAME6u m S SP p zp X).
  { constructor.
    - unfold DSLOW_FRAME6u. lia.
    - unfold ZRF, DSLOW_FRAME6u. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_rngE _ _ _ _ _ _ _ HL) as HRG0. unfold ZRF, DEFL_K6u in HRG0.
      apply Forall_cons_iff in HRG0 as [_ HRG0]. constructor; [cbn [fst snd]; lia | exact HRG0].
    - exact (zrh_in64E _ _ _ _ _ _ _ HL).
    - rewrite Ein. exact (zrh_ilenE _ _ _ _ _ _ _ HL).
    - exact (zrh_WE _ _ _ _ _ _ _ HL).
    - exact (zrh_HDE _ _ _ _ _ _ _ HL).
    - exact (zrh_PVE _ _ _ _ _ _ _ HL).
    - unfold ZRF, DSLOW_FRAME6u. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_mapE _ _ _ _ _ _ _ HL) as HM0. unfold ZRF, DEFL_K6u in HM0. apply Forall_cons_iff in HM0 as [_ HM0].
      constructor; [cbn [fst snd]; intros x Hx; apply MF; lia|].
      eapply Forall_impl; [| exact HM0]. intros [b k] Hb x Hx. apply HGR. exact (Hb x Hx).
    - unfold ZRF, DSLOW_FRAME6u. rewrite Ews, Ehs, Elbs, Eout.
      pose proof (zrh_apartE _ _ _ _ _ _ _ HL) as HA0. unfold ZRF, DEFL_K6u in HA0.
      apply (Defl6_5_free.apart_all_shrink0 (sp - 528) 528); [exact HA0 | lia | lia | lia].
    - exact HRC.
    - intros x Hx Hi. apply (zrh_imgE _ _ _ _ _ _ _ HL x); [| exact Hi].
      unfold ZRF, DSLOW_FRAME6u, DEFL_K6u in *. rewrite Ews, Ehs, Elbs, Eout in Hx. cbn [in_franges] in Hx |- *. lia.
    - exact (zrh_OE _ _ _ _ _ _ _ HL).
    - exact (zrh_S8E _ _ _ _ _ _ _ HL).
    - exact (zrh_S1E _ _ _ _ _ _ _ HL).
    - exact (zrh_strm1E _ _ _ _ _ _ _ HL).
    - exact (zrh_strm8E _ _ _ _ _ _ _ HL).
    - exact (zrh_HD2E _ _ _ _ _ _ _ HL).
    - exact (zrh_PV2E _ _ _ _ _ _ _ HL).
    - exact (zrh_PB1E _ _ _ _ _ _ _ HL). }
  assert (HZ : ZR6u m S p zp X).
  { unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays, ds6u_pendA. rewrite Epbl.
    repeat (split; [assumption|]). exact Zo. }
  destruct (SLOW m S p zp X flush ((waddr! (AddrUS.f_deflate + 0xec8)) : word) SP regs HL' ltac:(apply ret_ok_even; reflexivity) HZ HRD HSAFE Hfl P10 P11 P2 P1)
    as (R & m' & Hms & HZ' & A10 & A2 & Hfr & Hag & Hrod & Hrom & Hgr & Hk).
  unfold A6U_DEFLATE_SLOW in Hms. symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|]. split; [| split; [exact A10 | split; [exact A2 | exact Hfr]]].
  set (X' := fst (deflate_slow X flush)) in *.
  destruct Hk as (Kws & Khs & Klbs & Kwl & Kpl & Khl & Kbl & Kin & Kout & Kao & Kol).
  rewrite Ews in Kws, Kwl, Kpl. rewrite Ehs in Khs, Khl. rewrite Elbs in Klbs, Kbl. rewrite Ein in Kin. rewrite Eout in Kout.
  destruct HZ' as (Zsc & Zar & Ztl & ZwA & ZpA & ZhA & ZbA & Zzs & Zzi & Zzo).
   
  assert (HFG : forall x, in_franges (ZRFo DSLOW_FRAME6u S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (GDoE (ds_strm X')) x).
  { intros x Hx. unfold DeflKit6uE.GDoE. unfold ZRFo, DSLOW_FRAME6u, DEFL_K6u, DEFL_FR6u, ds6_SIZE, zsl_SIZE in Hx |- *. rewrite Ews, Ehs, Elbs in Hx.
    cbn [in_franges] in Hx |- *. lia. }
  assert (HFF : forall x, in_franges (ZRFo DSLOW_FRAME6u S SP p zp X (Z.of_nat (length (cs_out_rev (ds_strm X'))))) x ->
                          in_franges (DeflKit6uE.FdE S p zp ds sp DEFL_K6u) x).
  { intros x Hx. apply (GD_FdE _ _ _ _ _ _ _ _ _ _ _ HH). apply (GDo_GDE _ _ _ _ _ _ _ (ds_strm X')); [exact (HFG x Hx) | lia]. }
  split; [| split; [| exact (conj Kws (conj Khs Klbs))]].
  -  
    unfold BR. unfold ds6u_pendA in ZbA. rewrite Kbl in ZbA.
    split; [exact Zsc|]. split; [exact Zar|]. split; [exact Ztl|]. split; [exact ZbA|]. split; [exact Kbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | exact HFF]]|].
    split; [intros x Hx; apply Hgr; exact (MS x Hx)|]. split; [intros x Hx; apply Hgr; exact (MP x Hx)|].
    intros x Hx. apply Hgr. exact (HGR0 x Hx).
  -  
    unfold DeflKit6uE.RZE. unfold ds6u_windowA, ds6u_prevA, ds6u_headA in *.
    split; [exact ZwA|]. split; [exact ZpA|]. split; [exact ZhA|]. split; [exact Zzs|]. split; [exact Zzi|]. split; [exact Zzo|].
    split.
    + unfold DeflKit6uE.RZmiscE. split; [exact Hrod|]. split; [exact Hrom|].
      split; [eapply agree_out_trans; [eapply agree_out_weaken; [exact HAG | intros x Hx; eapply GDo_monoE; [exact Hx | lia]]
                                    | eapply agree_out_weaken; [exact Hag | exact HFG]]|].
      split; [unfold DEFL_K6u; intros x Hx; apply Hgr; apply MF; exact Hx|].
      intros x Hx. apply Hgr. exact (HGR x Hx).
    + unfold DeflKit6uE.CSTE. rewrite Kin. repeat (split; [first [assumption | reflexivity | lia]|]). lia.
Qed.

 
 
 

Definition bst_pcE (X : deflate_state) (bs : block_state) : word :=
  match bs with
  | finish_done => ((waddr! (AddrUS.f_deflate + 0xfec)) : word)
  | _ => if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) else ((waddr! (AddrUS.f_deflate + 0xff4)) : word)
  end.

Lemma bst_blkE : forall regs m1 m X bs,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw (bs_code bs) -> bs <> block_done ->
  0 <= cs_avail_out (ds_strm X) < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R (bst_pcE X bs) M s6u_rom)
    /\ DIE m1 M (bst_st X bs)
    /\ HREGSE R /\ (bs = finish_done -> getr R 11 = zw flush /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X bs HDI HRG P10 Hbd Hav. open_diE HDI. open_hregsE HRG.
  zs_cellE Zs (@zsl_avail_out) Z32.
  Local Ltac bst_fin Hms HDI HRG HR Hfr ks :=
    clear_apartsE;
    di_fwdE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) ks;
    ex2E; split; [exact Hms|]; split; [the_DIE|]; split; [hregs_via HRG Hfr|];
    split; [first [intros; discriminate | intros _; split; reg1E HR Hfr] | fr_weak Hfr].
  unfold bst_pcE, Defl6_5_free.bst_st. destruct bs; [| exfalso; exact (Hbd eq_refl) | |]; cbn [bs_code] in P10.
  -  
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + rewrite Hz in Z32.
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0)] 14%nat
        [true; true; false] [RVal (ELit 0)] NoBounds (@nil Z).
      bst_fin Hms HDI HRG HR Hfr (@nil dkindE).
    + pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0)] 14%nat
        [true; true; true] [RVal (EVar 36)] [(36%nat, 2 ^ 32)] [cs_avail_out (ds_strm X)].
      bst_fin Hms HDI HRG HR Hfr (@nil dkindE).
  -  
    apartFE 1%nat 6%nat A16.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + rewrite Hz in Z32.
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 2)] 16%nat
        [false; true; false] [RVal (ELit 0)] NoBounds (@nil Z).
      bst_fin Hms HDI HRG HR Hfr [KStatus].
    + pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 2)] 16%nat
        [false; true; true] [RVal (EVar 36)] [(36%nat, 2 ^ 32)] [cs_avail_out (ds_strm X)].
      bst_fin Hms HDI HRG HR Hfr [KStatus].
  -  
    apartFE 1%nat 6%nat A16.
    run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 3)] 16%nat
      [false; false; true] NoReads NoBounds (@nil Z).
    bst_fin Hms HDI HRG HR Hfr [KStatus].
Qed.

 
 
 

Definition t30_pcE (X : deflate_state) : word :=
  if negb (flush =? 4) then ((waddr! (AddrUS.f_deflate + 0xff4)) : word) else if ds_wrap X <=? 0 then ((waddr! (AddrUS.f_deflate + 0x11c8)) : word) else ((waddr! AddrUS.f_putShortMSB) : word).

Lemma t30_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  (ds_wrap X = 1 \/ ds_wrap X = -1) -> 0 <= cs_adler (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R (t30_pcE X) m s6u_rom)
    /\ HREGSE R
    /\ (flush = 4 -> 0 < ds_wrap X -> getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) / 2 ^ 16) /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x11e0)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P11 Hw Had. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_wrap C48. zs_cellE Zs (@zsl_adler) Z96.
  unfold t30_pcE.
  Local Ltac t30_fin Hms HRG HR Hfr :=
    ex1E; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _ Hc; exfalso; lia | intros _ _; repeat split; reg1E HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb].
  - destruct Hw as [Ew|Ew]; rewrite Ew in C48 |- *; cbn [Z.leb Z.compare].
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 16%nat
        [true; false; true] [RVal (ELit 1); RVal (EVar 36)] [(36%nat, 2 ^ 32)] [cs_adler (ds_strm X)].
      t30_fin Hms HRG HR Hfr.
    + assert (RD48 : exists bs, rdn s6u_segs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967295)
        by exact (cell_read_at s6u_segs m (S + 48) 4 _ _ C48 eq_refl).
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 8%nat
        [true; true] [RVal (ELit 4294967295)] NoBounds (@nil Z).
      t30_fin Hms HRG HR Hfr.
  - run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 35%nat); (11, EVar 34%nat)] 4%nat
      [false] NoReads NoBounds (@nil Z).
    t30_fin Hms HRG HR Hfr.
Qed.

 
 
 

Lemma t24_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 0 <= cs_adler (ds_strm X) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x11e0)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_putShortMSB) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw (cs_adler (ds_strm X) mod 2 ^ 16) /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x11ec)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Had. open_diE HDI. open_hregsE HRG.
  zs_cellE Zs (@zsl_adler) Z96.
  pose proof (cell_low2u s6u_segs m (strm + 96) _ Z96 ltac:(lia) ltac:(lia)) as Z96_2.
  assert (RD96 : exists bs, rdn s6u_segs m (zw (strm + 96)) 2 = Some bs /\ bytes_le_to_Z bs = cs_adler (ds_strm X) mod 2 ^ 16)
    by exact (cell_read_at s6u_segs m (strm + 96) 2 _ _ Z96_2 eq_refl).
  pose proof (Z.mod_pos_bound (cs_adler (ds_strm X)) (2 ^ 16) ltac:(lia)) as Hmb.
  runE 8%nat NoDirs [RVal (EVar 36)] [(36%nat, 2 ^ 16)] [cs_adler (ds_strm X) mod 2 ^ 16].
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
 
 

Lemma t30b_blkE : forall regs m,
  HREGSE regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x11ec)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x11f4)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG. open_minE. open_hregsE HRG.
  runE 4%nat NoDirs NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
 
 

Lemma DI_st_wrap'E : forall m1 m X v v' a, DIE m1 m X -> a = S + 48 -> v' mod 2 ^ 32 = v mod 2 ^ 32 ->
  DIE m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v').
Proof.
  intros m1 m X v v' a HDI Ha Ev.
  rewrite (DeflSlow6_1_free.Z_to_le_bytes_mod_eq 4 v v') by (change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32); symmetry; exact Ev).
  exact (DI_st_wrapE m1 m X v' a HDI Ha).
Qed.

Lemma t38_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> (ds_wrap X = 1 \/ ds_wrap X = -1) -> 0 <= ds_pending X < 2 ^ 63 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x11f4)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DIE m1 M (t2_st X)
    /\ getr R 2 = zw SP /\ getr R 12 = zw (if ds_pending X =? 0 then 1 else 0)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hw Hpd. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_wrap C48. sc_cellE Hsc ds6u_pending C40.
  unfold Defl6_6_free.t2_st.
  destruct Hw as [Ew|Ew]; rewrite Ew in C48 |- *; cbn [Z.ltb Z.compare Z.opp].
  - apartFE 1%nat 6%nat A16.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + rewrite Hz in C40.
      runE 16%nat [false] [RVal (ELit 1); RVal (ELit 0)] NoBounds (@nil Z).
      clear_apartsE.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_wrap'E m1 M1 X v (-1) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
      ex2E. split; [exact Hms|]. split; [first [exact HDI2 | rewrite Ew; exact HDI2]|]. split; [reg1E HR Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
    + runE 16%nat [false] [RVal (ELit 1); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
      clear_apartsE.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?M1 (zw ?a) (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_wrap'E m1 M1 X v (-1) a HDI ltac:(lia) ltac:(reflexivity)) as HDI2 end.
      ex2E. split; [exact Hms|]. split; [first [exact HDI2 | rewrite Ew; exact HDI2]|]. split; [reg1E HR Hfr|].
      split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
  - assert (RD48 : exists bs, rdn s6u_segs m (zw (S + 48)) 4 = Some bs /\ bytes_le_to_Z bs = 4294967295)
      by exact (cell_read_at s6u_segs m (S + 48) 4 _ _ C48 eq_refl).
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + rewrite Hz in C40.
      runE 12%nat [true] [RVal (ELit 4294967295); RVal (ELit 0)] NoBounds (@nil Z).
      ex2E. split; [exact Hms|]. split; [exact HDI|]. split; [reg1E HR Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
    + runE 12%nat [true] [RVal (ELit 4294967295); RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X].
      ex2E. split; [exact Hms|]. split; [exact HDI|]. split; [reg1E HR Hfr|].
      split; [symex_reg HR (12%bv : reg) as A12; rewrite A12; f_equal; destruct (Z.ltb_spec (ds_pending X) 1); lia | fr_weak Hfr].
Qed.

 
Lemma trl_st_equE : forall X, let a := cs_adler (ds_strm X) in
  psm_stE (psm_stE X (a / 2 ^ 24) (a / 2 ^ 16)) (a / 2 ^ 8) a = trl_st X.
Proof.
  intros X a. unfold psm_stE, Defl6_6_free.trl_st. cbv zeta. dsred. subst a.
  replace (ds_pending X + 2 + 1) with (ds_pending X + 3) by lia.
  replace (ds_pending X + 2 + 2) with (ds_pending X + 4) by lia.
  destruct X. reflexivity.
Qed.

End Walk.
End FXG.
