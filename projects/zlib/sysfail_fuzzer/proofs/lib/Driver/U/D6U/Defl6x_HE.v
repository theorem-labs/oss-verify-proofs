(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_HE to the zlib scripted driver library. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3
  RefDeflateHdr4 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u DeflBlkApi6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflKit6u DeflKit6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_1 Defl6u_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_2 Defl6u_2E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_3 Defl6u_3E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4 Defl6u_4E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4b Defl6u_4bE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_calls Defl6u_callsE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_1 Defl6w_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_2 Defl6w_2E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_3 Defl6w_3E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6w_4 Defl6w_4E Defl6w_5 Defl6w_5E Crc6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8 Defl6u_E8E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8M Defl6u_E8ME Defl6x_0 Defl6x_0E Defl6x_1 Defl6x_1E Defl6x_B Defl6x_BE Defl6w_4 Defl6w_4E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_B Defl6x_BE.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_H.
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
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
 
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.
Hypothesis TALIGN : tr_align_run6u.

 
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
Local Abbreviation hdr_blk_wE := (Defl6w_2E.hdr_blk_wE ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation fpret2_blkE := (Defl6u_3E.fpret2_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blkE := (Defl6u_3E.g_blkE ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation bc74_blkE := (Defl6u_4E.bc74_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation b84_pcE := (Defl6u_4E.b84_pcE flush).
Local Abbreviation b84_blkE := (Defl6u_4E.b84_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_stratE := (Defl6u_callsE.call_stratE ROM mem S p zp ds flush ra sp HF STS FAS SLS HUS RLS).
Local Abbreviation bst_pcE := Defl6u_4E.bst_pcE.
Local Abbreviation bst_blkE := (Defl6u_4E.bst_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_pcE := (Defl6u_4E.t30_pcE flush).
Local Abbreviation t30_blkE := (Defl6u_4E.t30_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blkwE := (Defl6w_1E.t30_blkwE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation w0_blkE := (Defl6w_1E.w0_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t24_blkE := (Defl6u_4E.t24_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30b_blkE := (Defl6u_4E.t30b_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t38_blkE := (Defl6u_4E.t38_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation trl_st_equE := Defl6u_4E.trl_st_equE.
 
Local Abbreviation bd_aE := (Defl6u_4bE.bd_aE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_tsbE := (Defl6u_4bE.call_tsbE ROM mem S p zp ds flush ra sp HF MEMCPY TSB).
Local Abbreviation bd_bgE := (Defl6w_3E.bd_bgE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_msgE := (Defl6w_3E.call_msgE ROM mem S p zp ds flush ra sp HF MEMSET).
Local Abbreviation bd_cE := (Defl6u_4bE.bd_cE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_d0E := (Defl6u_4bE.bd_d0E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_d1E := (Defl6u_4bE.bd_d1E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_eE := (Defl6u_4bE.bd_eE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x68_blkE := (Defl6u_4bE.x68_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd5_blkE := (Defl6u_E8E.bd5_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd1_blkE := (Defl6u_E8E.bd1_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd1b_blkE := (Defl6u_E8E.bd1b_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd2_blkE := (Defl6u_E8E.bd2_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd2b_blkE := (Defl6u_E8E.bd2b_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation bd_e8E := (Defl6u_E8E.bd_e8E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_taE := (Defl6u_E8E.call_taE ROM mem S p zp ds flush ra sp HF TALIGN).
Local Abbreviation prob_blkhE := (Defl6u_E8E.prob_blkhE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0h_blkE := (Defl6u_E8E.pend0h_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation rerr_blkE := (Defl6u_E8E.rerr_blkE ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation pro_a57E := (Defl6u_1E.pro_a57E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d57_blkE := (Defl6w_4E.d57_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gz_blk_wE := (Defl6w_4E.gz_blk_wE ROM mem S p zp ds flush ra sp HF Crc6u.crc32_null_run6u_ok).
Local Abbreviation fpret3_blkE := (Defl6w_4E.fpret3_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blk2E := (Defl6w_5E.t30_blk2E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t38_blk2E := (Defl6w_5E.t38_blk2E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t30_blknE := (Defl6w_5E.t30_blknE ROM mem S p zp ds flush ra sp HF).
 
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

 
Local Abbreviation REACHE := (Defl6u_E8ME.REACHE ROM mem S p zp ds sp).
Local Abbreviation KEEPE := Defl6u_E8ME.KEEPE.
Local Abbreviation KEEP_viaE := Defl6u_E8ME.KEEP_viaE.
Local Abbreviation reach_x64E := (Defl6u_E8ME.reach_x64E ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_bc74YE := (Defl6x_BE.reach_bc74YE ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS
                                     AST AFA ASL AHU ARL MEMSET TSB TALIGN).
Local Abbreviation bsafe := (bsafe_f SSAFE ds flush).
Local Abbreviation dhx_blkE := (Defl6x_0E.dhx_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hd_blkE := (Defl6x_0E.hd_blkE ROM mem S p zp ds flush ra sp HF).

Local Ltac keep_via HK Hfr := apply (KEEP_viaE _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACHE _ _ _ _ _ _ |- REACHE _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

 
Definition rpcE (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) else pc0.

 
Variable gzh : gz_header.



Variables (FE FN FC FH : deflate_state -> deflate_state * bool).
Hypothesis FE_eq : forall X, ds_status X = EXTRA_STATE ->
  deflate_extra_state gzh X = let '(st, b) := FE X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FN_eq : forall X, ds_status X = NAME_STATE ->
  deflate_name_state gzh X = let '(st, b) := FN X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FC_eq : forall X, ds_status X = COMMENT_STATE ->
  deflate_comment_state gzh X = let '(st, b) := FC X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FH_eq : forall X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state gzh X = let '(st, b) := FH X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FE_st : forall X, ds_status X = EXTRA_STATE -> snd (FE X) = false -> ds_status (fst (FE X)) = NAME_STATE.
Hypothesis FN_st : forall X, ds_status X = NAME_STATE -> snd (FN X) = false -> ds_status (fst (FN X)) = COMMENT_STATE.
Hypothesis FC_st : forall X, ds_status X = COMMENT_STATE -> snd (FC X) = false -> ds_status (fst (FC X)) = HCRC_STATE.

 
Variables (PG PE PN PC PH : (word -> option byte) -> deflate_state -> Prop).

 
Hypothesis SG : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PG m1 X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DIE m1 M (Defl6x_1E.gzx_stE gzh X) /\ HREGSE R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).



Definition STEPE (pc_in pc_out : word) (F : deflate_state -> deflate_state * bool)
    (P Pn : (word -> option byte) -> deflate_state -> Prop) (st : Z) : Prop :=
  forall regs m1 m X, DIE m1 m X -> HREGSE regs -> ds_status X = st -> P m1 X ->
    exists R M,
      msteps s6u_segs (mkst regs pc_in m s6u_rom) (mkst R (rpcE (snd (F X)) pc_out) M s6u_rom)
      /\ DIE m1 M (fst (F X)) /\ HREGSE R /\ (snd (F X) = false -> Pn m1 (fst (F X)))
      /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: 20%bv :: 21%bv :: c_clob) = false -> getr R r = getr regs r).    
Hypothesis SE : STEPE ((waddr! (AddrUS.f_deflate + 0x864)) : word) ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) FE PE PN EXTRA_STATE.
Hypothesis SN : STEPE ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) ((waddr! (AddrUS.f_deflate + 0xc04)) : word) FN PN PC NAME_STATE.
Hypothesis SC : STEPE ((waddr! (AddrUS.f_deflate + 0xc04)) : word) ((waddr! (AddrUS.f_deflate + 0xd50)) : word) FC PC PH COMMENT_STATE.
Hypothesis SH : STEPE ((waddr! (AddrUS.f_deflate + 0xd50)) : word) ((waddr! (AddrUS.f_deflate + 0xe2c)) : word) FH PH (fun _ _ => True) HCRC_STATE.

 

 
Definition resE (r : deflate_state * option Z) : deflate_state * Z :=
  match r with (s, Some rc) => (s, rc) | (s, None) => live_blk flush s end.



Lemma AFTER4y_blkE : forall Y, AFTER4yE flush Y = live_blk flush Y.
Proof using.
  intros Y. unfold AFTER4yE, BLKyE, live_blk, BSf, X6f, X6ff, X6df, X5f. reflexivity.
Qed.



Lemma chain_HE : forall regs0 R M0 M Y,
  DIE M0 M Y -> HREGSE R -> KEEPE regs0 R -> ds_status Y = HCRC_STATE -> PH M0 Y ->
  (forall Yf, deflate_hcrc_state gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xd50)) : word) M M0 (resE (deflate_hcrc_state gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  rewrite (FH_eq Y Hst) in HB |- *.
  destruct (SH R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & _ & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  destruct (FH Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcE in Hms1; cbv iota in HB |- *; unfold resE.
  - pose proof (reach_x64E regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (reach_bc74YE st regs0 R1 M0 M1 st (HB st eq_refl) HDI1 eq_refl HRG1 HK1 HR0) as HRB.
    rewrite (AFTER4y_blkE st) in HRB. reach_step Hms1.
Qed.

Lemma chain_CE : forall regs0 R M0 M Y,
  DIE M0 M Y -> HREGSE R -> KEEPE regs0 R -> ds_status Y = COMMENT_STATE -> PC M0 Y ->
  (forall Yf, from_comment gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xc04)) : word) M M0 (resE (from_comment gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_comment in HB |- *. rewrite (FC_eq Y Hst) in HB |- *.
  destruct (SC R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  pose proof (FC_st Y Hst) as Est.
  destruct (FC Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcE in Hms1; cbv iota in HB |- *.
  - unfold resE. pose proof (reach_x64E regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_HE regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

Lemma chain_NE : forall regs0 R M0 M Y,
  DIE M0 M Y -> HREGSE R -> KEEPE regs0 R -> ds_status Y = NAME_STATE -> PN M0 Y ->
  (forall Yf, from_name gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) M M0 (resE (from_name gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_name in HB |- *. rewrite (FN_eq Y Hst) in HB |- *.
  destruct (SN R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  pose proof (FN_st Y Hst) as Est.
  destruct (FN Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcE in Hms1; cbv iota in HB |- *.
  - unfold resE. pose proof (reach_x64E regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_CE regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

Lemma chain_EE : forall regs0 R M0 M Y,
  DIE M0 M Y -> HREGSE R -> KEEPE regs0 R -> ds_status Y = EXTRA_STATE -> PE M0 Y ->
  (forall Yf, from_extra gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x864)) : word) M M0 (resE (from_extra gzh Y)).
Proof.
  intros regs0 R M0 M Y HDI HRG HK Hst HPr HB HR0.
  unfold from_extra in HB |- *. rewrite (FE_eq Y Hst) in HB |- *.
  destruct (SE R M0 M Y HDI HRG Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & HPn & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  pose proof (FE_st Y Hst) as Est.
  destruct (FE Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcE in Hms1; cbv iota in HB |- *.
  - unfold resE. pose proof (reach_x64E regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - pose proof (chain_NE regs0 R1 M0 M1 st HDI1 HRG1 HK1 (Est eq_refl) (HPn eq_refl) HB HR0). reach_step Hms1.
Qed.

 

 
Definition HOKE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  (ds_status X = GZIP_STATE -> PG m1 X /\ PE m1 (Defl6x_1E.gzx_stE gzh X))
  /\ (ds_status X = EXTRA_STATE -> PE m1 X) /\ (ds_status X = NAME_STATE -> PN m1 X)
  /\ (ds_status X = COMMENT_STATE -> PC m1 X) /\ (ds_status X = HCRC_STATE -> PH m1 X).

Lemma reach_hdrE : forall regs0 R M0 M X,
  DIE M0 M X -> HREGSE R -> KEEPE regs0 R -> getr R 13 = zw (ds_status X) -> getr R 10 = zw strm ->
  hstat (ds_status X) -> (ds_status X = GZIP_STATE -> ds_gzhead X <> 0) -> HOKE M0 X ->
  (forall Yf, hdr_x gzh X = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x150)) : word) M M0 (resE (hdr_x gzh X)).
Proof.
  intros regs0 R M0 M X HDI HRG HK P13 P10 Hst Hg (HG & HE & HN & HC & HH0) HB HR0.
  unfold hdr_x in HB |- *.
  destruct (Z.eqb_spec (ds_status X) GZIP_STATE) as [E57|N57].
  -  
    rewrite (Defl6x_1E.gzx_st_eqE gzh X (Hg E57)) in HB |- *. cbv iota beta in HB |- *.
    destruct (HG E57) as (HPG & HPE).
    rewrite E57 in P13. unfold GZIP_STATE in P13.
    destruct (d57_blkE R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (SG R1 M0 M X HDI HRG1 A13 A10 HPG) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
    assert (HK2 : KEEPE regs0 R2) by keep_via HK1 Hfr2.
    assert (Es : ds_status (Defl6x_1E.gzx_stE gzh X) = EXTRA_STATE) by reflexivity.
    pose proof (chain_EE regs0 R2 M0 M2 _ HDI2 HRG2 HK2 Es HPE HB HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  -  
    cbv iota beta in HB |- *.
    assert (Hx : Defl6x_0E.hstE (ds_status X)).
    { unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst, N57.
      unfold Defl6x_0E.hstE. lia. }
    destruct (dhx_blkE R M (ds_status X) HRG P13 Hx) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
    destruct (hd_blkE R1 M (ds_status X) HRG1 A13 Hx) as (R2 & Hms2 & HRG2 & B13 & Hfr2).
    assert (HK2 : KEEPE regs0 R2) by keep_via HK1 Hfr2.
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12.
    unfold Defl6x_0E.hd_pcE in Hms12.
    unfold Defl6x_0E.hstE in Hx. destruct Hx as [E|[E|[E|E]]]; rewrite E in Hms12; cbn [Z.eqb Pos.eqb] in Hms12.
    + pose proof (chain_EE regs0 R2 M0 M X HDI HRG2 HK2 E (HE E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_NE regs0 R2 M0 M X HDI HRG2 HK2 E (HN E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_CE regs0 R2 M0 M X HDI HRG2 HK2 E (HC E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_comment in HB |- *. rewrite (comment_other gzh X ltac:(rewrite E; unfold COMMENT_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_HE regs0 R2 M0 M X HDI HRG2 HK2 E (HH0 E) HB HR0). reach_step Hms12.
Qed.

End Walk.
End FXG.
