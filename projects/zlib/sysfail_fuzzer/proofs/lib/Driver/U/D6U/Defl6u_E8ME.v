(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6u_E8ME to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Defl6u_5.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflBlkApi6u DeflBlkApi6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflKit6u DeflKit6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import FlushPend6u FlushPend6uE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6uApi Defl6uApiE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_1 Defl6u_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_2 Defl6u_2E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_3 Defl6u_3E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4 Defl6u_4E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_4b Defl6u_4bE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_calls Defl6u_callsE. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_1 Defl6w_1E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_2 Defl6w_2E. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_3 Defl6w_3E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6w_4 Defl6w_4E Defl6w_5 Defl6w_5E Crc6u.




From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_E8 Defl6u_E8E.




Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_E8M.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
End FXG.
Global Strategy expand [dsafe6uh dsafe6uhm].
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

 
 
 



Definition KEEPE (regs0 R : bvmap 5 word) : Prop :=
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
  /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27 /\ getr R 22 = getr regs0 22.

Lemma KEEP_viaE : forall regs0 R R' L,
  KEEPE regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [3; 4; 23; 24; 25; 26; 27; 22]%bv = true -> KEEPE regs0 R'.
Proof.
  intros regs0 R R' L (A3 & A4 & A23 & A24 & A25 & A26 & A27 & A22) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X3 & X4g & X23 & X24 & X25 & X26 & X27 & X22 & _).
  unfold KEEPE. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_viaE _ _ _ _ HK Hfr); reflexivity.

 
Definition REACHE (regs0 R : bvmap 5 word) (pc : word) (M M0 : word -> option byte) (e : deflate_state * Z) : Prop :=
  exists R' M', msteps s6u_segs (mkst R pc M s6u_rom) (mkst R' ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M' s6u_rom)
    /\ DIE M0 M' (fst e) /\ KEEPE regs0 R' /\ getr R' 12 = zw (snd e) /\ getr R' 2 = zw SP.

Lemma reach_x64E : forall regs0 R M0 M X,
  DIE M0 M X -> HREGSE R -> KEEPE regs0 R -> REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) M M0 (set_last_flush X (-1), Z_OK).
Proof.
  intros regs0 R M0 M X HDI HRG HK.
  destruct (x64_blkE R M0 M X HDI HRG) as (R' & M' & Hms & HDI' & A2 & A12 & Hfr).
  exists R', M'. split; [exact Hms|]. split; [exact HDI'|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_x38E : forall regs0 R M0 M X,
  DIE M0 M X -> getr R 2 = zw SP -> KEEPE regs0 R -> REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xff4)) : word) M M0 (X, Z_OK).
Proof.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (x38_blkE R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_xf0cE : forall regs0 R M0 M X,
  DIE M0 M X -> getr R 2 = zw SP -> KEEPE regs0 R -> REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x11c8)) : word) M M0 (X, Z_STREAM_END).
Proof.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (xf0c_blkE R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACHE _ _ _ _ _ _ |- REACHE _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

 
Lemma fp_pre_of6E : forall X, fp_pre6 PBL X -> FlushPend6uE.fp_preE ds X.
Proof.
  intros X (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot). unfold FlushPend6uE.fp_preE. cbv zeta.
  pose proof (DeflSlow6_6_free.fp_len_eq (tr_flush_bits X) ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  repeat (split; [first [assumption | lia]|]). lia.
Qed.

 
Lemma psm_st_strmE : forall X c1 c2, ds_strm (psm_stE X c1 c2) = ds_strm X.
Proof. intros X c1 c2. unfold psm_stE. cbv zeta. dsred. reflexivity. Qed.
Lemma psm_st_pendingE : forall X c1 c2, ds_pending (psm_stE X c1 c2) = ds_pending X + 2.
Proof. intros X c1 c2. unfold psm_stE. cbv zeta. dsred. reflexivity. Qed.
Lemma psm_st_strstartE : forall X c1 c2, ds_strstart (psm_stE X c1 c2) = ds_strstart X.
Proof. intros X c1 c2. unfold psm_stE. cbv zeta. dsred. reflexivity. Qed.

 
 
 

Lemma b2z_ltb1'E : forall q, (if q =? 0 then 1 else 0) = (if q =? 0 then Z_STREAM_END else Z_OK).
Proof. intros q. unfold Z_STREAM_END, Z_OK. destruct (Z.eqb_spec q 0); lia. Qed.

Lemma reach_trailerE : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G7h ds flush ->
  DIE M0 M X -> X = X7g ds flush -> HREGSE R -> KEEPE regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xfec)) : word) M M0 (live_tailg flush X).
Proof.
  intros regs0 R M0 M X HS HG7 HDI EX HRG HK P10 P11. subst X.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (Htl HG7) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr). clear Htl.
  pose proof Hlive as (Hf & _). set (X := X7g ds flush) in *.
  assert (EX8 : X8h ds flush = flush_pending (trl_stg X)) by reflexivity.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [destruct (Z.eq_dec flush 4) as [Ef|Ef]|].
  {  
    destruct (Htr Ef ltac:(lia)) as (Hfp & Hw8 & Hp8 & Hti & H2). destruct (H2 W2) as (Hp78 & Hti64).
    assert (ET : trl_stg X = tb_post X) by (unfold trl_stg; rewrite W2; reflexivity).
    rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
    destruct (t30_blk2E R M0 M X HDI HRG P10 P11 Ef W2 Ha7 ltac:(lia) Hp7 Hp78) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
    destruct (t30b_blkE R1 M1 HRG1) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
    assert (HK5 : KEEPE regs0 R5) by keep_via HK1 Hfr5.
    destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M1 (tb_post X) ((waddr! (AddrUS.f_deflate + 0x11f4)) : word) HDI1 D10 (proj1 (proj2 HRG5)) D1
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp)) as (R6 & M6 & Hms6 & HDI6 & E2 & E1 & Hfr6).
    assert (HRG6 : HREGSE R6) by hregs_via HRG5 Hfr6.
    assert (HK6 : KEEPE regs0 R6) by keep_via HK5 Hfr6.
    destruct (t38_blk2E R6 M0 M6 (flush_pending (tb_post X)) HDI6 HRG6 ltac:(rewrite Hw8; exact W2) Hp8)
      as (R7 & M7 & Hms7 & HDI7 & F2 & F12 & Hfr7).
    unfold live_tailg. rewrite (proj2 (Z.eqb_eq _ _) Ef). cbn [negb].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbv beta iota zeta. rewrite ET.
    exists R7, M7. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms5|].
      eapply msteps_trans; [exact Hms6 | exact Hms7]. }
    split; [exact HDI7|]. split; [keep_via HK6 Hfr7|]. split; [| exact F2].
    rewrite F12. cbn [snd]. rewrite b2z_ltb1'E. reflexivity. }
  {  
    destruct (t30_blknE R M0 M X HDI HRG P10 P11 (or_introl W2) ltac:(intros E; exfalso; exact (Ef E)))
      as (R1 & Hms1 & HRG1 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold t30_pcE in Hms1.
    replace (flush =? 4) with false in Hms1 |- * by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_x38E regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  destruct (Z.eq_dec (ds_wrap X) (-2)) as [Wm2|Wm2].
  {  
    destruct (t30_blknE R M0 M X HDI HRG P10 P11 (or_intror Wm2) ltac:(intros _; exact Wm2))
      as (R1 & Hms1 & HRG1 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold t30_pcE in Hms1.
    destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb] in Hms1 |- *.
    - replace (ds_wrap X <=? 0) with true in Hms1 |- * by (symmetry; apply Z.leb_le; lia).
      pose proof (reach_xf0cE regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    - pose proof (reach_x38E regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
   
  assert (Hw7' : -1 <= ds_wrap X <= 1) by lia.
  assert (ET : trl_stg X = trl_st X) by (unfold trl_stg; rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  destruct (t30_blkwE R M0 M X HDI HRG P10 P11 Hw7' Ha7) as (R1 & Hms1 & HRG1 & T1 & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  unfold live_tailg. rewrite ET. unfold t30_pcE in Hms1.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef].
  - replace (flush =? 4) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact Ef). cbn [negb] in Hms1 |- *.
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw].
    + replace (ds_wrap X <=? 0) with true in Hms1 by (symmetry; apply Z.leb_le; exact Hw). cbn [negb] in Hms1.
      pose proof (reach_xf0cE regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + replace (ds_wrap X <=? 0) with false in Hms1 by (symmetry; apply Z.leb_gt; exact Hw). cbn [negb] in Hms1.
      destruct (Htr Ef Hw) as (Hfp & Hw8 & Hp8 & Hti & _). rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
      destruct (T1 Ef Hw) as (A10 & A11 & A1).
      set (a := cs_adler (ds_strm X)) in *.
       
      destruct (psm_blkE R1 M0 M X (a / 2 ^ 16) (a / 2 ^ 24) (a / 2 ^ 16) ((waddr! (AddrUS.f_deflate + 0x11e0)) : word) HDI HRG1 A10 A11 A1
                  ltac:(apply ret_ok_even; reflexivity)
                  ltac:(split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]) ltac:(lia) ltac:(lia)
                  ltac:(apply byte3_of_hi16; lia) ltac:(reflexivity)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
      assert (HK2 : KEEPE regs0 R2) by keep_via HK1 Hfr2.
       
      destruct (t24_blkE R2 M0 M2 (psm_stE X (a / 2 ^ 24) (a / 2 ^ 16)) HDI2 HRG2 ltac:(rewrite psm_st_strmE; lia))
        as (R3 & Hms3 & HRG3 & C10 & C11 & C1 & Hfr3).
      assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
      rewrite psm_st_strmE in C11. fold a in C11.
      destruct (psm_blkE R3 M0 M2 (psm_stE X (a / 2 ^ 24) (a / 2 ^ 16)) (a mod 2 ^ 16) (a / 2 ^ 8) a ((waddr! (AddrUS.f_deflate + 0x11ec)) : word) HDI2 HRG3 C10 C11 C1
                  ltac:(apply ret_ok_even; reflexivity)
                  ltac:(pose proof (Z.mod_pos_bound a (2 ^ 16) ltac:(lia)); lia) ltac:(rewrite psm_st_pendingE; lia) ltac:(rewrite psm_st_pendingE; lia)
                  ltac:(apply byte1_of_low16; lia) ltac:(apply byte0_of_low16)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
      assert (HK4 : KEEPE regs0 R4) by keep_via HK3 Hfr4.
      subst a. rewrite (trl_st_equE X) in HDI4.
       
      destruct (t30b_blkE R4 M4 HRG4) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
      assert (HK5 : KEEPE regs0 R5) by keep_via HK4 Hfr5.
      destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                  ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M4 (trl_st X) ((waddr! (AddrUS.f_deflate + 0x11f4)) : word) HDI4 D10 (proj1 (proj2 HRG5)) D1
                  ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp)) as (R6 & M6 & Hms6 & HDI6 & E2 & E1 & Hfr6).
      assert (HRG6 : HREGSE R6) by hregs_via HRG5 Hfr6.
      assert (HK6 : KEEPE regs0 R6) by keep_via HK5 Hfr6.
      destruct (t38_blkE R6 M0 M6 (flush_pending (trl_st X)) HDI6 HRG6 ltac:(rewrite Hw8; lia) Hp8) as (R7 & M7 & Hms7 & HDI7 & F2 & F12 & Hfr7).
      exists R7, M7. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
        eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
      split; [exact HDI7|]. split; [keep_via HK6 Hfr7|]. split; [| exact F2].
      rewrite F12. cbn [snd]. rewrite b2z_ltb1'E. reflexivity.
  - replace (flush =? 4) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_x38E regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
Qed.

 
 
 

 
Definition BLKE : deflate_state * Z :=
  match BSg ds flush with
  | finish_done => live_tailg flush (X6g ds flush)
  | block_done => (if cs_avail_out (ds_strm (X6fh ds flush)) =? 0 then set_last_flush (X6fh ds flush) (-1) else X6fh ds flush, Z_OK)
  | _ => (if cs_avail_out (ds_strm (X6g ds flush)) =? 0 then set_last_flush (X6g ds flush) (-1) else X6g ds flush, Z_OK)
  end.

Lemma avail_out_bstE : forall X bs, cs_avail_out (ds_strm (bst_st X bs)) = cs_avail_out (ds_strm X).
Proof. intros X bs. unfold Defl6_5_free.bst_st. destruct bs; try reflexivity; destruct X; reflexivity. Qed.

 
Lemma clear_hash_eqE : forall X hs0, ds_hash_size X = hs0 ->
  clear_hash X = set_slid (set_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0)) (arr_fill (ds_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0.
Proof. intros X hs0 <-. unfold clear_hash, NIL. destruct X; reflexivity. Qed.

Lemma bd_st_eqE : forall X hs0, ds_hash_size (tr_stored_block X None 0 0) = hs0 ->
  bd_st X = Defl6_5b_free.bd_reset (set_slid (set_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))
                                (arr_fill (ds_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0).
Proof. intros X hs0 E. unfold bd_st, Defl6_5b_free.bd_reset. rewrite <- (clear_hash_eqE _ _ E). reflexivity. Qed.

Lemma lookahead_sh2E : forall X a b, ds_lookahead (set_head (set_head X a) b) = ds_lookahead X.
Proof. intros X a b. destruct X; reflexivity. Qed.

 
Lemma bd_stg_1E : forall X, tr_align X = bd_stg 1 X.
Proof. intros X. unfold bd_stg. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma bd_stg_5E : forall X, X = bd_stg 5 X.
Proof. intros X. unfold bd_stg. reflexivity. Qed.
Lemma bd_stg_2E : forall X, tr_stored_block X None 0 0 = bd_stg 2 X.
Proof. intros X. unfold bd_stg. reflexivity. Qed.

Lemma reach_callE : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DIE M0 M X -> X = X4g ds flush -> RefDeflateHdr5.blocks_cond (X4g ds flush) flush = true ->
  HREGSE R -> KEEPE regs0 R -> getr R 11 = zw flush -> rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xe44)) : word) M M0 BLKE.
Proof.
  intros regs0 R M0 M X HS HG4 HDI EX Hbc HRG HK P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (Hblk HG4 Hbc) as (HSF & Hao5 & Hbd).
   
  destruct (call_stratE R M0 M (X4g ds flush) AST AFA ASL AHU ARL HDI HRG P11 (Hlv4 (proj1 (proj1 HG4))) (Hsg4 (proj1 (proj1 HG4))) HSF HR0)
    as (R2 & M2 & Hms2 & HDI2 & B10 & HRG2 & Hfr2).
  assert (HK2 : KEEPE regs0 R2) by keep_via HK Hfr2.
  change (fst (run_compress_func (X4g ds flush) flush)) with (X5g ds flush) in HDI2.
  change (snd (run_compress_func (X4g ds flush) flush)) with (BSg ds flush) in B10.
  unfold BLKE.
  assert (A6 : forall bs, cs_avail_out (ds_strm (bst_st (X5g ds flush) bs)) = cs_avail_out (ds_strm (X5g ds flush))) by (intros bs; apply avail_out_bstE).
  destruct (BSg ds flush) eqn:EBS.
  -  
    destruct (bst_blkE R2 M0 M2 (X5g ds flush) need_more HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5g ds flush) need_more) with (X6g ds flush) in HDI3 by (unfold X6g; rewrite EBS; reflexivity).
    unfold bst_pcE in Hms3. replace (cs_avail_out (ds_strm (X6g ds flush))) with (cs_avail_out (ds_strm (X5g ds flush))) by (unfold X6g; rewrite EBS; symmetry; apply A6).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X5g ds flush))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X5g ds flush)) =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact Hz).
      pose proof (reach_x64E regs0 R3 M0 M3 (X6g ds flush) HDI3 HRG3 HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
    + replace (cs_avail_out (ds_strm (X5g ds flush)) =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact Hz).
      pose proof (reach_x38E regs0 R3 M0 M3 (X6g ds flush) HDI3 (proj1 (proj2 HRG3)) HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
  -  
    destruct (Hbd eq_refl) as ((Hf0 & Hf4) & Hta & Htsb & Hfp6 & Hao6 & H3).
    pose proof Hlive as (Hfl & _).
    assert (PRE : exists R8 M8,
      msteps s6u_segs (mkst R ((waddr! (AddrUS.f_deflate + 0xe44)) : word) M s6u_rom) (mkst R8 ((waddr! (AddrUS.f_deflate + 0xfdc)) : word) M8 s6u_rom)
      /\ DIE M0 M8 (X6fh ds flush) /\ HREGSE R8 /\ KEEPE regs0 R8).
    { destruct (Z.eq_dec flush 1) as [F1|F1]; [|destruct (Z.eq_dec flush 5) as [F5|F5]; [|destruct (Z.eq_dec flush 3) as [F3|F3]]].
      -  
        destruct (Hta F1) as (HBI5 & Hroom5).
        destruct (bd1_blkE R2 M0 M2 (X5g ds flush) HDI2 HRG2 B10 F1) as (R3 & Hms3 & HRG3 & C10 & C1 & Hfr3).
        assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
        destruct (call_taE R3 M0 M2 (X5g ds flush) ((waddr! (AddrUS.f_deflate + 0xf10)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                    HBI5 Hroom5 C10 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEPE regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : HREGSE R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q18). unfold HREGSE. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        destruct (bd1b_blkE R4 M4 HRG4) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
        assert (HK5 : KEEPE regs0 R5) by keep_via HK4 Hfr5.
        assert (EXd : tr_align (X5g ds flush) = X6dh ds flush).
        { rewrite F1. exact (bd_stg_1E (X5g ds 1)). }
        rewrite EXd in HDI4.
        destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                    ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M4 (X6dh ds flush) ((waddr! (AddrUS.f_deflate + 0xfdc)) : word) HDI4 D10 (proj1 (proj2 HRG5)) D1
                    ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp6)) as (R8 & M8 & Hms8 & HDI8 & F2' & F1' & Hfr8).
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                               eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5 | exact Hms8]|].
        split; [exact HDI8|]. split; [hregs_via HRG5 Hfr8 | keep_via HK5 Hfr8].
      -  
        destruct (bd5_blkE R2 M0 M2 (X5g ds flush) HDI2 HRG2 B10 F5) as (R3 & Hms3 & HRG3 & C10 & C1 & Hfr3).
        assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
        assert (EXd : X5g ds flush = X6dh ds flush).
        { rewrite F5. exact (bd_stg_5E (X5g ds 5)). }
        rewrite EXd in HDI2.
        destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                    ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R3 M0 M2 (X6dh ds flush) ((waddr! (AddrUS.f_deflate + 0xfdc)) : word) HDI2 C10 (proj1 (proj2 HRG3)) C1
                    ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp6)) as (R8 & M8 & Hms8 & HDI8 & F2' & F1' & Hfr8).
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms8]|].
        split; [exact HDI8|]. split; [hregs_via HRG3 Hfr8 | keep_via HK3 Hfr8].
      -  
        destruct (Htsb F1 F5) as (HBI5 & Hroom5). pose proof (H3 F3) as Hlk5.
        pose proof HDI2 as (_ & _ & (_ & Ehs5 & _)).
        destruct (bd_aE R2 M0 M2 (X5g ds flush) HDI2 HRG2 B10 F3) as (R3 & Hms3 & HRG3 & C10 & C11 & C12 & C13 & C2 & C1 & Hfr3).
        assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
        destruct (call_tsbE R3 M0 M2 (X5g ds flush) ((waddr! (AddrUS.f_deflate + 0xf64)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                    HBI5 Hroom5 C10 C11 C12 C13 C2 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEPE regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : HREGSE R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q18). unfold HREGSE. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        set (X5' := tr_stored_block (X5g ds flush) None 0 0) in *.
        destruct (bd_bgE R4 M0 M4 X5' HDI4 HRG4 F3) as (R5 & M5 & Hms5 & HDI5 & HRG5 & D10 & D11 & D12 & D2 & D1 & D19 & Hfr5).
        assert (HK5 : KEEPE regs0 R5) by keep_via HK4 Hfr5.
        destruct (call_msgE R5 M0 M5 _ HDI5 D10 D11 D12 D1) as (R6 & M6 & Hms6 & HDI6 & Hcl6 & Hfr6).
        assert (HK6 : KEEPE regs0 R6) by keep_via HK5 Hfr6.
        assert (HRG6 : HREGSE R6).
        { destruct HRG5 as (Q8 & Q2 & Q9 & Q18). unfold HREGSE. rewrite !Hfr6 by reflexivity. repeat split; assumption. }
        set (Xc := set_head (set_head X5' (arr_set (ds_head X5') (hs - 1) 0)) (arr_fill (ds_head (set_head X5' (arr_set (ds_head X5') (hs - 1) 0))) 0 (hs - 1) 0)) in *.
        assert (Hlkc : 0 <= ds_lookahead Xc < 2 ^ 31).
        { subst Xc X5'. rewrite lookahead_sh2E, Defl6_5b_free.tsb0_lookahead. exact Hlk5. }
        destruct (bd_cE R6 M0 M6 Xc HDI6 HRG6 Hlkc ltac:(rewrite (Hfr6 19%bv eq_refl); exact D19)) as (R7 & M7 & Hms7 & HDI7 & HRG7 & E10 & E1 & Hfr7).
        assert (HK7 : KEEPE regs0 R7) by keep_via HK6 Hfr7.
        assert (EXd : Defl6_5b_free.bd_reset (set_slid Xc 0) = X6dh ds flush).
        { unfold X6dh, bd_stg. rewrite (proj2 (Z.eqb_neq flush 1) F1), (proj2 (Z.eqb_neq flush 5) F5), (proj2 (Z.eqb_eq flush 3) F3).
          subst Xc X5'. symmetry. apply bd_st_eqE.
          rewrite Defl6_5b_free.tsb0_hash_size. congruence. }
        rewrite EXd in HDI7.
        destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                    ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R7 M0 M7 (X6dh ds flush) ((waddr! (AddrUS.f_deflate + 0xfdc)) : word) HDI7 E10 (proj1 (proj2 HRG7)) E1
                    ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp6)) as (R8 & M8 & Hms8 & HDI8 & F2' & F1' & Hfr8).
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|];
                               eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7 | exact Hms8]|].
        split; [exact HDI8|]. split; [hregs_via HRG7 Hfr8 | keep_via HK7 Hfr8].
      -  
        assert (F2 : flush = 2) by lia.
        destruct (Htsb F1 F5) as (HBI5 & Hroom5).
        destruct (bd2_blkE R2 M0 M2 (X5g ds flush) HDI2 HRG2 B10 F2) as (R3 & Hms3 & HRG3 & C10 & C11 & C12 & C13 & C2 & C1 & Hfr3).
        assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
        destruct (call_tsbE R3 M0 M2 (X5g ds flush) ((waddr! (AddrUS.f_deflate + 0xf64)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                    HBI5 Hroom5 C10 C11 C12 C13 C2 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEPE regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : HREGSE R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q18). unfold HREGSE. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        destruct (bd2b_blkE R4 M4 HRG4 F2) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
        assert (HK5 : KEEPE regs0 R5) by keep_via HK4 Hfr5.
        assert (EXd : tr_stored_block (X5g ds flush) None 0 0 = X6dh ds flush).
        { rewrite F2. exact (bd_stg_2E (X5g ds 2)). }
        rewrite EXd in HDI4.
        destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                    ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R5 M0 M4 (X6dh ds flush) ((waddr! (AddrUS.f_deflate + 0xfdc)) : word) HDI4 D10 (proj1 (proj2 HRG5)) D1
                    ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp6)) as (R8 & M8 & Hms8 & HDI8 & F2' & F1' & Hfr8).
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                               eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5 | exact Hms8]|].
        split; [exact HDI8|]. split; [hregs_via HRG5 Hfr8 | keep_via HK5 Hfr8]. }
    destruct PRE as (R8 & M8 & Hms18 & HDI8 & HRG8 & HK8).
    change (flush_pending (X6dh ds flush)) with (X6fh ds flush) in HDI8.
    destruct (Z.eq_dec (cs_avail_out (ds_strm (X6fh ds flush))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X6fh ds flush)) =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hz). cbv iota.
      destruct (bd_d0E R8 M0 M8 (X6fh ds flush) HDI8 HRG8 Hz) as (R9 & Hms9 & HRG9 & G10 & G11 & G12 & G2 & Hfr9).
      assert (HK9 : KEEPE regs0 R9) by keep_via HK8 Hfr9.
      destruct (x68_blkE R9 M0 M8 (X6fh ds flush) HDI8 HRG9 G12) as (R10 & M10 & Hms10 & HDI10 & H2 & H12 & Hfr10).
      exists R10, M10. split; [eapply msteps_trans; [exact Hms18 | eapply msteps_trans; [exact Hms9 | exact Hms10]]|].
      split; [exact HDI10|]. split; [keep_via HK9 Hfr10|]. split; [exact H12 | exact H2].
    + replace (cs_avail_out (ds_strm (X6fh ds flush)) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hz). cbv iota.
      destruct (bd_d1E R8 M0 M8 (X6fh ds flush) HDI8 HRG8 Hao6 Hz) as (R9 & Hms9 & HRG9 & G10 & G11 & G12 & G2 & Hfr9).
      assert (HK9 : KEEPE regs0 R9) by keep_via HK8 Hfr9.
      destruct (bd_e8E R9 M8 G2 G11 Hfl Hf4) as (R10 & Hms10 & H2 & Hfr10).
      assert (HK10 : KEEPE regs0 R10) by keep_via HK9 Hfr10.
      pose proof (reach_x38E regs0 R10 M0 M8 (X6fh ds flush) HDI8 H2 HK10).
      pose proof (msteps_trans _ _ _ _ Hms18 (msteps_trans _ _ _ _ Hms9 Hms10)) as Hms1_10. reach_step Hms1_10.
  -  
    destruct (bst_blkE R2 M0 M2 (X5g ds flush) finish_started HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5g ds flush) finish_started) with (X6g ds flush) in HDI3 by (unfold X6g; rewrite EBS; reflexivity).
    unfold bst_pcE in Hms3. replace (cs_avail_out (ds_strm (X6g ds flush))) with (cs_avail_out (ds_strm (X5g ds flush))) by (unfold X6g; rewrite EBS; symmetry; apply A6).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X5g ds flush))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X5g ds flush)) =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact Hz).
      pose proof (reach_x64E regs0 R3 M0 M3 (X6g ds flush) HDI3 HRG3 HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
    + replace (cs_avail_out (ds_strm (X5g ds flush)) =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact Hz).
      pose proof (reach_x38E regs0 R3 M0 M3 (X6g ds flush) HDI3 (proj1 (proj2 HRG3)) HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
  -  
    destruct (bst_blkE R2 M0 M2 (X5g ds flush) finish_done HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5g ds flush) finish_done) with (X6g ds flush) in HDI3 by (unfold X6g; rewrite EBS; reflexivity).
    unfold bst_pcE in Hms3.
    destruct (Bfd eq_refl) as (C11 & C10).
    assert (E7 : X6g ds flush = X7g ds flush) by (unfold X7g; rewrite Hbc; cbv beta iota; reflexivity).
    pose proof (reach_trailerE regs0 R3 M0 M3 (X6g ds flush) HS0 (conj HG4 (or_intror (conj Hbc EBS))) HDI3 E7 HRG3 HK3 C10 C11).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
Qed.

 
 
 

 
Definition AFTER4E : deflate_state * Z :=
  if RefDeflateHdr5.blocks_cond (X4g ds flush) flush then BLKE
  else if flush =? 0 then (X4g ds flush, Z_OK) else live_tailg flush (X4g ds flush).

Lemma reach_b84E : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DIE M0 M X -> X = X4g ds flush -> cs_avail_in (ds_strm (X4g ds flush)) = 0 ->
  HREGSE R -> KEEPE regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xe3c)) : word) M M0 AFTER4E.
Proof.
  intros regs0 R M0 M X HS HG4 HDI EX Hai0 HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  destruct (b84_blkE R M0 M (X4g ds flush) HDI HRG P11 (Hlk4 (proj1 (proj1 HG4))) (Hst4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
  unfold AFTER4E. rewrite (Defl6_5_free.blocks_cond_eq flush (X4g ds flush)), Hai0. cbn [Z.eqb negb orb].
  unfold b84_pcE in Hms1.
  destruct (Defl6_5_free.bc64_cond flush (X4g ds flush)) eqn:Ebc.
  - pose proof (reach_callE regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl ltac:(rewrite Defl6_5_free.blocks_cond_eq, Hai0; exact Ebc) HRG1 HK1 A11 HR0).
    reach_step Hms1.
  - destruct (Z.eqb_spec flush 0) as [Ef|Ef].
    + pose proof (reach_x38E regs0 R1 M0 M (X4g ds flush) HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + assert (E7 : X4g ds flush = X7g ds flush) by (unfold X7g; rewrite Defl6_5_free.blocks_cond_eq, Hai0, Ebc; cbn [Z.eqb negb orb]; reflexivity).
      assert (Hbcf : RefDeflateHdr5.blocks_cond (X4g ds flush) flush = false) by (rewrite Defl6_5_free.blocks_cond_eq, Hai0, Ebc; reflexivity).
      pose proof (reach_trailerE regs0 R1 M0 M (X4g ds flush) HS0 (conj HG4 (or_introl (conj Hbcf Ef))) HDI E7 HRG1 HK1 A10 A11). reach_step Hms1.
Qed.

Lemma reach_bc74E : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DIE M0 M X -> X = X4g ds flush ->
  HREGSE R -> KEEPE regs0 R -> rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0xe2c)) : word) M M0 AFTER4E.
Proof.
  intros regs0 R M0 M X HS HG4 HDI EX HRG HK HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (bc74_blkE R M0 M (X4g ds flush) HDI HRG (Hai4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm (X4g ds flush))) 0) as [Hz|Hz].
  - replace (cs_avail_in (ds_strm (X4g ds flush)) =? 0) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact Hz).
    pose proof (reach_b84E regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hz HRG1 HK1 A10 A11 HR0). reach_step Hms1.
  - replace (cs_avail_in (ds_strm (X4g ds flush)) =? 0) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact Hz).
    assert (Hbc : RefDeflateHdr5.blocks_cond (X4g ds flush) flush = true) by (rewrite Defl6_5_free.blocks_cond_eq; rewrite (proj2 (Z.eqb_neq _ _) Hz); reflexivity).
    unfold AFTER4E. rewrite Hbc.
    pose proof (reach_callE regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hbc HRG1 HK1 A11 HR0). reach_step Hms1.
Qed.

 
 
 

Definition AFTER3E : deflate_state * Z :=
  if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending (X4hg ds flush) =? 0) then (set_last_flush (X4hg ds flush) (-1), Z_OK)
  else if (ds_status ds =? 57) && negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK)
  else AFTER4E.



Lemma d57_frontE : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DIE M0 M (X3 ds flush) ->
  HREGSE R -> KEEPE regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm ->
  exists R6 M6,
    msteps s6u_segs (mkst R ((waddr! (AddrUS.f_deflate + 0x150)) : word) M s6u_rom) (mkst R6 ((waddr! AddrUS.f_flush_pending) : word) M6 s6u_rom)
    /\ DIE M0 M6 (gzip_s3_spec (X3 ds flush)) /\ HREGSE R6 /\ getr R6 10 = zw strm
    /\ getr R6 1 = ((waddr! (AddrUS.f_deflate + 0x83c)) : word) /\ KEEPE regs0 R6.
Proof.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite E57 in P13.
  destruct (proj2 H42 E57) as (Hw2 & Hgz).
   
  pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & K3lv & K3sg & K3gz & _ & _).
  assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (d57_blkE R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
  destruct (gz_blk_wE R1 M0 M (X3 ds flush) HDI HRG1 A13 A10
              ltac:(rewrite K3gz; exact Hgz) ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3sg; exact Hsg)
              ltac:(rewrite P3; lia) ltac:(rewrite P3; lia))
    as (R6 & M6 & Hms2 & HDI6 & HRG6 & E10 & E1 & Hfr6).
  assert (HK6 : KEEPE regs0 R6) by keep_via HK1 Hfr6.
  exists R6, M6. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|].
  split; [exact HDI6|]. split; [exact HRG6|]. split; [exact E10|]. split; [exact E1 | exact HK6].
Qed.

Lemma d57_b1E : forall regs0 R6 M0 M6,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DIE M0 M6 (gzip_s3_spec (X3 ds flush)) -> HREGSE R6 -> getr R6 10 = zw strm ->
  getr R6 1 = ((waddr! (AddrUS.f_deflate + 0x83c)) : word) -> KEEPE regs0 R6 ->
  exists R8 M7,
    msteps s6u_segs (mkst R6 ((waddr! AddrUS.f_flush_pending) : word) M6 s6u_rom) (mkst R8 (Defl6w_4E.pend3_pcE (X4zg ds flush)) M7 s6u_rom)
    /\ DIE M0 M7 (X4zg ds flush) /\ HREGSE R8 /\ KEEPE regs0 R8.
Proof.
  intros regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
              ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R6 M0 M6 (gzip_s3_spec (X3 ds flush)) ((waddr! (AddrUS.f_deflate + 0x83c)) : word) HDI6 E10 (proj1 (proj2 HRG6)) E1
              ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp)) as (R7 & M7 & Hms7 & HDI7 & F2 & F1 & Hfr7).
  assert (HRG7 : HREGSE R7) by hregs_via HRG6 Hfr7.
  assert (HK7 : KEEPE regs0 R7) by keep_via HK6 Hfr7.
  change (flush_pending (gzip_s3_spec (X3 ds flush))) with (X4zg ds flush) in HDI7.
  destruct (fpret3_blkE R7 M0 M7 (X4zg ds flush) HDI7 HRG7 Hp4 Hs4) as (R8 & Hms8 & HRG8 & Hfr8).
  assert (HK8 : KEEPE regs0 R8) by keep_via HK7 Hfr8.
  exists R8, M7. split; [exact (msteps_trans _ _ _ _ Hms7 Hms8)|]. split; [exact HDI7|]. split; [exact HRG8 | exact HK8].
Qed.

Lemma d57_b2E : forall regs0 R8 M0 M7,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DIE M0 M7 (X4zg ds flush) -> HREGSE R8 -> KEEPE regs0 R8 ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R8 (Defl6w_4E.pend3_pcE (X4zg ds flush)) M7 M0
    (if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4E).
Proof.
  intros regs0 R8 M0 M7 HS0 HG3 E57 HDI7 HRG8 HK8 HR0.
  unfold Defl6w_4E.pend3_pcE.
  destruct (Z.eqb_spec (ds_pending (X4zg ds flush)) 0) as [Hq|Hq]; cbn [negb].
  - assert (E4 : X4zg ds flush = X4g ds flush)
      by (unfold X4g; rewrite E57, (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E57 in E; discriminate E] | intros _; exact Hq]).
    exact (reach_bc74E regs0 R8 M0 M7 (X4zg ds flush) HS0 HG4 HDI7 E4 HRG8 HK8 HR0).
  - exact (reach_x64E regs0 R8 M0 M7 (X4zg ds flush) HDI7 HRG8 HK8).
Qed.

Lemma d57_afterE : ds_status ds = 57 ->
  AFTER3E = if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4E.
Proof.
  intros E57. unfold AFTER3E. rewrite E57.
  rewrite (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl, !Bool.andb_false_l, Bool.andb_true_l. cbv iota. reflexivity.
Qed.

Lemma reach_d57E : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DIE M0 M (X3 ds flush) ->
  HREGSE R -> KEEPE regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x150)) : word) M M0 AFTER3E.
Proof.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10 P11 HR0.
  rewrite (d57_afterE E57).
  destruct (d57_frontE regs0 R M0 M HS HG3 E57 HDI HRG HK P13 P10) as (R6 & M6 & Hms6 & HDI6 & HRG6 & E10 & E1 & HK6).
  destruct (d57_b1E regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6) as (R8 & M7 & Hms8 & HDI7 & HRG8 & HK8).
  pose proof (d57_b2E regs0 R8 M0 M7 HS HG3 E57 HDI7 HRG8 HK8 HR0) as H.
  pose proof (msteps_trans _ _ _ _ Hms6 Hms8) as Hms. reach_step Hms.
Qed.

Lemma reach_dispatchE : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G3 ds flush ->
  DIE M0 M X -> X = X3 ds flush ->
  HREGSE R -> KEEPE regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x150)) : word) M M0 AFTER3E.
Proof.
  intros regs0 R M0 M X HS HG3 HDI EX HRG HK P13 P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  destruct Hstat as [Hstat|E57]; [| exact (reach_d57E regs0 R M0 M HS0 HG3 E57 HDI HRG HK P13 P10 P11 HR0)].
  unfold AFTER3E.
  destruct Hstat as [E42|[E113|E666]]; rewrite E42 || rewrite E113 || rewrite E666;
    rewrite ?E42, ?E113, ?E666 in P13; cbn [Z.eqb Pos.eqb andb].
  -  
    destruct (proj1 H42 E42) as (Hw01 & Hss).
     
    pose proof (X3_keeps ds flush) as (_ & K3w & K3ss & K3wb & K3lv & K3sg & _ & K3ad & _).
    assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
    destruct (Z.eqb_spec (ds_wrap ds) 0) as [W0|W0]; cbn [negb andb].
    {  
      destruct (d42_blkE R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
      assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
      destruct (w0_blkE R1 M0 M (X3 ds flush) HDI HRG1 ltac:(rewrite K3w; exact W0)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hfr2).
      assert (HK2 : KEEPE regs0 R2) by keep_via HK1 Hfr2.
      assert (E4 : set_status (X3 ds flush) 113 = X4g ds flush) by (unfold X4g; rewrite E42, W0; reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ Hc; exfalso; exact (Hc W0)] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bc74E regs0 R2 M0 M2 (set_status (X3 ds flush) 113) HS0 HG4 HDI2 E4 HRG2 HK2 HR0).
      pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12. }
    assert (Hw1 : ds_wrap ds = 1) by (destruct Hw01 as [E|E]; [contradiction | exact E]).
    destruct (proj1 Hh HG3 E42 W0) as (Hpbl & Hfp & Hp4 & Hs4).
    destruct (d42_blkE R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
     
    destruct (hdr_blk_wE R1 M0 M (X3 ds flush) HDI HRG1
                ltac:(rewrite K3w; exact Hw1) ltac:(rewrite K3wb; exact Hwb) ltac:(rewrite K3sg; exact Hsg)
                ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3ss; exact Hss) ltac:(rewrite P3; lia)
                ltac:(pose proof (pending_le_tfb (hdr_stg (X3 ds flush))); destruct Hfp as (_ & Hfp1 & _); lia)
                ltac:(rewrite K3ad; exact Had))
      as (R6 & M6 & Hms2 & HDI6 & HRG6 & E10 & E1 & Hfr6).
    assert (HK6 : KEEPE regs0 R6) by keep_via HK1 Hfr6.
    destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R6 M0 M6 (hdr_stg (X3 ds flush)) ((waddr! (AddrUS.f_deflate + 0x250)) : word) HDI6 E10 (proj1 (proj2 HRG6)) E1
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp)) as (R7 & M7 & Hms7 & HDI7 & F2 & F1 & Hfr7).
    assert (HRG7 : HREGSE R7) by hregs_via HRG6 Hfr7.
    assert (HK7 : KEEPE regs0 R7) by keep_via HK6 Hfr7.
    change (flush_pending (hdr_stg (X3 ds flush))) with (X4hg ds flush) in HDI7.
    destruct (fpret2_blkE R7 M0 M7 (X4hg ds flush) HDI7 HRG7 Hp4 Hs4) as (R8 & Hms8 & HRG8 & G8 & Hfr8).
    assert (HK8 : KEEPE regs0 R8) by keep_via HK7 Hfr8.
    unfold pend_pc in Hms8.
    pose proof (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms7 Hms8))) as Hms18.
    destruct (Z.eqb_spec (ds_pending (X4hg ds flush)) 0) as [Hq|Hq]; cbn [negb].
    + destruct (G8 Hq) as (G10 & G13).
      destruct (g_blkE R8 M7 HRG8 G13) as (R9 & Hms9 & HRG9 & Hfr9).
      assert (HK9 : KEEPE regs0 R9) by keep_via HK8 Hfr9.
      assert (E4 : X4hg ds flush = X4g ds flush)
        by (unfold X4g; rewrite E42; cbn [Z.eqb Pos.eqb]; rewrite (proj2 (Z.eqb_neq _ _) W0); reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ _; exact Hq] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bc74E regs0 R9 M0 M7 (X4hg ds flush) HS0 HG4 HDI7 E4 HRG9 HK9 HR0).
      pose proof (msteps_trans _ _ _ _ Hms18 Hms9) as Hms19. reach_step Hms19.
    + pose proof (reach_x64E regs0 R8 M0 M7 (X4hg ds flush) HDI7 HRG8 HK8). reach_step Hms18.
  -  
    destruct (d113_blkE R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A11 & A13 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1.
    destruct (g_blkE R1 M HRG1 A13) as (R2 & Hms2 & HRG2 & Hfr2).
    assert (HK2 : KEEPE regs0 R2) by keep_via HK1 Hfr2.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E113; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E113 in E; discriminate E] | intros E; rewrite E113 in E; discriminate E]).
    pose proof (reach_bc74E regs0 R2 M0 M (X3 ds flush) HS0 HG4 HDI E4 HRG2 HK2 HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  -  
    destruct (d666_blkE R M0 M (X3 ds flush) HDI HRG P13 P10 (Hai3 E666)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & Hfr1).
    assert (HK1 : KEEPE regs0 R1) by keep_via HK Hfr1. rewrite P11 in A11.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E666; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E666 in E; discriminate E] | intros E; rewrite E666 in E; discriminate E]).
    pose proof (reach_b84E regs0 R1 M0 M (X3 ds flush) HS0 HG4 HDI E4 ltac:(rewrite <- E4; exact (Hai3 E666)) HRG1 HK1 A10 A11 HR0). reach_step Hms1.
Qed.

 
 
 

 
Definition FRONTE : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds flush)) =? 0) then (set_last_flush (X2 ds flush) (-1), Z_OK)
  else if rank_err ds flush then err_return (X1 ds flush) Z_BUF_ERROR
  else AFTER3E.

Lemma live_core_frontE : live_coreh ds flush = FRONTE.
Proof. reflexivity. Qed.

Lemma reach_frontE : forall regs0 R M1,
  dsafe6uhm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error) ->
  DIE M1 M1 ds -> rom_clear M1 AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEPE regs0 R -> REACHE regs0 R ((waddr! (AddrUS.f_deflate + 0x84)) : word) M1 M1 FRONTE.
Proof.
  intros regs0 R M1 [HS Hlf] HMSG' HDI HR1 P8 P2 P10 P11 P13 HK. pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  clear Hh Hai4 Hlk4 Hst4 Hlv4 Hsg4 Hai3 Hw3 Hw3' Hblk Htl.
  pose proof Hlive as (Hf & Hstat & Hao & Hai & Hf666 & H666 & H42 & _ & _ & _ & _ & Hpd & Hni & _). clear Hlive.
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31) by (destruct Hstat as [[E|[E|E]]|E]; rewrite E; lia).
  destruct (prob_blkhE R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf
              ltac:(intros En4 E666; exact (En4 (Hf666 E666))) Hst31 Hai Hao ltac:(lia) ltac:(exact (dfh_IE _ _ _ _ _ _ _ _ _ HF)) ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A13 & A10 & A11 & A14 & A12 & A1 & Hfr2).
  assert (HK2 : KEEPE regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  unfold prob_pcE in Hms2.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  - destruct (rank_err ds flush) eqn:Hrk.
    {  
      pose proof Hrk as Hrk0.
      unfold rank_err in Hrk. rewrite (proj2 (Z.eqb_eq _ _) Hq0) in Hrk. cbn [andb] in Hrk.
      apply andb_prop in Hrk as [Hrk Hf4b]. apply andb_prop in Hrk as [Ha0b Hrkb].
      apply Z.eqb_eq in Ha0b. apply Z.leb_le in Hrkb. apply negb_true_iff in Hf4b. apply Z.eqb_neq in Hf4b.
      assert (HR2 : rom_clear M2 AddrUS.img_lo AddrUS.a___init_ssp_1) by (apply (img_DIE M1 M2 (X1 ds flush) _ _ HDI2 HR1); lia).
      rewrite Ha0b in A14.
      destruct (rerr_blkE R2 M1 M2 (X1 ds flush) HDI2 HRG2 A14 A12 A11 Hf Hf4b Hlf Hrkb HR2 (HMSG' eq_refl))
        as (R3 & M3 & Hms3 & HDI3 & HRG3 & B12 & Hfr3).
      assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
      replace FRONTE with (err_return (X1 ds flush) Z_BUF_ERROR)
        by (unfold FRONTE; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk0; cbn [negb andb]; reflexivity).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      unfold err_return. cbn [fst snd].
      split; [exact HDI3|]. split; [exact HK3|]. split; [exact B12 | exact (proj1 (proj2 HRG3))]. }
    assert (HRK : cs_avail_in (ds_strm ds) = 0 -> flush <> 4 -> RANK (ds_last_flush ds) < RANK flush).
    { intros Ha0 Hf4. unfold rank_err in Hrk.
      rewrite (proj2 (Z.eqb_eq _ _) Hq0), (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_neq _ _) Hf4) in Hrk.
      cbn [andb negb] in Hrk. rewrite andb_true_r in Hrk. apply Z.leb_gt in Hrk. exact Hrk. }
    destruct (pend0h_blkE R2 M2 ds HRG2 A14 A12 A11 Hf Hai Hlf HRK) as (R3 & Hms3 & HRG3 & B10 & B11 & B13 & Hfr3).
    assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3. rewrite A10 in B10. rewrite A11 in B11. rewrite A13 in B13.
    assert (EX3 : X1 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hq0); reflexivity).
    assert (HG3 : G3 ds flush) by (intros P; exfalso; exact (P Hq0)).
    pose proof (reach_dispatchE regs0 R3 M1 M2 (X1 ds flush) HS0 HG3 HDI2 EX3 HRG3 HK3 B13 B10 B11 HR1) as H.
    replace FRONTE with AFTER3E by (unfold FRONTE; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk; cbn [negb andb]; reflexivity).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms. reach_step Hms.
  -  
    destruct (Hf2 Hq0) as (Hfp & Hav2 & Hst2 & Est2 & Eai2).
    destruct (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH ltac:(unfold DEFL_K6u, DEFL_FR6u; lia)
                ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS R2 M1 M2 (X1 ds flush) ((waddr! (AddrUS.f_deflate + 0x110)) : word) HDI2 A10 (proj1 (proj2 HRG2)) (A1 Hq0)
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_of6E _ Hfp)) as (R3 & M3 & Hms3 & HDI3 & C2 & C1 & Hfr3).
    assert (HRG3 : HREGSE R3) by hregs_via HRG2 Hfr3.
    assert (HK3 : KEEPE regs0 R3) by keep_via HK2 Hfr3.
    change (flush_pending (X1 ds flush)) with (X2 ds flush) in HDI3.
    destruct (fpret_blkE R3 M1 M3 (X2 ds flush) HDI3 HRG3 ltac:(lia) Hst2) as (R4 & Hms4 & HRG4 & D4 & Hfr4).
    assert (HK4 : KEEPE regs0 R4) by keep_via HK3 Hfr4.
    unfold Defl6_2_free.avail_pc in Hms4.
    pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 Hms4)) as Hms.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X2 ds flush))) 0) as [Hz|Hnz].
    + pose proof (reach_x64E regs0 R4 M1 M3 (X2 ds flush) HDI3 HRG4 HK4) as H.
      replace FRONTE with (set_last_flush (X2 ds flush) (-1), Z_OK)
        by (unfold FRONTE; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
      reach_step Hms.
    + destruct (D4 Hnz) as (D10 & D11 & D13). rewrite Est2 in D13.
      assert (EX3 : X2 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_neq _ _) Hq0); reflexivity).
      assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
      pose proof (reach_dispatchE regs0 R4 M1 M3 (X2 ds flush) HS0 HG3 HDI3 EX3 HRG4 HK4 D13 D10 D11 HR1) as H.
      replace FRONTE with AFTER3E
        by (unfold FRONTE, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
      reach_step Hms.
Qed.

 
 
 

 
Lemma DI_finE : forall m1 m X, DIE m1 m X -> agree_out [(sp - 64, 64)] mem m1 ->
  ZR6u m S p zp X /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DEFL_K6u. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6uE.GDoE, ZRFo, DEFL_K6u, DEFL_FR6u, ds6u_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq'E : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq'E r k z H eq_refl); clear H end.

Lemma reg_frame_finE : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false -> getr R4 r = getr R3 r) ->
  KEEPE regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.


Proof.
  intros R4 R3 regs H2 Hrest Hfr (K3 & K4 & K23 & K24 & K25 & K26 & K27 & K22) r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  destruct (bv_eqb r 10) eqn:E10.
  { exfalso. assert (Er : r = 10%bv) by (apply bv_eq; unfold bv_eqb in E10; apply Z.eqb_eq in E10; exact E10). subst r. discriminate Hr. }
  assert (E3 : reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2, E10. apply Bool.orb_false_elim in E1 as [E1a E1b]. rewrite E1a. cbn [orb]. exact E1b. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 22) eqn:E22.
  { assert (Er : r = 22%bv) by (apply bv_eq; unfold bv_eqb in E22; apply Z.eqb_eq in E22; exact E22). subst r. exact K22. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  destruct (bv_eqb r 23) eqn:E23.
  { assert (Er : r = 23%bv) by (apply bv_eq; unfold bv_eqb in E23; apply Z.eqb_eq in E23; exact E23). subst r. exact K23. }
  destruct (bv_eqb r 24) eqn:E24.
  { assert (Er : r = 24%bv) by (apply bv_eq; unfold bv_eqb in E24; apply Z.eqb_eq in E24; exact E24). subst r. exact K24. }
  destruct (bv_eqb r 25) eqn:E25.
  { assert (Er : r = 25%bv) by (apply bv_eq; unfold bv_eqb in E25; apply Z.eqb_eq in E25; exact E25). subst r. exact K25. }
  destruct (bv_eqb r 26) eqn:E26.
  { assert (Er : r = 26%bv) by (apply bv_eq; unfold bv_eqb in E26; apply Z.eqb_eq in E26; exact E26). subst r. exact K26. }
  destruct (bv_eqb r 27) eqn:E27.
  { assert (Er : r = 27%bv) by (apply bv_eq; unfold bv_eqb in E27; apply Z.eqb_eq in E27; exact E27). subst r. exact K27. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

 
 
 

Theorem deflate_runE : forall regs,
  dsafe6uhm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_core ds flush))
    /\ getr R 10 = zw (snd (deflate_core ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
    /\ rod6u m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs HSU HMSG' P10 P11 P2 P1. pose proof HSU as [HS Hlf].
  rewrite (core_liveh SSAFE ds flush HS), live_core_frontE.
  pose proof HS as (Hlive & _). pose proof Hlive as (_ & Hstat & _).
  assert (PRO : exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DIE M M ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_E8ME.FXG.Walk.FRME M regs /\ rom_clear M AddrUS.img_lo AddrUS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M).
  { destruct Hstat as [Hst|E57]; [exact (pro_aE regs Hst P10 P11 P2 P1) | exact (pro_a57E regs E57 P10 P11 P2 P1)]. }
  destruct PRO as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEPE regs R1) by (unfold KEEPE; repeat split; apply Hfr1; reflexivity).
  destruct (reach_frontE regs R1 M1 HSU HMSG' HDI1 HR1 A8 A2 A10 A11 A13 HK1) as (R' & M' & Hms & HDI' & HK' & B12 & B2).
  revert HDI' B12. generalize FRONTE. intros [X code] HDI' B12. cbn [fst snd] in HDI', B12 |- *.
  destruct (epi_blkE R' regs M1 M' X HDI' (FRM_keepE M1 M' X regs HDI' HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_finE M1 M' X HDI' Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_finE R9 R' regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK']|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.

 
 
 



Theorem deflate_run6u_okhE :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS ->
    lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS ->
    lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS ->
    lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS ->
    lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    deflate_run6uE ROM (fun ds f => DWF ds /\ dsafe6uh (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6uE.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  destruct (deflate_runE ROM mem S p zp ds flush ra sp
              {| dfh_KE := {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hfl; dsh_wfE := HWF; dsh_romE := HROM;
                            dsh_romlE := HRL; dsh_KE := HK6 |};
                 dfh_PE := HP; dfh_IE := HI; dfh_imgE := HROMC |}
              MEMCPY TFBITS ADLN STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs
              (conj (proj1 HSAFE) (proj1 (proj2 HSAFE)))
              ltac:(intros E; rewrite (proj2 (proj2 HSAFE)) in E; discriminate E) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6U_DEFLATE. replace (zw AddrUS.f_deflate) with ((waddr! AddrUS.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.



Definition deflate_run6umE (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6uE DEFL_K6u mem S sp p zp ds -> rom_clear mem AddrUS.img_lo AddrUS.a___init_ssp_1 -> DPTRS6u S p zp ->
    cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6u mem S p zp ds -> ROM mem -> SAFE ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_DEFLATE) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (deflate_core ds flush))
      /\ getr R 10 = zw (snd (deflate_core ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
      /\ rod6u m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core ds flush))
      /\ getr R 1 = ra.

 
Theorem deflate_run6u_okhmE :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6uE ROM AddrUS.f_deflate_stored deflate_stored STS ->
    lz_arm6uE ROM AddrUS.f_deflate_fast deflate_fast FAS ->
    lz_arm6uE ROM AddrUS.f_deflate_slow deflate_slow SLS ->
    lz_arm6uE ROM AddrUS.f_deflate_huff deflate_huff HUS ->
    lz_arm6uE ROM AddrUS.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    deflate_run6umE ROM (fun ds f => DWF ds /\ dsafe6uhm (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6umE.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI HMSG Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  destruct (deflate_runE ROM mem S p zp ds flush ra sp
              {| dfh_KE := {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hfl; dsh_wfE := HWF; dsh_romE := HROM;
                            dsh_romlE := HRL; dsh_KE := HK6 |};
                 dfh_PE := HP; dfh_IE := HI; dfh_imgE := HROMC |}
              MEMCPY TFBITS ADLN STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs HSAFE (fun _ => HMSG) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6U_DEFLATE. replace (zw AddrUS.f_deflate) with ((waddr! AddrUS.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.
End FXG.
