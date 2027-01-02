(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_3 to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_4b Crc6u Defl6w_4 Defl6x_1 Defl6x_2 FlushPend6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4 ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

 
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.
 
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

 
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
 
Local Abbreviation DI_scratch := (Defl6u_3.DI_scratch ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blk := (Defl6u_3.init_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_3.hdr_st_eq.
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
 
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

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

 
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

 
Local Ltac open_di HDI :=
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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

 
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

 
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

 
Local Ltac reg1 HR Hfr :=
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

 
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

 
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

 
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

 
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

 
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

 
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

 
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.
 
Definition dfCx3 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0x944)); (addr! (AddrUS.f_deflate + 0x9e8)); (addr! (AddrUS.f_deflate + 0xa9c));
       (addr! (AddrUS.f_deflate + 0xf1c)); AddrUS.f_crc32; AddrUS.f_crc32_z; AddrUS.f_flush_pending; AddrUS.f_memcpy] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx3 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.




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
    let res := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.run segs C fuel true dirs rds ss0 []) in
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
 
Local Ltac ob_tail :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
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
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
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


Local Ltac ob_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_one := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_pre := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_one :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac ob_fb_pre := cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_fb_one :=
  (try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.


Local Ltac ob_sc_left := symex_cbn.
Local Ltac ob_sok_left :=
  try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_fb_left := idtac.    Local Ltac ob_vb_pre := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end. Local Ltac ob_vb_one := (try exact I; symex_auto); ob_tail.


Local Ltac runx_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCx3 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

Local Abbreviation gzx_cell_m := (Defl6x_1.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1.gzx_apart S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_pending := (DeflKit6u.DI_st_pending ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH).
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH
                                 ltac:(unfold DEFL_K6u, DEFL_FR6u; lia) ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS).
Local Abbreviation SI := (Defl6x_2.SI ds).
Local Abbreviation call_crc_pbo := (Defl6x_2.call_crc_pbo ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fp_pre_HI := (Defl6x_2.fp_pre_HI ds).
Local Abbreviation SI_adler := (Defl6x_2.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2.SI_s ds).

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

 

 
Definition ex_trip (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state :=
  let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Fixpoint extra_loopm (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg lft : Z)
  : (deflate_state * Z * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg, lft)
  | Datatypes.S f =>
      if ds_pending_buf_size s <? ds_pending s + lft then
        let x := flush_pending (ex_trip gzh s beg) in
        if negb (ds_pending x =? 0) then inr x
        else extra_loopm f gzh x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
      else inl (s, beg, lft)
  end.

Lemma extra_loopm_eq : forall n gzh s beg lft,
  extra_loop n gzh s beg lft
  = match extra_loopm n gzh s beg lft with inl t => inl t | inr x => inr (set_last_flush x (-1)) end.
Proof.
  induction n as [|n IH]; intros gzh s beg lft; [reflexivity|].
  cbn [extra_loop extra_loopm]. unfold ex_trip.
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [|reflexivity]. cbv zeta.
  match goal with |- context [if negb ?c then _ else _] => destruct (negb c) end; [reflexivity | apply IH].
Qed.

Definition gzx_extra (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_extra h with
  | None => (set_status X NAME_STATE, false)
  | Some _ =>
      let lft := wrap32 (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) in
      match extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat lft))) h X (ds_pending X) lft with
      | inl (s1, beg1, lft1) =>
          let s1 := copy_extra h s1 lft1 in
          let s1 := set_pending s1 (ds_pending s1 + lft1) in
          (set_status (set_gzindex (hcrc_update h s1 beg1) 0) NAME_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_extra_eq : forall h X, ds_status X = EXTRA_STATE ->
  deflate_extra_state h X = let '(st, b) := gzx_extra h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_extra_state, gzx_extra. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_extra h) as [l|]; [|reflexivity]. cbv zeta. rewrite extra_loopm_eq.
  destruct (extra_loopm _ h X _ _) as [[[s1 beg1] lft1]|x]; reflexivity.
Qed.

 

Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap32 x = x.
Proof. intros x Hx. rewrite wrap32_mod. apply Z.mod_small. exact Hx. Qed.

Lemma land65535 : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof. intros x. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

Lemma cell_low2of4 : forall segs m a v, cell segs m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 -> cell segs m a 2 v.
Proof.
  intros segs m a v H Ha Ha4. unfold cell in *.
  pose proof (rdn_firstn segs m 4 (zw a) _ 2 H ltac:(lia)) as H2. exact H2.
Qed.

 
Lemma gz_extra_cells : forall m1 m X G E N C h l,
  DI m1 m X -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  cells s6u_segs m E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len h) 65535 < 2 ^ 64.
Proof.
  intros m1 m X G E N C h l HDI GC GA EX.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (gzx_cell_m m1 m X) in Ci; [exact Ci | exact HDI | eapply Defl6x_1.disj_sub; [exact AE | lia | cbn; lia] | lia | cbn; lia].
Qed.

 
Lemma DI_pb_upd : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= PBL ->
  DI m1 (wbytes m (zw (PB + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (DeflKit6u.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [dsred; eapply (DeflKit6u.RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | dsred; exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { change (dsl_arrays s6u_segs ?M S (set_pending_buf X ?x)) with (dsl_arrays s6u_segs M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes s6u_segs m PB PBL (arr_get (ds_pending_buf X)) i bs D
                  ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j), (Z.ltb_spec j PBL);
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.

Lemma nth_map_seq0 : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof.
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

 
Lemma call_mcx : forall regs m1 m X G E N C h l off (ra' : word),
  DI m1 m X -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (PB + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) -> getr regs 12 = zw off ->
  Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + off <= Z.land (gzh_extra_len h) 65535 ->
  0 <= ds_pending X -> ds_pending X + off <= PBL -> 0 <= off ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memcpy) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (copy_extra h X off)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l off ra' HDI P1 Hret P10 P11 P12 GC GA EX Hg0 Hg1 Hp0 Hp1 Ho.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (Ce & Be & E0 & E1).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (Hdj : PB + ds_pending X + off <= E + ds_gzindex X \/ E + ds_gzindex X + off <= PB + ds_pending X).
  { destruct (Z.eq_dec off 0) as [->|Ne]; [lia|].
    pose proof (gzx_apart3 E _ AE ltac:(lia) ltac:(lia)) as (_ & AEP & _). lia. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) (Z.to_nat off)).
  assert (Hrd : rdn s6u_segs m (zw (E + ds_gzindex X)) (Z.to_nat off) = Some bs).
  { subst bs. apply (cells_rdn s6u_segs m E (Z.land (gzh_extra_len h) 65535)); [exact Ce | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  pose proof HDI as (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  destruct (MEMCPY m regs (PB + ds_pending X) (E + ds_gzindex X) (Z.to_nat off) bs ra' Hrd
              ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(eapply mapped_sub; [exact MP | lia | rewrite Z2Nat.id by lia; lia])
              Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & B10 & Hfr).
  exists R, (wbytes m (zw (PB + ds_pending X)) bs). symex_pc_lit_in Hms. split; [exact Hms|].
  split; [| exact Hfr].
  unfold copy_extra. rewrite EX. cbv beta iota zeta.
  assert (Lt : length (buf_take l (ds_gzindex X) off) = Z.to_nat off) by (unfold buf_take; rewrite length_map, length_seq; reflexivity).
  apply DI_pb_upd; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt, Z2Nat.id by lia; lia].
  intros j Hj. rewrite Lt in Hj. subst bs.
  rewrite fbytes_nth by (try lia; intros i Hi; apply Be; rewrite Z2Nat.id in Hi by lia; lia).
  unfold buf_take. rewrite nth_map_seq0 by exact Hj. reflexivity.
Qed.

 

 
Local Ltac gz_ext_cells GC GA HDI m1 m X G h CE RE CL :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  let CL4 := fresh "CL4" in let RL := fresh "RL" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & CE & RE & CL4 & RL & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in CE; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia];
  apply (gzx_cell_m m1 m X) in CL4; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia];
  apply cell_low2of4 in CL4; [| lia | lia];
  assert (CL : cell s6u_segs m (G + 32) 2 (Z.land (gzh_extra_len h) 65535))
    by (eapply (SymAux.cell_mod s6u_segs); [exact CL4|]; rewrite land65535; change (8 * Z.of_nat 2) with 16; apply Z.mod_mod; lia);
  clear CL4.

 
Lemma ex_none : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = None ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x864)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (set_status X NAME_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA EX.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. cbn in Bx. subst E.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
    [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.



Definition ex_some_pc (X : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size X <? ds_pending X + lft then ((waddr! AddrUS.f_memcpy) : word)
  else ((waddr! (AddrUS.f_deflate + 0x9e8)) : word).

Lemma ex_some : forall regs m1 m X G E N C h l lft,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l ->
  0 <= ds_pending X <= ds_pending_buf_size X -> ds_pending_buf_size X < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 -> lft = Z.land (gzh_extra_len h) 65535 - ds_gzindex X ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x864)) : word) m s6u_rom) (mkst R (ex_some_pc X lft) m s6u_rom)
    /\ HREGS R /\ getr R 20 = zw (ds_pending X) /\ getr R 19 = zw lft
    /\ (ds_pending_buf_size X < ds_pending X + lft ->
        getr R 1 = ((waddr! (AddrUS.f_deflate + 0x8cc)) : word) /\ getr R 10 = zw (PB + ds_pending X)
        /\ getr R 11 = zw (E + ds_gzindex X) /\ getr R 12 = zw (ds_pending_buf_size X - ds_pending X)
        /\ getr R 21 = zw (ds_pending_buf_size X - ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l lft HDI HRG EG GC GA EX Hp Hpb Hgz Hlft.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16.
  unfold ex_some_pc. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 200%nat
      [false; false; false; false; false; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X; PB].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 200%nat
      [false; false; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

 
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.



Definition t1a_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) then ((waddr! AddrUS.f_crc32_z) : word)
  else ((waddr! AddrUS.f_flush_pending) : word).

Lemma t1_a : forall regs m1 m Y beg c G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 21 = zw c -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending_buf_size Y -> ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x8cc)) : word) m s6u_rom) (mkst R (t1a_pc h Y beg) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = true ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x918)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending_buf_size Y - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = false ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x930)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg c G E N C h HDI HRG P21 P20 EG GC GA Hb Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold t1a_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (20, EVar 37%nat)]
      100%nat [false; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 16)]
      [c; beg; ds_pending_buf_size Y; G; ds_gzindex Y].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; discriminate Hc'|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending_buf_size Y)) as [Lb|Lb]; cbn [andb].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (20, EVar 37%nat)]
        100%nat [false; false; false; false; false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [c; beg; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
      split; [intros Hc'; discriminate Hc'|]. (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (20, EVar 37%nat)]
        100%nat [false; false; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 16)]
        [c; beg; ds_pending_buf_size Y; G; hc32; ds_gzindex Y].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc'; discriminate Hc'|].
      split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
              split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
Qed.



Lemma t1_crcret : forall regs m1 m Y v c,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> getr regs 21 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x918)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ HREGS R
    /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x930)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (21, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition fret_pc (Y : deflate_state) (lft : Z) : word :=
  if negb (ds_pending Y =? 0) then ((waddr! (AddrUS.f_deflate + 0xf1c)) : word)
  else if ds_pending_buf_size Y <? lft then ((waddr! (AddrUS.f_deflate + 0x944)) : word)
  else ((waddr! (AddrUS.f_deflate + 0x9e8)) : word).

Lemma t1_fret : forall regs m1 m Y c lft,
  DI m1 m Y -> HREGS regs -> getr regs 21 = zw c -> getr regs 19 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x930)) : word) m s6u_rom) (mkst R (fret_pc Y (lft - c)) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y = 0 -> getr R 19 = zw (lft - c)
        /\ (ds_pending_buf_size Y < lft - c -> getr R 20 = zw (ds_pending_buf_size Y))
        /\ (lft - c <= ds_pending_buf_size Y -> getr R 20 = zw 0))
    /\ (forall r : reg, reg_in r [10; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c lft HDI HRG P21 P19 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|];
              split; [intros _; (reg1 HR Hfr) | intros Hc'; lia]|].
      (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|]; split; [intros Hc'; lia | intros _; (reg1 HR Hfr)]|].
      (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (21, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.



Lemma lp_copy : forall regs m1 m Y c G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> gzh_extra h = Some l -> ds_pending Y = 0 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= c < 2 ^ 31 ->
  ds_gzindex Y <= Z.land (gzh_extra_len h) 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x980)) : word) /\ getr R 10 = zw (PB + ds_pending Y)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw c
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c G E N C h l HDI HRG P19 EG GC GA EX Hp0 Hgz Hc Hgn.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending_buf C16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
    [false; false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 64); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63)]
    [c; G; E; ds_gzindex Y; PB].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.



Definition lpa_pc (h : gz_header) : word :=
  if negb (gzh_hcrc h =? 0) then ((waddr! AddrUS.f_crc32_z) : word) else ((waddr! AddrUS.f_flush_pending) : word).

Lemma lp_a : forall regs m1 m Y c G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 < ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x980)) : word) m s6u_rom) (mkst R (lpa_pc h) M s6u_rom)
    /\ HREGS R
    /\ (gzh_hcrc h <> 0 ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x9b4)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + 0) /\ getr R 12 = zw (ds_pending_buf_size Y - 0))
    /\ (gzh_hcrc h = 0 ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x9d0)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c G E N C h HDI HRG P19 EG GC GA Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold lpa_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
      [false; false; true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 16)]
      [c; ds_pending_buf_size Y; G; ds_gzindex Y].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; exfalso; exact (Hc' H0)|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat)] 100%nat
      [false; false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
      [c; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.



Lemma lp_crcret : forall regs m1 m Y v c,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> getr regs 20 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x9b4)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ HREGS R
    /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x9d0)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (20, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

Lemma lp_fret : forall regs m1 m Y c lft,
  DI m1 m Y -> HREGS regs -> getr regs 20 = zw c -> getr regs 19 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x9d0)) : word) m s6u_rom) (mkst R (fret_pc Y (lft - c)) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y = 0 -> getr R 19 = zw (lft - c)
        /\ (ds_pending_buf_size Y < lft - c -> getr R 20 = zw (ds_pending_buf_size Y))
        /\ (lft - c <= ds_pending_buf_size Y -> getr R 20 = zw 0))
    /\ (forall r : reg, reg_in r [10; 19; 20; 21]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y c lft HDI HRG P20 P19 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|];
              split; [intros _; (reg1 HR Hfr) | intros Hc'; lia]|].
      (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [(reg1 HR Hfr)|]; split; [intros Hc'; lia | intros _; (reg1 HR Hfr)]|].
      (fr_weak Hfr).
  - runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.



Lemma fin_a : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= beg < 2 ^ 31 -> 0 <= lft < 2 ^ 16 -> 0 <= ds_gzindex Y < 2 ^ 16 -> ds_gzindex Y <= Z.land (gzh_extra_len h) 65535 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x9e8)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_memcpy) : word) m s6u_rom)
    /\ HREGS R /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xa3c)) : word) /\ getr R 10 = zw (PB + beg)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw lft
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P20 P21 EG GC GA EX Hb Hl Hgz Hgn.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending_buf C16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (19, EVar 36%nat); (20, EVar 37%nat)]
    100%nat [false; false; false; false; false; false]
    [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
    [(36%nat, 2 ^ 16); (37%nat, 2 ^ 31); (38%nat, 2 ^ 63); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 64); (41%nat, 2 ^ 16)]
    [lft; beg; PB; G; E; ds_gzindex Y].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.



Definition finb_pc (h : gz_header) (Y : deflate_state) (beg lft : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) then ((waddr! AddrUS.f_crc32_z) : word)
  else ((waddr! (AddrUS.f_deflate + 0xa9c)) : word).

Lemma fin_b : forall regs m1 m Y beg lft G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y + lft < 2 ^ 31 -> 0 <= lft -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xa3c)) : word) m s6u_rom) (mkst R (finb_pc h Y beg lft) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = true ->
        DI m1 M (set_pending Y (ds_pending Y + lft))
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xa8c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y + lft - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = false ->
        DI m1 M (set_status (set_gzindex (set_pending Y (ds_pending Y + lft)) 0) NAME_STATE))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg lft G E N C h HDI HRG P20 P21 EG GC GA Hb Hp Hl Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold finb_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (19, EVar 36%nat); (20, EVar 37%nat)]
      100%nat [false; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79)]
      [lft; beg; ds_pending Y; G].
    5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; discriminate Hc'|].
    split; [intros _; eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]
                                           | reflexivity]|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y + lft)) as [Lb|Lb]; cbn [andb].
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (19, EVar 36%nat); (20, EVar 37%nat)]
        100%nat [false; false; false; false; false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [lft; beg; ds_pending Y; G; hc32; PB; cs_adler (ds_strm Y)].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
      split; [intros Hc'; discriminate Hc'|]. (fr_weak Hfr).
    + runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (19, EVar 36%nat); (20, EVar 37%nat)]
        100%nat [false; false; false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32)]
        [lft; beg; ds_pending Y; G; hc32].
      5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc'; discriminate Hc'|].
      split; [intros _; eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]
                                             | reflexivity]|].
      (fr_weak Hfr).
Qed.



Lemma fin_c : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xa8c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) NAME_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]
                               | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma SI_gz : forall Y beg v, SI Y beg -> SI (set_gzindex Y v) beg.
Proof. intros Y beg v H. destruct Y. exact H. Qed.

 
Lemma SI_cx : forall h l Y beg c, gzh_extra h = Some l -> SI Y beg ->
  (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256) ->
  0 <= ds_gzindex Y -> ds_gzindex Y + c <= Z.land (gzh_extra_len h) 65535 -> 0 <= c -> ds_pending Y + c <= PBL ->
  SI (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg.
Proof.
  intros h l Y beg c EX (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Bs Hg0 Hg1 Hc Hpc.
  unfold Defl6x_2.SI, copy_extra. rewrite EX. cbv beta iota zeta.
  split; [clear - HY; destruct Y; exact HY|].
  dsred. rewrite arr_len_upd.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
  intros i Hi. rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Hlen.
  unfold buf_take, zlength. rewrite length_map, length_seq, Z2Nat.id by lia.
  destruct (Z.leb_spec (ds_pending Y) i), (Z.ltb_spec i (ds_pending Y + c)), (Z.leb_spec 0 i), (Z.ltb_spec i PBL);
    cbn [andb]; try (apply Hby; lia); try lia.
  rewrite nth_map_seq0 by lia. cbv beta. apply Bs. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma ex_trip_eq : forall h Y beg c, c = ds_pending_buf_size Y - ds_pending Y -> 0 <= c < 2 ^ 32 ->
  ex_trip h Y beg
  = set_gzindex (hcrc_update h (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg) (ds_gzindex Y + c).
Proof.
  intros h Y beg c Ec Hc. unfold ex_trip. rewrite <- Ec, (wrap32_small c Hc). cbv zeta.
  assert (E1 : ds_pending_buf_size (copy_extra h Y c) = ds_pending Y + c) by (unfold copy_extra; dsred; lia).
  rewrite E1. f_equal.
  unfold hcrc_update; match goal with |- context [if ?b then _ else _] => destruct b end;
    unfold crc_pending, copy_extra; dsred; reflexivity.
Qed.

Lemma extra_loopm_S : forall n h s beg lft, extra_loopm (Datatypes.S n) h s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let x := flush_pending (ex_trip h s beg) in
    if negb (ds_pending x =? 0) then inr x
    else extra_loopm n h x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof. reflexivity. Qed.

Lemma extra_loopm_stop : forall n h s beg lft, ds_pending s + lft <= ds_pending_buf_size s ->
  extra_loopm n h s beg lft = inl (s, beg, lft).
Proof.
  intros [|n] h s beg lft H; [reflexivity|]. rewrite extra_loopm_S, (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

 
Definition ex_fin (h : gz_header) (Y : deflate_state) (beg lft : Z) : deflate_state :=
  let s1 := copy_extra h Y lft in
  let s1 := set_pending s1 (ds_pending s1 + lft) in
  set_status (set_gzindex (hcrc_update h s1 beg) 0) NAME_STATE.



Definition EX_CLOB : list reg := ([19; 20; 21]%bv ++ FlushPend6u.FP_CLOB6u).

 

Lemma t1_go : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y (ds_pending Y) -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (PBL - ds_pending Y) <= Z.land (gzh_extra_len h) 65535 ->
  getr regs 1 = ((waddr! (AddrUS.f_deflate + 0x8cc)) : word) -> getr regs 10 = zw (PB + ds_pending Y) ->
  getr regs 11 = zw (E + ds_gzindex Y) -> getr regs 12 = zw (PBL - ds_pending Y) ->
  getr regs 21 = zw (PBL - ds_pending Y) -> getr regs 20 = zw (ds_pending Y) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memcpy) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x930)) : word) M s6u_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y (ds_pending Y))) /\ HREGS R
    /\ SI (ex_trip h Y (ds_pending Y)) (ds_pending Y) /\ ds_pending (ex_trip h Y (ds_pending Y)) = PBL
    /\ ds_gzhead (ex_trip h Y (ds_pending Y)) = G
    /\ ds_gzindex (ex_trip h Y (ds_pending Y)) = ds_gzindex Y + (PBL - ds_pending Y)
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI HPL Hg0 Hg1 P1 P10 P11 P12 P21 P20.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y (ds_pending Y) (PBL - ds_pending Y) ltac:(lia) ltac:(lia)).
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL by lia.
  destruct (call_mcx regs m1 m Y G E N C h l (PBL - ds_pending Y) _ HDI P1 ltac:(apply ret_ok_even; reflexivity)
              P10 P11 P12 GC GA EX Hg0 Hg1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG Hfr1.
  pose proof (SI_cx h l Y (ds_pending Y) (PBL - ds_pending Y) EX HSI Be Hg0 Hg1 ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL in SIx by lia.
  set (Y1 := copy_extra h Y (PBL - ds_pending Y)) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (t1_a R1 m1 M1 Y1 (ds_pending Y) (PBL - ds_pending Y) G E N C h HDI1 HRG1 ltac:(regback) ltac:(regback)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold t1a_pc in Hms2. rewrite K1b in Hms2, Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  unfold hcrc_update. change (ds_pending X2) with PBL.
  destruct (negb (gzh_hcrc h =? 0) && (ds_pending Y <? PBL)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & A1 & A10 & A11 & A12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 (ds_pending Y) _ HDI2 HRG2 A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (t1_crcret R3 m1 M3 X2 _ (PBL - ds_pending Y) HDI3 HRG3 B10 ltac:(regback) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 (ds_pending Y)))))
                  = crc_pending X2 (ds_pending Y)).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 (ds_pending Y)) (ds_pending Y)) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 (ds_pending Y)) (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y))
      by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (call_fp R4 m1 M4 _ _ HDI4 C10 (proj1 (proj2 HRG4)) C1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & D2 & D1 & Hfr5).
    assert (HRG5 : HREGS R5) by hregs_via HRG4 Hfr5.
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & A1 & A10).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y)) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (call_fp R2 m1 M2 _ _ HDI2 A10 (proj1 (proj2 HRG2)) A1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & D2 & D1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

Lemma lp_go : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + PBL <= Z.land (gzh_extra_len h) 65535 -> getr regs 20 = zw PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x9d0)) : word) M s6u_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y 0)) /\ HREGS R
    /\ SI (ex_trip h Y 0) 0 /\ ds_pending (ex_trip h Y 0) = PBL /\ ds_gzhead (ex_trip h Y 0) = G
    /\ ds_gzindex (ex_trip h Y 0) = ds_gzindex Y + PBL
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 Hg1 P20.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y 0 PBL ltac:(lia) ltac:(lia)), Hp0, Z.add_0_l.
  destruct (lp_copy regs m1 m Y PBL G E N C h l HDI HRG P20 EG GC GA EX Hp0 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  destruct (call_mcx R0 m1 m Y G E N C h l PBL _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG0 Hfr1.
  pose proof (SI_cx h l Y 0 PBL EX HSI Be Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  set (Y1 := copy_extra h Y PBL) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (lp_a R1 m1 M1 Y1 PBL G E N C h HDI1 HRG1 ltac:(regback) ltac:(rewrite K1h; reflexivity) GC GA
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  rewrite K1b in Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  assert (E0P : (0 <? ds_pending X2) = true) by (apply Z.ltb_lt; unfold X2; dsred; lia).
  unfold hcrc_update. rewrite E0P, andb_true_r.
  unfold lpa_pc in Hms2. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb] in Hms2 |- *.
  - destruct (Hnc H0) as (HDI2 & A21 & A210).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (call_fp R2 m1 M2 _ _ HDI2 A210 (proj1 (proj2 HRG2)) A21 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & D2 & D1 & Hfr3).
    assert (HRG3 : HREGS R3) by hregs_via HRG2 Hfr3.
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
            eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hcr H0) as (HDI2 & A21 & A210 & A211 & A212).
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 0 _ HDI2 HRG2 A21 ltac:(apply ret_ok_even; reflexivity) A210 A211 A212
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (lp_crcret R3 m1 M3 X2 _ PBL HDI3 HRG3 B10 ltac:(regback) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 0)))) = crc_pending X2 0).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 0) 0) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 0) (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (call_fp R4 m1 M4 _ _ HDI4 C10 (proj1 (proj2 HRG4)) C1 ltac:(apply ret_ok_even; reflexivity)
                (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & D2 & D1 & Hfr5).
    assert (HRG5 : HREGS R5) by hregs_via HRG4 Hfr5.
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

 

Lemma fin_go : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 19 = zw lft -> getr regs 20 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  SI Y beg -> ds_pending Y = beg -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> ds_pending Y + lft <= PBL -> 0 <= lft ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x9e8)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) M s6u_rom)
    /\ DI m1 M (ex_fin h Y beg lft) /\ HREGS R
    /\ SI (ex_fin h Y beg lft) (ds_pending (ex_fin h Y beg lft)) /\ ds_gzhead (ex_fin h Y beg lft) = G
    /\ ds_gzindex (ex_fin h Y beg lft) = 0
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P19 P20 EG GC GA EX HSI Ep HPL Hg0 Hgl Hpl Hl0.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  unfold ex_fin. cbv zeta.
  destruct (fin_a regs m1 m Y beg lft G E N C h l HDI HRG P19 P20 EG GC GA EX ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  rewrite <- Ep in A10.
  destruct (call_mcx R0 m1 m Y G E N C h l lft _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) Hpl Hl0)
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : HREGS R1) by hregs_via HRG0 Hfr1.
  pose proof (SI_cx h l Y beg lft EX HSI Be Hg0 ltac:(lia) Hl0 Hpl) as SIx.
  set (Y1 := copy_extra h Y lft) in *.
  assert (K1 : ds_pending Y1 = ds_pending Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1p & K1h & K1s).
  rewrite K1p.
  destruct (fin_b R1 m1 M1 Y1 beg lft G E N C h HDI1 HRG1 ltac:(regback) ltac:(regback) ltac:(rewrite K1h; reflexivity)
              GC GA ltac:(lia) ltac:(lia) Hl0 ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold finb_pc in Hms2. rewrite K1p in Hms2, Hcr, Hnc.
  set (X2 := set_pending Y1 (ds_pending Y + lft)) in *.
  unfold hcrc_update. change (ds_pending X2) with (ds_pending Y + lft).
  destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & B1 & B10 & B11 & B12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbo R2 m1 M2 X2 beg _ HDI2 HRG2 B1 ltac:(apply ret_ok_even; reflexivity) B10 B11 B12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3 & Rcr).
    destruct (fin_c R3 m1 M3 X2 _ HDI3 HRG3 C10 ltac:(lia)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 beg)))) = crc_pending X2 beg).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (SIc : SI (crc_pending X2 beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    exists R4, M4.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|].
    split; [eapply SI_s; apply SI_gz; exact SIc|].
    split; [unfold crc_pending, X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - exists R2, M2.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact (Hnc eq_refl)|]. split; [exact HRG2|].
    split; [eapply SI_s; apply SI_gz; exact SIx|].
    split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

 

Definition ex_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrUS.f_deflate + 0x9e8)) : word) | inr _ => ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) end.
Definition ex_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
 
Definition ex_res_post (G n : Z) (R : bvmap 5 word) (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 19 = zw lft1 /\ getr R 20 = zw beg1 /\ ds_pending s1 = beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
      /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n /\ ds_pending s1 + lft1 <= PBL /\ 0 <= lft1
  | inr _ => True
  end.

Lemma ex_loop : forall n regs m1 m Y G E N C h l lft,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> PBL < lft ->
  getr regs 20 = zw PBL -> getr regs 19 = zw lft -> lft < Z.of_nat n ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x944)) : word) m s6u_rom)
                    (mkst R (ex_res_pc (extra_loopm n h Y 0 lft)) M s6u_rom)
    /\ DI m1 M (ex_res_st (extra_loopm n h Y 0 lft)) /\ HREGS R
    /\ ex_res_post G (Z.land (gzh_extra_len h) 65535) R (extra_loopm n h Y 0 lft)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m Y G E N C h l lft HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 Hgl Hlt P20 P19 Hfu.
  { pose proof (wf_lbs _ HWF). lia. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  rewrite extra_loopm_S, Hpbs, Hp0, (proj2 (Z.ltb_lt PBL (0 + lft)) ltac:(lia)), Z.sub_0_r, (wrap32_small PBL),
          (wrap32_small (lft - PBL)) by lia.
  cbv beta iota zeta.
  destruct (lp_go regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL Hg0 ltac:(lia) P20)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & SIt & Ept & EGt & Egt & Hfr1).
  set (t := ex_trip h Y 0) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (lp_fret R1 m1 M1 (flush_pending t) PBL lft HDI1 HRG1 ltac:(regback) ltac:(regback) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(rewrite Kb; lia))
    as (R2 & Hms2 & HRG2 & Hz & Hfr2).
  unfold fret_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms2 |- *.
  2: { exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
       split; [exact I|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B19 & Blp & Bex).
  pose proof (SI_flush0 t 0 SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms2, Blp, Bex.
  destruct (Z.ltb_spec PBL (lft - PBL)) as [Lt|Ge].
  - pose proof (Blp Lt) as B20.
    destruct (IH R2 m1 M1 (flush_pending t) G E N C h l (lft - PBL) HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0
                HPL ltac:(rewrite Kz, Egt; lia) ltac:(rewrite Kz, Egt; lia) Lt B20 B19 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hpost & Hfr3).
    exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop n h (flush_pending t) 0 (lft - PBL) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    pose proof (Bex Ge) as B20.
    exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact B19 | exact B20 | exact Z0 | exact SIx | rewrite Kg; exact EGt | rewrite Kz, Egt; lia
                  | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

Lemma ex_pre : forall regs m1 m X G E N C h l,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x864)) : word) m s6u_rom)
      (mkst R (ex_res_pc (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))) M s6u_rom)
    /\ DI m1 M (ex_res_st (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)))
    /\ HREGS R
    /\ ex_res_post G (Z.land (gzh_extra_len h) 65535) R
         (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL Hgz.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  remember (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) as lft eqn:Hlft.
  destruct (ex_some regs m1 m X G E N C h l lft HDI HRG EG GC GA EX ltac:(lia) ltac:(lia) Hgz Hlft)
    as (R1 & Hms1 & HRG1 & A20 & A19 & Atr & Hfr1).
  unfold ex_some_pc in Hms1.
  destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  2: { rewrite (extra_loopm_stop _ h X (ds_pending X) lft ltac:(lia)).
       exists R1, m. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [exact Hms1|]. split; [exact HDI|]. split; [exact HRG1|].
       split; [repeat match goal with |- _ /\ _ => split end;
               first [exact A19 | exact A20 | reflexivity | exact HSI | exact EG | lia]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Atr Lt) as (B1 & B10 & B11 & B12 & B21).
  rewrite Hpbs in B12, B21, Lt.
  destruct (t1_go R1 m1 m X G E N C h l HDI HRG1 EG GC GA EX HSI HPL ltac:(lia) ltac:(lia) B1 B10 B11 B12 B21 A20)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SIt & Ept & EGt & Egt & Hfr2).
  rewrite extra_loopm_S, Hpbs, (proj2 (Z.ltb_lt _ _) Lt), (wrap32_small (PBL - ds_pending X)),
          (wrap32_small (lft - (PBL - ds_pending X))) by lia.
  cbv beta iota zeta.
  set (t := ex_trip h X (ds_pending X)) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (t1_fret R2 m1 M2 (flush_pending t) (PBL - ds_pending X) lft HDI2 HRG2 ltac:(regback) ltac:(regback)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R3 & Hms3 & HRG3 & Hz & Hfr3).
  unfold fret_pc in Hms3.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms3 |- *.
  2: { exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
       split; [exact HDI2|]. split; [exact HRG3|]. split; [exact I|].
       intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B19' & Blp & Bex).
  pose proof (SI_flush0 t _ SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms3, Blp, Bex.
  destruct (Z.ltb_spec PBL (lft - (PBL - ds_pending X))) as [Lt2|Ge2].
  - pose proof (Blp Lt2) as B20'.
    destruct (ex_loop (Datatypes.S (Z.to_nat lft)) R3 m1 M2 (flush_pending t) G E N C h l (lft - (PBL - ds_pending X))
                HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0 HPL ltac:(rewrite Kz, Egt; lia)
                ltac:(rewrite Kz, Egt; lia) Lt2 B20' B19' ltac:(lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hpost & Hfr4).
    exists R4, M4. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                           eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop _ h (flush_pending t) 0 (lft - (PBL - ds_pending X)) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    pose proof (Bex Ge2) as B20'.
    exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact B19' | exact B20' | exact Z0 | exact SIx | rewrite Kg; exact EGt | rewrite Kz, Egt; lia
                  | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 



Lemma extra_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  (gzh_extra h <> None -> 0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x864)) : word) m s6u_rom)
                    (mkst R (Defl6x_2.ret_pc (snd (gzx_extra h X)) ((waddr! (AddrUS.f_deflate + 0xa9c)) : word)) M s6u_rom)
    /\ DI m1 M (fst (gzx_extra h X)) /\ HREGS R
    /\ (snd (gzx_extra h X) = false ->
        SI (fst (gzx_extra h X)) (ds_pending (fst (gzx_extra h X))) /\ ds_gzhead (fst (gzx_extra h X)) = G
        /\ ds_gzindex (fst (gzx_extra h X)) = match gzh_extra h with Some _ => 0 | None => ds_gzindex X end)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA HSI HPL Hgz.
  unfold gzx_extra. destruct (gzh_extra h) as [l|] eqn:EX.
  2: { destruct (ex_none regs m1 m X G E N C h HDI HRG EG GC GA EX) as (R & M & Hms & HDI' & HRG' & Hfr).
       exists R, M. cbn [fst snd Defl6x_2.ret_pc]. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; dsred; [exact EG | reflexivity]|].
       intros r0 Hr. frx Hfr. reflexivity. }
  pose proof (Hgz ltac:(discriminate)) as Hgz0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  cbv zeta. rewrite (wrap32_small (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)) by lia.
  destruct (ex_pre regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL Hgz0) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hpost & Hfr1).
  destruct (extra_loopm _ h X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  2: { exists R1, M1. cbn [fst snd Defl6x_2.ret_pc ex_res_pc ex_res_st] in Hms1, HDI1 |- *.
       split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|]. split; [intros Hc; discriminate Hc|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  cbn [ex_res_pc ex_res_st ex_res_post] in Hms1, HDI1, Hpost.
  destruct Hpost as (B19 & B20 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0).
  destruct (fin_go R1 m1 M1 s1 beg1 lft1 G E N C h l HDI1 HRG1 B19 B20 EG1 GC GA EX SI1 Ep HPL Hg1 Hgl Hpl Hl0)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SI2 & EG2 & Eg2 & Hfr2).
  exists R2, M2. cbn [fst snd Defl6x_2.ret_pc].
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  split; [intros _; split; [exact SI2|]; split; [exact EG2 | exact Eg2]|].
  intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
