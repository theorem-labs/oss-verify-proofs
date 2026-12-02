(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_1E to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_4b Crc6u Defl6w_4 Defl6w_4E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_1E Defl6u_2 Defl6u_2E Defl6u_3 Defl6u_3E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import L1SymSplitE1.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6x_1.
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
 
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

 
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

 


#[local] Ltac SymEx2Tac.symex_cbn_in H ::=
  let T := type of H in
  let T1 := eval cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in T in
  let T2 := eval cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in T1 in
  let E := fresh "__rcE" in
  let H' := fresh "__rc" in
  assert (E : T2 = T) by exact_no_check (@eq_refl Prop T2);
  assert (H' : T2) by exact (@eq_rect_r Prop T (fun P : Prop => P) H T2 E);
  clear E H; rename H' into H;
  rewrite ?Z.add_0_r in H.


 
Local Ltac sassum_ce := match goal with H : ?T |- ?G => constr_eq T G; exact H end.
 
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.


Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.


Local Ltac sx_store_kw :=
  apply symex_store_ok;
  [ lia | lia | lia
  | let x := fresh "x" in let Hx := fresh "Hx" in
    intros x Hx;
    first [ match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; clear - Hx; lia
            end
          | match goal with
            | W : forall y : word, ?lo <= bv_unsigned y < _ -> ?m y <> None |- ?m' x <> None =>
                let b := lo_base lo in let T := type of Hx in
                lazymatch T with context [b] => idtac end;
                apply W; match goal with |- ?G => let A := constr:(T /\ G) in keep_within A end; lia
            end
          | match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            end ] ].
 
Local Ltac auto_f :=
  first [ solve [sassum_ce | lazymatch goal with |- _ = _ => reflexivity end]
        | solve [(lazymatch goal with |- ?G => symex_arith_prop G end); lia]
        | solve [symex_ret_auto]
        | solve [symex_read_auto]
        | solve [sx_store_kw]
        | solve [symex_sok_auto]
        | solve [lia]
        | solve [split; lia] ].
 
Local Ltac side_s :=
  solve [ assumption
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
 
Local Ltac close1 :=
  lazymatch goal with
  | |- l1sx_todo 0%nat ?G => change G; first [ auto_f | side_s ]
  | |- l1sx_todo 3%nat ?G => change G;
      try (intros; symex_cbn; solve [auto | split; auto | lia]);
      first [ auto_f | side_s ]
  | |- l1sx_todo 4%nat ?G => change G;
      try (split; [lia|]); try (split; [lia|]);
      first [ auto_f | side_s ]
  end.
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


 
Definition dfCx1E : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0x65c)); (addr! (AddrUS.f_deflate + 0x768)); (addr! (AddrUS.f_deflate + 0x864));
       AddrUS.f_crc32; AddrUS.f_crc32_z; AddrUS.f_flush_pending] [].    

Local Ltac runw pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx1E fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
 
Local Ltac runw_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    l1sx_open s6u_segs dfCx1E fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

 

 
Fixpoint nul_lenE (l : list Z) : nat :=
  match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_lenE l') end.

 
Definition gzx_bufE (o : option (list Z)) (E n : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => E = 0
  | Some l => 0 < E /\ E + n < 2 ^ 64 /\ cells s6u_segs m E 1 1 n (buf_get l)    
              /\ (forall i, 0 <= i < n -> 0 <= buf_get l i < 256)
  end.

 
Definition gzx_strE (o : option (list Z)) (P : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => P = 0
  | Some l => 0 < P /\ P + Z.of_nat (nul_lenE l) + 1 < 2 ^ 64    
              /\ cells s6u_segs m P 1 1 (Z.of_nat (nul_lenE l) + 1) (buf_get l)
              /\ (forall i, 0 <= i <= Z.of_nat (nul_lenE l) -> 0 <= buf_get l i < 256)
  end.



Definition gzx_cellsE (m : word -> option byte) (G E N C : Z) (h : gz_header) : Prop :=
  0 < G /\ G + 80 <= 2 ^ 64 /\ G mod 8 = 0    
  /\ cell s6u_segs m G 4 (gzh_text h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_text h < 2 ^ 31
  /\ cell s6u_segs m (G + 8) 8 (gzh_time h) /\ 0 <= gzh_time h < 2 ^ 64
  /\ cell s6u_segs m (G + 20) 4 (gzh_os h mod 2 ^ 32)
  /\ cell s6u_segs m (G + 24) 8 E /\ 0 <= E < 2 ^ 64
  /\ cell s6u_segs m (G + 32) 4 (gzh_extra_len h) /\ 0 <= gzh_extra_len h < 2 ^ 32
  /\ cell s6u_segs m (G + 40) 8 N /\ 0 <= N < 2 ^ 64
  /\ cell s6u_segs m (G + 56) 8 C /\ 0 <= C < 2 ^ 64
  /\ cell s6u_segs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_hcrc h < 2 ^ 31
  /\ gzx_bufE (gzh_extra h) E (Z.land (gzh_extra_len h) 65535) m
  /\ gzx_strE (gzh_name h) N m /\ gzx_strE (gzh_comment h) C m.

 
Definition gzx_regionsE : franges :=
  [(sp - DEFL_K6u, DEFL_K6u - DEFL_FR6u); (S, ds6_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL);
   (strm, zsl_SIZE); (OUTB, OLEN0 + AV0)].



Definition gzx_rcellsE : list (Z * Z) := [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)].

Definition gzx_apartE (G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) gzx_rcellsE -> disj_franges gzx_regionsE (G + o) w)    
  /\ (E <> 0 -> disj_franges gzx_regionsE E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l -> disj_franges gzx_regionsE N (Z.of_nat (nul_lenE l) + 1))
  /\ (forall l, gzh_comment h = Some l -> disj_franges gzx_regionsE C (Z.of_nat (nul_lenE l) + 1)).

 
Lemma gzx_cell_mE : forall m1 m X a w v,
  DIE m1 m X -> disj_franges gzx_regionsE a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6u_segs m1 a w v -> cell s6u_segs m a w v.
Proof using .
  intros m1 m X a w v HDI Hd Ha Haw Hc.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & HC).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  apply (cell_agree_out s6u_segs _ m1 m a w v HAG); [| exact Ha | exact Haw | exact Hc].
  intros x Hx Hin. apply (Hd x Hx). unfold DeflKit6uE.GDoE in Hin. unfold gzx_regionsE. cbn [in_franges] in Hin |- *. lia.
Qed.

 

Definition gzx_flagsE (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end) + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

 
Definition gzx1_stE (h : gz_header) (X : deflate_state) : deflate_state :=
  put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) (gzx_flagsE h)) (Z.land (gzh_time h) 255))
    (Z.land (Z.shiftr (gzh_time h) 8) 255)) (Z.land (Z.shiftr (gzh_time h) 16) 255))
    (Z.land (Z.shiftr (gzh_time h) 24) 255).

 
Definition gzx2_stE (h : gz_header) (X : deflate_state) : deflate_state :=
  let s := put_byte (put_byte X (Defl6w_4E.gz_xflE X)) (Z.land (gzh_os h) 255) in
  match gzh_extra h with
  | Some _ => put_byte (put_byte s (Z.land (gzh_extra_len h) 255)) (Z.land (Z.shiftr (gzh_extra_len h) 8) 255)
  | None => s
  end.

 
Definition gzx3_stE (h : gz_header) (X : deflate_state) : deflate_state :=
  set_gzindex (set_status (if negb (gzh_hcrc h =? 0) then crc_pending X 0 else X) EXTRA_STATE) 0.

Definition gzx_stE (h : gz_header) (X : deflate_state) : deflate_state := gzx3_stE h (gzx2_stE h (gzx1_stE h X)).

Lemma status_gzindex_commE : forall Y v w, set_status (set_gzindex Y w) v = set_gzindex (set_status Y v) w.
Proof using . intros Y v w. destruct Y. reflexivity. Qed.

Lemma gzx_st_eqE : forall h X, ds_gzhead X <> 0 -> deflate_gzip_header_g h X = (gzx_stE h X, None).
Proof using .
  intros h X Hg. unfold deflate_gzip_header_g. rewrite (proj2 (Z.eqb_neq _ _) Hg). cbv zeta.
  unfold gzx_stE, gzx3_stE, gzx2_stE, gzx1_stE, gzx_flagsE, Defl6w_4E.gz_xflE.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm, status_gzindex_commE.
  destruct (gzh_extra h); reflexivity.
Qed.

 

Lemma disj_subE : forall F a n b k, disj_franges F a n -> a <= b -> b + k <= a + n -> disj_franges F b k.
Proof using . intros F a n b k H H1 H2 x Hx. apply H. lia. Qed.

 
Lemma disj_headE : forall lo len F a n, disj_franges ((lo, len) :: F) a n -> 0 < n -> 0 < len ->
  a + n <= lo \/ lo + len <= a.
Proof using .
  intros lo len F a n H Hn Hl.
  destruct (Z_le_gt_dec (a + n) lo); [left; lia|]. destruct (Z_le_gt_dec (lo + len) a); [right; lia|].
  exfalso. apply (H (Z.max a lo)); [lia | cbn [in_franges]; left; lia].
Qed.

Lemma disj_tlE : forall e F a n, disj_franges (e :: F) a n -> disj_franges F a n.
Proof using . intros [lo len] F a n H x Hx Hin. apply (H x Hx). cbn [in_franges]. right. exact Hin. Qed.

 
Lemma gzx_apart3E : forall a n, disj_franges gzx_regionsE a n -> 0 < n -> 0 < PBL ->
  (a + n <= S \/ S + ds6_SIZE <= a) /\ (a + n <= PB \/ PB + PBL <= a) /\ (a + n <= strm \/ strm + zsl_SIZE <= a).
Proof using .
  intros a n H Hn Hp. unfold gzx_regionsE in H.
  split; [apply (disj_headE S ds6_SIZE _ a n (disj_tlE _ _ _ _ H) Hn); unfold ds6_SIZE; lia|].
  do 4 apply disj_tlE in H.
  split; [apply (disj_headE PB PBL _ a n (disj_tlE _ _ _ _ H) Hn Hp)|].
  do 2 apply disj_tlE in H. apply (disj_headE strm zsl_SIZE _ a n H Hn). unfold zsl_SIZE; lia.
Qed.

 
Lemma gzx_cell_apE : forall G E N C h o w a, gzx_apartE G E N C h -> In (o, w) gzx_rcellsE -> a = G + o ->
  disj_franges gzx_regionsE a w.
Proof using . intros G E N C h o w a (AG & _) Hin ->. exact (AG o w Hin). Qed.

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

 
Lemma rcells_of80E : forall F G, disj_franges F G 80 -> forall o w, In (o, w) gzx_rcellsE -> disj_franges F (G + o) w.
Proof using .
  intros F G H o w Hin. apply (disj_subE F G 80); [exact H | |];
    cbn in Hin; repeat destruct Hin as [Hin|Hin]; try (injection Hin as <- <-; lia); contradiction.
Qed.

Lemma gzx_cell3E : forall G E N C h o w, gzx_apartE G E N C h -> In (o, w) gzx_rcellsE -> 0 < w -> 0 < PBL ->
  (G + o + w <= S \/ S + ds6_SIZE <= G + o) /\ (G + o + w <= PB \/ PB + PBL <= G + o)
  /\ (G + o + w <= strm \/ strm + zsl_SIZE <= G + o).
Proof using .
  intros G E N C h o w GA Hin Hw Hp.
  exact (gzx_apart3E (G + o) w (gzx_cell_apE G E N C h o w (G + o) GA Hin eq_refl) Hw Hp).
Qed.



Lemma hull8E : forall G R n, 9 <= n ->
  (G + 0 + 4 <= R \/ R + n <= G + 0) -> (G + 8 + 8 <= R \/ R + n <= G + 8) -> (G + 20 + 4 <= R \/ R + n <= G + 20) ->
  (G + 24 + 8 <= R \/ R + n <= G + 24) -> (G + 32 + 4 <= R \/ R + n <= G + 32) ->
  (G + 40 + 8 <= R \/ R + n <= G + 40) -> (G + 56 + 8 <= R \/ R + n <= G + 56) ->
  (G + 68 + 4 <= R \/ R + n <= G + 68) -> G + 72 <= R \/ R + n <= G.
Proof using .
  intros G R n Hn H0 H1 H2 H3 H4 H5 H6 H7.
  destruct (Z_le_gt_dec (R + n) G) as [L|L]; [right; exact L | left].
  assert (K0 : G + 4 <= R) by (destruct H0 as [H|H]; [clear - H; lia | clear - L H; lia]).
  assert (K1 : G + 16 <= R) by (destruct H1 as [H|H]; [clear - H; lia | clear - Hn K0 H; lia]).
  assert (K2 : G + 24 <= R) by (destruct H2 as [H|H]; [clear - H; lia | clear - Hn K1 H; lia]).
  assert (K3 : G + 32 <= R) by (destruct H3 as [H|H]; [clear - H; lia | clear - Hn K2 H; lia]).
  assert (K4 : G + 36 <= R) by (destruct H4 as [H|H]; [clear - H; lia | clear - Hn K3 H; lia]).
  assert (K5 : G + 48 <= R) by (destruct H5 as [H|H]; [clear - H; lia | clear - Hn K4 H; lia]).
  assert (K6 : G + 64 <= R) by (destruct H6 as [H|H]; [clear - H; lia | clear - Hn K5 H; lia]).
  destruct H7 as [H|H]; [clear - H; lia | clear - Hn K6 H; lia].
Qed.

Lemma gzx_apart_hullE : forall G E N C h, gzx_apartE G E N C h ->
  (G + 72 <= S \/ S + ds6_SIZE <= G) /\ (G + 72 <= strm \/ strm + zsl_SIZE <= G)
  /\ (9 <= PBL -> G + 72 <= PB \/ PB + PBL <= G).
Proof using HWF.
  intros G E N C h GA. pose proof (wf_lbs _ HWF) as Wl. assert (P0L : 0 < PBL) by lia. clear Wl.
  assert (L1 : 9 <= ds6_SIZE) by (unfold ds6_SIZE; lia). assert (L2 : 9 <= zsl_SIZE) by (unfold zsl_SIZE; lia).
  pose proof (gzx_cell3E G E N C h 0 4 GA ltac:(rcin) eq_refl P0L) as (S0 & P0 & Z0).
  pose proof (gzx_cell3E G E N C h 8 8 GA ltac:(rcin) eq_refl P0L) as (S1 & P1 & Z1).
  pose proof (gzx_cell3E G E N C h 20 4 GA ltac:(rcin) eq_refl P0L) as (S2 & P2 & Z2).
  pose proof (gzx_cell3E G E N C h 24 8 GA ltac:(rcin) eq_refl P0L) as (S3 & P3 & Z3).
  pose proof (gzx_cell3E G E N C h 32 4 GA ltac:(rcin) eq_refl P0L) as (S4 & P4 & Z4).
  pose proof (gzx_cell3E G E N C h 40 8 GA ltac:(rcin) eq_refl P0L) as (S5 & P5 & Z5).
  pose proof (gzx_cell3E G E N C h 56 8 GA ltac:(rcin) eq_refl P0L) as (S6 & P6 & Z6).
  pose proof (gzx_cell3E G E N C h 68 4 GA ltac:(rcin) eq_refl P0L) as (S7 & P7 & Z7).
  split; [apply (hull8E G S ds6_SIZE); assumption|]. split; [apply (hull8E G strm zsl_SIZE); assumption|].
  intros H9. apply (hull8E G PB PBL); assumption.
Qed.

 

Local Abbreviation DI_put_byteE := (Defl6w_4E.DI_put_byteE ROM mem S p zp ds flush ra sp HF).

Lemma land255_modE : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

 
Lemma snez32E : forall v x, x = v mod 2 ^ 32 -> -2 ^ 31 <= v < 2 ^ 31 -> (0 <? szwrap 32 x mod 2 ^ 64) = negb (v =? 0).
Proof using .
  intros v x -> Hv. unfold szwrap. change (32 - 1) with 31.
  destruct (Z.ltb_spec 0 (((v mod 2 ^ 32 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 64)) as [H|H];
    destruct (Z.eqb_spec v 0) as [E|E]; cbn [negb]; try reflexivity; exfalso;
    revert H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma xfl_valE : forall X, ds_level X <> 9 ->
  Defl6w_4E.gz_xflE X = Z.lor (if ds_level X <? 2 then 1 else 0) (Z.lxor (if ds_strategy X <? 2 then 1 else 0) 1) * 2 ^ 2.
Proof using .
  intros X H9. unfold Defl6w_4E.gz_xflE, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level X) 2), (Z.leb_spec 2 (ds_strategy X)), (Z.ltb_spec (ds_strategy X) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.

 
Lemma gzx_buf_nzE : forall o E n m, gzx_bufE o E n m -> 0 <= E ->
  (0 <? E) = match o with Some _ => true | None => false end.
Proof using . intros [l|] E n m H HE; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst E; reflexivity]. Qed.

Lemma gzx_str_nzE : forall o P m, gzx_strE o P m -> 0 <= P ->
  (0 <? P) = match o with Some _ => true | None => false end.
Proof using . intros [l|] P m H HP0; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst P; reflexivity]. Qed.

 
Lemma gzx_flags_machE : forall h E N C hc32 tx32,
  hc32 = gzh_hcrc h mod 2 ^ 32 -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  tx32 = gzh_text h mod 2 ^ 32 -> -2 ^ 31 <= gzh_text h < 2 ^ 31 ->
  (0 <? E) = match gzh_extra h with Some _ => true | None => false end ->
  (0 <? N) = match gzh_name h with Some _ => true | None => false end ->
  (0 <? C) = match gzh_comment h with Some _ => true | None => false end ->
  gzx_flagsE h mod 2 ^ 8 =
  Z.lor (Z.lor (Z.lor ((if 0 <? szwrap 32 hc32 mod 2 ^ 64 then 1 else 0) * 2 ^ 1)
                      (if 0 <? szwrap 32 tx32 mod 2 ^ 64 then 1 else 0))
               (Z.lor ((if 0 <? E then 1 else 0) * 2 ^ 2) ((if 0 <? N then 1 else 0) * 2 ^ 3)))
        ((if 0 <? C then 1 else 0) * 2 ^ 4) mod 2 ^ 8.
Proof using .
  intros h E N C hc32 tx32 H1 R1 H2 R2 HE HN HC.
  rewrite (snez32E _ _ H1 R1), (snez32E _ _ H2 R2), HE, HN, HC. unfold gzx_flagsE.
  destruct (gzh_text h =? 0), (gzh_hcrc h =? 0), (gzh_extra h), (gzh_name h), (gzh_comment h); reflexivity.
Qed.

 
Lemma szwrap_low8E : forall x, szwrap 32 x mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. unfold szwrap. change (32 - 1) with 31. Z.div_mod_to_equations. lia. Qed.

Lemma low8_of32E : forall v, (v mod 2 ^ 32) mod 2 ^ 8 = v mod 2 ^ 8.
Proof using . intros v. Z.div_mod_to_equations. lia. Qed.

Local Ltac gx1sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite land255_modE; reflexivity
        | solve [eapply gzx_flags_machE; eassumption]
        | solve [ rewrite land255_modE, szwrap_low8E;
                  first [ reflexivity
                        | match goal with Ex : ?x = ?v mod 2 ^ 32 |- context [?x mod 2 ^ 8] =>
                            rewrite Ex; symmetry; apply low8_of32E end ] ]
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Local Ltac gx1_di HDI :=
  unfold gzx1_stE;
  do 8 (eapply DI_put_byteE; [| gx1sc | gx1sc | gx1sc | gx1sc | gx1sc]);
  eapply DI_st_adlerE; [exact HDI | lia | unfold crc32_init; lia].

Lemma gzx1_blkE : forall regs m1 m X G E N C h,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw 0 -> getr regs 19 = zw strm ->
  ds_gzhead X = G -> gzx_cellsE m1 G E N C h -> gzx_apartE G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 8 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x27c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x65c)) : word) M s6u_rom)
    /\ DIE m1 M (gzx1_stE h X)
    /\ HREGSE R /\ getr R 10 = zw (Defl6w_4E.gz_xflE X) /\ getr R 19 = zw strm
    /\ (forall r : reg, reg_in r [5; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  intros regs m1 m X G E N C h HDI HRG P10 P19 EG GC GA Hlv Hsg Hp0 Hp8 HP9.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  pose proof (gzx_buf_nzE _ _ _ _ Bx ltac:(lia)) as NZE. pose proof (gzx_str_nzE _ _ _ Sn ltac:(lia)) as NZN.
  pose proof (gzx_str_nzE _ _ _ Sc ltac:(lia)) as NZC. clear Bx Sn Sc.
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hullE _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_mE m1 m X) in Ct; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 0 4); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Ctm; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 8 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Ce; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Cn; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 40 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Cc; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 56 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Cos Cxl.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  pose proof (Z.mod_pos_bound (gzh_text h) (2 ^ 32) ltac:(lia)) as Rt32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32. remember (gzh_text h mod 2 ^ 32) as tx32 eqn:Etx32.
  open_diE HDI. open_hregsE HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_pending_buf C16.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cellE Hsc ds6u_level C196. sc_cellE Hsc ds6u_strategy C200.
  zs_cellE Zs (@zsl_adler) Z96.
  apartFE 1%nat 5%nat A15. apartFE 1%nat 6%nat A16.
  

  destruct (Z.eq_dec (ds_level X) 9) as [L9|L9].
  - rewrite L9 in C196.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0); (19, EVar 35%nat)] 600%nat
      [true; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    64-65: try close1. 63: try close1. 62: try close1. 61: try close1. 60: try close1. 59: try close1. 58: try close1. 57: try close1. 47-56: try close1. 42-46: try close1. 37-41: try close1. 29-36: try close1. 16-28: try close1. 9-15: try close1. 1-8: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(gx1_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    replace (Defl6w_4E.gz_xflE X) with 2 by (unfold Defl6w_4E.gz_xflE; rewrite L9; reflexivity).
    split; [(reg1E HR Hfr)|]. split; [(reg1E HR Hfr)|]. (fr_weak Hfr).
  - runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0); (19, EVar 35%nat)] 600%nat
      [true; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31); (46%nat, 2 ^ 31)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h; ds_level X; ds_strategy X].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    65-66: try close1. 64: try close1. 63: try close1. 62: try close1. 61: try close1. 60: try close1. 59: try close1. 58: try close1. 47-57: try close1. 42-46: try close1. 37-41: try close1. 29-36: try close1. 16-28: try close1. 9-15: try close1. 1-8: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(gx1_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; symmetry; exact (xfl_valE X L9)|].
    split; [(reg1E HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma xfl_rangeE : forall X, 0 <= Defl6w_4E.gz_xflE X < 2 ^ 8.
Proof using .
  intros X. unfold Defl6w_4E.gz_xflE. destruct (ds_level X =? 9); [lia|].
  destruct (Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2); lia.
Qed.

Local Ltac gx2_di HDI :=
  unfold gzx2_stE;
  repeat (eapply DI_put_byteE; [| gx1sc | gx1sc | gx1sc | gx1sc | gx1sc]);
  exact HDI.

Lemma gzx2_blkE : forall regs m1 m X G E N C h,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw (Defl6w_4E.gz_xflE X) ->
  ds_gzhead X = G -> gzx_cellsE m1 G E N C h -> gzx_apartE G E N C h ->
  0 <= ds_pending X -> ds_pending X + 4 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x65c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x768)) : word) M s6u_rom)
    /\ DIE m1 M (gzx2_stE h X)
    /\ HREGSE R /\ getr R 10 = zw G
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA Hp0 Hp4 HP9.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  pose proof (gzx_buf_nzE _ _ _ _ Bx ltac:(lia)) as NZE. clear Bx Sn Sc.
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hullE _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_mE m1 m X) in Cos; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 20 4); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Ce; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_mE m1 m X) in Cxl; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Ct Ctm Cn Cc Chc.
  pose proof (Z.mod_pos_bound (gzh_os h) (2 ^ 32) ltac:(lia)) as Ros32.
  remember (gzh_os h mod 2 ^ 32) as os32 eqn:Eos32.
  pose proof (xfl_rangeE X) as Rxf.
  open_diE HDI. open_hregsE HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_pending_buf C16.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  apartFE 1%nat 5%nat A15. apartFE 1%nat 6%nat A16.
  unfold gzx2_stE. destruct (gzh_extra h) as [xl|] eqn:EX.
  - apply Z.ltb_lt in NZE.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 42%nat)] 600%nat
      [false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 32);
       (42%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os32; E; gzh_extra_len h; Defl6w_4E.gz_xflE X].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    36-37: try close1. 35: try close1. 34: try close1. 33: try close1. 27-32: try close1. 14-26: try close1. 1-13: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(gx2_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1E HR Hfr)|]. (fr_weak Hfr).
  - apply Z.ltb_ge in NZE. replace E with 0 in * by lia.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 42%nat)] 600%nat
      [false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (42%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os32; 0; 0; Defl6w_4E.gz_xflE X].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    25-26: try close1. 24: try close1. 14-23: try close1. 1-13: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(gx2_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1E HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma dsl_upd_gzindex6E : forall mem0 S0 p0 ds0 v,
  dsl_scalars s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc mem0 S0 p0 ds0 ->
  0 <= S0 -> S0 + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc
    (wbytes mem0 (zw (S0 + 64)) (Z_to_le_bytes 8 v)) S0 p0 (set_gzindex ds0 v).
Proof using .
  intros mem0 S0 p0 ds0 v H HS0 HS1.
  exact (fields_write_field s6u_segs mem0 S0 _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_dE _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (HFS_dE S p zp ds sp DEFL_K6u); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_gzindexE : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using HH. scalar_head dsl_upd_gzindex6E. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DIE m1 m X -> a = S + 64 -> DIE m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_SE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].
Qed.

 

Lemma call_crc_pbE : forall regs m1 m X (ra' : word),
  DIE m1 m X -> HREGSE regs -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw PB -> getr regs 12 = zw (ds_pending X) ->
  0 <= ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_crc32_z) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DIE m1 M X /\ HREGSE R
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)) < 2 ^ 32.
Proof using HL HRL HWF.
  intros regs m1 m X ra' HDI HRG P1 Hret P10 P11 P12 Hp Had Hb. pose proof HRG as (P8 & P2 & P9 & P18).
  assert (Esl : arr_slice (ds_pending_buf X) 0 (ds_pending X)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hb. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  pose proof (zrh_PB1E _ _ _ _ _ _ _ HL) as UPB1.
  apartFE 0%nat 5%nat A05. unfold DEFL_K6u in A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn s6u_segs m (zw PB) (length (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))))
                = Some (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { rewrite fbytes_length. replace PB with (PB + 0) by lia.
    apply (cells_rdn s6u_segs m PB PBL); [exact Hpb | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  rewrite fbytes_length in Hrd.
  

  destruct (Crc6u.crc32z_run6u_rl ROM HRL m regs (cs_adler (ds_strm X)) PB
              (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))) SP ra'
              ltac:(rewrite fbytes_length; exact Hrd) Had ltac:(lia) ltac:(rewrite fbytes_length; lia)
              ltac:(rewrite fbytes_length; lia) ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; unfold Crc6u.CRC_FR6U; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length, Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratchE m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6u.CRC_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGSE. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))).
    rewrite A10, Esl. reflexivity. }
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

 

Definition gzx3_pcE (h : gz_header) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrUS.f_deflate + 0x864)) : word) else ((waddr! AddrUS.f_crc32_z) : word).

Lemma gzx3_blkE : forall regs m1 m X G E N C h,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw G ->
  ds_gzhead X = G -> gzx_cellsE m1 G E N C h -> gzx_apartE G E N C h -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x768)) : word) m s6u_rom) (mkst R (gzx3_pcE h) M s6u_rom)
    /\ HREGSE R
    /\ (gzh_hcrc h = 0 -> DIE m1 M (gzx3_stE h X))
    /\ (gzh_hcrc h <> 0 -> M = m /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x78c)) : word)
                         /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw PB /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HP HWF.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA Hp Had.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & _).
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hullE _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_mE m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_apE _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Ct Ctm Cos Ce Cxl Cn Cc.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.
  open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_pending_buf C16.
  zs_cellE Zs (@zsl_adler) Z96.
  apartFE 1%nat 5%nat A15. apartFE 1%nat 6%nat A16.
  unfold gzx3_pcE. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
      [false; false; true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    1-9: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split.
    { intros _. unfold gzx3_stE. rewrite (proj2 (Z.eqb_eq _ _) H0). cbv [negb].
      eapply DI_st_gzindexE; [| reflexivity]. eapply DI_st_statusE; [exact HDI | reflexivity]. }
    split; [intros Hc; exfalso; exact (Hc H0)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    pose proof (FlushPend6u.cell_low4u s6u_segs m (S + 40) (ds_pending X) C40 ltac:(lia) ltac:(lia)) as C40w.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
      [false; false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31)]
      [G; hc32; cs_adler (ds_strm X); PB; ds_pending X].
    5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
     
    1-11: try close1.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_apartsE.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; exfalso; exact (H0 Hc)|].
    split; [intros _; split; [reflexivity|]; repeat (split; [(reg1E HR Hfr)|]); (reg1E HR Hfr)|].
    (fr_weak Hfr).
Qed.

 

Lemma gzx4_blkE : forall regs m1 m X v,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x78c)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DIE m1 M (set_gzindex (set_status (set_strm X (cset_adler (ds_strm X) v)) EXTRA_STATE) 0)
    /\ HREGSE R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HL HP.
  intros regs m1 m X v HDI HRG P10 Hv.
  open_diE HDI. open_hregsE HRG.
  zs_cellE Zs (@zsl_adler) Z96.
  apartFE 1%nat 6%nat A16.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  5: l1sx_cut_sok. 4: l1sx_cut_fb. 3: l1sx_ob_vb. 2: l1sx_ob_pins. 1: l1sx_cut_sc.
   
  1-6: try close1.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_apartsE.
  eexists _, _. split; [exact Hms|].
  split.
  { eapply DI_st_gzindexE; [| reflexivity]. eapply DI_st_statusE; [| reflexivity].
    eapply DI_st_adlerE; [exact HDI | reflexivity | exact Hv]. }
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma pb_putE : forall s c,
  (forall i, 0 <= i < ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
  0 <= ds_pending s < arr_len (ds_pending_buf s) ->
  forall i, 0 <= i < ds_pending (put_byte s c) -> 0 <= arr_get (ds_pending_buf (put_byte s c)) i < 256.
Proof using .
  intros s c Hb Hr i Hi. rewrite DeflateSetters.pending_put_byte in Hi. rewrite DeflateSetters.pending_buf_put_byte.
  destruct (Z.eq_dec i (ds_pending s)) as [->|Ne].
  - rewrite arr_get_set_same by lia. pose proof (wrap8_range c). lia.
  - rewrite arr_get_set_other by lia. apply Hb. lia.
Qed.

Lemma pblen_putE : forall s c, arr_len (ds_pending_buf (put_byte s c)) = arr_len (ds_pending_buf s).
Proof using . intros s c. rewrite DeflateSetters.pending_buf_put_byte. apply arr_len_set. Qed.

Lemma gzx_pb_bytesE : forall h X, ds_pending X = 0 -> 12 <= arr_len (ds_pending_buf X) ->
  forall i, 0 <= i < ds_pending (gzx2_stE h (gzx1_stE h X)) ->
  0 <= arr_get (ds_pending_buf (gzx2_stE h (gzx1_stE h X))) i < 256.
Proof using .
  intros h X H0 HLn. unfold gzx2_stE, gzx1_stE. cbv zeta.
  destruct (gzh_extra h);
    repeat (apply pb_putE;
            [| rewrite ?DeflateSetters.pending_put_byte, ?pblen_putE, ?DeflateSetters.pending_set_strm,
                       ?DeflateSetters.pending_buf_set_strm; lia]);
    rewrite ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_buf_set_strm; intros i Hi; lia.
Qed.

 

Local Abbreviation g57_blkE := (Defl6w_4E.g57_blkE ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_crc0E := (Defl6w_4E.call_crc0E ROM mem S p zp ds flush ra sp HF Crc6u.crc32_null_run6u_ok).

Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

Lemma gzx_hdr_blkE : forall regs m1 m X G E N C h,
  DIE m1 m X -> HREGSE regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  ds_gzhead X = G -> gzx_cellsE m1 G E N C h -> gzx_apartE G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> ds_pending X = 0 -> 12 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DIE m1 M (gzx_stE h X) /\ HREGSE R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HL HP HRL HWF.
  intros regs m1 m X G E N C h HDI HRG P13 P10 EG GC GA Hlv Hsg Hp0 Hpl.
  pose proof HDI as (HB0 & _). pose proof HB0 as (_ & _ & _ & _ & Epbl & _).
  destruct (g57_blkE regs m HRG P13 P10) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A19 & A1 & Hfr1).
  destruct (call_crc0E R1 m1 m X _ HDI HRG1 A11 A1 ltac:(apply ret_ok_even; reflexivity))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
  assert (B19 : getr R2 19 = zw strm) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  destruct (gzx1_blkE R2 m1 M2 X G E N C h HDI2 HRG2 B10 B19 EG GC GA Hlv Hsg ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C19 & Hfr3).
  assert (EG1 : ds_gzhead (gzx1_stE h X) = G)
    by (unfold gzx1_stE; rewrite !DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; exact EG).
  assert (Ex1 : Defl6w_4E.gz_xflE (gzx1_stE h X) = Defl6w_4E.gz_xflE X)
    by (unfold Defl6w_4E.gz_xflE, gzx1_stE; rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte,
          DeflateSetters.level_set_strm, DeflateSetters.strategy_set_strm; reflexivity).
  assert (Hp1 : ds_pending (gzx1_stE h X) = ds_pending X + 8)
    by (unfold gzx1_stE; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  rewrite <- Ex1 in C10.
  destruct (gzx2_blkE R3 m1 M3 (gzx1_stE h X) G E N C h HDI3 HRG3 C10 EG1 GC GA ltac:(lia) ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
  assert (EG2 : ds_gzhead (gzx2_stE h (gzx1_stE h X)) = G)
    by (unfold gzx2_stE; destruct (gzh_extra h); rewrite !DeflateSetters.gzhead_put_byte; exact EG1).
  assert (Hp2 : ds_pending (gzx2_stE h (gzx1_stE h X)) = ds_pending (gzx1_stE h X) + match gzh_extra h with Some _ => 4 | None => 2 end)
    by (unfold gzx2_stE; destruct (gzh_extra h); rewrite !DeflateSetters.pending_put_byte; lia).
  assert (Hpx : 10 <= ds_pending (gzx2_stE h (gzx1_stE h X)) <= 12) by (rewrite Hp2, Hp1; destruct (gzh_extra h); lia).
  assert (Had2 : cs_adler (ds_strm (gzx2_stE h (gzx1_stE h X))) = 0)
    by (unfold gzx2_stE, gzx1_stE; destruct (gzh_extra h); rewrite !DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm;
        reflexivity).
  destruct (gzx3_blkE R4 m1 M4 (gzx2_stE h (gzx1_stE h X)) G E N C h HDI4 HRG4 D10 EG2 GC GA ltac:(lia)
              ltac:(rewrite Had2; lia))
    as (R5 & M5 & Hms5 & HRG5 & H5a & H5b & Hfr5).
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - replace (gzx3_pcE h) with ((waddr! (AddrUS.f_deflate + 0x864)) : word) in Hms5
      by (unfold gzx3_pcE; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact (H5a H0)|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - replace (gzx3_pcE h) with ((waddr! AddrUS.f_crc32_z) : word) in Hms5
      by (unfold gzx3_pcE; rewrite (proj2 (Z.eqb_neq _ _) H0); reflexivity).
    destruct (H5b H0) as (EM5 & E1 & E10 & E11 & E12). subst M5.
    destruct (call_crc_pbE R5 m1 M4 (gzx2_stE h (gzx1_stE h X)) _ HDI4 HRG5 E1 ltac:(apply ret_ok_even; reflexivity)
                E10 E11 E12 ltac:(lia) ltac:(rewrite Had2; lia)
                (gzx_pb_bytesE h X Hp0 ltac:(lia)))
      as (R6 & M6 & Hms6 & HDI6 & HRG6 & F10 & Hfr6 & Hcr).
    destruct (gzx4_blkE R6 m1 M6 (gzx2_stE h (gzx1_stE h X)) _ HDI6 HRG6 F10 ltac:(lia))
      as (R7 & M7 & Hms7 & HDI7 & HRG7 & Hfr7).
    exists R7, M7.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|];
            eapply msteps_trans; [exact Hms6 | exact Hms7]|].
    split.
    { eapply DI_eqstE; [exact HDI7|]. unfold gzx_stE, gzx3_stE. rewrite (proj2 (Z.eqb_neq _ _) H0). cbv [negb].
      unfold crc_pending. rewrite Z.sub_0_r. reflexivity. }
    split; [exact HRG7|].
    intros r Hr. frx Hfr7. frx Hfr6. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
