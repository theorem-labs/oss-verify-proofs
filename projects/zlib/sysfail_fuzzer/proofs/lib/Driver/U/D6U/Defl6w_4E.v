(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6w_4E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflateHdr4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_4b Crc6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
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
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6w_4.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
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


Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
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
 
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := (symex_cbn; symex_auto); ob_tail.
Local Ltac ob_sok_a := cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac ob_sok_b :=
  (try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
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
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac runE fuel dirs rds vbx pvx := run_genE HPINSE fuel dirs rds vbx pvx.

Local Ltac run_open fuel dirs rds vbx pvx := run_gen_open HPINSE fuel dirs rds vbx pvx.
 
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


 

 
Definition dfCw4E : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0x260)); (addr! (AddrUS.f_deflate + 0xe2c)); (addr! (AddrUS.f_deflate + 0xf1c));
       AddrUS.f_crc32; AddrUS.f_flush_pending] [].

Local Ltac runw pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCw4E fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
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
    symex_open s6u_segs dfCw4E fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Hypothesis CRC0 : Crc6u.crc32_null_run6u.

 



Definition gz_stE (s : deflate_state) : deflate_state := RefDeflateHdr4.gzip_s3_spec s.

Lemma gz_hdr_specE : forall s, deflate_gzip_header s =
  (let s := flush_pending (gz_stE s) in
   if negb (Z.eqb (ds_pending s) 0) then (set_last_flush s (-1), Some Z_OK) else (s, None)).
Proof. intros s. exact (RefDeflateHdr4.deflate_gzip_header_spec s). Qed.

 
Definition gz_xflE (X : deflate_state) : Z :=
  if Z.eqb (ds_level X) 9 then 2
  else if Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2 then 4
  else 0.

Definition gz_stxE (X : deflate_state) : deflate_state :=
  set_status (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) 0) 0) 0) 0) 0) (gz_xflE X)) OS_CODE) BUSY_STATE.

Lemma gz_st_xE : forall X, gz_stE X = gz_stxE X.
Proof.
  intros X. unfold gz_stE, RefDeflateHdr4.gzip_s3_spec, gz_stxE, gz_xflE. cbv zeta.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm.
  reflexivity.
Qed.

 
Lemma xfl_machE : forall X, ds_level X <> 9 ->
  gz_xflE X mod 2 ^ 8 = (Z.lor (if ds_level X <? 2 then 1 else 0) (Z.lxor (if ds_strategy X <? 2 then 1 else 0) 1) * 2 ^ 2) mod 2 ^ 8.
Proof.
  intros X H9. unfold gz_xflE, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level X) 2), (Z.leb_spec 2 (ds_strategy X)), (Z.ltb_spec (ds_strategy X) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.

 
Lemma DI_put_byteE : forall m1 m X v a1 a2 c c',
  DIE m1 m X -> a1 = S + 40 -> v = ds_pending X + 1 -> a2 = PB + ds_pending X -> 0 <= ds_pending X < PBL ->
  c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DIE m1 (wbytes (wbytes m (zw a1) (Z_to_le_bytes 8 v)) (zw a2) (Z_to_le_bytes 1 c)) (put_byte X c').
Proof.
  intros m1 m X v a1 a2 c c' HDI Ha1 Hv Ha2 Hp Hc. subst v.
  pose proof (DI_st_pendingE ROM mem S p zp ds _ _ sp _ _ HH m1 m X (ds_pending X + 1) a1 HDI Ha1) as H1.
  pose proof (DI_st_pbE ROM mem S p zp ds _ _ sp _ _ HH m1 _ (set_pending X (ds_pending X + 1)) a2 (ds_pending X) c c' H1 Ha2 Hp Hc)
    as H2.
  eapply DI_eqstE; [exact H2|]. unfold put_byte. destruct X. reflexivity.
Qed.

 

Lemma d57_blkE : forall regs m,
  HREGSE regs -> getr regs 13 = zw 57 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x150)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = getr regs 10 /\ getr R 13 = zw 57
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13. open_minE. open_hregsE HRG.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 57)] 8%nat
    [false; true] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1E HR Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
Qed.

Lemma g57_blkE : forall regs m,
  HREGSE regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_crc32) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw 0 /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 19 = zw strm
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x27c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG P13 P10. open_minE. open_hregsE HRG.
  runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (13, ELit 57); (10, EVar 35%nat)] 12%nat
    [false] NoReads NoBounds (@nil Z). 5: ob_sok_a. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 1: ob_sc_b.
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

Lemma call_crc0E : forall regs m1 m X (ra' : word),
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw 0 -> getr regs 1 = ra' -> ret_ok ra' ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_crc32) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DIE m1 M X /\ HREGSE R /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI HRG P11 P1 Hret. pose proof HRG as (P8 & P2 & P9 & P18).
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  destruct (CRC0 m regs SP ra' ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia) Hret P1 P2 P11)
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratchE m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6u.CRC_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGSE. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split; [exact A10 | exact Hfr].
Qed.

 

Local Ltac gzsc L9 :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | exact (xfl_machE _ L9)
        | unfold gz_xflE; rewrite L9; reflexivity
        | vm_compute; reflexivity ].

Local Ltac gz_di HDI L9 :=
  unfold gz_stxE;
  eapply DI_st_statusE; [| lia];
  do 10 (eapply DI_put_byteE; [| gzsc L9 | gzsc L9 | gzsc L9 | gzsc L9 | gzsc L9]);
  eapply DI_st_adlerE; [exact HDI | lia | unfold crc32_init; lia].

Lemma gz_hdr_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw 0 -> getr regs 19 = zw strm ->
  ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 10 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x27c)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DIE m1 M (gz_stE X)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x83c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 P19 Hgz Hlv Hsg Hp0 Hp10. rewrite (gz_st_xE X). open_diE HDI. open_hregsE HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_pending_buf C16.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite Hgz in C56.
  sc_cellE Hsc ds6u_level C196. sc_cellE Hsc ds6u_strategy C200.
  zs_cellE Zs (@zsl_adler) Z96.
  apartFE 1%nat 5%nat A15. apartFE 1%nat 6%nat A16.
  

  destruct (Z.eq_dec (ds_level X) 9) as [L9|L9].
  - rewrite L9 in C196.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0); (19, EVar 35%nat)] 400%nat
      [true; false; false; false; false; false; false; false; false; true;
       false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       false; false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EVar 36); RVal (ELit 0); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62)] [PB; ds_pending X]. 5: ob_sok_a. 21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 38: ob_sc_b. 37: ob_sc_b. 36: ob_sc_b. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_apartsE.
    ex2E. split; [exact Hms|]. split; [gz_di HDI L9|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
  - runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0); (19, EVar 35%nat)] 400%nat
      [true; false; false; false; false; false; false; false; false; true;
       false; false; false; false; false; false; false; false; false; false; false; false; false; false; false;
       true; false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EVar 36); RVal (ELit 0); RVal (EVar 38); RVal (EVar 39)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 31); (39%nat, 2 ^ 31)] [PB; ds_pending X; ds_level X; ds_strategy X]. 5: ob_sok_a. 21: ob_sok_b. 20: ob_sok_b. 19: ob_sok_b. 18: ob_sok_b. 17: ob_sok_b. 16: ob_sok_b. 15: ob_sok_b. 14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 39: ob_sc_b. 38: ob_sc_b. 37: ob_sc_b. 36: ob_sc_b. 35: ob_sc_b. 34: ob_sc_b. 33: ob_sc_b. 32: ob_sc_b. 31: ob_sc_b. 30: ob_sc_b. 29: ob_sc_b. 28: ob_sc_b. 27: ob_sc_b. 26: ob_sc_b. 25: ob_sc_b. 24: ob_sc_b. 23: ob_sc_b. 22: ob_sc_b. 21: ob_sc_b. 20: ob_sc_b. 19: ob_sc_b. 18: ob_sc_b. 17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    clear_apartsE.
    ex2E. split; [exact Hms|]. split; [gz_di HDI L9|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 

Definition pend3_pcE (X : deflate_state) : word :=
  if ds_pending X =? 0 then ((waddr! (AddrUS.f_deflate + 0xe2c)) : word) else ((waddr! (AddrUS.f_deflate + 0xf1c)) : word).

Lemma fpret3_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 0 <= ds_pending X < 2 ^ 63 -> ds_status X = 113 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x83c)) : word) m s6u_rom) (mkst R (pend3_pcE X) m s6u_rom)
    /\ HREGSE R
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hpd Hst. open_diE HDI. open_hregsE HRG.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_status C8. rewrite Hst in C8.
  unfold pend3_pcE. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
  - rewrite Hz in C40.
    runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 16%nat
      [false; true; false; false] [RVal (ELit 0); RVal (ELit 113)] NoBounds (@nil Z). 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - runw_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 8%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 63)] [ds_pending X]. 5: ob_sok_a. 6: ob_sok_b. 5: ob_sok_b. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a. 2: ob_sc_b. 1: ob_sc_b.
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

 

Lemma gz_blk_wE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm ->
  ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 10 <= PBL ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DIE m1 M (gz_stE X)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0x83c)) : word)
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 Hgz Hlv Hsg Hp0 Hp10.
  destruct (g57_blkE regs m HRG P13 P10) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & A19 & A1 & Hfr1).
  destruct (call_crc0E R1 m1 m X _ HDI HRG1 A11 A1 ltac:(apply ret_ok_even; reflexivity))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
  assert (B19 : getr R2 19 = zw strm) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  destruct (gz_hdr_blkE R2 m1 M2 X HDI2 HRG2 B10 B19 Hgz Hlv Hsg Hp0 Hp10)
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C1 & Hfr3).
  exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HRG3|]. split; [exact C10|]. split; [exact C1|].
  intros r Hr.
  rewrite (Hfr3 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
          (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)),
          (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
  reflexivity.
Qed.

End Walk.
End FXG.
