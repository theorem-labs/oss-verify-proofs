(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6u_E8E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Defl6u_2.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_1E Defl6u_2 Defl6u_2E Defl6u_3 Defl6u_3E TrAlign6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_4b.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Defl6u_E8.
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
Local Ltac ob_fb_left := idtac.   


Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

 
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


 
Hypothesis TALIGN : tr_align_run6u.

 
Definition dfC8E : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0x84)); (addr! (AddrUS.f_deflate + 0x110)); (addr! (AddrUS.f_deflate + 0x14c)); (addr! (AddrUS.f_deflate + 0x150)); (addr! (AddrUS.f_deflate + 0x174)); (addr! (AddrUS.f_deflate + 0x204)); (addr! (AddrUS.f_deflate + 0x23c)); (addr! (AddrUS.f_deflate + 0x250)); (addr! (AddrUS.f_deflate + 0x260));
       (addr! (AddrUS.f_deflate + 0xe2c)); (addr! (AddrUS.f_deflate + 0xe3c)); (addr! (AddrUS.f_deflate + 0xe44)); (addr! (AddrUS.f_deflate + 0xec8)); (addr! (AddrUS.f_deflate + 0xf1c)); (addr! (AddrUS.f_deflate + 0xf20)); (addr! (AddrUS.f_deflate + 0xf28)); (addr! (AddrUS.f_deflate + 0xfec)); (addr! (AddrUS.f_deflate + 0xff4)); (addr! (AddrUS.f_deflate + 0x11c8)); (addr! (AddrUS.f_deflate + 0x11e0)); (addr! (AddrUS.f_deflate + 0x11ec)); (addr! (AddrUS.f_deflate + 0x11f4));
       AddrUS.f_flush_pending; AddrUS.f_putShortMSB; AddrUS.f_adler32; AddrUS.f_deflate_slow; (addr! (AddrUS.f_deflate + 0x1224)); AddrUS.f__tr_stored_block; AddrUS.f_memset;
       AddrUS.f__tr_align] [].
Local Ltac run8 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfC8E fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

 
 
 

 
Lemma bd5_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw (bs_code block_done) -> flush = 5 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf5. open_diE HDI. open_hregsE HRG. cbn [bs_code] in P10.
  rewrite Hf5 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 5); (10, ELit 1)] 20%nat
    [true; false; false; true] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Lemma bd1_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw (bs_code block_done) -> flush = 1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f__tr_align) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xf10)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf1. open_diE HDI. open_hregsE HRG. cbn [bs_code] in P10.
  rewrite Hf1 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 1); (10, ELit 1)] 20%nat
    [true; false; false; false; false] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Lemma bd1b_blkE : forall regs m,
  HREGSE regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xf10)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG. open_minE. open_hregsE HRG.
  run8 HPINSE 8%nat NoDirs NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Lemma bd2_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 10 = zw (bs_code block_done) -> flush = 2 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f__tr_stored_block) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xf64)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf2. open_diE HDI. open_hregsE HRG. cbn [bs_code] in P10.
  rewrite Hf2 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 2); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Lemma bd2b_blkE : forall regs m,
  HREGSE regs -> flush = 2 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xf64)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_flush_pending) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG Hf2. open_minE. open_hregsE HRG. rewrite Hf2 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 2)] 10%nat [true] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
Lemma bd_e8E : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 0 <= flush <= 5 -> flush <> 4 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xff4)) : word) m s6u_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hfl Hf4. open_minE.
  run8 [(2, EVar 33%nat); (11, EVar 34%nat)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [reg1E HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Lemma ta_keepsE : forall X,
  ds_window (tr_align X) = ds_window X /\ ds_prev (tr_align X) = ds_prev X /\ ds_head (tr_align X) = ds_head X
  /\ ds_strm (tr_align X) = ds_strm X /\ ds_w_size (tr_align X) = ds_w_size X /\ ds_hash_size (tr_align X) = ds_hash_size X
  /\ ds_lit_bufsize (tr_align X) = ds_lit_bufsize X.
Proof.
  intros X. rewrite tr_align_eq.
  assert (K : forall s v l, ds_window (send_bits s v l) = ds_window s /\ ds_prev (send_bits s v l) = ds_prev s
                /\ ds_head (send_bits s v l) = ds_head s /\ ds_strm (send_bits s v l) = ds_strm s
                /\ ds_w_size (send_bits s v l) = ds_w_size s /\ ds_hash_size (send_bits s v l) = ds_hash_size s
                /\ ds_lit_bufsize (send_bits s v l) = ds_lit_bufsize s).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T];
      [rewrite send_bits_flush_eq by exact T | rewrite send_bits_keep_eq by lia]; repeat split; reflexivity. }
  assert (KB : forall s, ds_window (bi_flush s) = ds_window s /\ ds_prev (bi_flush s) = ds_prev s
                /\ ds_head (bi_flush s) = ds_head s /\ ds_strm (bi_flush s) = ds_strm s
                /\ ds_w_size (bi_flush s) = ds_w_size s /\ ds_hash_size (bi_flush s) = ds_hash_size s
                /\ ds_lit_bufsize (bi_flush s) = ds_lit_bufsize s).
  { intros s. unfold bi_flush, put_short, put_byte. cbv zeta.
    destruct (ds_bi_valid s =? 16); [|destruct (8 <=? ds_bi_valid s)]; repeat split; reflexivity. }
  destruct (KB (send_bits (send_bits X 2 3) 0 7)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  destruct (K (send_bits X 2 3) 0 7) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  destruct (K X 2 3) as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; congruence.
Qed.

Definition FtaE : franges := [(S, ds6_SIZE); (PB, PBL)].

Lemma call_taE : forall regs m1 m X (ra' : word),
  DIE m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_align X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f__tr_align) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DIE m1 m' (tr_align X)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6u in Hsp.
  unfold mapped, DEFL_K6u, DEFL_FR6u in MF.
  pose proof (BRH_dE _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  apartFE 0%nat 1%nat A01. apartFE 0%nat 5%nat A05. apartFE 1%nat 5%nat A15.
  assert (HBRH : BRH FtaE S p PBL).
  { unfold BRH, FtaE, ds6_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  destruct (TALIGN FtaE m m S p PBL X ra' regs HBRH Hret (BR_self s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc _ FtaE _ _ _ _ _ _ HB)
              HBI Hroom (DeflKit6uE.UBT_dE _ _ _ _ _ _ _ _ _ _ _ HH) P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6U_TR_ALIGN in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp DEFL_K6u) FtaE mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold FtaE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_FdE; unfold DEFL_K6u; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges FtaE (bv_unsigned x) -> m x <> None).
  { unfold FtaE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx]. }
  destruct (ta_keepsE X) as (Kw & Kp & Kh & Ks & Kws & Khs & Klb).
  split.
  { split; [exact HB2|].
    split; [| rewrite Kws, Khs, Klb; exact (conj Ews (conj Ehs Elbs))].
    rewrite Kw, Kp, Kh, Ks.
    eapply (RZ_agreeE _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ FtaE HR Hag); try exact HGR'; try exact HFM.
    - unfold FtaE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_GDoE; unfold DEFL_K6u, DEFL_FR6u; lia.
    - apartFE 1%nat 2%nat A12. apartFE 2%nat 5%nat A25. unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartFE 1%nat 3%nat A13. apartFE 3%nat 5%nat A35. unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartFE 1%nat 4%nat A14. apartFE 4%nat 5%nat A45. unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartFE 1%nat 6%nat A16. apartFE 5%nat 6%nat A56. unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartFE 1%nat 7%nat A17. apartFE 5%nat 7%nat A57. unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6u_segs FtaE m m' a w v Hag); [| lia | lia | exact Hc].
  unfold FtaE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

 
 
 
 

Lemma prob_blkhE : forall regs m1 m X,
  DIE m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status X <> 666) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  cs_avail_in (ds_strm X) = 0 ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x84)) : word) m s6u_rom) (mkst R (Defl6u_2E.prob_pcE X) M s6u_rom)
    /\ DIE m1 M (set_last_flush X flush)
    /\ HREGSE R /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 12 = zw (ds_last_flush X)
    /\ (ds_pending X <> 0 -> getr R 1 = ((waddr! (AddrUS.f_deflate + 0x110)) : word))
    /\ (forall r : reg, reg_in r [1; 9; 12; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI P8 P2 P10 P11 P13 Hf Hf0 Hst Hai Hao Hpd HAI0 Hlf. open_diE HDI.
  zs_cellE Zs (@zsl_next_out) C24. zs_cellE Zs (@zsl_avail_in) C8. zs_cellE Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  zs_cellE Zs (@zsl_avail_out) C32.
  sc_cellE Hsc ds6u_pending C40. sc_cellE Hsc ds6u_last_flush C76.
  assert (RD76 : exists bs, rdn s6u_segs m (zw (S + 76)) 4 = Some bs /\ bytes_le_to_Z bs = ds_last_flush X mod 2 ^ 32)
    by exact (cell_read_at s6u_segs m (S + 76) 4 _ _ C76 eq_refl).
  pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 32) ltac:(lia)) as Hlfm.
  pose proof (Defl6u_2E.sx32_of_modE (ds_last_flush X) Hlf) as Hsx.
  pose proof (zrh_OE _ _ _ _ _ _ _ HL) as HO.
  apartFE 1%nat 6%nat A16.
  unfold Defl6u_2E.prob_pcE.
  Local Ltac pro_b_finh Hms HDI HR Hfr Hsx :=
    clear_apartsE; rewrite ?le_bytes_sx32 in Hms;
    di_fwdE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush];
    ex2E; split; [exact Hms|]; split; [the_DIE|];
    split; [unfold HREGSE; repeat split; reg1E HR Hfr|];
    split; [reg1E HR Hfr|]; split; [reg1E HR Hfr|]; split; [reg1E HR Hfr|]; split; [reg1E HR Hfr|];
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; rewrite Hsx; reflexivity|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1E HR Hfr]|];
    fr_weak Hfr.
  destruct (Z.eq_dec flush 4) as [Ef|Ef4].
  -  
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hp0|Hpn]; [rewrite Hp0 in *|];
      (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|]).
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; true; false; true]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + exfalso; exact (Hnz HAI0).
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; true; false; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + exfalso; exact (Hnz HAI0).
  -  
    pose proof (Hf0 Ef4) as Hs6.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hp0|Hpn]; [rewrite Hp0 in *|];
      (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|]).
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; false; true; false; true]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + exfalso; exact (Hnz HAI0).
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; false; true; false; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + exfalso; exact (Hnz HAI0).
Qed.

 
 
 
 

 
Lemma rank_code_lfE : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 64 (szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1 - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9)) = RANK lf.
Proof.
  intros lf H. rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) 9).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = 9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (Defl6u_2.szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1 - c) (lf * 2 - c)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap32_small by lia. rewrite szwrap64_small by lia.
  unfold RANK. destruct (Z.ltb_spec 4 lf); lia.
Qed.

Lemma rank_code_fE : forall f, 0 <= f <= 5 ->
  szwrap 64 (szwrap 32 (Z.land ((if 0 <? (f + -5) mod 2 ^ 64 then 1 else 0) + -1) (-9) + f * 2 ^ 1)) = RANK f.
Proof.
  intros f H. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.

Lemma pend0h_blkE : forall regs m X,
  HREGSE regs -> getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 12 = zw (ds_last_flush X) -> getr regs 11 = zw flush ->
  0 <= flush <= 5 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> - 2 ^ 30 <= ds_last_flush X < 2 ^ 30 ->
  (cs_avail_in (ds_strm X) = 0 -> flush <> 4 -> RANK (ds_last_flush X) < RANK flush) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x150)) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m X HRG P14 P12 P11 Hf Hai Hlf Hrk. open_minE. open_hregsE HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in P14.
    rewrite <- zw_mod in P12.
    pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 64) ltac:(lia)) as Hlb.
    destruct (Z.eq_dec flush 4) as [Ef|Ef4].
    + run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
        [true; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
      1: apply Defl6u_2.rank_chk1; exact Hlf.
      1: apply Defl6u_2.rank_chk2; exact Hlf.
      ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
    + pose proof (Hrk Hz Ef4) as Hr.
      run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
        [true; false; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
      1: apply Defl6u_2.rank_chk1; exact Hlf.
      1: apply Defl6u_2.rank_chk2; exact Hlf.
      1: rewrite (rank_code_lfE _ Hlf), (rank_code_fE _ Hf); exact Hr.
      ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
  - run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (14, EVar 36%nat)] 4%nat
      [false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1E. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1E HR Hfr|]). fr_weak Hfr.
Qed.

 
 
 

 
Lemma got_errmsg_cellE : forall m, rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 -> cell s6u_segs m (0 + AddrUS.a_deflate_2) 8 AddrUS.d_z_errmsg.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + AddrUS.a_deflate_2))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma errmsg7_cellE : forall m, rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 -> cell s6u_segs m (0 + (AddrUS.d_z_errmsg + 56)) 8 AddrUS.d_lit_zerr_buffer_error.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + (AddrUS.d_z_errmsg + 56)))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma zsl_upd_msgE : forall mem' strm' p' S' st v,
  zsl_scalars s6u_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6u_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6u_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioE : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgE : forall m1 m X v a, DIE m1 m X -> a = strm + 48 ->
  DIE m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioE (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgE m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

 
Lemma rerr_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 14 = zw 0 -> getr regs 12 = zw (ds_last_flush ds) -> getr regs 11 = zw flush ->
  0 <= flush <= 5 -> flush <> 4 -> - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 -> RANK flush <= RANK (ds_last_flush ds) ->
  rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DIE m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)))
    /\ HREGSE R /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P14 P12 P11 Hf Hf4 Hlf Hrk HR0 HMSG. open_diE HDI. open_hregsE HRG.
  pose proof (got_errmsg_cellE m HR0) as CG. pose proof (errmsg7_cellE m HR0) as CE.
   
  let a' := eval vm_compute in (AddrUS.d_z_errmsg + 56) in
  change (cell s6u_segs m (0 + a') 8 AddrUS.d_lit_zerr_buffer_error) in CE.
  rewrite <- zw_mod in P12.
  pose proof (Z.mod_pos_bound (ds_last_flush ds) (2 ^ 64) ltac:(lia)) as Hlb.
  run_open_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 48%nat
    [true; false; false; false; false; true] [RVal (ELit AddrUS.d_z_errmsg); RVal (ELit AddrUS.d_lit_zerr_buffer_error)]
    [(36%nat, 2 ^ 64)] [ds_last_flush ds mod 2 ^ 64].
  5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  1: apply Defl6u_2.rank_chk1; exact Hlf.
  1: apply Defl6u_2.rank_chk2; exact Hlf.
  1: rewrite (rank_code_lfE _ Hlf), (rank_code_fE _ Hf); exact Hrk.
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
      pose proof (DI_st_msgE m1 M0 X (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1
  end.
  rewrite HMSG in HD1.
  ex2E. split; [exact Hms|]. split; [exact HD1|]. split; [hregs_via HRG Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
