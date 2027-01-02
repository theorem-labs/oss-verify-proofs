(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_2 to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_4b Crc6u Defl6w_4 Defl6x_1 FlushPend6u.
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
Local Ltac ob_vb_pre := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end.
Local Ltac ob_vb_one := (try exact I; symex_auto); ob_tail. Local Ltac ob_sok_a := try exact I; unfold rg_goal; cbn [fst snd]; symex_cbn; repeat match goal with | |- context [Z.to_nat ?e] => let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end. Local Ltac ob_sok_b := try (split; [lia|]). Local Ltac ob_sok_c := symex_auto; ob_tail.

 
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


 
Definition dfCx2 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0xd94)); (addr! (AddrUS.f_deflate + 0xe2c)); (addr! (AddrUS.f_deflate + 0xf1c));
       AddrUS.f_crc32; AddrUS.f_crc32_z; AddrUS.f_flush_pending; AddrUS.f_memcpy] [].

Local Ltac runw pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx2 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_put_byte := (Defl6w_4.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gzx_cell_m := (Defl6x_1.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1.gzx_apart S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_crc0 := (Defl6w_4.call_crc0 ROM mem S p zp ds flush ra sp HF Crc6u.crc32_null_run6u_ok).

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite Defl6x_1.land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

 

Definition HI (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X < 8 /\ 0 <= ds_bi_buf X < 2 ^ 16 /\ ds_pending_out X = 0
  /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64.

Lemma tfb_id : forall X, 0 <= ds_bi_valid X < 8 -> tr_flush_bits X = X.
Proof.
  intros X H. unfold tr_flush_bits, bi_flush.
  rewrite (proj2 (Z.eqb_neq (ds_bi_valid X) 16) ltac:(lia)), (proj2 (Z.leb_gt 8 (ds_bi_valid X)) ltac:(lia)).
  reflexivity.
Qed.

Lemma fp_pre_HI : forall X, HI X -> 0 <= ds_pending X <= PBL -> PBL < 2 ^ 31 -> FlushPend6u.fp_pre ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPend6u.fp_pre. cbv zeta. rewrite (tfb_id X B1).
  destruct (FlushPend6u.fp_len_equ X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

Lemma HI_put_byte : forall X c, HI X -> HI (put_byte X c).
Proof.
  intros X c (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_put_byte, DeflateSetters.bi_buf_put_byte, DeflateSetters.pending_out_put_byte,
          DeflateSetters.strm_put_byte. repeat split; lia.
Qed.

Lemma HI_adler : forall X v, HI X -> HI (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros X v (B1 & B2 & Po & Av & Tt). unfold HI.
  rewrite DeflateSetters.bi_valid_set_strm, DeflateSetters.bi_buf_set_strm, DeflateSetters.pending_out_set_strm,
          DeflateSetters.strm_set_strm. revert Av Tt. destruct (ds_strm X). cbn. intros. repeat split; lia.
Qed.

Lemma HI_status : forall X v, HI X -> HI (set_status X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_gzindex : forall X v, HI X -> HI (set_gzindex X v).
Proof. intros X v H. destruct X. exact H. Qed.

Lemma HI_flush : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 -> ds_pending (flush_pending X) = 0 -> HI (flush_pending X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [intros _; exact HX|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end;
     intros H0; [| dsred in H0; lia]);
    unfold HI; dsred; cbn [cs_avail_out cs_total_out cset_avail_out cset_total_out];
    rewrite ?DeflateSetters.cs_avail_out_cs_emit, ?DeflateSetters.cs_total_out_cs_emit; repeat split;
    rewrite ?wrap64_mod; try lia;
    apply Z.mod_pos_bound; lia.
Qed.

 

Definition hc_bytes (X : deflate_state) : deflate_state :=
  let a := cs_adler (ds_strm X) in
  let s := put_byte (put_byte X (Z.land a 255)) (Z.land (Z.shiftr a 8) 255) in
  set_strm s (cset_adler (ds_strm s) crc32_init).

Definition hc_fin (s : deflate_state) : deflate_state * bool :=
  let x := flush_pending (set_status s BUSY_STATE) in (x, negb (ds_pending x =? 0)).

Definition gzx_hcrc (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  if negb (gzh_hcrc h =? 0) then
    if ds_pending_buf_size X <? ds_pending X + 2 then
      let x := flush_pending X in
      if negb (ds_pending x =? 0) then (x, true) else hc_fin (hc_bytes x)
    else hc_fin (hc_bytes X)
  else hc_fin X.

Lemma gzx_hcrc_eq : forall h X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state h X = let '(st, b) := gzx_hcrc h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_hcrc_state. rewrite Hs, Z.eqb_refl.
  unfold gzx_hcrc, hc_fin, hc_bytes, need_room.
  destruct (gzh_hcrc h =? 0); cbn [negb];
    [ | destruct (ds_pending_buf_size X <? ds_pending X + 2); [destruct (ds_pending (flush_pending X) =? 0) |]];
    cbv beta iota zeta; cbn [negb];
    repeat match goal with |- context [if (?a =? 0) then _ else _] => destruct (a =? 0) end; reflexivity.
Qed.

 

 
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

 
Lemma hc0_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_hcrc h = 0 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd50)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_status X BUSY_STATE) /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe24)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA H0.
  hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32.
  assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
    [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition hc1_pc (X : deflate_state) : word :=
  if ds_pending_buf_size X <? ds_pending X + 2 then ((waddr! AddrUS.f_flush_pending) : word)
  else ((waddr! (AddrUS.f_deflate + 0xd94)) : word).

Lemma hc1_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_hcrc h <> 0 -> 0 <= ds_pending X < 2 ^ 62 -> 0 <= ds_pending_buf_size X < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd50)) : word) m s6u_rom) (mkst R (hc1_pc X) m s6u_rom)
    /\ HREGS R /\ getr R 11 = zw strm /\ getr R 12 = zw (ds_pending X)
    /\ (ds_pending_buf_size X < ds_pending X + 2 ->
        getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xd84)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA H0 Hp Hpb.
  hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32.
  assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
  assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
    by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold hc1_pc. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Lb|Lb].
  - runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 32); (38%nat, 2 ^ 62); (39%nat, 2 ^ 62)]
      [G; hc32; ds_pending X; ds_pending_buf_size X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 32); (38%nat, 2 ^ 62); (39%nat, 2 ^ 62)]
      [G; hc32; ds_pending X; ds_pending_buf_size X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

 
Definition pend_pc (X : deflate_state) (pc0 : word) : word :=
  if ds_pending X =? 0 then pc0 else ((waddr! (AddrUS.f_deflate + 0xf1c)) : word).

Lemma hcb_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_pending X < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd84)) : word) m s6u_rom)
                    (mkst R (pend_pc X ((waddr! (AddrUS.f_deflate + 0xd94)) : word)) m s6u_rom)
    /\ HREGS R /\ (ds_pending X = 0 -> getr R 11 = zw strm /\ getr R 12 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

 
Lemma hcc_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw strm -> getr regs 12 = zw (ds_pending X) ->
  0 <= ds_pending X -> ds_pending X + 2 <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd94)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_crc32) : word) M s6u_rom)
    /\ DI m1 M (put_byte (put_byte X (Z.land (cs_adler (ds_strm X)) 255)) (Z.land (Z.shiftr (cs_adler (ds_strm X)) 8) 255))
    /\ HREGS R /\ getr R 11 = zw 0 /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe0c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 P12 Hp0 Hp2 Had.
  open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56.
  runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 35%nat); (12, EVar 38%nat)] 200%nat
    [false; false; false; false; false; false] [RVal (EVar 36); RVal (EVar 37)]
    [(36%nat, 2 ^ 63); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [PB; cs_adler (ds_strm X); ds_pending X].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [(repeat (eapply DI_put_byte; [| gx2sc | gx2sc | gx2sc | gx2sc | gx2sc]); exact HDI)|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 
Lemma hcd_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw 0 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe0c)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_strm X (cset_adler (ds_strm X) 0)) BUSY_STATE) /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xe24)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, ELit 0)] 100%nat
    (@nil bool) NoReads NoBounds (@nil Z).
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [| reflexivity]; eapply DI_st_adler; [exact HDI | reflexivity | lia]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 
Lemma hce_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_pending X < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xe24)) : word) m s6u_rom)
                    (mkst R (pend_pc X ((waddr! (AddrUS.f_deflate + 0xe2c)) : word)) m s6u_rom)
    /\ HREGS R /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0)] NoBounds (@nil Z).
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
  - runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma fp_counts : forall X, HI X -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= ds_pending (flush_pending X) <= ds_pending X /\ cs_adler (ds_strm (flush_pending X)) = cs_adler (ds_strm X).
Proof.
  intros X HX Hp. pose proof HX as (B1 & B2 & Po & Av & Tt).
  unfold flush_pending. rewrite (tfb_id X B1). cbv zeta. rewrite wrap32_mod, (Z.mod_small (ds_pending X)) by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [L|L];
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [Z0|Z0] end;
     [split; [lia | reflexivity]|]);
    dsred;
    (match goal with |- context [if ?a =? 0 then _ else _] => destruct (Z.eqb_spec a 0) as [P0|P0] end);
    dsred; cbn [cs_adler cset_avail_out cset_total_out]; rewrite ?DeflateSetters.cs_adler_cs_emit; split; lia.
Qed.

Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u HH
                                 ltac:(unfold DEFL_K6u, DEFL_FR6u; lia) ltac:(unfold DEFL_FR6u; lia) MEMCPY TFBITS).

 

Definition ret_pc (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) else pc0.

Lemma pend_ret_pc : forall x pc0, pend_pc x pc0 = ret_pc (negb (ds_pending x =? 0)) pc0.
Proof. intros x pc0. unfold pend_pc, ret_pc. destruct (ds_pending x =? 0); reflexivity. Qed.

 
Lemma hc_tail : forall regs m1 m Y,
  DI m1 m Y -> HREGS regs -> getr regs 11 = zw strm -> getr regs 12 = zw (ds_pending Y) -> HI Y ->
  0 <= ds_pending Y -> ds_pending Y + 2 <= PBL -> PBL < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd94)) : word) m s6u_rom)
                    (mkst R (ret_pc (snd (hc_fin (hc_bytes Y))) ((waddr! (AddrUS.f_deflate + 0xe2c)) : word)) M s6u_rom)
    /\ DI m1 M (fst (hc_fin (hc_bytes Y))) /\ HREGS R
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y HDI HRG P11 P12 HY Hp0 Hp2 HPL Had.
  destruct (hcc_blk regs m1 m Y HDI HRG P11 P12 Hp0 Hp2 Had) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A11 & A1 & Hfr1).
  destruct (call_crc0 R1 m1 M1 _ _ HDI1 HRG1 A11 A1 ltac:(apply ret_ok_even; reflexivity))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
  destruct (hcd_blk R2 m1 M2 _ HDI2 HRG2 B10) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C1 & Hfr3).
  set (Y3 := set_status (set_strm (put_byte (put_byte Y (Z.land (cs_adler (ds_strm Y)) 255))
                                            (Z.land (Z.shiftr (cs_adler (ds_strm Y)) 8) 255))
                                  (cset_adler (ds_strm (put_byte (put_byte Y (Z.land (cs_adler (ds_strm Y)) 255))
                                                                  (Z.land (Z.shiftr (cs_adler (ds_strm Y)) 8) 255))) 0))
                        BUSY_STATE) in *.
  assert (HI3 : HI Y3) by (subst Y3; apply HI_status, HI_adler, HI_put_byte, HI_put_byte; exact HY).
  assert (P3 : ds_pending Y3 = ds_pending Y + 2)
    by (subst Y3; dsred; rewrite !DeflateSetters.pending_put_byte; lia).
  destruct (call_fp R3 m1 M3 Y3 _ HDI3 C10 (proj1 (proj2 HRG3)) C1 ltac:(apply ret_ok_even; reflexivity)
              (fp_pre_HI Y3 HI3 ltac:(lia) HPL))
    as (R4 & M4 & Hms4 & HDI4 & D2 & D1 & Hfr4).
  assert (HRG4 : HREGS R4) by hregs_via HRG3 Hfr4.
  pose proof (fp_counts Y3 HI3 ltac:(lia)) as (Fp & _).
  destruct (hce_blk R4 m1 M4 (flush_pending Y3) HDI4 HRG4 ltac:(lia)) as (R5 & Hms5 & HRG5 & Hfr5).
  assert (EY : fst (hc_fin (hc_bytes Y)) = flush_pending Y3 /\ snd (hc_fin (hc_bytes Y)) = negb (ds_pending (flush_pending Y3) =? 0))
    by (unfold hc_fin, hc_bytes; subst Y3; split; reflexivity).
  destruct EY as (EY1 & EY2). rewrite EY1, EY2. rewrite pend_ret_pc in Hms5.
  exists R5, M4.
  split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
          eapply msteps_trans; [exact Hms4 | exact Hms5]|].
  split; [exact HDI4|]. split; [exact HRG5|].
  intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

Lemma hcrc_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  HI X -> 0 <= ds_pending X <= PBL -> ds_pending_buf_size X = PBL -> PBL < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd50)) : word) m s6u_rom)
                    (mkst R (ret_pc (snd (gzx_hcrc h X)) ((waddr! (AddrUS.f_deflate + 0xe2c)) : word)) M s6u_rom)
    /\ DI m1 M (fst (gzx_hcrc h X)) /\ HREGS R
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA HX Hp Hpbs HPL Had. pose proof (wf_lbs _ HWF) as Wlbs.
  unfold gzx_hcrc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb].
  - destruct (hc0_blk regs m1 m X G E N C h HDI HRG EG GC GA H0) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & Hfr1).
    destruct (call_fp R1 m1 M1 (set_status X BUSY_STATE) _ HDI1 A10 (proj1 (proj2 HRG1)) A1
                ltac:(apply ret_ok_even; reflexivity) (fp_pre_HI _ (HI_status _ _ HX) ltac:(dsred; lia) HPL))
      as (R2 & M2 & Hms2 & HDI2 & B2 & B1 & Hfr2).
    assert (HRG2 : HREGS R2) by hregs_via HRG1 Hfr2.
    pose proof (fp_counts (set_status X BUSY_STATE) (HI_status _ _ HX) ltac:(dsred; lia)) as (Fp & _).
    replace (ds_pending (set_status X BUSY_STATE)) with (ds_pending X) in Fp by (dsred; reflexivity).
    destruct (hce_blk R2 m1 M2 _ HDI2 HRG2 ltac:(lia)) as (R3 & Hms3 & HRG3 & Hfr3).
    rewrite pend_ret_pc in Hms3. unfold hc_fin. cbn [fst snd].
    exists R3, M2.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (hc1_blk regs m1 m X G E N C h HDI HRG EG GC GA H0 ltac:(lia) ltac:(lia))
      as (R1 & Hms1 & HRG1 & A11 & A12 & A1x & Hfr1).
    unfold hc1_pc in Hms1. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + 2)) as [Lb|Lb].
    + destruct (A1x Lb) as (A10 & A1).
      destruct (call_fp R1 m1 m X _ HDI A10 (proj1 (proj2 HRG1)) A1 ltac:(apply ret_ok_even; reflexivity)
                  (fp_pre_HI _ HX ltac:(lia) HPL))
        as (R2 & M2 & Hms2 & HDI2 & B2 & B1 & Hfr2).
      assert (HRG2 : HREGS R2) by hregs_via HRG1 Hfr2.
      pose proof (fp_counts X HX ltac:(lia)) as (Fp & Fa).
      destruct (hcb_blk R2 m1 M2 _ HDI2 HRG2 ltac:(lia)) as (R3 & Hms3 & HRG3 & C1x & Hfr3).
      unfold pend_pc in Hms3. destruct (Z.eqb_spec (ds_pending (flush_pending X)) 0) as [Hz|Hz]; cbn [negb].
      * destruct (C1x Hz) as (C11 & C12).
        destruct (hc_tail R3 m1 M2 (flush_pending X) HDI2 HRG3 C11 ltac:(rewrite Hz; exact C12)
                    (HI_flush X HX ltac:(lia) Hz) ltac:(lia) ltac:(lia) HPL ltac:(rewrite Fa; exact Had))
          as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
        exists R4, M4.
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                eapply msteps_trans; [exact Hms3 | exact Hms4]|].
        split; [exact HDI4|]. split; [exact HRG4|].
        intros r Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
      * exists R3, M2. cbn [fst snd ret_pc].
        split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        split; [exact HDI2|]. split; [exact HRG3|].
        intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    + destruct (hc_tail R1 m1 m X HDI HRG1 A11 A12 HX ltac:(lia) ltac:(lia) HPL Had)
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hfr4).
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|].
      intros r Hr. frx Hfr4. frx Hfr1. reflexivity.
Qed.

 

Fixpoint str_loopm (fuel : nat) (gzh : gz_header) (str : list Z) (s : deflate_state) (beg : Z)
  : (deflate_state * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg)
  | Datatypes.S f =>
      let '(s1, beg1, stop) :=
        if ds_pending s =? ds_pending_buf_size s then
          let x := flush_pending (hcrc_update gzh s beg) in
          if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
        else (s, beg, false) in
      if stop then inr s1
      else
        let val := buf_get str (ds_gzindex s1) in
        let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
        if val =? 0 then inl (s2, beg1) else str_loopm f gzh str s2 beg1
  end.

Lemma str_loopm_eq : forall n gzh str s beg,
  str_loop n gzh str s beg
  = match str_loopm n gzh str s beg with inl p => inl p | inr x => inr (set_last_flush x (-1)) end.
Proof.
  induction n as [|n IH]; intros gzh str s beg; [reflexivity|].
  cbn [str_loop str_loopm].
  destruct (ds_pending s =? ds_pending_buf_size s);
    [destruct (negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0)) |];
    cbv beta iota zeta; try reflexivity;
    match goal with |- context [if (buf_get ?a ?b =? 0) then _ else _] => destruct (buf_get a b =? 0) end;
    [reflexivity | apply IH | reflexivity | apply IH].
Qed.

Definition gzx_name (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_name h with
  | None => (set_status X COMMENT_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (set_gzindex (hcrc_update h s1 beg1) 0) COMMENT_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_name_eq : forall h X, ds_status X = NAME_STATE ->
  deflate_name_state h X = let '(st, b) := gzx_name h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_name_state, gzx_name. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_name h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

Definition gzx_comment (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_comment h with
  | None => (set_status X HCRC_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (hcrc_update h s1 beg1) HCRC_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_comment_eq : forall h X, ds_status X = COMMENT_STATE ->
  deflate_comment_state h X = let '(st, b) := gzx_comment h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_comment_state, gzx_comment. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_comment h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

 

Definition dfCx2n : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0xab8)); (addr! (AddrUS.f_deflate + 0xb28)); (addr! (AddrUS.f_deflate + 0xb94));
       (addr! (AddrUS.f_deflate + 0xc04)); (addr! (AddrUS.f_deflate + 0xf1c)); AddrUS.f_crc32; AddrUS.f_crc32_z; AddrUS.f_flush_pending] [].

Local Ltac runn pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx2n fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
 
Local Ltac runn_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCx2n fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

 
Local Ltac gz_ptr_cell GC GA HDI m1 m X CP which :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _);
  pose proof GA as (AG & _);
  lazymatch which with
  | 40 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  | 56 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  end;
  apply (gzx_cell_m m1 m X) in CP; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ which 8); [exact GA | rcin | lia] | lia | cbn; lia].

 
Definition nm_entry_pc (h : gz_header) : word :=
  match gzh_name h with None => ((waddr! (AddrUS.f_deflate + 0xc04)) : word) | Some _ => ((waddr! (AddrUS.f_deflate + 0xab8)) : word) end.

Lemma nm_entry : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) m s6u_rom) (mkst R (nm_entry_pc h) M s6u_rom)
    /\ HREGS R
    /\ (gzh_name h = None -> DI m1 M (set_status X COMMENT_STATE))
    /\ (gzh_name h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 40.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & _ & SN & _).
  pose proof (Defl6x_1.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40.
  unfold nm_entry_pc. destruct (gzh_name h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; N; ds_pending X]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace N with 0 in * by lia.
    runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.



Definition nm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrUS.f_crc32_z) : word)
     else ((waddr! AddrUS.f_flush_pending) : word))
  else ((waddr! (AddrUS.f_deflate + 0xb28)) : word).

Lemma nm_head : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xab8)) : word) m s6u_rom) (mkst R (nm_head_pc h Y beg) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y -> getr R 10 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrUS.f_deflate + 0xb08)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 1 = ((waddr! (AddrUS.f_deflate + 0xb14)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold nm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
      [false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
        [false; false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
        [false; false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 
Lemma nm_crcret : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xb08)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xb14)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Lemma nm_fret : forall regs m1 m Y G,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xb14)) : word) m s6u_rom)
                    (mkst R (pend_pc Y ((waddr! (AddrUS.f_deflate + 0xb28)) : word)) m s6u_rom)
    /\ HREGS R /\ (ds_pending Y = 0 -> getr R 10 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

 
Lemma gz_str_byte : forall m1 m Y P l i,
  DI m1 m Y -> Defl6x_1.gzx_str (Some l) P m1 -> disj_franges (Defl6x_1.gzx_regions S p zp ds sp) P (Z.of_nat (Defl6x_1.nul_len l) + 1) ->
  0 <= i <= Z.of_nat (Defl6x_1.nul_len l) ->
  cell s6u_segs m (P + i) 1 (buf_get l i) /\ 0 <= buf_get l i < 256 /\ 0 < P /\ P + i < 2 ^ 64.
Proof.
  intros m1 m Y P l i HDI (P0 & P1 & Cs & Bs) Hd Hi.
  pose proof (Cs i ltac:(lia)) as Ci. rewrite Z.mul_1_l in Ci.
  split; [| split; [apply Bs; lia | lia]].
  apply (gzx_cell_m m1 m Y) in Ci; [exact Ci | exact HDI | eapply Defl6x_1.disj_sub; [exact Hd | lia | cbn; lia] | lia | cbn; lia].
Qed.



Definition nm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrUS.f_deflate + 0xb94)) : word)
  else ((waddr! (AddrUS.f_deflate + 0xab8)) : word).

Local Ltac gx2scd := first [ reflexivity | lia | dsred; lia | dsred; reflexivity | gx2sc ].

Lemma nm_copy : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xb28)) : word) m s6u_rom) (mkst R (nm_copy_pc l Y) M s6u_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [10; 11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h l HDI HRG P10 P12 P13 EG GC GA EN Hgz Hp0 Hp1 Hb.
  gz_ptr_cell GC GA HDI m1 m Y CN 40.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & _ & SN & _).
  pose proof GA as (_ & _ & AN & _). rewrite EN in SN.
  destruct (gz_str_byte m1 m Y N l (ds_gzindex Y) HDI SN (AN l EN) Hgz) as (Cb & Rb & N0 & N1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  pose proof (Defl6x_1.gzx_apart3 S p zp ds sp N (Z.of_nat (Defl6x_1.nul_len l) + 1) (AN l EN) ltac:(lia) ltac:(lia))
    as (ANS & ANP & ANZ). unfold ds6_SIZE, zsl_SIZE in ANS, ANZ.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16.
  apartF 1%nat 5%nat A15.
  unfold nm_copy_pc. destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
  - runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false; false; false; false; false; false; false; false; false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_a. 5: ob_sok_b. 5: ob_sok_b. 5: ob_sok_c. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false; false; false; false; false; false; false; false; true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; N; PB; buf_get l (ds_gzindex Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_a. 5: ob_sok_b. 5: ob_sok_b. 5: ob_sok_c. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition nm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrUS.f_crc32_z) : word)
  else ((waddr! (AddrUS.f_deflate + 0xc04)) : word).

Lemma nm_end : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xb94)) : word) m s6u_rom) (mkst R (nm_end_pc h Y beg) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false -> DI m1 M (set_status (set_gzindex Y 0) COMMENT_STATE))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xbdc)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold nm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
      [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
        [false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
        [false; false; false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; eapply DI_st_status; [eapply DI_st_gzindex; [exact HDI | reflexivity] | reflexivity]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.

 
Lemma nm_end2 : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xbdc)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0xc04)) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) COMMENT_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma adler_crc_pending : forall X beg,
  cs_adler (ds_strm (crc_pending X beg))
  = crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg)).
Proof. intros X beg. unfold crc_pending. dsred. destruct (ds_strm X). reflexivity. Qed.

Lemma call_crc_pbo : forall regs m1 m X beg (ra' : word),
  DI m1 m X -> HREGS regs -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw (PB + beg) -> getr regs 12 = zw (ds_pending X - beg) ->
  0 <= beg < ds_pending X -> ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_crc32_z) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M X /\ HREGS R
    /\ getr R 10 = zw (cs_adler (ds_strm (crc_pending X beg)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= cs_adler (ds_strm (crc_pending X beg)) < 2 ^ 32.
Proof.
  intros regs m1 m X beg ra' HDI HRG P1 Hret P10 P11 P12 Hb Hp Had Hby. pose proof HRG as (P8 & P2 & P9 & P18).
  rewrite adler_crc_pending.
  set (k := Z.to_nat (ds_pending X - beg)).
  assert (Esl : arr_slice (ds_pending_buf X) beg (ds_pending X - beg)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { unfold arr_slice. symmetry. subst k. apply bZ_fbytes_slice. intros i Hi. apply Hby. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6u, DEFL_FR6u in Hsp, MF.
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1.
  apartF 0%nat 5%nat A05. unfold DEFL_K6u in A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn s6u_segs m (zw (PB + beg)) (length (fbytes (arr_get (ds_pending_buf X)) beg k))
                = Some (fbytes (arr_get (ds_pending_buf X)) beg k)).
  { rewrite fbytes_length. apply (cells_rdn s6u_segs m PB PBL); [exact Hpb | lia | subst k; rewrite Z2Nat.id by lia; lia | lia | lia]. }
  

  destruct (Crc6u.crc32z_run6u_rl ROM HRL m regs (cs_adler (ds_strm X)) (PB + beg)
              (fbytes (arr_get (ds_pending_buf X)) beg k) SP ra'
              Hrd Had ltac:(lia) ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; lia) ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; unfold Crc6u.CRC_FR6U; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length; subst k; rewrite Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6u.CRC_FR6U, DEFL_K6u; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 18%bv eq_refl). repeat split; assumption. }
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) beg (ds_pending X - beg))));
          rewrite A10, Esl; reflexivity|].
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

 

Definition SI (Y : deflate_state) (beg : Z) : Prop :=
  HI Y /\ 0 <= beg <= ds_pending Y /\ ds_pending Y <= PBL /\ ds_pending_buf_size Y = PBL
  /\ 0 <= cs_adler (ds_strm Y) < 2 ^ 64
  /\ (forall i, 0 <= i < ds_pending Y -> 0 <= arr_get (ds_pending_buf Y) i < 256)
  /\ arr_len (ds_pending_buf Y) = PBL.

Lemma fp_keeps : forall X, HI X ->
  ds_pending_buf_size (flush_pending X) = ds_pending_buf_size X /\ ds_pending_buf (flush_pending X) = ds_pending_buf X
  /\ ds_gzhead (flush_pending X) = ds_gzhead X /\ ds_gzindex (flush_pending X) = ds_gzindex X.
Proof.
  intros X (B1 & _). unfold flush_pending. rewrite (tfb_id X B1). cbv zeta.
  repeat (match goal with |- context [if ?a then _ else _] => destruct a end); dsred; repeat split; reflexivity.
Qed.

Lemma SI_copy : forall Y beg g v, SI Y beg -> ds_pending Y < PBL -> SI (put_byte (set_gzindex Y g) v) beg.
Proof.
  intros Y beg g v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hlt.
  assert (E1 : ds_pending (set_gzindex Y g) = ds_pending Y) by (dsred; reflexivity).
  assert (E2 : ds_pending_buf (set_gzindex Y g) = ds_pending_buf Y) by (dsred; reflexivity).
  unfold SI. split; [apply HI_put_byte, HI_gzindex; exact HY|].
  rewrite DeflateSetters.pending_put_byte, E1. split; [lia|]. split; [lia|].
  split; [unfold put_byte; dsred; exact Hpbs|].
  split; [rewrite DeflateSetters.strm_put_byte; dsred; exact Had|].
  split; [| rewrite Defl6x_1.pblen_put, E2; exact Hlen].
  intros i Hi. apply Defl6x_1.pb_put; [rewrite E1, E2; exact Hby | rewrite E1, E2; lia |].
  rewrite DeflateSetters.pending_put_byte, E1. lia.
Qed.

Lemma SI_adler : forall Y beg v, SI Y beg -> 0 <= v < 2 ^ 64 -> SI (set_strm Y (cset_adler (ds_strm Y) v)) beg.
Proof.
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Hv. unfold SI.
  assert (Ea : cs_adler (cset_adler (ds_strm Y) v) = v) by (destruct (ds_strm Y); reflexivity).
  split; [apply HI_adler; exact HY|]. dsred. try rewrite Ea.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption; intros i Hi; apply Hby; lia.
Qed.

Lemma SI_flush0 : forall Y beg, SI Y beg -> PBL < 2 ^ 31 -> ds_pending (flush_pending Y) = 0 -> SI (flush_pending Y) 0.
Proof.
  intros Y beg (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) HPL H0.
  pose proof (fp_keeps Y HY) as (K1 & K2 & _ & _). pose proof (fp_counts Y HY ltac:(lia)) as (_ & Ka).
  unfold SI. split; [apply HI_flush; [exact HY | lia | exact H0]|].
  rewrite H0, K1, K2, Ka. repeat match goal with |- _ /\ _ => split end; try lia; try assumption. all: intros i Hi; lia.
Qed.

 
Lemma nul_len_zero : forall l, buf_get l (Z.of_nat (Defl6x_1.nul_len l)) = 0.
Proof.
  induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1.nul_len]. destruct (Z.eqb_spec b 0) as [->|Nb]; [reflexivity|].
  unfold buf_get in *. rewrite Nat2Z.id in *. cbn [nth]. exact IH.
Qed.

Lemma buf_nz_lt : forall l i, 0 <= i <= Z.of_nat (Defl6x_1.nul_len l) -> buf_get l i <> 0 -> i < Z.of_nat (Defl6x_1.nul_len l).
Proof.
  intros l i Hi Hn. destruct (Z.eq_dec i (Z.of_nat (Defl6x_1.nul_len l))) as [->|Ne]; [|lia].
  exfalso. apply Hn. apply nul_len_zero.
Qed.

 

Definition str_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrUS.f_deflate + 0xb94)) : word) | inr _ => ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) end.
Definition str_res_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (s1, _) => s1 | inr x => x end.

Lemma nm_loop : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_name h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1.nul_len l) -> Z.of_nat (Defl6x_1.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xab8)) : word) m s6u_rom)
                    (mkst R (str_res_pc (str_loopm n h l Y beg)) M s6u_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 EG GC GA EN HSI HPL Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
   
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> HREGS regs' -> getr regs' 10 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> ds_gzhead Y' = G -> SI Y' beg' -> ds_pending Y' < PBL ->
                 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1.nul_len l) ->
                 Z.of_nat (Defl6x_1.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps s6u_segs (mkst regs' ((waddr! (AddrUS.f_deflate + 0xb28)) : word) m' s6u_rom)
                                   (mkst R (str_res_pc r) M s6u_rom)
                   /\ DI m1 M (str_res_st r) /\ HREGS R
                   /\ match r with inl (s1, beg1) => getr R 12 = zw beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G | inr _ => True end
                   /\ (forall r0 : reg, reg_in r0 FlushPend6u.FP_CLOB6u = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q10 Q12 Q13 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (nm_copy regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q10 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold nm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [str_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact SI2 | exact EG2]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 EG2 GC GA EN SI2 HPL ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (nm_head regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold nm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A10 & A12 & A13).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A10 A12 A13 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
   
  assert (FL : exists R3 M3,
             msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xab8)) : word) m s6u_rom)
                             (mkst R3 ((waddr! (AddrUS.f_deflate + 0xb14)) : word) M3 s6u_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ HREGS R3 /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 FlushPend6u.FP_CLOB6u = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).

      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbo R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (nm_crcret R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C1 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (call_fp R3 m1 M3 (crc_pending Y beg) _ HDI3 C10 (proj1 (proj2 HRG3)) C1
                  ltac:(apply ret_ok_even; reflexivity) (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & D2 & D1 & Hfr4).
      assert (HRG4 : HREGS R4) by hregs_via HRG3 Hfr4.
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - destruct (Hfl Eq eq_refl) as (A1 & A10).
      destruct (call_fp R1 m1 m Y _ HDI A10 (proj1 (proj2 HRG1)) A1 ltac:(apply ret_ok_even; reflexivity)
                  (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & D2 & D1 & Hfr4).
      assert (HRG4 : HREGS R4) by hregs_via HRG1 Hfr4.
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact HSI|]. split; [exact EG|]. split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (nm_fret R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A10 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A10 A12 ltac:(rewrite Z0; exact A13) ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [str_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.

 

Lemma nul_len_le : forall l, (Defl6x_1.nul_len l <= length l)%nat.
Proof. induction l as [|b l IH]; [reflexivity|]. cbn [Defl6x_1.nul_len length]. destruct (b =? 0); lia. Qed.

Lemma SI_s : forall Y beg v, SI Y beg -> SI (set_status Y v) (ds_pending (set_status Y v)).
Proof.
  intros Y beg v (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

Lemma SI_sg : forall Y beg v w, SI Y beg -> SI (set_status (set_gzindex Y w) v) (ds_pending (set_status (set_gzindex Y w) v)).
Proof.
  intros Y beg v w (HY & Hb & Hp & Hpbs & Had & Hby & Hlen). unfold SI.
  split; [apply HI_status, HI_gzindex; exact HY|]. dsred.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
Qed.

 
Lemma name_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  (forall l, gzh_name h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1.nul_len l)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xa9c)) : word) m s6u_rom)
                    (mkst R (ret_pc (snd (gzx_name h X)) ((waddr! (AddrUS.f_deflate + 0xc04)) : word)) M s6u_rom)
    /\ DI m1 M (fst (gzx_name h X)) /\ HREGS R
    /\ (snd (gzx_name h X) = false ->
        SI (fst (gzx_name h X)) (ds_pending (fst (gzx_name h X))) /\ ds_gzhead (fst (gzx_name h X)) = G
        /\ ds_gzindex (fst (gzx_name h X)) = match gzh_name h with Some _ => 0 | None => ds_gzindex X end)
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA HSI HPL Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (nm_entry regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  unfold gzx_name, nm_entry_pc in *. destruct (gzh_name h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG | dsred; reflexivity]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (nm_loop (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 EG GC GA EN HSI HPL Hgz0
              ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc str_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (nm_end R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold nm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbo R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (nm_end2 R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_sg; exact SIc|]; split; [unfold crc_pending; dsred; exact EG1 | dsred; reflexivity]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact (Hnc eq_refl)|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_sg; exact SI1|]; split; [dsred; exact EG1 | dsred; reflexivity]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.




Definition dfCx2c : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrUS.f_deflate + 0xc20)); (addr! (AddrUS.f_deflate + 0xc90)); (addr! (AddrUS.f_deflate + 0xcfc));
       (addr! (AddrUS.f_deflate + 0xd50)); (addr! (AddrUS.f_deflate + 0xf1c)); AddrUS.f_crc32; AddrUS.f_crc32_z; AddrUS.f_flush_pending] [].

Local Ltac runc pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCx2c fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
 
Local Ltac runc_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dfCx2c fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.

 
Definition cm_entry_pc (h : gz_header) : word :=
  match gzh_comment h with None => ((waddr! (AddrUS.f_deflate + 0xd50)) : word) | Some _ => ((waddr! (AddrUS.f_deflate + 0xc20)) : word) end.

Lemma cm_entry : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc04)) : word) m s6u_rom) (mkst R (cm_entry_pc h) M s6u_rom)
    /\ HREGS R
    /\ (gzh_comment h = None -> DI m1 M (set_status X HCRC_STATE))
    /\ (gzh_comment h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 56.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & SN).
  pose proof (Defl6x_1.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40.
  unfold cm_entry_pc. destruct (gzh_comment h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; C; ds_pending X]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace C with 0 in * by lia.
    runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.



Definition cm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrUS.f_crc32_z) : word)
     else ((waddr! AddrUS.f_flush_pending) : word))
  else ((waddr! (AddrUS.f_deflate + 0xc90)) : word).

Lemma cm_head : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc20)) : word) m s6u_rom) (mkst R (cm_head_pc h Y beg) m s6u_rom)
    /\ HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y -> getr R 10 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrUS.f_deflate + 0xc70)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 1 = ((waddr! (AddrUS.f_deflate + 0xc7c)) : word) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. pose proof (fields_nth s6u_segs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold cm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runc [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
      [false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
        [false; false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 39%nat)] 100%nat
        [false; false; false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 
Lemma cm_crcret : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc70)) : word) m s6u_rom)
                    (mkst R ((waddr! AddrUS.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xc7c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Lemma cm_fret : forall regs m1 m Y G,
  DI m1 m Y -> HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc7c)) : word) m s6u_rom)
                    (mkst R (pend_pc Y ((waddr! (AddrUS.f_deflate + 0xc90)) : word)) m s6u_rom)
    /\ HREGS R /\ (ds_pending Y = 0 -> getr R 10 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_pending C40.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.



Definition cm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrUS.f_deflate + 0xcfc)) : word)
  else ((waddr! (AddrUS.f_deflate + 0xc20)) : word).

Lemma cm_copy : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc90)) : word) m s6u_rom) (mkst R (cm_copy_pc l Y) M s6u_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [10; 11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h l HDI HRG P10 P12 P13 EG GC GA EN Hgz Hp0 Hp1 Hb.
  gz_ptr_cell GC GA HDI m1 m Y CN 56.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & SN).
  pose proof GA as (_ & _ & _ & AN). rewrite EN in SN.
  destruct (gz_str_byte m1 m Y C l (ds_gzindex Y) HDI SN (AN l EN) Hgz) as (Cb & Rb & N0 & N1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  pose proof (Defl6x_1.gzx_apart3 S p zp ds sp C (Z.of_nat (Defl6x_1.nul_len l) + 1) (AN l EN) ltac:(lia) ltac:(lia))
    as (ANS & ANP & ANZ). unfold ds6_SIZE, zsl_SIZE in ANS, ANZ.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16.
  apartF 1%nat 5%nat A15.
  unfold cm_copy_pc. destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
  - runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false; false; false; false; false; false; false; false; false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; C; PB; buf_get l (ds_gzindex Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_a. 5: ob_sok_b. 5: ob_sok_b. 5: ob_sok_c. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false; false; false; false; false; false; false; false; true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; C; PB; buf_get l (ds_gzindex Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_a. 5: ob_sok_b. 5: ob_sok_b. 5: ob_sok_c. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition cm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrUS.f_crc32_z) : word)
  else ((waddr! (AddrUS.f_deflate + 0xd50)) : word).

Lemma cm_end : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xcfc)) : word) m s6u_rom) (mkst R (cm_end_pc h Y beg) M s6u_rom)
    /\ HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false -> DI m1 M (set_status Y HCRC_STATE))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrUS.f_deflate + 0xd44)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth s6u_segs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold cm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
      [false; false; true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
        [false; false; false; false; false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, EVar 37%nat)] 100%nat
        [false; false; false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one. 1: ob_sc_one.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.

 
Lemma cm_end2 : forall regs m1 m Y v,
  DI m1 m Y -> HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xd44)) : word) m s6u_rom)
                    (mkst R ((waddr! (AddrUS.f_deflate + 0xd50)) : word) M s6u_rom)
    /\ DI m1 M (set_status (set_strm Y (cset_adler (ds_strm Y) v)) HCRC_STATE) /\ HREGS R
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runc_open [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v]. 5: ob_sok_pre. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 5: ob_sok_one. 4: ob_fb. 3: ob_vb_pre. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 3: ob_vb_one. 2: ob_pins. 1: ob_sc_pre.
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.

Definition cstr_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrUS.f_deflate + 0xcfc)) : word) | inr _ => ((waddr! (AddrUS.f_deflate + 0xf1c)) : word) end.

Lemma cm_loop : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> HREGS regs -> getr regs 12 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1.nul_len l) -> Z.of_nat (Defl6x_1.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc20)) : word) m s6u_rom)
                    (mkst R (cstr_res_pc (str_loopm n h l Y beg)) M s6u_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 EG GC GA EN HSI HPL Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
   
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> HREGS regs' -> getr regs' 10 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> ds_gzhead Y' = G -> SI Y' beg' -> ds_pending Y' < PBL ->
                 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1.nul_len l) ->
                 Z.of_nat (Defl6x_1.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps s6u_segs (mkst regs' ((waddr! (AddrUS.f_deflate + 0xc90)) : word) m' s6u_rom)
                                   (mkst R (cstr_res_pc r) M s6u_rom)
                   /\ DI m1 M (str_res_st r) /\ HREGS R
                   /\ match r with inl (s1, beg1) => getr R 12 = zw beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G | inr _ => True end
                   /\ (forall r0 : reg, reg_in r0 FlushPend6u.FP_CLOB6u = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q10 Q12 Q13 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (cm_copy regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q10 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold cm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [cstr_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact SI2 | exact EG2]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 EG2 GC GA EN SI2 HPL ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (cm_head regs m1 m Y beg G E N C h HDI HRG P12 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold cm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A10 & A12 & A13).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A10 A12 A13 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
   
  assert (FL : exists R3 M3,
             msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc20)) : word) m s6u_rom)
                             (mkst R3 ((waddr! (AddrUS.f_deflate + 0xc7c)) : word) M3 s6u_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ HREGS R3 /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 FlushPend6u.FP_CLOB6u = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).

      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbo R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (cm_crcret R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & C1 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (call_fp R3 m1 M3 (crc_pending Y beg) _ HDI3 C10 (proj1 (proj2 HRG3)) C1
                  ltac:(apply ret_ok_even; reflexivity) (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & D2 & D1 & Hfr4).
      assert (HRG4 : HREGS R4) by hregs_via HRG3 Hfr4.
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - destruct (Hfl Eq eq_refl) as (A1 & A10).
      destruct (call_fp R1 m1 m Y _ HDI A10 (proj1 (proj2 HRG1)) A1 ltac:(apply ret_ok_even; reflexivity)
                  (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & D2 & D1 & Hfr4).
      assert (HRG4 : HREGS R4) by hregs_via HRG1 Hfr4.
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact HSI|]. split; [exact EG|]. split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (cm_fret R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A10 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A10 A12 ltac:(rewrite Z0; exact A13) ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [cstr_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.



Lemma comment_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> HREGS regs -> ds_gzhead X = G -> Defl6x_1.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  SI X (ds_pending X) -> PBL < 2 ^ 31 ->
  (forall l, gzh_comment h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1.nul_len l)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0xc04)) : word) m s6u_rom)
                    (mkst R (ret_pc (snd (gzx_comment h X)) ((waddr! (AddrUS.f_deflate + 0xd50)) : word)) M s6u_rom)
    /\ DI m1 M (fst (gzx_comment h X)) /\ HREGS R
    /\ (snd (gzx_comment h X) = false ->
        SI (fst (gzx_comment h X)) (ds_pending (fst (gzx_comment h X))) /\ ds_gzhead (fst (gzx_comment h X)) = G)
    /\ (forall r : reg, reg_in r FlushPend6u.FP_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X G E N C h HDI HRG EG GC GA HSI HPL Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (cm_entry regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  unfold gzx_comment, cm_entry_pc in *. destruct (gzh_comment h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI | dsred; exact EG]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (cm_loop (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 EG GC GA EN HSI HPL Hgz0
              ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (cm_end R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold cm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbo R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (cm_end2 R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_s; exact SIc | unfold crc_pending; dsred; exact EG1]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact (Hnc eq_refl)|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_s; exact SI1 | dsred; exact EG1]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
