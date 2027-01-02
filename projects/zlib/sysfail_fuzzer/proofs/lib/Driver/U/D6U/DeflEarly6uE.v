(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate DeflEarly6uE to the zlib scripted driver library. *)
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
  ZIface GzHeader DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u FillWin6uA DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_1E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Defl6u_5 Defl6u_5E Defl6u_E8 Defl6u_E8E Defl6x_1 Defl6x_1E Defl6xApi Defl6xApiE.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflEarly6u.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition deflate_run6ugeE (ROM : (word -> option byte) -> Prop) (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
    ZRH6uE DEFL_K6u mem S sp p zp ds -> rom_clear mem AddrUS.img_lo AddrUS.a___init_ssp_1 -> DPTRS6u S p zp ->
    cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrUS.d_lit_zerr_stream_error ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6u mem S p zp ds -> ROM mem ->
    (ds_gzhead ds <> 0 -> Defl6x_1E.gzx_cellsE mem (ds_gzhead ds) E N C gzh
                          /\ Defl6xApiE.gzx_apart6uE S p zp ds sp (ds_gzhead ds) E N C gzh) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps s6u_segs (mkst regs (zw A6U_DEFLATE) mem s6u_rom) (mkst R ra m' s6u_rom)
      /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
      /\ rod6u m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ getr R 1 = ra.
End FXG.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (f0 : Z) (ra : word) (sp : Z).
Variable flush : Z.    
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
Hypothesis HF : DFHE ROM mem S p zp ds f0 ra sp.
Let HH : DKHE ROM mem S p zp ds f0 ra sp DEFL_K6u DEFL_FR6u := dfh_KE _ _ _ _ _ _ _ _ _ HF.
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

Local Abbreviation HREGSE := (Defl6u_1E.HREGSE S p flush sp).
Local Abbreviation HREGS_viaE := (Defl6u_1E.HREGS_viaE S p flush sp).
Local Abbreviation HPINSE := Defl6u_1E.HPINSE.
Local Abbreviation dVBE := dVBe.
Local Abbreviation dfCu := Defl6u_1.dfCu.
Local Abbreviation FRME := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME sp).
Local Abbreviation FRM_keepE := (Defl6u_1E.FRM_keepE ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation frame_imgE := (Defl6u_1E.frame_imgE ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation mask_cellE := Defl6u_1E.mask_cellE.
Local Abbreviation epi_blkE := (Defl6u_1E.epi_blkE ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation DI_st_msgE := (Defl6u_E8E.DI_st_msgE ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation got_errmsg_cellE := Defl6u_E8E.got_errmsg_cellE.
Local Abbreviation errmsg7_cellE := Defl6u_E8E.errmsg7_cellE.
Local Abbreviation DI_finE := (Defl6u_5E.DI_finE ROM mem S p zp ds sp).
Local Abbreviation KEEPE := Defl6u_5E.KEEPE.
Local Abbreviation reg_frame_finE := Defl6u_5E.reg_frame_finE.

 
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



 
Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

 

 
Local Ltac pro_m st :=
  run_genE [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 44%nat
    [false; true; false; false; false; true; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
Local Ltac pro_m_open st :=
  run_open_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 44%nat
    [false; true; false; false; false; true; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].

 
Lemma pro_e_loE : forall regs,
  (ds_status ds = 42 \/ ds_status ds = 57 \/ ds_status ds = 69 \/ ds_status ds = 73) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DIE M M ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6uE.FXG.Walk.FRME M regs /\ rom_clear M AddrUS.img_lo AddrUS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_initE _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_diE HDI. pose proof (dfh_imgE _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22.
  zs_cellE Zs (@zsl_zalloc) C64. zs_cellE Zs (@zsl_zfree) C72. zs_cellE Zs (@zsl_state) C56.
  sc_cellE Hsc ds6u_strm C0. rewrite Z.add_0_r in C0. sc_cellE Hsc ds6u_status C8.
  pose proof (mask_cellE mem (dfh_imgE _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartFE 0%nat 1%nat A01. apartFE 0%nat 6%nat A06.
  destruct Hst as [E|[E|[E|E]]]; rewrite E in *.
  - run_open_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 44%nat [false; true; false; false; false; true; false; true; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 42)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_m_open 57.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_m_open 69.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_m_open 73.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_e_hiE : forall regs,
  (ds_status ds = 91 \/ ds_status ds = 103 \/ ds_status ds = 113 \/ ds_status ds = 666) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DIE M M ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6uE.FXG.Walk.FRME M regs /\ rom_clear M AddrUS.img_lo AddrUS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_initE _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_diE HDI. pose proof (dfh_imgE _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22.
  zs_cellE Zs (@zsl_zalloc) C64. zs_cellE Zs (@zsl_zfree) C72. zs_cellE Zs (@zsl_state) C56.
  sc_cellE Hsc ds6u_strm C0. rewrite Z.add_0_r in C0. sc_cellE Hsc ds6u_status C8.
  pose proof (mask_cellE mem (dfh_imgE _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartFE 0%nat 1%nat A01. apartFE 0%nat 6%nat A06.
  destruct Hst as [E|[E|[E|E]]]; rewrite E in *.
  - pro_m_open 91.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_m_open 103.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_m_open 113.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - run_open_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 44%nat [false; true; false; false; false; true; false; true; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 666)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    clear A01 A06.
    di_topE HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2E.
    (split; [exact Hms|]).
    (split; [the_DIE|]).
    (split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.Defl6u_1E.FRME; repeat split; frame_cellsE|]).
    (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]).
    repeat (split; [reg1E HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_eE : forall regs,
  dstat_any (ds_status ds) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0x84)) : word) M s6u_rom)
    /\ DIE M M ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflEarly6uE.FXG.Walk.FRME M regs /\ rom_clear M AddrUS.img_lo AddrUS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof.
  intros regs Hst.
  destruct Hst as [E|[E|[E|[E|Hh]]]].
  - exact (pro_e_loE regs (or_introl E)).
  - exact (pro_e_loE regs (or_intror (or_introl E))).
  - exact (pro_e_loE regs (or_intror (or_intror (or_introl E)))).
  - exact (pro_e_loE regs (or_intror (or_intror (or_intror E)))).
  - exact (pro_e_hiE regs Hh).
Qed.

 
Lemma ea_blkE : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 5 < flush < 2 ^ 31 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x84)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) m s6u_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [14]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hf. open_minE.
  run_genE [(2, EVar 33%nat); (11, EVar 34%nat)] 6%nat [true] NoReads NoBounds (@nil Z).
  ex1E. split; [exact Hms|]. split; [reg1E HR Hfr|]. split; [reg1E HR Hfr | fr_weak Hfr].
Qed.

 
Lemma eb_blkE : forall regs m1 m,
  DIE m1 m ds -> rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> flush <> 4 -> ds_status ds = 666 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  cs_avail_in (ds_strm ds) = 0 ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrUS.d_lit_zerr_stream_error ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x84)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DIE m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_STREAM_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [9; 10; 11; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hs Hai Hni Hil HAI0 HMSG. open_diE HDI.
  zs_cellE Zs (@zsl_next_out) C24. zs_cellE Zs (@zsl_avail_in) C8. zs_cellE Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  pose proof (got_errmsg_cellE m HR0) as CG. pose proof (errmsg4_cell m HR0) as CE.
  let a' := eval vm_compute in (AddrUS.d_z_errmsg + 32) in
  change (cell s6u_segs m (0 + a') 8 AddrUS.d_lit_zerr_stream_error) in CE.
  pose proof (zrh_OE _ _ _ _ _ _ _ HL) as HO.
  rewrite Hs in P13.
  Local Ltac eb_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msgE _ M0 ds (MSG_ERR Z_STREAM_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2E; split; [exact Hms|]; split; [the_DIE|]; split; [reg1E HR Hfr|]; split; [reg1E HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz].
  - rewrite Hz in C8.
    run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, ELit 666)] 40%nat
      [false; false; true; false; false; true]
      [RVal (EVar 36); RVal (ELit 0); RVal (ELit AddrUS.d_z_errmsg); RVal (ELit AddrUS.d_lit_zerr_stream_error)]
      [(36%nat, 2 ^ 64)] [OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    eb_fin HDI HR Hfr Hms HMSG.
  - exfalso; exact (Hnz HAI0).
Qed.

 
Lemma ec_blkE : forall regs m1 m,
  DIE m1 m ds -> rom_clear m AddrUS.img_lo AddrUS.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status ds <> 666) -> 0 <= ds_status ds < 2 ^ 31 ->
  cs_avail_out (ds_strm ds) = 0 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  cs_avail_in (ds_strm ds) = 0 ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate + 0x84)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DIE m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_BUF_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hst Hao0 Hai Hni Hil HAI0 HMSG. open_diE HDI.
  zs_cellE Zs (@zsl_next_out) C24. zs_cellE Zs (@zsl_avail_in) C8. zs_cellE Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  zs_cellE Zs (@zsl_avail_out) C32. rewrite Hao0 in C32.
  pose proof (got_errmsg_cellE m HR0) as CG. pose proof (errmsg7_cellE m HR0) as CE.
  let a' := eval vm_compute in (AddrUS.d_z_errmsg + 56) in
  change (cell s6u_segs m (0 + a') 8 AddrUS.d_lit_zerr_buffer_error) in CE.
  pose proof (zrh_OE _ _ _ _ _ _ _ HL) as HO.
  Local Ltac ec_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msgE _ M0 ds (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2E; split; [exact Hms|]; split; [the_DIE|]; split; [reg1E HR Hfr|]; split; [reg1E HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz];
    [rewrite Hz in C8 | exfalso; exact (Hnz HAI0)];
    (destruct (Z.eq_dec flush 4) as [Ef|Ef]; [| pose proof (Hf4 Ef) as Hs6]).
  - run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; true; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrUS.d_z_errmsg); RVal (ELit AddrUS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_genE [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; false; true; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrUS.d_z_errmsg); RVal (ELit AddrUS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
Qed.

 
Theorem early_runE : forall regs (gzh : gz_header),
  dearly ds flush ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrUS.d_lit_zerr_stream_error ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrUS.d_lit_zerr_buffer_error ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6u m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs gzh HE HMS HMB P10 P11 P2 P1.
  rewrite (early_core_g gzh ds flush HE).
  pose proof HE as (Hst & Hai & Hni & Hil & Hc).
  assert (Hfl : 0 <= flush < 2 ^ 31) by (destruct Hc as [Ha|[Hb|Hc]]; unfold Z_BLOCK in *; lia).
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31)
    by (destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; lia).
  assert (HIN0 : cs_avail_in (ds_strm ds) = 0) by exact (dfh_IE _ _ _ _ _ _ _ _ _ HF).
  destruct (pro_eE regs Hst Hfl P10 P11 P2 P1)
    as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEPE regs R1) by (unfold KEEPE; repeat split; apply Hfr1; reflexivity).
   
  assert (BLK : forall (X : deflate_state) (rc : Z),
             (exists R2 M2, msteps s6u_segs (mkst R1 ((waddr! (AddrUS.f_deflate + 0x84)) : word) M1 s6u_rom)
                                   (mkst R2 ((waddr! (AddrUS.f_deflate + 0xf28)) : word) M2 s6u_rom)
                            /\ DIE M1 M2 X /\ KEEPE regs R2 /\ getr R2 12 = zw rc /\ getr R2 2 = zw SP) ->
             exists R m',
               msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
               /\ ZR6u m' S p zp X /\ getr R 10 = zw rc /\ getr R 2 = zw sp
               /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
               /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m'
               /\ rod6u m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds X /\ getr R 1 = ra).
  { intros X rc (R2 & M2 & Hms2 & HDI2 & HK2 & B12 & B2).
    destruct (epi_blkE R2 regs M1 M2 X HDI2 (FRM_keepE M1 M2 X regs HDI2 HFRM) P1 B2)
      as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
    destruct (DI_finE M1 M2 X HDI2 Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
    split; [apply (reg_frame_finE R9 R2 regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK2]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
    split; [exact Hk | rewrite Hrest by reflexivity; exact P1]. }
  destruct Hc as [Ha|[(Hb0 & Hbs & Hbf)|(Hc0 & Hcs & Hco)]].
  -  
    replace (Z_BLOCK <? flush) with true by (symmetry; apply Z.ltb_lt; exact (proj1 Ha)). cbn [fst snd].
    apply BLK.
    destruct (ea_blkE R1 M1 A2 A11 ltac:(unfold Z_BLOCK in Ha; lia)) as (R2 & Hms2 & B2 & B12 & Hfr2).
    exists R2, M1. split; [exact Hms2|]. split; [exact HDI1|].
    split; [unfold KEEPE in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27 & K22);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  -  
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hb0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with true
      by (rewrite Hbs, Z.eqb_refl; cbn [andb]; symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact Hbf).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (eb_blkE R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hb0; lia)
                ltac:(unfold Z_FINISH in Hbf; exact Hbf) ltac:(unfold FINISH_STATE in Hbs; exact Hbs) Hai Hni Hil HIN0 HMS)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEPE in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27 & K22);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  -  
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hc0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with false
      by (destruct Hcs as [Hn|Hn];
          [ rewrite (proj2 (Z.eqb_neq _ _) Hn); reflexivity
          | rewrite Hn; cbn [negb]; destruct (ds_status ds =? FINISH_STATE); reflexivity ]).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (ec_blkE R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hc0; lia)
                ltac:(intros Hn4; destruct Hcs as [Hn|Hn]; [unfold FINISH_STATE in Hn; exact Hn | unfold Z_FINISH in Hn; exfalso; exact (Hn4 Hn)])
                Hst31 Hco Hai Hni Hil HIN0 HMB)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEPE in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27 & K22);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [exact B12 | exact B2].
Qed.
End Walk.

 
Theorem deflate_run6uge_earlyE : forall ROM, rom_local6u ROM -> deflate_run6ugeE ROM SAFEE.
Proof.
  intros ROM HRL. unfold deflate_run6ugeE.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI HMS HMB Hret HZR HROM _ [HWF HE] P10 P11 P2 P1.
  assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
  assert (Hf0 : 0 <= 0 <= 5) by lia.
  destruct (early_runE ROM mem S p zp ds 0 ra sp flush
              {| dfh_KE := {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hf0; dsh_wfE := HWF; dsh_romE := HROM;
                            dsh_romlE := HRL; dsh_KE := HK6 |};
                 dfh_PE := HP; dfh_IE := HI; dfh_imgE := HROMC |}
              regs gzh HE HMS HMB P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6U_DEFLATE. replace (zw AddrUS.f_deflate) with ((waddr! AddrUS.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

Theorem deflate_run6uge_U6E : deflate_run6ugeE ROM6u SAFEE.
Proof. exact (deflate_run6uge_earlyE ROM6u rom_local6u_ok). Qed.
End FXG.
