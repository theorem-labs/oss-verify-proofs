(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE DeflStored6u_1 DeflStored6u_1E DeflStoredCall6u DeflStoredCall6uE DeflStored6u_4 DeflStored6u_4E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStored6u_6.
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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKHE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp DSTORED_FRAME6u) mem S p PBL).
Local Abbreviation RZE := (DeflKit6uE.RZE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation DI_eqstE := (DeflKit6uE.DI_eqstE ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).

Let HL : ZRH6uE DSTORED_FRAME6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_romlE _ _ _ _ _ _ _ _ _ _ _ HH.

 


 

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).   
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).   
Local Abbreviation HREGSE := (DeflStored6u_1E.HREGSE S ds flush sp).
Local Abbreviation HREGS_via3 := (DeflStored6u_1E.HREGS_viaE S ds flush sp).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rngE : 0 <= NZF < 2.
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rngE : 0 <= F4 < 2.
Proof. destruct (flush =? 4); lia. Qed.

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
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
            | apply even_plus_shl1; [assumption | lia | nf; lia]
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
  let vb := eval vm_compute in (dsVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINSE fuel dirs rds pinsx vbx pvx X.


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


Local Ltac run_gen_open base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVBE ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac run_open fuel dirs rds pinsx vbx pvx X := run_gen_open HPINSE fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8E _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1E _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1E _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8E _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1E _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_OE _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2E _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2E _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_ilenE _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HDE _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PVE _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_WE _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6u in Hsp, MF.

Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSTORED_FRAME6u, DSTORED_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rngE; pose proof F4_rngE.

Ltac mod_normE :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leafE := first [ reflexivity | lia | progress f_equal; mod_leafE ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_normE; mod_leafE ].

Ltac di_fwd_recE HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_recE HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6uE.DIE _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_hE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_startE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_lengthE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstartE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookaheadE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insertE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_nextE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pendingE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_lengthE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_matchE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_availableE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_outE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pbE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fcE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prevE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_headE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frameE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwdE HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_recE HDI M ksr.

Ltac clear_apartsE := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leafE extra := first [ reflexivity | lia | progress extra; st_leafE extra | rewrite (szwrap_small 32) by lia; st_leafE extra | progress f_equal; st_leafE extra ].
Ltac st_peelE extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peelE extra | st_leafE extra]
  end.
Ltac st_closeE extra := cbn [set_tree_fc tree_fc]; dsred; st_peelE extra.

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

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSTORED_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flushE _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqstE; [exact H|] end.
Local Abbreviation e3_stE := DeflStored6u_4E.e3_stE.
Local Abbreviation e9_stE := DeflStored6u_4E.e9_stE.
Local Abbreviation e5_insE := (DeflStored6u_4E.e5_insE ds).

Ltac di_fwd6_recE M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes _ ?v) =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd6_recE M1 rest;
          lazymatch goal with
          | H1 : DeflKit6uE.DIE _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | DeflStored6u_4.S4Strstart => pose proof (DI_st_strstartE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6u_4.S4Insert => pose proof (DI_st_insertE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6u_4.S4BlockStart => pose proof (DI_st_block_startE ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6u_4.S4Matches => pose proof (DeflStoredCall6uE.DI_st_matchesE ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              | DeflStored6u_4.S4HighWater => pose proof (DeflStoredCall6uE.DI_st_high_waterE ROM mem S p zp ds flush ra sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2
              end;
              clear H1
          end
      end
  | _ => idtac
  end.
Ltac di_fwd6E M ks := let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd6_recE M ksr.
Local Ltac fwd6 ks := lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => di_fwd6E M ks end.

Local Ltac probe tag := lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac tag g; fail end.

 
Lemma sx_ge_uE : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> (h <? a) = false -> szwrap 32 a mod 2 ^ 64 <= h.
Proof.
  intros h a Hh Ha E. apply Z.ltb_ge in E. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia.
Qed.
Lemma sx_lt_uE : forall h a, 0 <= h < 2 ^ 31 -> 0 <= a < 2 ^ 32 -> h < a -> h < szwrap 32 a mod 2 ^ 64.
Proof. intros h a Hh Ha E. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.szwrap32_u64 by lia. destruct (Z.ltb_spec a (2 ^ 31)); lia. Qed.

Local Ltac m_side :=
  first [ apply sx_lt_uE; lia
        | match goal with |- szwrap 32 ?a mod _ < szwrap 32 ?b mod _ =>
            rewrite (szwrap_small 32 a) by lia; rewrite (Z.mod_small a) by lia; apply sx_lt_uE; lia end ].

 
 
 

Definition mhaveE (X : deflate_state) : Z := wrap32 (ds_window_size X - ds_strstart X).
Definition m1_slideE (X : deflate_state) : bool := (mhaveE X <? cs_avail_in (ds_strm X)) && (ws <=? ds_block_start X).

Lemma m1_noslideE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw (ds_strstart X) ->
  0 <= ds_strstart X <= ds_window_size X -> ds_window_size X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X < 2 ^ 63 -> m1_slideE X = false ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x508)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x598)) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw (mhaveE X) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6u_1E.ds6u_window_sizeE _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  assert (Emh : mhaveE X = ds_window_size X - ds_strstart X)
    by (unfold mhaveE; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slideE in Hsl. rewrite Emh in Hsl |- *.
  revert Hsl. destruct (Z.ltb_spec (ds_window_size X - ds_strstart X) (cs_avail_in (ds_strm X))) as [T|T]; cbn [andb]; intros Hsl.
  - apply Z.leb_gt in Hsl.
    run_open 16%nat [false; false; false; true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44)]
      [(11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 32); (43%nat, 2 ^ 63); (44%nat, 2 ^ 31)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws] X. 5: (ob_sok_pre; ob_sok_one). 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1A" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1A" g end; fail ].
  - run_open 12%nat [false; false; true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
      [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X)] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1B" g; fail] end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M1B" g end; fail ].
Qed.

Lemma m1_slide_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw (ds_strstart X) ->
  ws <= ds_strstart X <= ds_window_size X -> ds_window_size X <= 2 * ws -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  ds_block_start X < 2 ^ 63 -> m1_slideE X = true ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x508)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_memcpy) : word) M s6u_rom)
    /\ DIE m1 M (set_strstart (set_block_start X (ds_block_start X - ws)) (ds_strstart X - ws))
    /\ HREGSE R /\ getr R 18 = zw (mhaveE X) /\ getr R 10 = zw W /\ getr R 11 = zw (W + ws) /\ getr R 12 = zw (ds_strstart X - ws)
    /\ getr R 1 = ((waddr! (AddrUS.f_deflate_stored + 0x56c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hss Hwsz Hai Hbs Hsl. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  pose proof (DeflStored6u_1E.ds6u_window_sizeE _ _ _ _ Hsc) as C104. apply cell_low4 in C104; [| lia | lia].
  pose proof (ds6u_block_start _ _ _ _ Hsc) as C152. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  assert (Emh : mhaveE X = ds_window_size X - ds_strstart X)
    by (unfold mhaveE; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold m1_slideE in Hsl. rewrite Emh in Hsl |- *.
  apply andb_prop in Hsl. destruct Hsl as [Hs1 Hs2]. apply Z.ltb_lt in Hs1. apply Z.leb_le in Hs2.
  run_open 30%nat [false; false; false; false; false; false] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
    [(11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (42%nat, 2 ^ 32); (43%nat, 2 ^ 63); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    [ds_strstart X; strm; ds_window_size X; cs_avail_in (ds_strm X); ds_block_start X; ws; W] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
  all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M1C" g; fail] end.
  clear_apartsE. fwd6 [DeflStored6u_4.S4BlockStart; DeflStored6u_4.S4Strstart].
  first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with |- ?g => idtac "FIN-M1C" g end; fail ].
Qed.

 
 
 

Lemma m2_blkE : forall regs m1 m X h,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw h -> 0 <= h -> h + ws < 2 ^ 31 ->
  0 <= ds_matches X < 2 ^ 31 -> 0 <= ds_insert X < 2 ^ 31 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x56c)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x598)) : word) M s6u_rom)
    /\ DIE m1 M (e3_stE X) /\ HREGSE R /\ getr R 18 = zw (h + ws) /\ getr R 11 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h HDI HRG P18 Hh0 Hh1 Hmt Hin Hss. open_di HDI. open_hregs HRG.
  pose proof (ds6u_matchesE _ _ _ _ Hsc) as C5928. pose proof (ds6u_insert _ _ _ _ Hsc) as C5932.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold DeflStored6u_4E.e3_stE. cbv zeta. destruct (Z.ltb_spec (ds_matches X) 2) as [M2|M2].
  - assert (Ess : ds_strstart (set_matches X (ds_matches X + 1)) = ds_strstart X) by reflexivity.
    assert (Ein' : ds_insert (set_matches X (ds_matches X + 1)) = ds_insert X) by reflexivity.
    rewrite Ess, Ein'. destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run_open 16%nat [false; false] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31)] [h; ds_matches X; ws; ds_insert X; ds_strstart X] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2A" g; fail end.
      clear_apartsE. fwd6 [DeflStored6u_4.S4Matches; DeflStored6u_4.S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M2A" g end; fail ].
    + run_open 16%nat [false; true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31)] [h; ds_matches X; ws; ds_insert X; ds_strstart X] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2B" g; fail end.
      clear_apartsE. fwd6 [DeflStored6u_4.S4Matches].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M2B" g end; fail ].
  - destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) as [I1|I1].
    + run_open 16%nat [true; false] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31)] [h; ds_matches X; ws; ds_insert X; ds_strstart X] X. 5: ob_sok_pre. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2C" g; fail end.
      clear_apartsE. fwd6 [DeflStored6u_4.S4Insert].
      first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M2C" g end; fail ].
    + run_open 16%nat [true; true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31); (43%nat, 2 ^ 31)] [h; ds_matches X; ws; ds_insert X; ds_strstart X] X. 5: ob_sok_pre. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M2D" g; fail end.
      first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M2D" g end; fail ].
Qed.

 
 
 

Definition m3_haveE (X : deflate_state) (h : Z) : Z := if cs_avail_in (ds_strm X) <? h then cs_avail_in (ds_strm X) else h.

Lemma m3_zeroE : forall regs m1 m X h,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw h -> 0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> m3_haveE X h = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x598)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x60c)) : word) m s6u_rom)
    /\ HREGSE R /\ (forall r : reg, reg_in r [10; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h HDI HRG P18 Hh Hai Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h) as [T|T];
    [ replace (m3_haveE X h) with (cs_avail_in (ds_strm X)) in Hz by (unfold m3_haveE; rewrite (proj2 (Z.ltb_lt _ _) T); reflexivity)
    | replace (m3_haveE X h) with h in Hz by (unfold m3_haveE; rewrite (proj2 (Z.ltb_ge _ _) T); reflexivity) ].
  - run_open 12%nat [false; false; false; true] [RVal (EVar 40); RVal (EVar 41)] [(18, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)] [h; strm; cs_avail_in (ds_strm X)] X. 5: ob_sok_pre. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M3A" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3A" g end; fail ].
  - destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0'|A0'].
    + run_open 12%nat [false; false; false; true] [RVal (EVar 40); RVal (EVar 41)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)] [h; strm; cs_avail_in (ds_strm X)] X. 5: ob_sok_pre. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M3B" g; fail end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M3B" g end; fail ].
    + run_open 12%nat [false; false; true; true] [RVal (EVar 40); RVal (EVar 41)] [(18, EVar 39%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 32)] [h; strm; cs_avail_in (ds_strm X)] X. 5: ob_sok_pre. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 6: ob_sc_one. 5: ob_sc_one. 4: ob_sc_one. 3: ob_sc_one. 2: ob_sc_one. 1: ob_sc_one.
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3C" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M3C" g end; fail ].
Qed.

Lemma m3_callE : forall regs m1 m X h,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw h -> getr regs 11 = zw (ds_strstart X) -> 0 <= h < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X < 2 ^ 31 -> ds_strstart X + m3_haveE X h <= 2 * ws -> m3_haveE X h <> 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x598)) : word) m s6u_rom) (mkst R ((waddr! AddrUS.f_read_buf) : word) m s6u_rom)
    /\ HREGSE R /\ getr R 18 = zw (m3_haveE X h) /\ getr R 10 = zw strm /\ getr R 11 = zw (W + ds_strstart X)
    /\ getr R 12 = zw (m3_haveE X h) /\ getr R 1 = ((waddr! (AddrUS.f_deflate_stored + 0x5e4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h HDI HRG P18 P11 Hh Hai Hss Hsh Hz. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0. pose proof (zsl_avail_in s6u_segs _ _ _ _ _ Zs) as C8.
  pose proof (ds6u_window _ _ _ _ Hsc) as C96. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h) as [T|T];
    [ replace (m3_haveE X h) with (cs_avail_in (ds_strm X)) in * by (unfold m3_haveE; rewrite (proj2 (Z.ltb_lt _ _) T); reflexivity)
    | replace (m3_haveE X h) with h in * by (unfold m3_haveE; rewrite (proj2 (Z.ltb_ge _ _) T); reflexivity) ].
  - run_open 20%nat [false; false; false; false; false; false] [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat); (11, EVar 40%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32); (43%nat, 2 ^ 63)] [h; ds_strstart X; strm; cs_avail_in (ds_strm X); W] X. 5: (ob_sok_pre; ob_sok_one). 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M3D" g; fail end.
    first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M3D" g end; fail ].
  - destruct (Z.eq_dec (cs_avail_in (ds_strm X)) h) as [E|E].
    + run_open 20%nat [false; false; false; false; false; false] [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat); (11, EVar 40%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32); (43%nat, 2 ^ 63)] [h; ds_strstart X; strm; cs_avail_in (ds_strm X); W] X. 5: (ob_sok_pre; ob_sok_one). 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M3E" g; fail end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M3E" g end; fail ].
    + run_open 20%nat [false; false; true; false; false; false] [RVal (EVar 41); RVal (EVar 42); RVal (EVar 43)] [(18, EVar 39%nat); (11, EVar 40%nat)]
        [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32); (43%nat, 2 ^ 63)] [h; ds_strstart X; strm; cs_avail_in (ds_strm X); W] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
      all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => first [m_side | idtac "SIDE-M3F" g; fail] end.
      first [ solve [ ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
            | match goal with |- ?g => idtac "FIN-M3F" g end; fail ].
Qed.

 
 
 

Lemma m4_blkE : forall regs m1 m X h,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw h -> 0 < h < 2 ^ 31 -> 0 <= ds_strstart X -> ds_strstart X + h < 2 ^ 31 ->
  0 <= ds_insert X <= 2 * ws ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x5e4)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x60c)) : word) M s6u_rom)
    /\ DIE m1 M (set_insert (set_strstart X (ds_strstart X + h)) (e5_insE X h))
    /\ HREGSE R /\ getr R 11 = zw (ds_strstart X + h)
    /\ (forall r : reg, reg_in r [10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X h HDI HRG P18 Hh Hss Hsh Hin. open_di HDI. open_hregs HRG.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as C172. pose proof (ds6u_w_size _ _ _ _ Hsc) as C80.
  pose proof (ds6u_insert _ _ _ _ Hsc) as C5932. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold DeflStored6u_4E.e5_insE, MIN.
  destruct (Z.le_gt_cases (ds_insert X) ws) as [I0|I0].
  2: {  
    assert (Ew : wrap32 (ws - ds_insert X) = ws - ds_insert X + 2 ^ 32)
      by (rewrite wrap32_mod; symmetry; apply (Z.mod_unique _ _ (-1)); lia).
    rewrite Ew. replace (ws - ds_insert X + 2 ^ 32 <? h) with false by (symmetry; apply Z.ltb_ge; lia).
    run_open 14%nat [true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(18, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [h; ds_strstart X; ws; ds_insert X] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g =>
      first [ rewrite (szwrap_small 32) by lia;
              rewrite <- (Z.mod_unique (ws - ds_insert X) (2 ^ 64) (-1) (ws - ds_insert X + 2 ^ 64)) by lia; lia
            | idtac "SIDE-M4C" g; fail ] end.
    clear_apartsE. fwd6 [DeflStored6u_4.S4Strstart; DeflStored6u_4.S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M4C" g end; fail ]. }
  rewrite wrap32_mod, (Z.mod_small (ws - ds_insert X)) by lia.
  destruct (Z.ltb_spec h (ws - ds_insert X)) as [T|T].
  - replace (ws - ds_insert X <? h) with false by (symmetry; apply Z.ltb_ge; lia).
    run_open 14%nat [true] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(18, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [h; ds_strstart X; ws; ds_insert X] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M4A" g; fail end.
    clear_apartsE. fwd6 [DeflStored6u_4.S4Strstart; DeflStored6u_4.S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M4A" g end; fail ].
  - replace (if ws - ds_insert X <? h then ws - ds_insert X else h) with (ws - ds_insert X)
      by (destruct (Z.ltb_spec (ws - ds_insert X) h); lia).
    run_open 14%nat [false] [RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)] [(18, EVar 39%nat)]
      [(39%nat, 2 ^ 31); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31); (42%nat, 2 ^ 31)] [h; ds_strstart X; ws; ds_insert X] X. 5: (ob_sok_pre; ob_sok_one). 4: (ob_fb_pre; ob_fb_one). 3: ob_vb. 2: ob_pins. 1: (ob_sc_pre; ob_sc_one).
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M4B" g; fail end.
    clear_apartsE. fwd6 [DeflStored6u_4.S4Strstart; DeflStored6u_4.S4Insert].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M4B" g end; fail ].
Qed.

 
 
 

Lemma m5_blkE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> getr regs 11 = zw (ds_strstart X) -> 0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x60c)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x620)) : word) M s6u_rom)
    /\ DIE m1 M (e9_stE X) /\ HREGSE R /\ getr R 10 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P11 Hhw Hss. open_di HDI. open_hregs HRG.
  pose proof (DeflStored6u_1E.ds6u_high_waterE _ _ _ _ Hsc) as C5944.
  unfold DeflStored6u_4E.e9_stE. destruct (Z.ltb_spec (ds_high_water X) (ds_strstart X)) as [T|T].
  - run_open 8%nat [false] [RVal (EVar 40)] [(11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63)] [ds_strstart X; ds_high_water X] X. 5: ob_sok_pre. 7: ob_sok_one. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 2: ob_sc_one. 1: ob_sc_one.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M5A" g; fail end.
    clear_apartsE. fwd6 [DeflStored6u_4.S4HighWater].
    first [ solve [ ex2; split; [exact Hms|]; split; [eq_DI; st_closeE idtac|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5A" g end; fail ].
  - run_open 8%nat [true] [RVal (EVar 40)] [(11, EVar 39%nat)] [(39%nat, 2 ^ 31); (40%nat, 2 ^ 63)] [ds_strstart X; ds_high_water X] X. 5: ob_sok_pre. 6: ob_sok_one. 5: ob_sok_one. 4: ob_fb_pre. 8: ob_fb_one. 7: ob_fb_one. 6: ob_fb_one. 5: ob_fb_one. 4: ob_fb_one. 3: ob_vb. 2: ob_pins. 1: ob_sc_pre. 2: ob_sc_one. 1: ob_sc_one.
    all: lazymatch goal with H : msteps _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-M5B" g; fail end.
    first [ solve [ ex2; split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-M5B" g end; fail ].
Qed.

End Walk.
End FXG.
