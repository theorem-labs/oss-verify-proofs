(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflStored6p_3E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvStored.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_4pE DeflSlow6_5pE DeflSlow6_5bpE DeflSlow6_6pE DeflSlow6_7pE DeflSlow6_MpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl AdlerModel RefDeflStored3 RefDeflStored4 RefDeflStored5.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p DeflBlkApi6p DeflKit6pE DeflStored6p_1E DeflStoredCall6pE DeflStored6p_2E DeflStored6p_2bE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Crc6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HI0 : arr_len (cs_input (ds_strm ds)) = 0 := ZRH6pE_I0 _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HIN64 : 0 <= zp_in zp < 2 ^ 64 := ZRH6pE_IN _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

 
 
 

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).   
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).   
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_1E.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1E.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_1E.FRM ds flush sp).
Local Abbreviation FRM_keep := (DeflStored6p_1E.FRM_keep ROM mem S p zp ds flush ra sp HH).
Local Abbreviation HREGSF := (DeflStored6p_2E.HREGSF S sp).
Local Abbreviation HREGSF_via3 := (DeflStored6p_2E.HREGSF_via S sp).
Local Abbreviation HREGS_F := (DeflStored6p_2E.HREGS_F S sp).
Local Abbreviation HREGS_of_F := (DeflStored6p_2E.HREGS_of_F S sp).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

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
      eapply (length_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPSImg.psegsS m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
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
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

 
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6pE.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.


Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Lemma stored_k32 : DSTORED_FR6p + 32 <= DSTORED_FRAME6p. Proof using HMB. unfold DSTORED_FR6p, DSTORED_FRAME6p. lia. Qed.
Lemma stored_fr0 : 0 < DSTORED_FR6p. Proof using HMB. unfold DSTORED_FR6p. lia. Qed.

Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.



Variable m0 : word -> option byte.

Definition TOPC (m1 : word -> option byte) : Prop :=
  forall a (w : nat) v, sp - DSTORED_FR6p <= a -> a + Z.of_nat w <= sp -> cell DPSImg.psegsS m0 a w v -> cell DPSImg.psegsS m1 a w v.

Definition SR (m1 : word -> option byte) (X : deflate_state) : Prop :=
  agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m1 /\ TOPC m1.

Lemma SR_mono : forall m1 X X', SR m1 X ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) <= Z.of_nat (length (cs_out_rev (ds_strm X'))) -> SR m1 X'.
Proof using .
  intros m1 X X' [H Ht] Hl. split; [| exact Ht]. eapply agree_out_weaken; [exact H|].
  unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
Qed.

 
Lemma FRM_TOPC : forall ln m1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.FRM ln m0 -> TOPC m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.FRM ln m1.
Proof using HH HMB.
  intros ln m1 (A8 & A16 & A24 & A32 & A40 & A48) HT.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_1E.FRM. repeat split; (apply HT; [unfold DSTORED_FR6p; lia | cbn; lia | assumption]).
Qed.

 
Definition fp_pre (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1 /\ ds_pending_out X1 + fp_len X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Local Abbreviation call_bits := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.call_bits ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p TFBITS HH).
Local Abbreviation call_mc := (DeflKit6pE.call_mc ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH).
Local Abbreviation fpc_blk := (DeflStored6p_2E.fpc_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation fpd_blk := (DeflStored6p_2E.fpd_blk ROM mem S p zp ds flush ra sp HH HMB).

 


 

Lemma fp_inline : forall regs m1 m X,
  DI m1 m X -> HREGSF regs -> DeflSlow6_6pE.FPR S p 23%bv 19%bv regs -> getr regs 10 = zw S ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate_stored + 0x228)) : word) -> fp_pre X ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_flush_bits) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X)
    /\ HREGSF R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 20; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof using HMB HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG F P10 P1 (HBI & Hp10a & Hp10b & Hpo10 & Hpl10 & Hav10 & Htot10).
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.call_bits regs m1 m X ((waddr! (AddrPS.f_deflate_stored + 0x228)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) P10 P1)
    as (R4 & m4 & Hms4 & HDI4 & Hfr4 & _).
  rewrite DeflM.flush_pending_eq. cbv zeta.
  revert Hp10a Hp10b Hpo10 Hpl10 Hav10 Htot10 HDI4. generalize (tr_flush_bits X).
  intros X10 Hp10a Hp10b Hpo10 Hpl10 Hav10 Htot10 HDI4.
  assert (HRG4 : HREGSF R4) by (apply (HREGSF_via3 _ _ _ HRG Hfr4); reflexivity).
  assert (F4 : DeflSlow6_6pE.FPR S p 23%bv 19%bv R4).
  { destruct F as [Fa Fb]. split; [rewrite (Hfr4 23%bv eq_refl); exact Fa | rewrite (Hfr4 19%bv eq_refl); exact Fb]. }
  destruct (DeflSlow6_6pE.fp_len_eq X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  assert (Hpd10 : 0 <= ds_pending X10 < 2 ^ 31) by lia.
  assert (Hpo10' : 0 <= ds_pending_out X10 <= PBL) by lia.
  destruct (fpc_blk R4 m1 m4 X10 HDI4 HRG4 F4 Hpd10 Hav10 Hpo10') as (R5 & Hms5 & HRG5 & F5 & Hcopy & Hfr5).
  unfold DeflSlow6_6pE.fpa_pc in Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz].
  - exists R5, m4. split; [eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI4|]. split; [exact HRG5|].
    intros r Hr. rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr4. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (Hcopy Hnz) as (C10 & C11 & C12 & C20 & C1).
    set (n := Z.to_nat (fp_len X10)).
    assert (En : Z.of_nat n = fp_len X10) by (subst n; lia).
    rewrite <- En in C12.
    destruct (call_mc R5 m1 m4 X10 n ((waddr! (AddrPS.f_deflate_stored + 0x24c)) : word) HDI4
                ltac:(apply ret_ok_even; reflexivity) Hpo10 ltac:(rewrite En; lia) ltac:(rewrite En; lia) C1 C10 C11 C12)
      as (R6 & Hms6 & D10 & Hfr6).
    set (M0 := wbytes m4 (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X10))))) (fbytes (arr_get (ds_pending_buf X10)) (ds_pending_out X10) n)) in *.
    assert (HDI6 : DI M0 M0 X10).
    { subst M0. apply (DeflKit6pE.DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1); [exact HDI4|]. rewrite fbytes_length, En. lia. }
    assert (HRG6 : HREGSF R6) by (apply (HREGSF_via3 _ _ _ HRG5 Hfr6); reflexivity).
    assert (F6 : DeflSlow6_6pE.FPR S p 23%bv 19%bv R6).
    { destruct F5 as [Fa Fb]. split; [rewrite (Hfr6 23%bv eq_refl); exact Fa | rewrite (Hfr6 19%bv eq_refl); exact Fb]. }
    assert (C20' : getr R6 20 = zw (fp_len X10)) by (rewrite (Hfr6 20%bv eq_refl); exact C20).
    destruct (fpd_blk R6 M0 M0 X10 (fp_len X10) HDI6 HRG6 F6 C20' ltac:(lia) ltac:(lia) ltac:(lia) Hpo10 ltac:(lia) Htot10)
      as (R7 & Hms7 & HRG7 & _ & Hfr7).
    exists R7, (DeflSlow6_6pE.fp_tower S p zp M0 X10 (fp_len X10)).
    split; [eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6 | exact Hms7]|].
    split.
    { pose proof (DeflKit6pE.fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 m4 X10 n (cs_total_out (ds_strm X10) + fp_len X10) HDI4) as FF.
      cbv zeta in FF. rewrite En in FF. unfold DeflSlow6_6pE.fp_tower. subst M0.
      apply FF; lia. }
    split; [exact HRG7|].
    intros r Hr.
    rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr4. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

 
 
 

Definition ds_bss (s : deflate_state) := (ds_block_start s, ds_strstart s).
Lemma keeps_bss : keeps ds_bss true true.
Proof using . constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.

Lemma tsb_bss : forall s buf len last, ds_bss (tr_stored_block s buf len last) = ds_bss s.
Proof using . intros. exact (k_tr_stored_block ds_bss true true keeps_bss eq_refl s buf len last). Qed.
Lemma hdr4_bss : forall s len, ds_bss (hdr4 s len) = ds_bss s.
Proof using . intros [] len. reflexivity. Qed.
Lemma tfbits_bss : forall s, ds_bss (tr_flush_bits s) = ds_bss s.
Proof using . intros s. destruct (DeflSlow6_1pE.tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; [reflexivity| |]; destruct s; reflexivity. Qed.
Lemma fp_tail_bss : forall s len, ds_bss (fp_tail s len) = ds_bss s.
Proof using . intros [] len. unfold fp_tail. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma bss_trip_a : forall s last len,
  ds_bss (flush_pending (hdr4 (tr_stored_block s None 0 last) len)) = ds_bss s.
Proof using .
  intros s last len. rewrite DeflM.flush_pending_eq. cbv zeta.
  destruct (_ =? 0); [| rewrite fp_tail_bss]; rewrite tfbits_bss, hdr4_bss, tsb_bss; reflexivity.
Qed.

Local Abbreviation call_tsb_g := (DeflStoredCall6pE.call_tsb_g ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH stored_k32 stored_fr0).
Local Abbreviation b3_blk := (DeflStored6p_2E.b3_blk ROM mem S p zp ds flush ra sp HH HMB).

 


 

Lemma tc_a : forall regs m1 m X last,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate_stored + 0x1cc)) : word) ->
  getr regs 9 = zw (slen X) -> getr regs 18 = zw last ->
  0 <= last <= 1 -> 0 <= slen X < 65536 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  fp_pre (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  exists R M,
    (msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_stored_block) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)))
    /\ HREGSF R /\ getr R 9 = zw (slen X) /\ getr R 18 = zw last
    /\ getr R 21 = getr regs 21 /\ getr R 22 = getr regs 22 /\ getr R 27 = getr regs 27)
    /\ K34 regs R.
Proof using HMB HWF MEMCPY TFBITS.
  intros regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P9 P18 Hlast Hlen HBI Hroom Hfp.
  pose proof HRG as (_ & P2 & _).
  destruct (call_tsb_g regs m1 m X ((waddr! (AddrPS.f_deflate_stored + 0x1cc)) : word) None 0 0 last HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) Hlast ltac:(lia) (conj eq_refl eq_refl)
              P10 P11 P12 P13 P2 P1)
    as (R1 & m2 & Hms1 & HDI1 & _ & Hfr1).
  symex_pc_lit_in Hms1.
  assert (HRG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R1) by (apply (HREGS_via3 _ _ _ HRG Hfr1); reflexivity).
  destruct (b3_blk R1 m1 m2 (tr_stored_block X None 0 last) (slen X) HDI1 HRG1
              ltac:(rewrite (Hfr1 9%bv eq_refl); exact P9) Hlen ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A10 & A23 & A19 & A1 & A9 & Hfr2).
  destruct (fp_inline R2 m1 M2 _ HDI2 HRG2 (conj A23 A19) A10 A1 Hfp)
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
  exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HRG3|].
  split; [rewrite (Hfr3 9%bv eq_refl); exact A9|].
  split; [rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); exact P18|].
  split; [rewrite (Hfr3 21%bv eq_refl), (Hfr2 21%bv eq_refl), (Hfr1 21%bv eq_refl); reflexivity|].
  split; [rewrite (Hfr3 22%bv eq_refl), (Hfr2 22%bv eq_refl), (Hfr1 22%bv eq_refl); reflexivity|].
  rewrite (Hfr3 27%bv eq_refl), (Hfr2 27%bv eq_refl), (Hfr1 27%bv eq_refl); reflexivity.
Qed.

 
 
 

Local Abbreviation call_mcw := (DeflStoredCall6pE.call_mcw ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH).
Local Abbreviation b4_L := DeflStored6p_2E.b4_L.
Local Abbreviation b4_zero := (DeflStored6p_2E.b4_zero ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b4_copy := (DeflStored6p_2E.b4_copy ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b5_blk := (DeflStored6p_2E.b5_blk ROM mem S p zp ds flush ra sp HH HMB).

 
Definition tcb_pc (len : Z) : word :=
  if len =? 0 then ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) else ((waddr! (AddrPS.f_deflate_stored + 0x30c)) : word).

Lemma tc_b : forall regs m1 m X len,
  DI m1 m X -> HREGSF regs -> getr regs 9 = zw len -> getr regs 21 = zw (ds_strstart X - ds_block_start X) ->
  getr regs 22 = zw (ds_strstart X) -> getr regs 27 = zw (ds_block_start X) ->
  0 <= len < 65536 -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  (let left := ds_strstart X - ds_block_start X in
   left <> 0 -> ds_block_start X + b4_L len left <= 2 * ws
                /\ Z.of_nat (length (cs_out_rev (ds_strm X))) + b4_L len left <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64) ->
  let left := ds_strstart X - ds_block_start X in
  exists R M,
    (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x294)) : word) m s6p_rom)
           (mkst R (tcb_pc (if negb (left =? 0) then len - b4_L len left else len)) M s6p_rom)
    /\ DI m1 M (if negb (left =? 0) then awpost X (b4_L len left) else X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R /\ getr R 9 = zw (if negb (left =? 0) then len - b4_L len left else len) /\ getr R 18 = getr regs 18)
    /\ K34 regs R.
Proof using HMB HWF MEMCPY.
  intros regs m1 m X len HDI HRG P9 P21 P22 P27 Hlen Hbs Hss Hcp left. subst left. cbv zeta in Hcp.
  destruct (Z.eqb_spec (ds_strstart X - ds_block_start X) 0) as [L0|L0]; cbn [negb].
  - destruct (b4_zero regs m1 m X len HDI HRG P22 P27 P9 Hlen ltac:(lia)) as (R & Hms & HRG' & A9 & Hfr).
    exists R, m. split; [| k34_chain]. split; [exact Hms|]. split; [exact HDI|]. split; [exact HRG'|].
    split; [exact A9 | exact (Hfr 18%bv eq_refl)].
  - destruct (Hcp L0) as (Hbsl & HLo & Htot).
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & EoutB & _ & _)) & _).
    pose proof (DeflSlow6_1pE.wf_wsz _ HWF) as WwsB.
    set (L := b4_L len (ds_strstart X - ds_block_start X)) in *.
    assert (HLp : 0 <= L <= len) by (subst L; unfold DeflStored6p_2E.b4_L; destruct (Z.ltb_spec len (ds_strstart X - ds_block_start X)); lia).
    assert (HLa : L <= cs_avail_out (ds_strm X)) by lia.
    destruct (b4_copy regs m1 m X len HDI HRG P9 P21 P22 P27 Hlen ltac:(lia) Hss)
      as (R1 & Hms1 & HRG1 & A9 & A19 & A10 & A11 & A12 & A1 & Hfr1).
    fold L in A19, A12.
    destruct (call_mcw R1 m1 m X (Z.to_nat L) ((waddr! (AddrPS.f_deflate_stored + 0x2d0)) : word) HDI
                ltac:(apply ret_ok_even; reflexivity))
      as (R2 & Hms2 & B10 & Hfr2); rewrite ?Z2Nat.id by lia; try lia; try assumption.
    symex_pc_lit_in Hms2.
    assert (HRG2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R2) by (apply (HREGS_via3 _ _ _ HRG1 Hfr2); reflexivity).
    destruct (b5_blk R2 m1 m X len L HDI HRG2
                ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9)
                ltac:(rewrite (Hfr2 19%bv eq_refl); exact A19) HLp ltac:(lia) HLa ltac:(lia) Hbsl Htot)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C9 & Hfr3).
    exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact C9|].
    rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl). reflexivity.
Qed.

 


 

 
Definition rbx_cs (st : cstrm) (wrap n : Z) : cstrm :=
  let bytes := arr_slice (cs_input st) (cs_next_in st) n in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  DeflStored6p_2bE.rb_io (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
                         else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n.

Local Abbreviation rb1_blk := (DeflStored6p_2bE.rb1_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation rb2_blk := (DeflStored6p_2bE.rb2_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation rb3_blk := (DeflStored6p_2bE.rb3_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation rb4_blk := (DeflStored6p_2bE.rb4_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation DI_agree_frame := (DeflStoredCall6pE.DI_agree_frame ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).

Lemma rb_run : forall regs m1 m X len,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> 0 < len < 65536 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> DeflStored6p_2bE.rb_nP X len <= cs_avail_out (ds_strm X) ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + DeflStored6p_2bE.rb_nP X len <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let n := DeflStored6p_2bE.rb_nP X len in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x30c)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0xd8)) : word) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R /\ getr R 9 = zw len /\ getr R 22 = zw strm /\ getr R 19 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r)
    /\ (n = 0 -> DI m1 M X)
    /\ (n <> 0 -> exists M0,
          DI M0 M (set_strm X (rbx_cs (ds_strm X) (ds_wrap X) n))
          /\ agree_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p (cs_emit (ds_strm X) bytes)) m1 M0
          /\ cells DPSImg.psegsS M (OUTB + olen) 1 1 n
               (fun i => bnth (fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
Proof using ADLER HL HMB MEMCPY HI0.
  intros regs m1 m X len HDI HRG P9 Hlen Hai Hnao Hni Hnl Hw Hcan Had Hti Hib n olen bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FRAME6p in Hsp.
  apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67. apartF 7%nat 8%nat A78. pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  assert (Hn : 0 <= n <= len /\ n <= cs_avail_in (ds_strm X))
    by (subst n; unfold DeflStored6p_2bE.rb_nP; destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
   
  destruct (rb1_blk regs m1 m X len HDI HRG P9 Hlen Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRG1 & A27 & A9 & A19 & A21 & Hregs & Hfr1).
  fold n in Hms1, HDIa, A21, Hregs. unfold DeflStored6p_2bE.rb1_pc in Hms1. fold n in Hms1.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - exists R1, MA. split; [exact Hms1|]. split; [exact HRG1|]. split; [exact A27|]. split; [exact A9|]. split; [exact A19|].
    split; [intros r Hr; apply Hfr1; eapply reg_in_sub; [|exact Hr]; reflexivity|].
    split; [intros _; exact HDIa | intros Hc; exfalso; exact (Hc N0)].
  - 

    exfalso. fold n in Hnl. pose proof HI0 as HI0'. rewrite <- Ein in HI0'. lia.
Qed.

 
 
 

Lemma ss_ss3 : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof using . intros [] a b. reflexivity. Qed.

 
Lemma rbpost_eq : forall s n, 0 <= ds_wrap s <= 2 -> 0 < n <= cs_avail_in (ds_strm s) ->
  let X5 := set_strm s (rbx_cs (ds_strm s) (ds_wrap s) n) in
  rbpost s n = set_strm X5 (cset_total_out (cset_avail_out (cs_emit (ds_strm X5) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n))
                                             (cs_avail_out (ds_strm X5) - n))
                                           (wrap64 (cs_total_out (ds_strm X5) + n))).
Proof using HMB.
  intros s n Hw Hn X5. subst X5. unfold rbpost, read_buf, rbx_cs, DeflStored6p_2bE.rb_io. cbv zeta.
  replace (if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) with n
    by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1].
  - rewrite !ss_ss3. first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
  - destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2];
      rewrite !ss_ss3; first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
Qed.

 
Lemma rbx_cs_out : forall st w n,
  cs_avail_out (rbx_cs st w n) = cs_avail_out st /\ cs_total_out (rbx_cs st w n) = cs_total_out st
  /\ cs_out_rev (rbx_cs st w n) = cs_out_rev st.
Proof using . intros st w n. unfold rbx_cs, DeflStored6p_2bE.rb_io. cbv zeta. destruct (w =? 1); [|destruct (w =? 2)]; cbn; auto. Qed.

Local Abbreviation b7_blk := (DeflStored6p_2bE.b7_blk ROM mem S p zp ds flush ra sp HH HMB).

 
Lemma tc_c : forall regs m1 m X len,
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> 0 <= len < 65536 ->
  (len <> 0 -> len <= cs_avail_in (ds_strm X) < 2 ^ 32 /\ len <= cs_avail_out (ds_strm X)
               /\ 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm ds))
               /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
               /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64
               /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)) ->
  exists R m1' M,
    (msteps DPSImg.psegsS (mkst regs (tcb_pc len) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) M s6p_rom)
    /\ DI m1' M (if negb (len =? 0) then rbpost X len else X) /\ SR m1' (if negb (len =? 0) then rbpost X len else X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R /\ getr R 18 = getr regs 18)
    /\ K34 regs R.
Proof using ADLER HL HMB MEMCPY.
  intros regs m1 m X len HDI HSR HRG P27 Hlen Hrd.
  unfold tcb_pc.
  destruct (Z.eqb_spec len 0) as [L0|L0]; cbn [negb].
  - exists regs, m1, m. split; [| k34_chain]. split; [apply mst_refl|]. split; [exact HDI|]. split; [exact HSR|].
    split; [exact HRG | reflexivity].
  - destruct (Hrd L0) as (Hai & Hla & Hni & Hnl & Hw & Hcan & Had & Hti & Hto & Hib).
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & EinC & _ & _ & _)) & _).
    rewrite <- EinC in Hnl, Hib.
    assert (Hrn : DeflStored6p_2bE.rb_nP X len = len)
      by (unfold DeflStored6p_2bE.rb_nP; destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    destruct (rb_run regs m1 m X len HDI HRG P27 ltac:(lia) ltac:(lia) ltac:(rewrite Hrn; lia) Hni ltac:(rewrite Hrn; lia)
                Hw Hcan Had Hti Hib)
      as (R2 & M & Hms2 & HRG2 & E27 & E9 & E19 & Hfr2 & _ & Hnz).
    rewrite Hrn in Hnz. destruct (Hnz L0) as (M0 & HDI2 & Hag2 & Hcl2).
    destruct (b7_blk R2 M0 M _ len (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) HDI2 HRG2 E27 E9
                ltac:(cbn [ds_strm set_strm]; rewrite (proj2 (proj2 (rbx_cs_out _ _ _))); exact E19) ltac:(lia)
                ltac:(cbn [ds_strm set_strm]; rewrite (proj1 (rbx_cs_out _ _ _)); exact Hla) Hni
                ltac:(cbn [ds_strm set_strm]; rewrite (proj1 (proj2 (rbx_cs_out _ _ _))); exact Hto)
                ltac:(cbn [ds_strm set_strm]; rewrite (proj2 (proj2 (rbx_cs_out _ _ _))); exact Hcl2))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
    assert (Erb := rbpost_eq X len Hw ltac:(lia)). cbv zeta in Erb.
    exists R3, M0, M3. split; [| k34_chain].
    split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [rewrite Erb; exact HDI3|].
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (ds_strm (rbpost X len)))) = Z.of_nat (length (cs_out_rev (ds_strm X))) + len).
      { rewrite Erb. cbn [ds_strm set_strm]. unfold cs_emit. cbn [cs_out_rev cset_total_out cset_avail_out cset_out_rev].
        rewrite (proj2 (proj2 (rbx_cs_out _ _ _))). rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      destruct HSR as [HSRa HSRt]. unfold SR. rewrite El.
      assert (El2 : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) len))))
                    = Z.of_nat (length (cs_out_rev (ds_strm X))) + len).
      { unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      split.
      - eapply agree_out_trans.
        + eapply agree_out_weaken; [exact HSRa|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
        + eapply agree_out_weaken; [exact Hag2|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GDo, ZRFo. rewrite El2. cbn [in_franges]. unfold DSTORED_FRAME6p, DSTORED_FR6p. intros x Hx. lia.
      - pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & _ & _)) & _).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
        intros a w v Ha0 Ha1 Hc.
        assert (Hsp' : 240 <= sp <= 2 ^ 63) by exact Hsp.
        assert (Ha0' : sp - 160 <= a) by exact Ha0.
        apply (cell_agree_out DPSImg.psegsS _ m1 M0 a w v Hag2); [| lia | lia | exact (HSRt a w v Ha0 Ha1 Hc)].
        intros x Hx Hin.
        exact (DeflKit6pE.out_GDo ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH _ x Hin ltac:(rewrite El2; lia) ltac:(lia)). }
    split; [exact HRG3|].
    rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl). reflexivity.
Qed.

 
 
 

Lemma emit_len : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof using . intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_mono : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof using HMB.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1pE.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1pE.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_len, E; lia.
Qed.

Lemma hdr4_strm : forall s len, ds_strm (hdr4 s len) = ds_strm s.
Proof using . intros s len. unfold hdr4. cbn [ds_strm set_pending_buf]. reflexivity. Qed.

Lemma awpost_out : forall s L, Z.of_nat (length (cs_out_rev (ds_strm (awpost s L))))
                               = Z.of_nat (length (cs_out_rev (ds_strm s))) + Z.max 0 L.
Proof using HMB.
  intros s L. unfold awpost. cbn [ds_strm set_strm set_block_start cs_out_rev cset_avail_out cset_total_out].
  rewrite emit_len. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

 
Definition strip (s : deflate_state) (last : Z) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 last in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma strip_eq : forall X last,
  strip X last =
  (let s3 := flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) in
   let s4 := if negb (sleft X =? 0) then awpost s3 (sL X) else s3 in
   let len' := if negb (sleft X =? 0) then slen X - sL X else slen X in
   if negb (len' =? 0) then rbpost s4 len' else s4).
Proof using . intros X last. unfold strip. cbv zeta. destruct (negb (sleft X =? 0)); reflexivity. Qed.

Lemma strip_vars : forall X last s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  (if negb (len' =? 0) then rbpost s4 len' else s4) = strip X last.
Proof using . intros X last s3 s4 len' -> -> ->. rewrite strip_eq. reflexivity. Qed.

Lemma trip_core : forall regs m1 m X last s3 s4 len',
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate_stored + 0x1cc)) : word) ->
  getr regs 9 = zw (slen X) -> getr regs 18 = zw last ->
  getr regs 21 = zw (ds_strstart X - ds_block_start X) -> getr regs 22 = zw (ds_strstart X) -> getr regs 27 = zw (ds_block_start X) ->
  0 <= last <= 1 -> 0 <= slen X < 65536 -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  fp_pre (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  (sleft X <> 0 -> 0 <= ds_block_start s3 /\ ds_block_start s3 + sL X <= 2 * ws
                   /\ Z.of_nat (length (cs_out_rev (ds_strm s3))) + sL X <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64) ->
  (len' <> 0 -> len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4)
                /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
                /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
                /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
                /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)) ->
  exists R m1' M,
    (msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_stored_block) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x100)) : word) M s6p_rom)
    /\ DI m1' M (if negb (len' =? 0) then rbpost s4 len' else s4) /\ SR m1' (if negb (len' =? 0) then rbpost s4 len' else s4)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_3E.FXG.Walk.HREGS R /\ getr R 18 = zw last)
    /\ K34 regs R.
Proof using ADLER HL HMB HWF MEMCPY TFBITS.
  intros regs m1 m X last s3 s4 len' HDI HSR HRG P10 P11 P12 P13 P1 P9 P18 P21 P22 P27 Hlast Hlen Hbs Hss HBI Hroom Hfp Es3 Es4 El' Hcp Hrd.
  destruct (tc_a regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P9 P18 Hlast Hlen HBI Hroom Hfp)
    as (R1 & M1 & (Hms1 & HDI1 & HRG1 & A9 & A18 & A21 & A22 & A27) & K1).
  rewrite <- Es3 in HDI1.
  pose proof (bss_trip_a X last (slen X)) as Ebss. rewrite <- Es3 in Ebss. unfold ds_bss in Ebss.
  injection Ebss as Ebs3 Ess3.
  assert (EL : b4_L (slen X) (ds_strstart X - ds_block_start X) = sL X) by reflexivity.
  destruct (tc_b R1 m1 M1 s3 (slen X) HDI1 HRG1 A9
              ltac:(rewrite A21, P21, Ebs3, Ess3; reflexivity) ltac:(rewrite A22, P22, Ess3; reflexivity)
              ltac:(rewrite A27, P27, Ebs3; reflexivity) Hlen ltac:(rewrite Ebs3, Ess3; lia) ltac:(rewrite Ess3; lia)
              ltac:(cbv zeta; rewrite Ebs3, Ess3, EL; intros Hnz; destruct (Hcp Hnz) as (_ & HA & HB & HC);
                    rewrite Ebs3 in HA; split; [exact HA | split; assumption]))
    as (R2 & M2 & (Hms2 & HDI2 & HRG2 & B27 & B18) & K2).
  rewrite Ebs3, Ess3, EL in HDI2, B27, Hms2. fold (sleft X) in HDI2, B27, Hms2. rewrite <- Es4 in HDI2.
  rewrite <- El' in B27, Hms2.
  assert (HSR4 : SR m1 s4).
  { apply (SR_mono m1 X s4 HSR). rewrite Es4, Es3.
    pose proof (fp_out_mono (hdr4 (tr_stored_block X None 0 last) (slen X))) as F.
    rewrite hdr4_strm, DeflStoredCall6pE.tsbg_strm in F.
    destruct (negb (sleft X =? 0)); [| lia].
    rewrite awpost_out. lia. }
  assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
  assert (Hl' : 0 <= len' < 65536).
  { rewrite El'. destruct (Z.eqb_spec (sleft X) 0); cbn [negb]; [lia|].
    unfold sL. destruct (Z.ltb_spec (slen X) (sleft X)); lia. }
  destruct (tc_c R2 m1 M2 s4 len' HDI2 HSR4 HRG2 B27 Hl' Hrd)
    as (R3 & m1' & M3 & (Hms3 & HDI3 & HSR3 & HRG3 & C18) & K3).
  exists R3, m1', M3. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HSR3|]. split; [exact HRG3|].
  rewrite C18, B18. exact A18.
Qed.

End Walk.
End FXG.
