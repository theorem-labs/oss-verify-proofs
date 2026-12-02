(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflStored6p_5E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflStored6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p DeflBlkApi6p DeflKit6pE DeflStored6p_1E DeflStoredCall6pE DeflStored6p_4E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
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
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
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
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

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

Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation e1_blk := (DeflStored6p_4E.e1_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e1b_blk := (DeflStored6p_4E.e1b_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation u1_blk := (DeflStored6p_4E.u1_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e2_ws := (DeflStored6p_4E.e2_ws ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e2_noslide := (DeflStored6p_4E.e2_noslide ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e2_slide_blk := (DeflStored6p_4E.e2_slide_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e3_blk := (DeflStored6p_4E.e3_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e4_blk := (DeflStored6p_4E.e4_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e5_blk := (DeflStored6p_4E.e5_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e6_blk := (DeflStored6p_4E.e6_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e7_blk := (DeflStored6p_4E.e7_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation call_mcwin := (DeflStoredCall6pE.call_mcwin ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH).
Local Abbreviation rdn_input := (DeflStoredCall6pE.rdn_input ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).
Local Abbreviation rdn_window := (DeflStoredCall6pE.rdn_window ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).
Local Abbreviation e9_st := DeflStored6p_4E.e9_st.
Local Abbreviation e3_st := DeflStored6p_4E.e3_st.

 
 
 



Definition UWS (s : deflate_state) : deflate_state :=
  let s := set_matches s 2 in
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) 0 (arr_slice (cs_input st) (cs_next_in st - ds_w_size s) (ds_w_size s))) in
  let s := set_strstart s (ds_w_size s) in
  set_insert s (ds_strstart s).

Definition USLIDE (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s - ds_w_size s) in
  let s := set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)) in
  let s := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s in
  if Z.ltb (ds_strstart s) (ds_insert s) then set_insert s (ds_strstart s) else s.

Definition UCOPY (s : deflate_state) (used : Z) : deflate_state :=
  let st := ds_strm s in
  let s := set_window s (arr_upd (ds_window s) (ds_strstart s) (arr_slice (cs_input st) (cs_next_in st - used) used)) in
  let s := set_strstart s (ds_strstart s + used) in
  set_insert s (ds_insert s + MIN used (wrap32 (ds_w_size s - ds_insert s))).

Definition SBS (s : deflate_state) : deflate_state := set_block_start s (ds_strstart s).

Definition DSU (s : deflate_state) (used : Z) : deflate_state :=
  e9_st (if negb (Z.eqb used 0) then
           SBS (if Z.leb (ds_w_size s) used then UWS s
                else UCOPY (if Z.leb (ds_window_size s - ds_strstart s) used then USLIDE s else s) used)
         else s).

 
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Lemma dsu_split : forall s used, deflate_stored_used s used = DSU s (wrap32 (used - cs_avail_in (ds_strm s))).
Proof. intros s used. kref. Qed.

Lemma used_dsu : forall X, 0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 ->
  deflate_stored_used X A0 = DSU X (A0 - cs_avail_in (ds_strm X)).
Proof. intros X H. rewrite dsu_split, wrap32_mod, (Z.mod_small (A0 - cs_avail_in (ds_strm X))) by lia. reflexivity. Qed.

Lemma used_eq_zero : forall X, A0 - cs_avail_in (ds_strm X) = 0 -> deflate_stored_used X A0 = e9_st X.
Proof. intros X H. rewrite used_dsu by lia. rewrite H. kref. Qed.

Lemma used_eq_ws : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> ds_w_size X <= A0 - cs_avail_in (ds_strm X) ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> deflate_stored_used X A0 = e9_st (SBS (UWS X)).
Proof.
  intros X U0 U1 U2. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_le _ _) U1). kref.
Qed.

Lemma used_eq_copy : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> A0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> DeflStored6p_4E.e2_slide X (A0 - cs_avail_in (ds_strm X)) = false ->
  deflate_stored_used X A0 = e9_st (SBS (UCOPY X (A0 - cs_avail_in (ds_strm X)))).
Proof.
  intros X U0 U1 U2 Hsl. unfold DeflStored6p_4E.e2_slide in Hsl. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), Hsl. kref.
Qed.

Lemma used_eq_slide : forall X, A0 - cs_avail_in (ds_strm X) <> 0 -> A0 - cs_avail_in (ds_strm X) < ds_w_size X ->
  0 <= A0 - cs_avail_in (ds_strm X) < 2 ^ 32 -> DeflStored6p_4E.e2_slide X (A0 - cs_avail_in (ds_strm X)) = true ->
  deflate_stored_used X A0 = e9_st (SBS (UCOPY (USLIDE X) (A0 - cs_avail_in (ds_strm X)))).
Proof.
  intros X U0 U1 U2 Hsl. unfold DeflStored6p_4E.e2_slide in Hsl. rewrite used_dsu by lia. unfold DSU.
  rewrite (proj2 (Z.eqb_neq _ 0) U0), (proj2 (Z.leb_gt _ _) U1), Hsl. kref.
Qed.

 
 
 

Lemma upd_slice_get : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_upd w off (arr_slice a src n)) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite (arr_get_upd _ _ _ _ 0). rewrite arr_slice_length. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; try lia.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia.
Qed.

Lemma blit_get : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_blit w off a src n) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; lia.
Qed.

Lemma e9_ss : forall X, ds_strstart (e9_st X) = ds_strstart X.
Proof. intros X. unfold DeflStored6p_4E.e9_st. destruct (_ <? _); reflexivity. Qed.

Lemma e3_keep : forall {A} (f : deflate_state -> A), (forall X v, f (set_matches X v) = f X) -> (forall X v, f (set_insert X v) = f X) ->
  forall X, f (e3_st X) = f X.
Proof.
  intros A f Hm Hi X. unfold DeflStored6p_4E.e3_st. cbv zeta.
  destruct (ds_matches X <? 2); destruct (_ <? _); rewrite ?Hi, ?Hm; reflexivity.
Qed.

Lemma e3_ins : forall X, 0 <= ds_insert X <= 2 * ws -> 0 <= ds_strstart X -> 0 <= ds_insert (e3_st X) <= 2 * ws.
Proof.
  intros X Hi Hs. unfold DeflStored6p_4E.e3_st. cbv zeta.
  destruct (ds_matches X <? 2);
    [ destruct (Z.ltb_spec (ds_strstart (set_matches X (ds_matches X + 1))) (ds_insert (set_matches X (ds_matches X + 1))))
    | destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) ]; cbn [ds_strstart ds_insert set_matches set_insert] in *; lia.
Qed.

 
 
 

Lemma copy_run : forall regs m1 m X u ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.HREGS regs -> getr regs 18 = zw u -> getr regs 9 = zw u -> getr regs 11 = zw (ds_strstart X) ->
  0 < u < ws -> 0 <= ds_strstart X -> ds_strstart X + u <= 2 * ws ->
  u <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  0 <= ds_insert X <= 2 * ws -> ds_w_size X = ws -> 0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    (msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_stored + 0x418)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (e9_st (SBS (UCOPY X u))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart X + u) /\ getr R 11 = zw (ds_strstart X + u)
    /\ getr R 13 = zw flush)
    /\ K34 regs R.
Proof using HL HWF HRL HMB MEMCPY HI0.
  intros regs m1 m X u ln HDI HFR HRG P18 P9 P11 Hu Hss0 Hss1 Hni Hib Hins Ews Hhw.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & _).
   
  exfalso. rewrite Ein in Hni. pose proof HI0. lia.
Qed.

 
 
 

Definition UPRE (X : deflate_state) : Prop :=
  0 <= cs_avail_in (ds_strm X) <= A0 /\ A0 < 2 ^ 32
  /\ ds_window_size X = 2 * ws /\ 0 <= ds_strstart X <= 2 * ws
  /\ A0 - cs_avail_in (ds_strm X) <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X))
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256)
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ 0 <= ds_insert X <= 2 * ws /\ 0 <= ds_matches X < 2 ^ 31 /\ 0 <= ds_high_water X < 2 ^ 63.

 
Definition ustart (brk : bool) : word :=
  if brk then ((waddr! (AddrPS.f_deflate_stored + 0x3a0)) : word) else ((waddr! (AddrPS.f_deflate_stored + 0x37c)) : word).

Lemma used_run : forall regs m1 m X ln (brk : bool),
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> UPRE X ->
  exists R M,
    (msteps DPSImg.psegsS (mkst regs (ustart brk) m s6p_rom)
           (mkst R ((waddr! (AddrPS.f_deflate_stored + 0x4c0)) : word) M s6p_rom)
    /\ DI m1 M (deflate_stored_used X A0) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.HREGS R
    /\ getr R 10 = zw (ds_strstart (deflate_stored_used X A0)) /\ getr R 11 = zw (ds_strstart (deflate_stored_used X A0))
    /\ getr R 13 = zw flush)
    /\ K34 regs R.
Proof using HL HWF HRL HMB MEMCPY HI0.
  intros regs m1 m X ln brk HDI HFR HRG P10 (Hai & HA0 & Hwsz & Hss & Hni & Hib & Hwb & Hins & Hmt & Hhw).
  pose proof (DeflSlow6_1pE.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & (Ews & _ & _)).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof Hni as Hni'. rewrite Ein in Hni'.
  apartF 2%nat 8%nat A28.
  assert (E1 : exists R1, msteps DPSImg.psegsS (mkst regs (ustart brk) m s6p_rom) (mkst R1 (DeflStored6p_4E.e1_pc ds X) m s6p_rom)
                 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflStored6p_5E.FXG.Walk.HREGS R1 /\ getr R1 10 = zw strm /\ getr R1 9 = zw (USEDX mod 2 ^ 64)
                 /\ getr R1 11 = zw (szwrap 32 (cs_avail_in (ds_strm X))) /\ K34 regs R1).
  { destruct brk; unfold ustart.
    - destruct (e1b_blk regs m1 m X ln HDI HFR HRG P10 Hai HA0) as (R1 & Hms1 & HRG1 & A10 & A9 & A11 & Hfr1).
      exists R1. do 5 (split; [assumption|]). k34_chain.
    - destruct (e1_blk regs m1 m X ln HDI HFR HRG P10 Hai HA0) as (R1 & Hms1 & HRG1 & A10 & A9 & A11 & Hfr1).
      exists R1. do 5 (split; [assumption|]). k34_chain. }
  destruct E1 as (R1 & Hms1 & HRG1 & A10 & A9 & A11 & K1).
  destruct (Z.eq_dec (A0 - cs_avail_in (ds_strm X)) 0) as [U0|U0].
  -  
    assert (Epc : DeflStored6p_4E.e1_pc ds X = ((waddr! (AddrPS.f_deflate_stored + 0x388)) : word))
      by (unfold DeflStored6p_4E.e1_pc, DeflStored6p_4E.su; rewrite (proj2 (Z.eqb_eq _ 0) U0); reflexivity).
    rewrite Epc in Hms1. rewrite (used_eq_zero X U0), e9_ss.
    destruct (u1_blk R1 m1 m X ln HDI HFR HRG1 Hhw ltac:(lia)) as (R9 & M9 & Hms9 & HDI9 & HRG9 & B10 & B11 & B13 & Hfr9).
    exists R9, M9. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms9]|]. split; [exact HDI9|].
    split; [exact HRG9|]. split; [exact B10|]. split; [exact B11 | exact B13].
  - 

    exfalso. pose proof HI0 as HI0'. rewrite <- Ein in HI0'. lia.
Qed.

End Walk.
End FXG.
