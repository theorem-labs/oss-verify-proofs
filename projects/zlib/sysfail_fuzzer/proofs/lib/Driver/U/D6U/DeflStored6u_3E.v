(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflStored6u_3E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/DeflInvStored.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5 ZChkAdl RefFlushPend1 AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE DeflStored6u_1 DeflStored6u_1E DeflStoredCall6u DeflStoredCall6uE ReadBuf6u FlushPend6u FlushPend6uE DeflStored6u_2 DeflStored6u_2E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStored6u_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflSlow6u_1E.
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
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINSTE fuel dirs rds pinsx vbx pvx X.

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
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLER : adler32_run6u ROM.

Lemma stored_k48E : DSTORED_FR6u + 48 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_k176E : DSTORED_FR6u + 176 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_fr0E : 0 < DSTORED_FR6u. Proof. unfold DSTORED_FR6u. lia. Qed.



Variable m0 : word -> option byte.

Definition TOPCE (m1 : word -> option byte) : Prop :=
  forall a (w : nat) v, sp - DSTORED_FR6u <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m0 a w v -> cell s6u_segs m1 a w v.

Definition SRE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m1 /\ TOPCE m1.

 
Definition stripE (s : deflate_state) (last : Z) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 last in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma ss_ss3E : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

 
Lemma rbpost_eqE : forall s n, 0 <= ds_wrap s <= 2 -> 0 < n <= cs_avail_in (ds_strm s) ->
  let X5 := set_strm s (rbx_cs (ds_strm s) (ds_wrap s) n) in
  rbpost s n = set_strm X5 (cset_total_out (cset_avail_out (cs_emit (ds_strm X5) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n))
                                             (cs_avail_out (ds_strm X5) - n))
                                           (wrap64 (cs_total_out (ds_strm X5) + n))).
Proof.
  intros s n Hw Hn X5. subst X5. unfold rbpost, read_buf, rbx_cs, rb_io. cbv zeta.
  replace (if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) with n
    by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1].
  - rewrite !ss_ss3E. first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
  -  
    destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2];
      rewrite !ss_ss3E; first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
Qed.

Local Abbreviation call_tsb_gE := (DeflStoredCall6uE.call_tsb_gE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH stored_k48E stored_fr0E).
Local Abbreviation call_fpE := (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH stored_k48E stored_fr0E MEMCPY TFBITS).
Local Abbreviation b3_blkE := (DeflStored6u_2E.b3_blkE ROM mem S p zp ds flush ra sp HH HMB).

Lemma SR_monoE : forall m1 X X', SRE m1 X ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) <= Z.of_nat (length (cs_out_rev (ds_strm X'))) -> SRE m1 X'.
Proof.
  intros m1 X X' [H Ht] Hl. split; [| exact Ht]. eapply agree_out_weaken; [exact H|].
  unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
Qed.

 
 
 

Lemma tc_aE : forall regs m1 m X last,
  DIE m1 m X -> HREGSE regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word) ->
  getr regs 18 = zw (slen X) -> getr regs 19 = zw last -> getr regs 9 = zw (sleft X) ->
  0 <= last <= 1 -> 0 <= slen X < 65536 -> 0 <= sleft X < 2 ^ 31 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  FlushPend6uE.fp_preE ds (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! AddrUS.f__tr_stored_block) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x230)) : word) M s6u_rom)
    /\ DIE m1 M (flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)))
    /\ HREGSE R /\ getr R 18 = zw (slen X) /\ getr R 19 = zw last /\ getr R 9 = zw (sleft X))
    /\ K34 regs R.
Proof.
  intros regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp.
  pose proof HRG as (_ & P2 & _).
  destruct (call_tsb_gE regs m1 m X ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word) None 0 0 last HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) Hlast ltac:(lia) (conj eq_refl eq_refl)
              P10 P11 P12 P13 P2 P1)
    as (R1 & m2 & Hms1 & HDI1 & _ & Hfr1).
  symex_pc_lit_in Hms1.
  assert (HRG1 : HREGSE R1) by (apply (HREGS_via3 _ _ _ HRG Hfr1); reflexivity).
  destruct (b3_blkE R1 m1 m2 (tr_stored_block X None 0 last) (slen X) (sleft X) HDI1 HRG1
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18) ltac:(rewrite (Hfr1 9%bv eq_refl); exact P20)
              Hlen Hleft ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A10 & A1 & A18 & A20 & Hfr2).
  pose proof HRG2 as (_ & Q2 & _).
  destruct (call_fpE R2 m1 M2 _ ((waddr! (AddrUS.f_deflate_stored + 0x230)) : word) HDI2 A10 Q2 A1
              ltac:(apply ret_ok_even; reflexivity) Hfp)
    as (R3 & M3 & Hms3 & HDI3 & B2 & B1 & Hfr3).
  symex_pc_lit_in Hms3.
  exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|].
  split; [apply (HREGS_via3 _ _ _ HRG2 Hfr3); reflexivity|].
  split; [rewrite (Hfr3 18%bv eq_refl); exact A18|].
  split; [rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); exact P19|].
  rewrite (Hfr3 9%bv eq_refl); exact A20.
Qed.

 
 
 

Local Abbreviation call_mcwE := (DeflStoredCall6uE.call_mcwE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH).
Local Abbreviation b4_zeroE := (DeflStored6u_2E.b4_zeroE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b4_copyE := (DeflStored6u_2E.b4_copyE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b5_blkE := (DeflStored6u_2E.b5_blkE ROM mem S p zp ds flush ra sp HH HMB).

Lemma tc_bE : forall regs m1 m X len left,
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw len -> getr regs 9 = zw left -> 0 <= len < 65536 -> 0 <= left < 2 ^ 31 ->
  (left <> 0 -> 0 <= ds_block_start X /\ ds_block_start X + b4_LE len left <= 2 * ws
                /\ Z.of_nat (length (cs_out_rev (ds_strm X))) + b4_LE len left <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x230)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x2ec)) : word) M s6u_rom)
    /\ DIE m1 M (if negb (left =? 0) then awpost X (b4_LE len left) else X)
    /\ HREGSE R /\ getr R 18 = zw (if negb (left =? 0) then len - b4_LE len left else len) /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X len left HDI HRG P18 P20 Hlen Hleft Hcp.
  destruct (Z.eqb_spec left 0) as [L0|L0]; cbn [negb].
  - subst left. destruct (b4_zeroE regs m1 m X HDI HRG P20) as (R & Hms & HRG' & Hfr).
    exists R, m. split; [| k34_chain]. split; [exact Hms|]. split; [exact HDI|]. split; [exact HRG'|].
    split; [rewrite (Hfr 18%bv eq_refl); exact P18 | exact (Hfr 19%bv eq_refl)].
  - destruct (Hcp L0) as (Hbs0 & Hbsl & HLo & Htot).
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & EoutB & _ & _)) & _).
    pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as WwsB.
    assert (HLpB : 0 <= b4_LE len left) by (unfold b4_LE; destruct (Z.ltb_spec len left); lia).
    assert (HLa : b4_LE len left <= cs_avail_out (ds_strm X)) by lia.
    assert (Hbs : 0 <= ds_block_start X < 2 ^ 31) by lia.
    assert (HLp : 0 <= b4_LE len left <= len) by (unfold b4_LE; destruct (Z.ltb_spec len left); lia).
    destruct (b4_copyE regs m1 m X len left HDI HRG P18 P20 Hlen ltac:(lia) Hbs)
      as (R1 & Hms1 & HRG1 & A18 & A20 & A10 & A11 & A12 & A1 & Hfr1).
    destruct (call_mcwE R1 m1 m X (Z.to_nat (b4_LE len left)) ((waddr! (AddrUS.f_deflate_stored + 0x288)) : word) HDI
                ltac:(apply ret_ok_even; reflexivity))
      as (R2 & Hms2 & B10 & Hfr2); rewrite ?Z2Nat.id by lia; try lia; try assumption.
    symex_pc_lit_in Hms2.
    assert (HRG2 : HREGSE R2) by (apply (HREGS_via3 _ _ _ HRG1 Hfr2); reflexivity).
    destruct (b5_blkE R2 m1 m X len (b4_LE len left) HDI HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20)
                HLp ltac:(lia) HLa ltac:(lia) Hbsl Htot)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C18 & Hfr3).
    exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact C18|].
    rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl). reflexivity.
Qed.

 
 
 

Local Abbreviation b6_zeroE := (DeflStored6u_2E.b6_zeroE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b6_callE := (DeflStored6u_2E.b6_callE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b7_blkE := (DeflStored6u_2E.b7_blkE ROM mem S p zp ds flush ra sp HH HMB).

 
Lemma rbx_cs_outE : forall st w n,
  cs_avail_out (rbx_cs st w n) = cs_avail_out st /\ cs_total_out (rbx_cs st w n) = cs_total_out st
  /\ cs_out_rev (rbx_cs st w n) = cs_out_rev st.
Proof. intros st w n. unfold rbx_cs, rb_io. cbv zeta. destruct (w =? 1); [|destruct (w =? 2)]; cbn; auto. Qed.

Lemma tc_cE : forall regs m1 m X len,
  DIE m1 m X -> SRE m1 X -> HREGSE regs -> getr regs 18 = zw len -> 0 <= len < 65536 ->
  (len <> 0 -> len <= cs_avail_in (ds_strm X) < 2 ^ 32 /\ len <= cs_avail_out (ds_strm X)
               /\ 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm ds))
               /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
               /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64
               /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)) ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DIE m1' M (if negb (len =? 0) then rbpost X len else X) /\ SRE m1' (if negb (len =? 0) then rbpost X len else X)
    /\ HREGSE R /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X len HDI HSR HRG P18 Hlen Hrd.
  destruct (Z.eqb_spec len 0) as [L0|L0]; cbn [negb].
  - subst len. destruct (b6_zeroE regs m1 m X HDI HRG P18) as (R & Hms & HRG' & Hfr).
    exists R, m1, m. split; [| k34_chain]. split; [exact Hms|]. split; [exact HDI|]. split; [exact HSR|]. split; [exact HRG' | exact (Hfr 19%bv eq_refl)].
  -  
    destruct (Hrd L0) as (_ & _ & Hni & Hnl & _).
    pose proof (zrh_ilenE _ _ _ _ _ _ _ HL) as UI. exfalso. lia.
Qed.

 
 
 

Lemma emit_lenE : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_monoE : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_lenE, E; lia.
Qed.

 
Lemma hdr4_strmE : forall s len, ds_strm (hdr4 s len) = ds_strm s.
Proof. intros s len. unfold hdr4. cbn [ds_strm set_pending_buf]. reflexivity. Qed.

Lemma awpost_outE : forall s L, Z.of_nat (length (cs_out_rev (ds_strm (awpost s L))))
                               = Z.of_nat (length (cs_out_rev (ds_strm s))) + Z.max 0 L.
Proof.
  intros s L. unfold awpost. cbn [ds_strm set_strm set_block_start cs_out_rev cset_avail_out cset_total_out].
  rewrite emit_lenE. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

Lemma strip_eqE : forall X last,
  stripE X last =
  (let s3 := flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) in
   let s4 := if negb (sleft X =? 0) then awpost s3 (sL X) else s3 in
   let len' := if negb (sleft X =? 0) then slen X - sL X else slen X in
   if negb (len' =? 0) then rbpost s4 len' else s4).
Proof. intros X last. unfold stripE. cbv zeta. destruct (negb (sleft X =? 0)); reflexivity. Qed.

Lemma trip_coreE : forall regs m1 m X last s3 s4 len',
  DIE m1 m X -> SRE m1 X -> HREGSE regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word) ->
  getr regs 18 = zw (slen X) -> getr regs 19 = zw last -> getr regs 9 = zw (sleft X) ->
  0 <= last <= 1 -> 0 <= slen X < 65536 -> 0 <= sleft X < 2 ^ 31 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  FlushPend6uE.fp_preE ds (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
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
    (msteps s6u_segs (mkst regs ((waddr! AddrUS.f__tr_stored_block) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DIE m1' M (if negb (len' =? 0) then rbpost s4 len' else s4) /\ SRE m1' (if negb (len' =? 0) then rbpost s4 len' else s4)
    /\ HREGSE R /\ getr R 19 = zw last)
    /\ K34 regs R.
Proof.
  intros regs m1 m X last s3 s4 len' HDI HSR HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp Es3 Es4 El' Hcp Hrd.
  destruct (tc_aE regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp)
    as (R1 & M1 & (Hms1 & HDI1 & HRG1 & A18 & A19 & A20) & K1).
  rewrite <- Es3 in HDI1.
  assert (EL : b4_LE (slen X) (sleft X) = sL X) by reflexivity.
  destruct (tc_bE R1 m1 M1 s3 (slen X) (sleft X) HDI1 HRG1 A18 A20 Hlen Hleft ltac:(rewrite EL; exact Hcp))
    as (R2 & M2 & (Hms2 & HDI2 & HRG2 & B18 & B19) & K2).
  rewrite EL, <- Es4 in HDI2. rewrite EL, <- El' in B18.
  assert (HSR4 : SRE m1 s4).
  { apply (SR_monoE m1 X s4 HSR). rewrite Es4, Es3.
    pose proof (fp_out_monoE (hdr4 (tr_stored_block X None 0 last) (slen X))) as F.
    rewrite hdr4_strmE, tsbg_strm in F.
    destruct (negb (sleft X =? 0)); [| lia].
    rewrite awpost_outE. lia. }
  assert (Hl' : 0 <= len' < 65536).
  { rewrite El'. destruct (Z.eqb_spec (sleft X) 0); cbn [negb]; [lia|].
    unfold sL. destruct (Z.ltb_spec (slen X) (sleft X)); lia. }
  destruct (tc_cE R2 m1 M2 s4 len' HDI2 HSR4 HRG2 B18 Hl' Hrd)
    as (R3 & m1' & M3 & (Hms3 & HDI3 & HSR3 & HRG3 & C19) & K3).
  exists R3, m1', M3. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HSR3|]. split; [exact HRG3|].
  rewrite C19, B19. exact A19.
Qed.

 
Lemma strip_varsE : forall X last s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  (if negb (len' =? 0) then rbpost s4 len' else s4) = stripE X last.
Proof. intros X last s3 s4 len' -> -> ->. rewrite strip_eqE. reflexivity. Qed.

 
 
 

Definition hbrkE (X : deflate_state) : bool := if flush =? 4 then sbrkB MINB X else sbrk flush MINB X.
Definition hlastE (X : deflate_state) : Z := if flush =? 4 then slast X else 0.
Definition hstopE (X : deflate_state) : bool := (cs_avail_out (ds_strm X) <? hdrb X) || hbrkE X.

Lemma lh_have_hdrbE : forall X, DeflStored6u_1E.lh_haveE X = hdrb X.
Proof. intros X. reflexivity. Qed.



Lemma l0_sL1E : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> DeflStored6u_1E.b2_l0E X = sL1 X.
Proof.
  intros X Hl Ha. unfold DeflStored6u_1E.b2_l0E, DeflStored6u_1E.b2_lE, sL1, MAX_STORED, sleft in *.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) 65535);
    destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) (65535 - (ds_strstart X - ds_block_start X)));
    destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535);
    cbn [andb]; first [lia | rewrite wrap32_mod, Z.mod_small by lia; lia].
Qed.

Lemma slen_codeE : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) ->
  slen X = (if DeflStored6u_1E.b2_l0E X <? DeflStored6u_1E.b2_hvE X then DeflStored6u_1E.b2_l0E X else DeflStored6u_1E.b2_hvE X).
Proof.
  intros X Hl Ha. rewrite (l0_sL1E X Hl Ha). unfold slen, DeflStored6u_1E.b2_hvE. change (DeflStored6u_1E.lh_haveE X) with (hdrb X).
  destruct (Z.ltb_spec (sL1 X) (cs_avail_out (ds_strm X) - hdrb X));
    destruct (Z.ltb_spec (cs_avail_out (ds_strm X) - hdrb X) (sL1 X)); lia.
Qed.

Lemma all_modelE : forall X, sall X = DeflStored6u_1E.b2_allE (slen X) (sleft X) (cs_avail_in (ds_strm X)).
Proof. intros X. reflexivity. Qed.

Lemma hbrk_codeE : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= slen X ->
  hbrkE X = (slen X <? MINB) && DeflStored6u_1E.b2d_brkE flush (slen X) (DeflStored6u_1E.b2_allE (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X Hl Ha Hs. unfold hbrkE, sbrk, sbrkB, DeflStored6u_1E.b2d_brkE, Z_FINISH, Z_NO_FLUSH.
  rewrite (all_modelE X).
  destruct (Z.eqb_spec flush 4) as [F4e|F4e]; [rewrite F4e|];
    destruct (slen X <? MINB), (slen X =? 0), (flush =? 0), (DeflStored6u_1E.b2_allE (slen X) (sleft X) (cs_avail_in (ds_strm X)));
    cbn; reflexivity.
Qed.

Lemma hlast_codeE : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= slen X ->
  hlastE X = DeflStored6u_1E.b2_lastE flush (DeflStored6u_1E.b2_allE (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X Hl Ha Hs. unfold hlastE, slast, DeflStored6u_1E.b2_lastE.
  rewrite (all_modelE X).
  destruct (Z.eqb_spec flush 4); cbn [andb]; reflexivity.
Qed.

Local Abbreviation lh_blkE := (DeflStored6u_1E.lh_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2a_blkE := (DeflStored6u_1E.b2a_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_10cE := (DeflStored6u_1E.b2c_10cE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_124E := (DeflStored6u_1E.b2c_124E ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2d_140E := (DeflStored6u_1E.b2d_140E ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2e_154E := (DeflStored6u_1E.b2e_154E ROM mem S p zp ds flush ra sp HH HMB).

Local Ltac fr2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity));
  apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity.

 
Lemma head_after_b2cE : forall regs m1 m X len (all : bool),
  DIE m1 m X -> HREGSE regs -> getr regs 18 = zw len -> getr regs 11 = zw (if all then 1 else 0) -> 0 <= len <= 65535 ->
  exists R,
    (msteps s6u_segs (mkst regs (DeflStored6u_1E.b2c_pcE ds len) m s6u_rom)
           (mkst R (if (len <? MINB) && DeflStored6u_1E.b2d_brkE flush len all
                    then ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word) else ((waddr! AddrUS.f__tr_stored_block) : word)) m s6u_rom)
    /\ HREGSE R
    /\ ((len <? MINB) && DeflStored6u_1E.b2d_brkE flush len all = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (DeflStored6u_1E.b2_lastE flush all)
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word) /\ getr R 18 = zw len
        /\ getr R 19 = zw (DeflStored6u_1E.b2_lastE flush all))
    /\ ((len <? MINB) && DeflStored6u_1E.b2d_brkE flush len all = true ->
        forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r))
    /\ K34 regs R.
Proof.
  intros regs m1 m X len all HDI HRG P18 P11 Hl.
  unfold DeflStored6u_1E.b2c_pcE.
  destruct (Z.ltb_spec len MINB) as [T|T]; cbn [andb].
  - destruct (b2d_140E regs m1 m X len all HDI HRG P18 P11 Hl) as (R1 & Hms1 & HRG1 & A18 & A11 & Hfr1).
    unfold DeflStored6u_1E.b2d_pcE in Hms1.
    destruct (DeflStored6u_1E.b2d_brkE flush len all) eqn:EB.
    + exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _ r Hr; apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity|].
      intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (b2e_154E R1 m1 m X len all HDI HRG1 A18 A11 Hl)
        as (R2 & Hms2 & HRG2 & E18 & E19 & E10 & E11 & E12 & E13 & E1 & Hfr2).
      exists R2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HRG2|].
      split; [intros _; repeat (split; [assumption|]); assumption|].
      split; [intros Hc; discriminate Hc|].
      fr2 Hfr2 Hfr1.
  - destruct (b2e_154E regs m1 m X len all HDI HRG P18 P11 Hl)
      as (R2 & Hms2 & HRG2 & E18 & E19 & E10 & E11 & E12 & E13 & E1 & Hfr2).
    exists R2. split; [| k34_chain]. split; [exact Hms2|]. split; [exact HRG2|].
    split; [intros _; repeat (split; [assumption|]); assumption|].
    split; [intros Hc; discriminate Hc|].
    exact Hfr2.
Qed.

Lemma szwrap32_rngE : forall v, - 2 ^ 31 <= szwrap 32 v < 2 ^ 31.
Proof. intros v. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (v + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. Qed.

 
Lemma trip_headE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs -> 0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0xa8)) : word) m s6u_rom)
           (mkst R (if hstopE X then ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word) else ((waddr! AddrUS.f__tr_stored_block) : word)) m s6u_rom)
    /\ HREGSE R
    /\ (hstopE X = true -> getr R 19 = zw 1 /\ getr R 10 = zw strm)
    /\ (hstopE X = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (hlastE X)
        /\ getr R 1 = ((waddr! (AddrUS.f_deflate_stored + 0x16c)) : word) /\ getr R 18 = zw (slen X)
        /\ getr R 19 = zw (hlastE X) /\ getr R 9 = zw (sleft X)))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HRG Hbv Hao Hai Hbs Hss.
  pose proof (hdrb_range X Hbv) as Hh.
  destruct (lh_blkE regs m1 m X HDI HRG ltac:(lia) Hao) as (R1 & Hms1 & HRG1 & A19 & A10 & A11 & A13 & Hfr1).
  unfold DeflStored6u_1E.lh_pcE in Hms1. rewrite lh_have_hdrbE in Hms1.
  unfold hstopE.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T0|T0]; cbn [orb].
  - exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
    split; [intros _; split; assumption | intros Hc; discriminate Hc].
  - assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hsln : 0 <= slen X <= 65535) by (unfold MAX_STORED in Rs1; lia).
    pose proof (slen_codeE X Hsl ltac:(lia)) as Eslen.
    rewrite (hbrk_codeE X Hsl ltac:(lia) ltac:(lia)), (hlast_codeE X Hsl ltac:(lia) ltac:(lia)).
    destruct (b2a_blkE R1 m1 m X HDI HRG1 A10 A11 A13 A19 Hbs Hss Hai
                ltac:(rewrite lh_have_hdrbE; lia) ltac:(rewrite lh_have_hdrbE; lia))
      as (R2 & Hms2 & HRG2 & B19 & B10 & B18 & B11 & B9 & B12 & Hfr2).
    assert (Hl0 : 0 <= DeflStored6u_1E.b2_l0E X <= 65535)
      by (rewrite (l0_sL1E X Hsl ltac:(lia)); unfold MAX_STORED in Rs1; lia).
    assert (Hhv : 0 <= DeflStored6u_1E.b2_hvE X) by (unfold DeflStored6u_1E.b2_hvE; change (DeflStored6u_1E.lh_haveE X) with (hdrb X); lia).
    unfold DeflStored6u_1E.b2a_pcE in Hms2.
     
    assert (HC : exists R3,
               msteps s6u_segs (mkst R2 (if DeflStored6u_1E.b2_l0E X <? DeflStored6u_1E.b2_hvE X
                                         then ((waddr! (AddrUS.f_deflate_stored + 0x10c)) : word)
                                         else ((waddr! (AddrUS.f_deflate_stored + 0x124)) : word)) m s6u_rom)
                      (mkst R3 (DeflStored6u_1E.b2c_pcE ds (slen X)) m s6u_rom)
               /\ HREGSE R3 /\ getr R3 18 = zw (slen X)
               /\ getr R3 11 = zw (if DeflStored6u_1E.b2_allE (slen X) (sleft X) (cs_avail_in (ds_strm X)) then 1 else 0)
               /\ (forall r : reg, reg_in r [11; 12; 18]%bv = false -> getr R3 r = getr R2 r)).
    { destruct (Z.ltb_spec (DeflStored6u_1E.b2_l0E X) (DeflStored6u_1E.b2_hvE X)) as [T1|T1].
      - assert (Ec : slen X = DeflStored6u_1E.b2_l0E X) by (rewrite Eslen; destruct (Z.ltb_spec (DeflStored6u_1E.b2_l0E X) (DeflStored6u_1E.b2_hvE X)); lia).
        rewrite <- Ec in B18.
        destruct (b2c_10cE R2 m1 m X (slen X) HDI HRG2 B18 B9 B12 B10 Hsln ltac:(unfold DeflStored6u_1E.b2_lE; lia) Hai)
          as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
        exists R3. split; [exact Hms3|]. split; [exact HRG3|]. split; [exact C18|]. split; [exact C11|].
        intros r Hr. apply Hfr3. eapply reg_in_sub; [| exact Hr]; reflexivity.
      - assert (Ec : slen X = DeflStored6u_1E.b2_hvE X) by (rewrite Eslen; destruct (Z.ltb_spec (DeflStored6u_1E.b2_l0E X) (DeflStored6u_1E.b2_hvE X)); lia).
        rewrite (szwrap_small 32 (DeflStored6u_1E.b2_hvE X)) in B11 by lia. rewrite <- Ec in B11.
        destruct (b2c_124E R2 m1 m X (slen X) HDI HRG2 B11 B9 B12 B10 Hsln ltac:(unfold DeflStored6u_1E.b2_lE; lia) Hai)
          as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
        exists R3. split; [exact Hms3|]. split; [exact HRG3|]. split; [exact C18|]. split; [exact C11 | exact Hfr3]. }
    destruct HC as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
    destruct (head_after_b2cE R3 m1 m X (slen X) _ HDI HRG3 C18 C11 Hsln) as (R4 & (Hms4 & HRG4 & D0 & D1 & Dfr) & K4).
    exists R4. split; [| k34_chain].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HRG4|].
    split.
    + intros HB. rewrite HB in D1. specialize (D1 eq_refl).
      rewrite (D1 19%bv eq_refl), (Hfr3 19%bv eq_refl), (D1 10%bv eq_refl), (Hfr3 10%bv eq_refl). split; assumption.
    + intros HB. destruct (D0 HB) as (E10 & E11 & E12 & E13 & E1 & E18 & E19).
      repeat (split; [assumption|]).
      rewrite (Dfr 9%bv eq_refl), (Hfr3 9%bv eq_refl). exact B9.
Qed.

 
 
 

 
Definition trip_preE (X : deflate_state) (last : Z) : Prop :=
  forall s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  BINV PBL X /\ 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL
  /\ FlushPend6uE.fp_preE ds (hdr4 (tr_stored_block X None 0 last) (slen X))
  /\ (sleft X <> 0 -> 0 <= ds_block_start s3 /\ ds_block_start s3 + sL X <= 2 * ws
                      /\ Z.of_nat (length (cs_out_rev (ds_strm s3))) + sL X <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64)
  /\ (len' <> 0 -> len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4)
                   /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
                   /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
                   /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
                   /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)).

Definition trip_pcE (X : deflate_state) : word :=
  if hstopE X then ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word)
  else if hlastE X =? 0 then ((waddr! (AddrUS.f_deflate_stored + 0xa8)) : word) else ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word).
Definition trip_stE (X : deflate_state) : deflate_state := if hstopE X then X else stripE X (hlastE X).

Local Abbreviation b8_blkE := (DeflStored6u_2E.b8_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b8b_blkE := (DeflStored6u_2E.b8b_blkE ROM mem S p zp ds flush ra sp HH HMB).

Lemma trip_runE : forall regs m1 m X,
  DIE m1 m X -> SRE m1 X -> HREGSE regs ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  (hstopE X = false -> trip_preE X (hlastE X)) ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0xa8)) : word) m s6u_rom) (mkst R (trip_pcE X) M s6u_rom)
    /\ DIE m1' M (trip_stE X) /\ SRE m1' (trip_stE X) /\ HREGSE R
    /\ (hstopE X = true -> getr R 19 = zw 1 /\ getr R 10 = zw strm)
    /\ (hstopE X = false -> hlastE X <> 0 -> getr R 19 = zw 0 /\ getr R 10 = zw strm))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss Hpre.
  destruct (trip_headE regs m1 m X HDI HRG Hbv Hao Hai Hbs Hss) as (R1 & (Hms1 & HRG1 & Hst1 & Hgo1) & K1).
  unfold trip_pcE, trip_stE.
  destruct (hstopE X) eqn:EH.
  - exists R1, m1, m. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HDI|]. split; [exact HSR|]. split; [exact HRG1|].
    split; [exact Hst1 | intros Hc; discriminate Hc].
  - destruct (Hgo1 eq_refl) as (A10 & A11 & A12 & A13 & A1 & A18 & A19 & A20).
    assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (hdrb_range X Hbv) as Hh.
    assert (Hgo : cs_avail_out (ds_strm X) >= hdrb X).
    { unfold hstopE in EH. apply Bool.orb_false_elim in EH. destruct EH as [EH _]. apply Z.ltb_ge in EH. lia. }
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hlast : 0 <= hlastE X <= 1) by (unfold hlastE; destruct (flush =? 4); [destruct (slast_range X); lia | lia]).
    destruct (Hpre eq_refl _ _ _ eq_refl eq_refl eq_refl) as (HBI & Hroom & Hfp & Hcp & Hrd).
    destruct (trip_coreE R1 m1 m X (hlastE X) _ _ _ HDI HSR HRG1 A10 A11 A12 A13 A1 A18 A19 A20 Hlast
                ltac:(unfold MAX_STORED in Rs1; lia) ltac:(unfold sleft; lia) HBI Hroom Hfp eq_refl eq_refl eq_refl Hcp Hrd)
      as (R2 & m1' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B19) & K2).
    rewrite (strip_varsE X (hlastE X) _ _ _ eq_refl eq_refl eq_refl) in HDI2, HSR2.
    destruct (b8_blkE R2 m1' M2 _ (hlastE X) HDI2 HRG2 B19 Hlast) as (R3 & Hms3 & HRG3 & Hfr3).
    unfold DeflStored6u_2E.b8_pcE in Hms3.
    destruct (Z.eqb_spec (hlastE X) 0) as [L0|L0].
    + exists R3, m1', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HDI2|]. split; [exact HSR2|]. split; [exact HRG3|].
      split; [intros Hc; discriminate Hc | intros _ Hc; exfalso; exact (Hc L0)].
    + destruct (b8b_blkE R3 m1' M2 _ HDI2 HRG3) as (R4 & Hms4 & HRG4 & C19 & C10 & Hfr4).
      exists R4, m1', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                                 eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI2|]. split; [exact HSR2|]. split; [exact HRG4|].
      split; [intros Hc; discriminate Hc | intros _ _; split; assumption].
Qed.

 
 
 

 
Lemma body_eq_hE : forall X,
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 32 ->
  deflate_stored_body X flush MINB = if hstopE X then (X, 0, true) else (stripE X (hlastE X), hlastE X, false).
Proof.
  intros X Hbs Hss. unfold hstopE.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T|T]; cbn [orb].
  - apply body_brkA. exact T.
  - unfold hbrkE, hlastE. destruct (Z.eqb_spec flush 4) as [F4|F4].
    + assert (E : deflate_stored_body X flush MINB = deflate_stored_body X Z_FINISH MINB) by (rewrite F4; reflexivity).
      rewrite E, (body_eqB MINB X Hbs Hss ltac:(lia)). destruct (sbrkB MINB X); reflexivity.
    + rewrite (body_eqA flush MINB X ltac:(unfold Z_FINISH; exact F4) Hbs Hss ltac:(lia)).
      destruct (sbrk flush MINB X); reflexivity.
Qed.

Definition lboundsE (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X <= 16 /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32
  /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X < 2 ^ 31.

 
Fixpoint lpreE (n : nat) (X : deflate_state) : Prop :=
  lboundsE X /\
  match n with
  | O => hstopE X = true
  | Datatypes.S f => hstopE X = false -> trip_preE X (hlastE X) /\ (hlastE X = 0 -> lpreE f (stripE X (hlastE X)))
  end.

Lemma loop_runE : forall n regs m1 m X,
  DIE m1 m X -> SRE m1 X -> HREGSE regs -> lpreE n X ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0xa8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x370)) : word) M s6u_rom)
    /\ DIE m1' M (fst (deflate_stored_loop n X flush MINB)) /\ SRE m1' (fst (deflate_stored_loop n X flush MINB))
    /\ HREGSE R /\ getr R 19 = zw (if snd (deflate_stored_loop n X flush MINB) =? 0 then 1 else 0) /\ getr R 10 = zw strm)
    /\ K34 regs R.
Proof.
  induction n as [|f IH]; intros regs m1 m X HDI HSR HRG HLp.
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hst).
    destruct (trip_runE regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; rewrite Hst in Hc; discriminate Hc))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop & _) & K1).
    unfold trip_pcE, trip_stE in *. rewrite Hst in Hms, HDI', HSR'.
    destruct (Hstop Hst) as (A19 & A10).
    exists R, m1', M. split; [| k34_chain]. cbn [deflate_stored_loop fst snd]. repeat (split; [assumption|]); assumption.
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hnext).
    cbn [deflate_stored_loop]. rewrite (body_eq_hE X Hbs ltac:(lia)).
    destruct (trip_runE regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; exact (proj1 (Hnext Hc))))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop & Hlast) & K1).
    unfold trip_pcE, trip_stE in *.
    destruct (hstopE X) eqn:EH.
    + destruct (Hstop eq_refl) as (A19 & A10).
      exists R, m1', M. split; [| k34_chain]. cbn [fst snd]. repeat (split; [assumption|]); assumption.
    + destruct (Hnext eq_refl) as (_ & Hrec).
      destruct (Z.eqb_spec (hlastE X) 0) as [L0|L0].
      * destruct (IH R m1' M _ HDI' HSR' HRG' (Hrec L0)) as (R2 & m1'' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B19 & B10) & K2).
        exists R2, m1'', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        repeat (split; [assumption|]); assumption.
      * destruct (Hlast eq_refl L0) as (A19 & A10).
        exists R, m1', M. split; [| k34_chain]. cbn [fst snd]. replace (hlastE X =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0).
        repeat (split; [assumption|]); assumption.
Qed.

End Walk.
End FXG.
