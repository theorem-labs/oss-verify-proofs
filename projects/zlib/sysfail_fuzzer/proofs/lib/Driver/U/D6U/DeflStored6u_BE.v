(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflStored6u_BE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflSlow6u_9.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefFlushPend1 AdlerModel ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE DeflStored6u_1 DeflStored6u_1E DeflStoredCall6u ReadBuf6u FlushPend6u FlushPend6uE DeflStored6u_3 DeflStored6u_3E DeflStored6u_4 DeflStored6u_4E DeflStored6u_5 DeflStored6u_5E DeflStored6u_8 DeflStored6u_8E DeflStored6u_9 DeflStored6u_9E DeflStored6u_A DeflStored6u_AE.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStored6u_B.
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

Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation NF := (Z.to_nat (cs_avail_out (ds_strm ds) + 1)).
Local Abbreviation pro_blkE := (DeflStored6u_8E.pro_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation epi_blkE := (DeflStored6u_8E.epi_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation FRMSE := (DeflStored6u_8E.FRMSE flush sp).
Local Abbreviation loop_runE := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3E.loop_runE ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS).
Local Abbreviation SRE := (DeflStored6u_3E.SRE mem S p zp ds sp).
Local Abbreviation TOPCE := (DeflStored6u_3E.TOPCE sp).
Local Abbreviation lpreE := (DeflStored6u_3E.lpreE ds flush).
Local Abbreviation used_runE := (DeflStored6u_5E.used_runE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation UPREE := (DeflStored6u_5E.UPREE ds).
Local Abbreviation e10_blkE := (DeflStored6u_4E.e10_blkE ROM mem S p zp ds flush ra sp HH HMB).

 
Lemma biuBE : forall regs m1 m X,
  DIE m1 m X -> HREGSE regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x748)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DIE m1 M X /\ HREGSE R
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof.
  first [ exact (DeflStored6u_4E.biu_blkE ROM mem S p zp ds flush ra sp HH HMB)
        | exact (DeflStored6u_4E.biu_blkE ROM mem S p zp ds flush ra sp HH) ].
Qed.
Local Abbreviation mid_runE := (DeflStored6u_AE.mid_runE ROM mem S p zp ds flush ra sp HH HMB MEMCPY).
Local Abbreviation MPREE := (DeflStored6u_AE.MPREE ds).
Local Abbreviation MIDSE := DeflStored6u_AE.MIDSE.
Local Abbreviation fin_runE := (DeflStored6u_9E.fin_runE ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS).
Local Abbreviation FIN2E := (DeflStored6u_9E.FIN2E flush).
Local Abbreviation FCONDE := (DeflStored6u_9E.FCONDE flush).
Local Abbreviation FTSBE := (DeflStored6u_9E.FTSBE flush).
Local Abbreviation FLENE := DeflStored6u_9E.FLENE.
Local Abbreviation e9_stE := DeflStored6u_4E.e9_stE.
Local Abbreviation e3_stE := DeflStored6u_4E.e3_stE.
Local Abbreviation K34 := DeflStoredCall6u.K34.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

 
 
 

Lemma uslide_strmE : forall X, ds_strm (DeflStored6u_5E.USLIDEE X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6u_5E.USLIDEE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma used_strmE : forall X u, ds_strm (deflate_stored_used X u) = ds_strm X.
Proof.
  intros X u. rewrite DeflStored6u_5E.dsu_splitE. unfold DeflStored6u_5E.DSUE, DeflStored6u_4E.e9_stE, DeflStored6u_5E.SBSE.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | exact (uslide_strmE X)].
Qed.

Lemma e9_strmE : forall X, ds_strm (e9_stE X) = ds_strm X.
Proof. intros X. unfold DeflStored6u_4E.e9_stE. destruct (_ <? _); reflexivity. Qed.

Lemma e3_strmE : forall X, ds_strm (e3_stE X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6u_4E.e3_stE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma e3_wrapE : forall X, ds_wrap (e3_stE X) = ds_wrap X.
Proof.
  intros X. unfold DeflStored6u_4E.e3_stE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma mrd_outE : forall Z0 h, 0 <= ds_wrap Z0 <= 2 -> cs_out_rev (ds_strm (DeflStored6u_AE.MRDE Z0 h)) = cs_out_rev (ds_strm Z0).
Proof.
  intros Z0 h Hw. unfold DeflStored6u_AE.MRDE. destruct (negb (h =? 0)); [| reflexivity].
  rewrite (ReadBuf6u.read_buf_win_eq Z0 (ds_strstart Z0) h Hw).
  destruct (ReadBuf6u.rb_n Z0 h =? 0); cbv beta iota zeta; [reflexivity|].
  cbn [ds_strm set_insert set_strstart set_strm set_window]. exact (proj2 (proj2 (DeflStored6u_3E.rbx_cs_outE _ _ _))).
Qed.

Lemma mids_outE : forall X, 0 <= ds_wrap X <= 2 -> cs_out_rev (ds_strm (MIDSE X)) = cs_out_rev (ds_strm X).
Proof.
  intros X Hw. unfold DeflStored6u_AE.MIDSE. destruct (DeflStored6u_AE.MSCE X).
  - rewrite DeflStored6u_AE.slide_splitE. cbv beta iota.
    rewrite mrd_outE by (rewrite e3_wrapE; exact Hw). rewrite e3_strmE. reflexivity.
  - cbv beta iota. apply mrd_outE. exact Hw.
Qed.

Lemma emit_len'E : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_mono'E : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_len'E, E; lia.
Qed.

Lemma fin2_outE : forall Y, (length (cs_out_rev (ds_strm Y)) <= length (cs_out_rev (ds_strm (fst (FIN2E Y)))))%nat.
Proof.
  intros Y. unfold DeflStored6u_9E.FIN2E. destruct (DeflStored6u_9E.FCONDE flush Y); cbn [fst]; [| lia].
  unfold DeflStored6u_9E.FBLKE.
  pose proof (fp_out_mono'E (set_block_start (FTSBE Y) (ds_block_start (FTSBE Y) + FLENE Y))) as F.
  cbn [ds_strm set_block_start] in F. unfold DeflStored6u_9E.FTSBE in F. rewrite DeflStoredCall6u.tsbg_strm in F. exact F.
Qed.

 
 
 

Lemma FRMS_keepE : forall m0 m1 m X regs0, FRMSE m0 regs0 -> TOPCE m0 m1 -> DIE m1 m X -> FRMSE m regs0.
Proof.
  intros m0 m1 m X regs0 HF HT HDI.
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6u in Hsp.
  unfold DeflStored6u_8E.FRMSE in *.
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & C0).
  repeat split;
    (eapply (DeflKit6uE.top_keepE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | apply HT; [unfold DSTORED_FR6u; lia | cbn; lia | eassumption]
                                                       | unfold DSTORED_FR6u; lia | cbn; lia]).
Qed.

Lemma DI_fin_stE : forall m1 m X olen,
  DIE m1 m X -> agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds olen) mem m1 -> olen <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  ZR6u m S p zp X /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X olen (HB & HR & HS3) Hag1 Hol1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6uE.GDoE, ZRFo, DSTORED_FRAME6u, DSTORED_FR6u, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq7E : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits7 :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq7E r k z H eq_refl); clear H end.

Lemma reg_frame_fin7E : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr R3 r) ->
  K34 regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof.
  intros R4 R3 regs H2 Hrest Hfr [K3 K4] r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits7. lia.
Qed.

 
 
 

 
Definition SPREE : Prop :=
  5 <= ds_pending_buf_size ds < 2 ^ 31 /\ 0 <= A0 < 2 ^ 32
  /\ lpreE NF ds
  /\ let XL := fst (deflate_stored_loop NF ds flush MINB) in
     let lst := negb (snd (deflate_stored_loop NF ds flush MINB) =? 0) in
     let XU := deflate_stored_used XL A0 in
     let YF := e9_stE (MIDSE XU) in
     UPREE XL
     /\ 0 <= ds_strstart XU < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm XU) < 2 ^ 32 /\ 0 <= ds_block_start XU < 2 ^ 63
     /\ (DeflStored6u_4E.e10_retE flush XU lst = false ->
          MPREE XU
          /\ 0 <= ds_bi_valid YF <= 64 /\ 14 <= ds_pending_buf_size YF < 2 ^ 31
          /\ 0 <= ds_block_start YF <= ds_strstart YF /\ ds_strstart YF <= 2 * ws
          /\ 0 <= cs_avail_in (ds_strm YF) < 2 ^ 32
          /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window YF) j < 256)
          /\ (FCONDE YF = true -> BINV PBL YF /\ ds_pending (FTSBE YF) <= PBL
                                /\ FlushPend6uE.fp_preE ds (set_block_start (FTSBE YF) (ds_block_start (FTSBE YF) + FLENE YF)))).

Theorem deflate_stored_runE : forall regs,
  SPREE -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_stored) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_stored ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_stored ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_stored ds flush))))))) mem m'
    /\ rod6u m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_stored ds flush)).
Proof.
  intros regs HS P10 P11 P2 P1.
  destruct HS as (Hpbs & HA0 & Hlp & HS). cbv zeta in HS.
   
  assert (EM : forall XL last, deflate_stored_loop NF ds flush MINB = (XL, last) ->
            deflate_stored ds flush =
            if negb (last =? 0) then (deflate_stored_used XL A0, finish_done)
            else if negb (flush =? 0) && negb (flush =? 4) && (cs_avail_in (ds_strm (deflate_stored_used XL A0)) =? 0)
                    && (ds_strstart (deflate_stored_used XL A0) =? ds_block_start (deflate_stored_used XL A0))
                 then (deflate_stored_used XL A0, block_done)
                 else FIN2E (e9_stE (MIDSE (deflate_stored_used XL A0)))).
  { intros XL last EL. unfold deflate_stored. rewrite EL.
    rewrite (DeflStored6u_AE.mid_splitE flush), (DeflStored6u_AE.mid2_finE flush), (DeflStored6u_9E.fin_splitE flush). kref. }
  destruct (deflate_stored_loop NF ds flush MINB) as [XL last] eqn:EL. cbn [fst snd] in HS.
  rewrite (EM XL last eq_refl). clear EM.
  destruct HS as (HU & Hss & Hai & Hbs & Hmid).
  pose proof (dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH) as HWF0. pose proof (DeflSlow6_1_free.wf_wsz _ HWF0) as Wws.
   
  destruct (pro_blkE regs P10 P11 P2 P1 Hpbs HA0) as (R0 & M0 & Hms0 & HDI0 & HFRM & HRG0 & Hfr0 & Hag0).
  assert (HSR0 : SRE M0 M0 ds).
  { split; [| intros a w v _ _ Hc; exact Hc].
    eapply agree_out_weaken; [exact Hag0|]. unfold ZRFo, DSTORED_FRAME6u. cbn [in_franges]. intros x Hx.
    pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6u in Hsp. lia. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_BE.FXG.Walk.loop_runE M0 NF R0 M0 M0 ds HDI0 HSR0 HRG0 Hlp) as (R1 & m1 & M1 & (Hms1 & HDI1 & HSR1 & HRG1 & B19 & B10) & K1).
  rewrite EL in HDI1, HSR1, B19. cbn [fst snd] in HDI1, HSR1, B19.
  destruct (used_runE R1 m1 M1 XL HDI1 HRG1 B10 HU) as (R2 & M2 & (Hms2 & HDI2 & HRG2 & C11 & C19) & K2).
  set (XU := deflate_stored_used XL A0) in *.
  assert (P19 : getr R2 19 = zw (if negb (last =? 0) then 0 else 1)) by (rewrite C19, B19; destruct (last =? 0); reflexivity).
   
  assert (CSP2 : cell s6u_segs M2 SP 8 flush).
  { pose proof (FRMS_keepE M0 m1 M2 _ regs HFRM (proj2 HSR1) HDI2) as HF2.
    destruct HF2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0). exact C0. }
  destruct (e10_blkE R2 m1 M2 XU (negb (last =? 0)) HDI2 HRG2 P19 C11 CSP2 Hss Hai Hbs) as (R3 & Hms3 & HRG3 & D11 & D10 & Hfr3).
  unfold DeflStored6u_4E.e10_pcE in Hms3.
  assert (Hout0 : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm XU))))
    by (unfold XU; rewrite used_strmE; lia).
   
  assert (FIN : forall R M X (code : Z),
            DIE m1 M X -> K34 regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_stored) : word) mem s6u_rom)
                   (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x750)) : word) M s6u_rom) ->
            Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
            exists R' m',
              msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_stored) : word) mem s6u_rom) (mkst R' ra m' s6u_rom)
              /\ ZR6u m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6u m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms Hol.
    destruct (epi_blkE R regs m1 M X HDI (FRMS_keepE M0 m1 M X regs HFRM (proj2 HSR1) HDI) P1 A2)
      as (R9 & Hms9 & B2 & B10' & Hrest & Hfr9).
    destruct (DI_fin_stE m1 M X _ HDI (proj1 HSR1) Hol) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10'; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_fin7E R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  assert (K3 : K34 regs R3) by k34_chain.
  revert Hms3 D10. destruct (DeflStored6u_4E.e10_retE flush XU (negb (last =? 0))) eqn:Hret; intros Hms3 D10.
  -  
    pose proof HRG3 as (_ & A2 & _).
    unfold DeflStored6u_4E.e10_retE in Hret.
    revert Hms3 D10. destruct (negb (last =? 0)) eqn:Hl; cbn [orb] in Hret; intros Hms3 D10.
    +  
      destruct (biuBE R3 m1 M2 XU HDI2 HRG3) as (R3' & M3 & Hms3' & HDI3 & HRG3' & Hfr3').
      assert (A2' : getr R3' 2 = zw SP) by (rewrite (Hfr3' 2%bv eq_refl); exact A2).
      assert (A10' : getr R3' 10 = zw 3) by (rewrite (Hfr3' 10%bv eq_refl); exact (D10 eq_refl)).
      assert (K3' : K34 regs R3') by k34_chain.
      destruct (FIN R3' M3 XU 3 HDI3 K3' A10' A2' ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
                                                             eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms3']) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
    + rewrite Hret.
      destruct (FIN R3 M2 XU 1 HDI2 K3 (D10 eq_refl) A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
                                                             eapply msteps_trans; [exact Hms2 | exact Hms3]) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
  -  
    destruct (Hmid ltac:(first [exact Hret | reflexivity])) as (HMP & Hbv & Hpbs' & Hbs' & Hss' & Hai' & Hwb & Hblk).
    unfold DeflStored6u_4E.e10_retE in Hret. apply Bool.orb_false_elim in Hret. destruct Hret as [Hl Hc].
    rewrite Hl, Hc. rewrite Hl in Hms3.
    destruct (mid_runE R3 m1 M2 XU HDI2 HRG3 D11 HMP) as (R4 & M4 & (Hms4 & HDI4 & HRG4 & E10) & K4).
    assert (CSP : cell s6u_segs M4 SP 8 flush).
    { pose proof (FRMS_keepE M0 m1 M4 _ regs HFRM (proj2 HSR1) HDI4) as HF4.
      destruct HF4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0). exact C0. }
    destruct (fin_runE R4 m1 M4 _ HDI4 HRG4 ltac:(rewrite DeflStored6u_5E.e9_ssE; exact E10) Hbv Hpbs' Hbs' Hss' Hai' Hwb CSP Hblk)
      as (R5 & M5 & (Hms5 & HDI5 & F10 & F2) & K5).
    assert (K5' : K34 regs R5) by k34_chain.
    assert (Hout : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm (fst (FIN2E (e9_stE (MIDSE XU)))))))).
    { pose proof (fin2_outE (e9_stE (MIDSE XU))) as F. rewrite e9_strmE, mids_outE in F.
      - assert (EX : ds_strm XU = ds_strm XL) by (unfold XU; apply used_strmE). rewrite EX in F. lia.
      - destruct HMP as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Hw & _)). exact Hw. }
    destruct (FIN R5 M5 _ _ HDI5 K5' F10 F2
                ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                      eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]) Hout)
      as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    exists R', m'. repeat (split; [assumption|]). assumption.
Qed.

End Walk.

 
 
 

Definition stored_safe6uE (ds : deflate_state) (flush : Z) : Prop :=
  0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769 /\ SPREE ds flush.

Definition deflate_stored_run6uE (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6uE ROM AddrUS.f_deflate_stored DSTORED_FRAME6u deflate_stored SAFE.

Theorem deflate_stored_run6u_okE :
  forall (ROM : (word -> option byte) -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_run6u ROM -> rom_local6u ROM ->
    deflate_stored_run6uE ROM (fun ds flush => DWF ds /\ stored_safe6uE ds flush).
Proof.
  intros ROM MEMCPY TFBITS ADLER HRL.
  unfold deflate_stored_run6uE, lz_contract6uE.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF [HMB HSAFE]] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DSTORED_FR6u <= DSTORED_FRAME6u) by (unfold DSTORED_FRAME6u, DSTORED_FR6u; lia).
  destruct (deflate_stored_runE ROM mem S p zp ds flush ra sp
              {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hfl; dsh_wfE := HWF; dsh_romE := HROM; dsh_romlE := HRL;
                 dsh_KE := HKK |}
              HMB MEMCPY TFBITS regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. replace (zw AddrUS.f_deflate_stored) with ((waddr! AddrUS.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
