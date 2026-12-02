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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefFlushPend1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE DeflStored6u_1 DeflStored6u_1E DeflStoredCall6u DeflStoredCall6uE FlushPend6u FlushPend6uE DeflStored6u_4 DeflStored6u_4E DeflStored6u_7 DeflStored6u_7E.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStored6u_9.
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
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.

Lemma stored_k48'E : DSTORED_FR6u + 48 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_fr0'E : 0 < DSTORED_FR6u. Proof. unfold DSTORED_FR6u. lia. Qed.

Local Abbreviation call_tsb_gE := (DeflStoredCall6uE.call_tsb_gE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH stored_k48'E stored_fr0'E).
Local Abbreviation call_fpE := (FlushPend6uE.call_fpE ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH stored_k48'E stored_fr0'E MEMCPY TFBITS).
Local Abbreviation m6a_blkE := (DeflStored6u_7E.m6a_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6b_blkE := (DeflStored6u_7E.m6b_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6c_blkE := (DeflStored6u_7E.m6c_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6d_blkE := (DeflStored6u_7E.m6d_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m7_blkE := (DeflStored6u_7E.m7_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m8_blkE := (DeflStored6u_7E.m8_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m9_blkE := (DeflStored6u_7E.m9_blkE ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation HREGSLE := (DeflStored6u_7E.HREGSLE S ds flush sp).
Local Abbreviation HREGSL_viaE := (DeflStored6u_7E.HREGSL_viaE S ds flush sp).
Local Abbreviation e9_stE := DeflStored6u_4E.e9_stE.
Local Abbreviation m6_hE := DeflStored6u_7E.m6_hE.

 
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

 
 
 

Definition FLEFTE (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCONDE (s : deflate_state) : bool :=
  (MIN (m6_hE s) (ds_w_size s) <=? FLEFTE s)
  || ((negb (FLEFTE s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFTE s <=? m6_hE s)).
Definition FLENE (s : deflate_state) : Z := MIN (FLEFTE s) (m6_hE s).
Definition FLASTE (s : deflate_state) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm s) =? 0) && (FLENE s =? FLEFTE s) then 1 else 0.
Definition FTSBE (s : deflate_state) : deflate_state := tr_stored_block s (Some (ds_block_start s)) (FLENE s) (FLASTE s).
Definition FBLKE (s : deflate_state) : deflate_state :=
  flush_pending (set_block_start (FTSBE s) (ds_block_start (FTSBE s) + FLENE s)).
Definition FIN2E (s : deflate_state) : deflate_state * block_state :=
  if FCONDE s then (FBLKE s, if negb (FLASTE s =? 0) then finish_started else need_more) else (s, need_more).

Lemma fin_splitE : forall s, deflate_stored_fin s flush = FIN2E (e9_stE s).
Proof. intros s. kref. Qed.

Lemma keeps_bsE : keeps ds_block_start true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma tsbg_bsE : forall s buf len last, ds_block_start (tr_stored_block s buf len last) = ds_block_start s.
Proof. intros. exact (k_tr_stored_block ds_block_start true true keeps_bsE eq_refl s buf len last). Qed.

Lemma code_lastE : forall l, 0 <= l <= 1 -> bs_code (if negb (l =? 0) then finish_started else need_more) = 2 * l.
Proof. intros l Hl. assert (E : l = 0 \/ l = 1) by lia. destruct E as [->| ->]; reflexivity. Qed.

Lemma flast_rngE : forall s, 0 <= FLASTE s <= 1.
Proof. intros s. unfold FLASTE. destruct (_ && _ && _); lia. Qed.

 
 
 

Lemma fin_blk_runE : forall regs m1 m Y,
  DIE m1 m Y -> HREGSE regs -> getr regs 11 = zw (m6_hE Y) -> getr regs 12 = zw (ds_block_start Y) ->
  getr regs 13 = zw (FLEFTE Y) -> getr regs 14 = zw (FLEFTE Y) ->
  0 <= m6_hE Y < 2 ^ 31 -> 0 <= FLEFTE Y < 2 ^ 31 -> 0 <= ds_block_start Y -> ds_block_start Y + FLEFTE Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  BINV PBL Y -> ds_pending (FTSBE Y) <= PBL ->
  FlushPend6uE.fp_preE ds (set_block_start (FTSBE Y) (ds_block_start (FTSBE Y) + FLENE Y)) ->
  cell s6u_segs m SP 8 flush ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x6b4)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DIE m1 M (FBLKE Y) /\ getr R 10 = zw (2 * FLASTE Y) /\ getr R 2 = zw SP)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y HDI HRG P11 P12 P13 P14 Hh Hl Hbs Hbl Hai Hwb HBI Hroom Hfp CSP.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (flast_rngE Y) as Hlast.
  assert (Hlen : 0 <= FLENE Y <= FLEFTE Y) by (unfold FLENE, MIN; destruct (Z.ltb_spec (m6_hE Y) (FLEFTE Y)); lia).
  destruct (m7_blkE regs m1 m Y (m6_hE Y) (FLEFTE Y) HDI HRG P11 P12 P13 P14 Hh Hl Hbs Hbl Hai CSP)
    as (R7 & Hms7 & HRG7 & A18 & A10 & A11 & A12 & A13 & A1 & Hfr7).
  pose proof HRG7 as (_ & Q2 & _).
  destruct (call_tsb_gE R7 m1 m Y ((waddr! (AddrUS.f_deflate_stored + 0x720)) : word) (Some (ds_block_start Y)) (W + ds_block_start Y)
              (FLENE Y) (FLASTE Y) HDI ltac:(apply ret_ok_even; reflexivity) HBI Hroom Hlast ltac:(lia)
              ltac:(split; [reflexivity|]; split; [exact Hbs|]; split; [lia | intros j Hj; apply Hwb; lia])
              A10 A11 A12 A13 Q2 A1)
    as (R8 & m8 & Hms8 & HDI8 & _ & Hfr8).
  symex_pc_lit_in Hms8.
  assert (HRG8 : HREGSLE R8 (FLASTE Y)) by (apply (HREGSL_viaE _ _ _ _ HRG7 Hfr8); reflexivity).
  destruct (m8_blkE R8 m1 m8 (FTSBE Y) (FLENE Y) (FLASTE Y) HDI8 HRG8 ltac:(rewrite (Hfr8 18%bv eq_refl); exact A18) ltac:(lia)
              ltac:(unfold FTSBE; rewrite tsbg_bsE; lia) Hlast)
    as (R9 & M9 & Hms9 & HDI9 & HRG9 & B10 & B1 & Hfr9).
  pose proof HRG9 as (_ & Q2' & _).
  destruct (call_fpE R9 m1 M9 _ ((waddr! (AddrUS.f_deflate_stored + 0x740)) : word) HDI9 B10 Q2' B1 ltac:(apply ret_ok_even; reflexivity) Hfp)
    as (R10 & M10 & Hms10 & HDI10 & C2 & C1 & Hfr10).
  symex_pc_lit_in Hms10.
  assert (HRG10 : HREGSLE R10 (FLASTE Y)) by (apply (HREGSL_viaE _ _ _ _ HRG9 Hfr10); reflexivity).
  destruct (m9_blkE R10 m1 M10 _ (FLASTE Y) HDI10 HRG10 Hlast) as (R11 & M11 & Hms11 & HDI11 & HRG11 & D10 & Hfr11).
  exists R11, M11. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms7|]; eapply msteps_trans; [exact Hms8|]; eapply msteps_trans; [exact Hms9|];
          eapply msteps_trans; [exact Hms10 | exact Hms11]|].
  split; [exact HDI11|]. split; [exact D10|]. destruct HRG11 as (_ & D2 & _). exact D2.
Qed.

 
 
 

Lemma fin_runE : forall regs m1 m Y,
  DIE m1 m Y -> HREGSE regs -> getr regs 10 = zw (ds_strstart Y) ->
  0 <= ds_bi_valid Y <= 64 -> 14 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= ds_block_start Y <= ds_strstart Y -> ds_strstart Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  cell s6u_segs m SP 8 flush ->
  (FCONDE Y = true -> BINV PBL Y /\ ds_pending (FTSBE Y) <= PBL
                     /\ FlushPend6uE.fp_preE ds (set_block_start (FTSBE Y) (ds_block_start (FTSBE Y) + FLENE Y))) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_stored + 0x620)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrUS.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DIE m1 M (fst (FIN2E Y)) /\ getr R 10 = zw (bs_code (snd (FIN2E Y))) /\ getr R 2 = zw SP)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y HDI HRG P10 Hbv Hpbs Hbs Hss Hai Hwb CSP Hblk.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & _ & (Ews & _ & _)).
  assert (Hh : 0 <= m6_hE Y < 2 ^ 31).
  { unfold DeflStored6u_7E.m6_hE, DeflStored6u_7E.m6_hhE, MIN, MAX_STORED. rewrite Z.shiftr_div_pow2 by lia.
    assert (5 <= (ds_bi_valid Y + 42) / 2 ^ 3 <= 14) by (change (2 ^ 3) with 8; split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
    destruct (Z.ltb_spec 65535 (ds_pending_buf_size Y - (ds_bi_valid Y + 42) / 2 ^ 3)); lia. }
  assert (EL : FLEFTE Y = ds_strstart Y - ds_block_start Y) by (unfold FLEFTE; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  assert (EFC : FCONDE Y = (MIN (m6_hE Y) ws <=? ds_strstart Y - ds_block_start Y)
                          || DeflStored6u_7E.m6d_goE flush Y (m6_hE Y) (ds_strstart Y - ds_block_start Y))
    by (unfold FCONDE, DeflStored6u_7E.m6d_goE; rewrite EL, Ews; reflexivity).
  destruct (m6a_blkE regs m1 m Y HDI HRG Hbv Hpbs) as (R1 & Hms1 & HRG1 & A11 & Hfr1).
  destruct (m6b_blkE R1 m1 m Y (m6_hE Y) HDI HRG1 ltac:(rewrite (Hfr1 10%bv eq_refl); exact P10) A11 Hh Hbs ltac:(lia))
    as (R2 & Hms2 & HRG2 & B10 & B12 & B13 & Hfr2).
  assert (Hmb : 0 <= MIN (m6_hE Y) ws < 2 ^ 31) by (unfold MIN; destruct (Z.ltb_spec ws (m6_hE Y)); lia).
  destruct (m6c_blkE R2 m1 m Y (MIN (m6_hE Y) ws) (ds_strstart Y - ds_block_start Y) HDI HRG2 B10 B13 Hmb ltac:(lia))
    as (R3 & Hms3 & HRG3 & C14 & Hfr3).
  unfold DeflStored6u_7E.m6c_pcE in Hms3.
  assert (P11' : getr R3 11 = zw (m6_hE Y)) by (rewrite (Hfr3 11%bv eq_refl), (Hfr2 11%bv eq_refl); exact A11).
  assert (P12' : getr R3 12 = zw (ds_block_start Y)) by (rewrite (Hfr3 12%bv eq_refl); exact B12).
  assert (P13' : getr R3 13 = zw (ds_strstart Y - ds_block_start Y)) by (rewrite (Hfr3 13%bv eq_refl); exact B13).
  unfold FIN2E. rewrite EFC. revert Hms3.
  destruct (Z.leb_spec (MIN (m6_hE Y) ws) (ds_strstart Y - ds_block_start Y)) as [G1|G1]; intros Hms3; cbn [orb fst snd].
  -  
    assert (Hb : FCONDE Y = true) by (rewrite EFC; first [reflexivity | rewrite (proj2 (Z.leb_le _ _) G1); reflexivity]).
    destruct (Hblk Hb) as (HBI & Hroom & Hfp).
    destruct (fin_blk_runE R3 m1 m Y HDI HRG3 P11' P12' ltac:(rewrite EL; exact P13') ltac:(rewrite EL; exact C14)
                Hh ltac:(rewrite EL; lia) ltac:(lia) ltac:(rewrite EL; lia) Hai Hwb HBI Hroom Hfp CSP)
      as (R & M & (Hms & HDI' & D10 & D2) & K9).
    exists R, M. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms]|].
    split; [exact HDI'|]. split; [rewrite code_lastE by apply flast_rngE; exact D10 | exact D2].
  - destruct (m6d_blkE R3 m1 m Y (m6_hE Y) (ds_strstart Y - ds_block_start Y) HDI HRG3 P13' P11' ltac:(lia) Hh Hai CSP)
      as (R4 & Hms4 & HRG4 & D10 & Hfr4).
    unfold DeflStored6u_7E.m6d_pcE in Hms4. revert Hms4 D10.
    destruct (DeflStored6u_7E.m6d_goE flush Y (m6_hE Y) (ds_strstart Y - ds_block_start Y)) eqn:Hgo; intros Hms4 D10; cbn [fst snd].
    + assert (Hb : FCONDE Y = true) by (rewrite EFC; first [reflexivity | rewrite Hgo; apply Bool.orb_true_r]).
      destruct (Hblk Hb) as (HBI & Hroom & Hfp).
      destruct (fin_blk_runE R4 m1 m Y HDI HRG4 ltac:(rewrite (Hfr4 11%bv eq_refl); exact P11')
                  ltac:(rewrite (Hfr4 12%bv eq_refl); exact P12') ltac:(rewrite (Hfr4 13%bv eq_refl), EL; exact P13')
                  ltac:(rewrite (Hfr4 14%bv eq_refl), EL; exact C14)
                  Hh ltac:(rewrite EL; lia) ltac:(lia) ltac:(rewrite EL; lia) Hai Hwb HBI Hroom Hfp CSP)
        as (R & M & (Hms & HDI' & D10' & D2) & K9).
      exists R, M. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms]|].
      split; [exact HDI'|]. split; [rewrite code_lastE by apply flast_rngE; exact D10' | exact D2].
    + exists R4, m. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI|]. split; [exact (D10 eq_refl)|]. destruct HRG4 as (_ & D2 & _). exact D2.
Qed.

End Walk.
End FXG.
