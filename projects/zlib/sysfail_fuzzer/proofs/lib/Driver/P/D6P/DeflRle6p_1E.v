(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_3pE DeflSlow6_5pE DeflSlow6_6pE.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p Lmatch6_runp FillWin6ApE FillWin6DpE DeflBlkApi6p DeflKit6pE DeflCall6pE DeflHuff6p_ME DeflRle6p_ME.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition drCp : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrPS.f_deflate_rle + 0x84)); (addr! (AddrPS.f_deflate_rle + 0x90)); (addr! (AddrPS.f_deflate_rle + 0xa0));
       (addr! (AddrPS.f_deflate_rle + 0xc4)); (addr! (AddrPS.f_deflate_rle + 0xd0)); (addr! (AddrPS.f_deflate_rle + 0xfc));
       (addr! (AddrPS.f_deflate_rle + 0x168)); (addr! (AddrPS.f_deflate_rle + 0x16c)); (addr! (AddrPS.f_deflate_rle + 0x1fc));
       (addr! (AddrPS.f_deflate_rle + 0x230)); (addr! (AddrPS.f_deflate_rle + 0x248)); (addr! (AddrPS.f_deflate_rle + 0x26c));
       (addr! (AddrPS.f_deflate_rle + 0x330)); (addr! (AddrPS.f_deflate_rle + 0x40c)); (addr! (AddrPS.f_deflate_rle + 0x414));
       (addr! (AddrPS.f_deflate_rle + 0x438)); (addr! (AddrPS.f_deflate_rle + 0x470)); (addr! (AddrPS.f_deflate_rle + 0x488));
       (addr! (AddrPS.f_deflate_rle + 0x4ac)); (addr! (AddrPS.f_deflate_rle + 0x4f4)); (addr! (AddrPS.f_deflate_rle + 0x538));
       (addr! (AddrPS.f_deflate_rle + 0x550)); (addr! (AddrPS.f_deflate_rle + 0x574)); (addr! (AddrPS.f_deflate_rle + 0x5bc));
       (addr! (AddrPS.f_deflate_rle + 0x5cc));
       AddrPS.f_fill_window; AddrPS.f__tr_flush_block; AddrPS.f__tr_flush_bits; AddrPS.f_memcpy] [].



 
Definition HREGS (S flush sp : Z) (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw (sp - 128) /\ getr R 9 = zw flush /\ getr R 20 = zw 4294967295
  /\ getr R 21 = zw (S + 212) /\ getr R 22 = zw 259 /\ getr R 23 = zw (S + 5888) /\ getr R 24 = zw 3 /\ getr R 25 = zw 250
  /\ getr R 27 = zw (AddrPS.p_deflate_rle__7c).

Lemma HREGS_via : forall S flush sp R R' L,
  HREGS S flush sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 9; 20; 21; 22; 23; 24; 25; 27]%bv = true ->
  HREGS S flush sp R'.
Proof using .
  intros S flush sp R R' L (A8 & A2 & A9 & A20 & A21 & A22 & A23 & A24 & A25 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X9 & X20 & X21 & X22 & X23 & X24 & X25 & X27 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

 
Definition TREGS (S sp : Z) (R : bvmap 5 word) : Prop := getr R 8 = zw S /\ getr R 2 = zw (sp - 128).

Lemma TREGS_via : forall S sp R R' L,
  TREGS S sp R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2]%bv = true ->
  TREGS S sp R'.
Proof using .
  intros S sp R R' L (A8 & A2) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & _).
  unfold TREGS. rewrite !Hfr by assumption. split; assumption.
Qed.

Lemma HREGS_TREGS : forall S flush sp R, HREGS S flush sp R -> TREGS S sp R.
Proof using . intros S flush sp R (A8 & A2 & _). split; assumption. Qed.

Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (20, ELit 4294967295); (21, EAdd (EVar 32%nat) (ELit 212));
   (22, ELit 259); (23, EAdd (EVar 32%nat) (ELit 5888)); (24, ELit 3); (25, ELit 250); (27, ELit (AddrPS.p_deflate_rle__7c))].
 
Definition HPINST : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 34%nat); (20, ELit 4294967295); (22, ELit 259); (24, ELit 3); (25, ELit 250);
   (27, ELit (AddrPS.p_deflate_rle__7c))].
 
Definition TPINS : list (Z * expr) := [(8, EVar 32%nat); (2, EVar 33%nat)].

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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DRLE_FRAME6p DRLE_FR6p.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DRLE_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DRLE_FRAME6p DRLE_FR6p).
Local Abbreviation HREGSs := (HREGS S flush sp).
Local Abbreviation TREGSs := (TREGS S sp).
Local Abbreviation FPR := (DeflSlow6_6pE.FPR S p).
Local Abbreviation fp_tower := (DeflSlow6_6pE.fp_tower S p zp).
Local Abbreviation fb_bufp := (DeflSlow6_6pE.fb_bufp p).
Local Abbreviation fb_len := DeflSlow6_6pE.fb_len.

Let HL : ZRH6p DRLE_FRAME6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S flush sp _ _ _ HRG Hfr); reflexivity.
Local Ltac tregs_via HRG Hfr := apply (TREGS_via S sp _ _ _ HRG Hfr); reflexivity.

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
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS drCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.
Local Ltac runW fuel dirs rds pinsx vbx pvx X := run_gen TPINS fuel dirs rds pinsx vbx pvx X.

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
  unfold DRLE_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DRLE_FRAME6p, DRLE_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  let P21 := fresh "P21" in let P22 := fresh "P22" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P20 & P21 & P22 & P23 & P24 & P25 & P27).
Local Ltac open_tregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in pose proof HRG as (P8 & P2).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 | rewrite sxm16 ].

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
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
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

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.



Definition LOC (m : word -> option byte) : Prop :=
  cell DPSImg.psegsS m (SP + 16) 8 (S + 2504) /\ cell DPSImg.psegsS m (SP + 8) 8 AddrPS.d__length_code.

Lemma LOC_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DRLE_FRAME6p in Hsp.
  unfold LOC. split;
    (eapply (cell_agree_out DPSImg.psegsS (DeflKit6pE.GDo S p zp ds sp DRLE_FRAME6p DRLE_FR6p (ds_strm X)) m1 m);
      [exact HAG | intros x Hx Hin; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.out_GDo _ _ _ _ _ _ _ _ _ _ _ HH _ _ Hin ltac:(lia) ltac:(unfold DRLE_FR6p; lia)) | lia | cbn; lia | assumption]).
Qed.

 
 
 

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <=? 258 then ((waddr! AddrPS.f_fill_window) : word) else ((waddr! (AddrPS.f_deflate_rle + 0xc4)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0x90)) : word) m s6p_rom) (mkst R (head_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (ds_lookahead X <= 258 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_rle + 0xa0)) : word))
    /\ (258 < ds_lookahead X -> getr R 11 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <=? 258) && (flush =? 0) then ((waddr! (AddrPS.f_deflate_rle + 0x40c)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrPS.f_deflate_rle + 0x414)) : word)
  else if (ds_lookahead X <? 3) || (ds_strstart X =? 0) then ((waddr! (AddrPS.f_deflate_rle + 0x168)) : word)
  else ((waddr! (AddrPS.f_deflate_rle + 0xd0)) : word).

 
Definition fillr_st (X : deflate_state) : deflate_state :=
  if ((ds_lookahead X <=? 258) && (flush =? 0)) || (ds_lookahead X =? 0) then X else set_match_length X 0.

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_lookahead X <= 2 * ws -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xa0)) : word) m s6p_rom) (mkst R (fillr_pc X) M s6p_rom)
    /\ DI m1 M (fillr_st X)
    /\ HREGSs R /\ getr R 11 = zw (ds_lookahead X)
    /\ (ds_lookahead X <> 0 -> negb ((ds_lookahead X <=? 258) && (flush =? 0)) = true -> getr R 10 = zw (ds_strstart X))
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk Hstr. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160.
  unfold fillr_pc, fillr_st.
  Local Ltac fr0_fin HRG Hms HR Hfr :=
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ Hn; discriminate Hn | intros _ _; reg1 HR Hfr] | fr_weak Hfr].
  Local Ltac fr1_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros; exfalso; lia | let Hn := fresh "Hn" in intros _ Hn; discriminate Hn | intros _ _; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec flush 0) as [F0|F0]; destruct (Z.leb_spec (ds_lookahead X) 258) as [Hlo|Hhi]; cbn [andb orb].
  - run 8%nat [false; true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    fr0_fin HRG Hms HR Hfr.
  - replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run 14%nat [false; false; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X.
      fr1_fin HDI HRG Hms HR Hfr.
    + run 14%nat [false; false; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X.
      fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0].
    + rewrite L0 in C180.
      run 8%nat [true; true] [RVal (ELit 0)] NoPins NoBounds (@nil Z) X.
      lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
      split; [exact Hms|]; split; [the_DI|]; split; [hregs_via HRG Hfr|].
      split; [rewrite L0; reg1 HR Hfr|]. split; [intros; exfalso; lia | fr_weak Hfr].
    + destruct (Z.ltb_spec (ds_lookahead X) 3) as [L3|L3]; cbn [orb].
      * run 12%nat [true; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
          [ds_lookahead X; ds_strstart X] X.
        fr1_fin HDI HRG Hms HR Hfr.
      * destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
        -- run 14%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X.
           fr1_fin HDI HRG Hms HR Hfr.
        -- run 14%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
             [ds_lookahead X; ds_strstart X] X.
           fr1_fin HDI HRG Hms HR Hfr.
  - destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; [lia|].
    replace (ds_lookahead X <? 3) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
    + run 14%nat [true; false; false; false] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X.
      fr1_fin HDI HRG Hms HR Hfr.
    + run 14%nat [true; false; false; true] [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 65537); (36%nat, 2 ^ 31)]
        [ds_lookahead X; ds_strstart X] X.
      fr1_fin HDI HRG Hms HR Hfr.
Qed.

 
 
 

Definition nofill_pc (X : deflate_state) : word :=
  if ds_strstart X =? 0 then ((waddr! (AddrPS.f_deflate_rle + 0x168)) : word) else ((waddr! (AddrPS.f_deflate_rle + 0xd0)) : word).

Lemma nofill_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xc4)) : word) m s6p_rom) (mkst R (nofill_pc X) M s6p_rom)
    /\ DI m1 M (set_match_length X 0)
    /\ HREGSs R /\ getr R 10 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hstr. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_match_length _ _ _ _ Hsc) as C160.
  unfold nofill_pc.
  Local Ltac nf_fin HDI HRG Hms HR Hfr :=
    clear_aparts;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|]; split; [eq_DI; st_close idtac|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_strstart X) 0) as [S0|S0].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. nf_fin HDI HRG Hms HR Hfr.
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 2 ^ 31)] [ds_strstart X] X. nf_fin HDI HRG Hms HR Hfr.
Qed.

 


 

Definition scan3_pc (X : deflate_state) : word :=
  if r_ok3 X then ((waddr! (AddrPS.f_deflate_rle + 0xfc)) : word) else ((waddr! (AddrPS.f_deflate_rle + 0x168)) : word).

Lemma scan3_blk : forall regs m1 m X,
  DI m1 m X -> HREGSs regs -> getr regs 10 = zw (ds_strstart X) ->
  1 <= ds_strstart X -> ds_strstart X + MAX_MATCH < 2 * ws ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_rle + 0xd0)) : word) m s6p_rom) (mkst R (scan3_pc X) m s6p_rom)
    /\ HREGSs R
    /\ (r_ok3 X = true -> getr R 13 = zw (W + ds_strstart X) /\ getr R 12 = zw (W + ds_strstart X + 258)
                          /\ getr R 14 = zw (arr_get (ds_window X) (ds_strstart X - 1)) /\ getr R 15 = zw 0)
    /\ (forall r : reg, reg_in r [12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Hs1 Hs258 Hwb. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  unfold MAX_MATCH in Hs258.
  set (str := ds_strstart X) in *.
  assert (Ewb : forall j, 0 <= j < 2 * ws -> wb (ds_window X) j = arr_get (ds_window X) j)
    by (intros j Hj; apply wb_get; [intros i Hi; apply Hwb; rewrite <- Lw; exact Hi | rewrite Lw; lia]).
  assert (E0 : wb (ds_window X) (str + -1) = arr_get (ds_window X) (str - 1))
    by (replace (str + -1) with (str - 1) by lia; apply Ewb; lia).
  pose proof (Ewb str ltac:(lia)) as E1.
  pose proof (Ewb (str + 1) ltac:(lia)) as E2. pose proof (Ewb (str + 2) ltac:(lia)) as E3.
  unfold scan3_pc, r_ok3. fold str.
  replace (str - 1 + 1) with str in * by lia.
  cbn [rle_cmpk]. replace (str - 1 + 1) with str by lia. replace (str + 1 + 1) with (str + 2) by lia.
  Local Ltac s3_fin Hms HRG HR Hfr E0 :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [first [ let Hc := fresh "Hc" in intros Hc; discriminate Hc
                  | intros _; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                    split; [ let A14 := fresh "A14" in symex_reg HR (14%bv : reg) as A14; rewrite A14; nf; rewrite E0; reflexivity
                           | reg1 HR Hfr ] ]
           | fr_weak Hfr].
  destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) str)) as [Q0|Q0].
  - destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) (str + 1))) as [Q1|Q1].
    + destruct (Z.eqb_spec (arr_get (ds_window X) (str - 1)) (arr_get (ds_window X) (str + 2))) as [Q2|Q2]; cbn [snd].
      * run 20%nat [false; false; false]
          [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1))); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2)))]
          [(10, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X.
        all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; lia).
        s3_fin Hms HRG HR Hfr E0.
      * run 20%nat [false; false; true]
          [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1))); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2)))]
          [(10, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X.
        all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; lia).
        s3_fin Hms HRG HR Hfr E0.
    + cbn [snd].
      run 20%nat [false; true]
        [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35));
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 1)))]
        [(10, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X.
      all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; lia).
      s3_fin Hms HRG HR Hfr E0.
  - cbn [snd].
    run 20%nat [true]
      [RVal (EVar 36); RVal (EApp1 0%nat (EAdd (EVar 35) (ELit (-1)))); RVal (EApp1 0%nat (EVar 35))]
      [(10, EVar 35%nat)] [(35%nat, 65536); (36%nat, 2 ^ 63)] [str; W] X.
    all: try (nf; rewrite ?E0, ?E1, ?E2, ?E3; lia).
    s3_fin Hms HRG HR Hfr E0.
Qed.

End Walk.
End FXG.
