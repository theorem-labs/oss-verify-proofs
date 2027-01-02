(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflSlow6_2pE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflSlow6_2.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  RomRead TreesRod FlushBlockModel BitsLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition dsC6p : cfg :=
  CFG dfFB [] [EVar 1%nat; EVar 35%nat]
      [(addr! (AddrPS.f_deflate_slow + 0x84)); (addr! (AddrPS.f_deflate_slow + 0xa8)); (addr! (AddrPS.f_deflate_slow + 0xb8)); (addr! (AddrPS.f_deflate_slow + 0xc8)); (addr! (AddrPS.f_deflate_slow + 0xec)); (addr! (AddrPS.f_deflate_slow + 0xf4)); (addr! (AddrPS.f_deflate_slow + 0x194)); (addr! (AddrPS.f_deflate_slow + 0x1ac)); (addr! (AddrPS.f_deflate_slow + 0x1d4)); (addr! (AddrPS.f_deflate_slow + 0x1d8)); (addr! (AddrPS.f_deflate_slow + 0x1e0)); (addr! (AddrPS.f_deflate_slow + 0x2f8)); (addr! (AddrPS.f_deflate_slow + 0x368)); (addr! (AddrPS.f_deflate_slow + 0x370)); (addr! (AddrPS.f_deflate_slow + 0x3f4)); (addr! (AddrPS.f_deflate_slow + 0x424));
       (addr! (AddrPS.f_deflate_slow + 0x410)); (addr! (AddrPS.f_deflate_slow + 0x440)); (addr! (AddrPS.f_deflate_slow + 0x480)); (addr! (AddrPS.f_deflate_slow + 0x498)); (addr! (AddrPS.f_deflate_slow + 0x4bc)); (addr! (AddrPS.f_deflate_slow + 0x504)); (addr! (AddrPS.f_deflate_slow + 0x52c)); (addr! (AddrPS.f_deflate_slow + 0x544)); (addr! (AddrPS.f_deflate_slow + 0x568)); (addr! (AddrPS.f_deflate_slow + 0x5b4)); (addr! (AddrPS.f_deflate_slow + 0x5bc));
       (addr! (AddrPS.f_deflate_slow + 0x640)); (addr! (AddrPS.f_deflate_slow + 0x67c)); (addr! (AddrPS.f_deflate_slow + 0x6b4)); (addr! (AddrPS.f_deflate_slow + 0x6cc)); (addr! (AddrPS.f_deflate_slow + 0x6f0)); (addr! (AddrPS.f_deflate_slow + 0x738)); (addr! (AddrPS.f_deflate_slow + 0x778)); (addr! (AddrPS.f_deflate_slow + 0x790)); (addr! (AddrPS.f_deflate_slow + 0x7b4)); (addr! (AddrPS.f_deflate_slow + 0x7fc)); (addr! (AddrPS.f_deflate_slow + 0x808)); (addr! (AddrPS.f_deflate_slow + 0x80c));
       AddrPS.f_fill_window; AddrPS.f_longest_match; AddrPS.f__tr_flush_block; AddrPS.f__tr_flush_bits; AddrPS.f_memcpy] [].

Definition LOC4 (sp : Z) (m : word -> option byte) : Prop :=
  cell DPSImg.psegsS m (sp - 128 + 16) 8 4294967295 /\ cell DPSImg.psegsS m (sp - 128 + 8) 8 4097.

 
Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof using . intros P H; exact H. Qed.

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
Local Abbreviation SP := (sp - 128).
Hypothesis HH : DSH ROM mem S p zp ds flush ra sp.
Local Abbreviation DI := (DeflSlow6_1pE.DI ROM mem S p zp ds sp).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflSlow6_1pE.Fd S p zp ds sp) mem S p PBL).
Local Abbreviation RZ := (DeflSlow6_1pE.RZ ROM mem S p zp ds sp).

Let HL : ZRH6p DSLOW_FRAME6 mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflSlow6_1pE.HREGS S sp).
Local Abbreviation DI_eqst := (DeflSlow6_1pE.DI_eqst ROM mem S p zp ds sp).
Local Abbreviation LOC := (LOC4 sp).

Lemma LOC4_DI : forall m1 m X, LOC m1 -> DI m1 m X -> LOC m.
Proof using HH.
  intros m1 m X (L1 & L2) (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _) & (_ & _ & _ & _ & Eout & Hao & Hol)) & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  unfold LOC4. split;
    (eapply (cell_agree_out DPSImg.psegsS _ m1 m); [exact HAG | intros x Hx Hin; eapply out_GDo; [exact HH | exact Hin | lia | lia] | lia | cbn; lia | assumption]).
Qed.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via S sp _ _ _ HRG Hfr); reflexivity.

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
    symex DPSImg.psegsS dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
 
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.



Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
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
          | assert (Hfb : fb_goals EE fbv);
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
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.
Local Ltac run_genO base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dfVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPSImg.psegsS dsC6p fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac runO fuel dirs rds pinsx vbx pvx X := run_genO HPINS fuel dirs rds pinsx vbx pvx X.
 
Local Ltac side_left :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

 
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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPSImg.psegsS _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DSLOW_FRAME6 in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P21 := fresh "P21" in let P22 := fresh "P22" in
  let P27 := fresh "P27" in let P20 := fresh "P20" in let P23 := fresh "P23" in let P24 := fresh "P24" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P21 & P22 & P27 & P20 & P23 & P24 & P26).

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
          | H1 : DeflSlow6_1pE.DI _ ?mem ?S ?p ?zp ?ds ?sp ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

 
Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

 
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


 
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _);
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

 
Lemma le_bytes_sx32 : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof using . intros x. apply Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.
Lemma sx32_cases : forall a, 0 <= a < 2 ^ 32 ->
  (a < 2 ^ 31 /\ szwrap 32 a mod 2 ^ 64 = a) \/ (2 ^ 31 <= a /\ szwrap 32 a mod 2 ^ 64 = a + 2 ^ 64 - 2 ^ 32).
Proof using .
  intros a Ha. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 31) with 2147483648. change (2 ^ 64) with 18446744073709551616.
  destruct (Z_lt_le_dec a 2147483648).
  - left. split; [lia|]. rewrite (Z.mod_small (a + 2147483648)) by lia. rewrite Z.mod_small by lia. lia.
  - right. split; [lia|]. replace ((a + 2147483648) mod 4294967296) with (a + 2147483648 - 4294967296) by (Z.to_euclidean_division_equations; lia).
    Z.to_euclidean_division_equations; lia.
Qed.
Lemma sx32_u64_ge : forall a q, 0 <= a < 2 ^ 32 -> 0 <= q < 2 ^ 31 -> q <= a -> q <= szwrap 32 a mod 2 ^ 64.
Proof using . intros a q Ha Hp Hle. destruct (sx32_cases a Ha) as [[? E]|[? E]]; rewrite E; lia. Qed.
Lemma sx32_u64_nz : forall a, 0 < a < 2 ^ 32 -> szwrap 32 a mod 2 ^ 64 <> 0.
Proof using . intros a Ha. destruct (sx32_cases a ltac:(lia)) as [[? E]|[? E]]; rewrite E; lia. Qed.
 
Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

 
 
 

Definition ltail_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart X (ds_strstart X + 1)) (ds_lookahead X - 1).

Definition ltail_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) =? 0 then ((waddr! (AddrPS.f_deflate_slow + 0x80c)) : word) else ((waddr! (AddrPS.f_deflate_slow + 0xa8)) : word).

Lemma ltail_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  0 <= ds_strstart X -> 1 <= ds_lookahead X -> ds_strstart X + ds_lookahead X <= 2 * ws ->
  cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0x84)) : word) m s6p_rom) (mkst R (ltail_pc X) M s6p_rom)
    /\ DI m1 M (ltail_st X)
    /\ HREGS R /\ (cs_avail_out (ds_strm X) = 0 -> getr R 10 = zw 0)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hs0 Hl1 Hsl Hav. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. replace (S + 0) with S in C0 by lia. pose proof (zsl_avail_out DPSImg.psegsS _ _ _ _ _ Zs) as Z32.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  apartF 1%nat 6%nat A16.
  unfold ltail_pc. destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in Z32.
    run 12%nat [true] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0)] NoPins
      [(35%nat, 2 ^ 63); (36%nat, 65537); (37%nat, 65537)]
      [strm; ds_strstart X; ds_lookahead X] X.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart; KLookahead].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold ltail_st; st_close idtac|].
    split; [hregs_via HRG Hfr|]. split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
    run 12%nat [false] [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] NoPins
      [(35%nat, 2 ^ 63); (36%nat, 65537); (37%nat, 65537); (38%nat, 2 ^ 32)]
      [strm; ds_strstart X; ds_lookahead X; cs_avail_out (ds_strm X)] X.
    clear_aparts.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KStrstart; KLookahead].
    ex2. split; [exact Hms|].
    split; [lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end; unfold ltail_st; st_close idtac|].
    split; [hregs_via HRG Hfr|]. split; [intros E; exfalso; exact (Hnz E) | fr_weak Hfr].
Qed.

 
 
 

Definition head_pc (X : deflate_state) : word :=
  if ds_lookahead X <? 262 then ((waddr! AddrPS.f_fill_window) : word) else ((waddr! (AddrPS.f_deflate_slow + 0xec)) : word).

Lemma head_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0xa8)) : word) m s6p_rom) (mkst R (head_pc X) m s6p_rom)
    /\ HREGS R
    /\ (ds_lookahead X < 262 -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_slow + 0xb8)) : word))
    /\ (262 <= ds_lookahead X -> getr R 10 = zw (ds_lookahead X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold head_pc. destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi].
  - run 6%nat [false] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros _; split; reg1 HR Hfr|]. split; [intros; exfalso; lia|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - run 6%nat [true] [RVal (EVar 35)] NoPins [(35%nat, 65537)] [ds_lookahead X] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
    split; [intros; exfalso; lia|]. split; [intros _; reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Definition fillr_pc (X : deflate_state) : word :=
  if (ds_lookahead X <? 262) && (flush =? 0) then ((waddr! (AddrPS.f_deflate_slow + 0x5b4)) : word)
  else if ds_lookahead X =? 0 then ((waddr! (AddrPS.f_deflate_slow + 0x5bc)) : word) else ((waddr! (AddrPS.f_deflate_slow + 0xc8)) : word).

Lemma fillr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw flush -> 0 <= ds_lookahead X <= 2 * ws ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0xb8)) : word) m s6p_rom) (mkst R (fillr_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw (ds_lookahead X)
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG H9 Hlk. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_lookahead _ _ _ _ Hsc) as C180.
  unfold fillr_pc.
  destruct (Z.eqb_spec flush 0) as [Fz|Fnz].
  - destruct (Z.ltb_spec (ds_lookahead X) 262) as [Hlo|Hhi]; cbn [andb].
    + run 8%nat [false; true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 65537)] [ds_lookahead X] X.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      run 8%nat [false; false; false] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 65537)] [ds_lookahead X] X.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
  - replace ((ds_lookahead X <? 262) && false) with false by (destruct (_ <? _); reflexivity).
    destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0].
    + run 8%nat [true; true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 65537)] [ds_lookahead X] X.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
    + run 8%nat [true; false] [RVal (EVar 35)] [(9, EVar 34%nat)] [(35%nat, 65537)] [ds_lookahead X] X.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

Lemma ret0_blk : forall regs m,
  getr regs 2 = zw SP ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0x5b4)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_slow + 0x80c)) : word) m s6p_rom)
    /\ getr R 10 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs m P2. open_min.
  run_gen [(2, EVar 33%nat)] 3%nat NoDirs NoReads NoPins NoBounds (@nil Z) ds.
  ex1. split; [exact Hms|]. repeat split; reg1 HR Hfr.
Qed.

 
 
 

Definition ins_str (X : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  set_head (set_prev (set_ins_h X h) (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) (arr_get (ds_head X) h)))
           (arr_set (ds_head X) h (wrap16 str)).

Lemma ins_str_eq : forall X str, insert_string X str = (ins_str X str, arr_get (ds_head X) (update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)))).
Proof using . intros X str. unfold insert_string, ins_str, MIN_MATCH. cbv zeta. dsred. reflexivity. Qed.

 
Definition PLR (R : bvmap 5 word) (X : deflate_state) : Prop :=
  getr R 10 = zw (ds_match_length X) /\ getr R 12 = zw (ds_prev_length X).

 
 
 

 
Definition prev_st (X : deflate_state) : deflate_state :=
  set_prev_length (set_prev_match (set_match_length X 2) (ds_match_start X)) (ds_match_length X).

Definition short_pc (X : deflate_state) : word :=
  if 2 <? ds_lookahead X then ((waddr! (AddrPS.f_deflate_slow + 0xf4)) : word) else ((waddr! (AddrPS.f_deflate_slow + 0x1d8)) : word).

Lemma short_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (ds_lookahead X) ->
  0 <= ds_lookahead X <= 2 * ws -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0xc8)) : word) m s6p_rom) (mkst R (short_pc X) M s6p_rom)
    /\ (2 < ds_lookahead X -> M = m /\ getr R 12 = zw (ds_match_length X) /\ getr R 13 = zw (szwrap 32 (ds_match_start X)))
    /\ (ds_lookahead X <= 2 -> DI m1 M (prev_st X) /\ PLR R (prev_st X))
    /\ HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q10 Hlk Hml Hms0. open_di HDI. open_hregs HRG. pose proof (wf_wsz _ HWF) as Wws.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160. pose proof (ds6p_match_start _ _ _ _ Hsc) as C176.
  unfold short_pc. destruct (Z.ltb_spec 2 (ds_lookahead X)) as [Hhi|Hlo].
  - run 8%nat [true] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 32)] [ds_lookahead X; ds_match_length X; ds_match_start X] X.
    ex2. split; [exact Hms|]. split; [intros _; split; [reflexivity|]; split; reg1 HR Hfr|].
    split; [intros; exfalso; lia|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
  - run 12%nat [false] [RVal (EVar 36); RVal (EVar 37)] [(10, EVar 35%nat)]
        [(35%nat, 65537); (36%nat, 259); (37%nat, 2 ^ 32)] [ds_lookahead X; ds_match_length X; ds_match_start X] X.
    clear_aparts. norm_sx Hms.
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KMatchLength; KPrevMatch; KPrevLength].
    ex2. split; [exact Hms|]. split; [intros; exfalso; lia|].
    split.
    { intros _. split.
      - lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end. unfold prev_st. st_close idtac.
      - unfold PLR, prev_st. dsred. split; reg1 HR Hfr. }
    split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

 
Lemma h45c_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0xec)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate_slow + 0xf4)) : word) m s6p_rom)
    /\ HREGS R /\ getr R 12 = zw (ds_match_length X) /\ getr R 13 = zw (szwrap 32 (ds_match_start X))
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Hml Hms0. open_di HDI. open_hregs HRG.
  pose proof (ds6p_match_length _ _ _ _ Hsc) as C160. pose proof (ds6p_match_start _ _ _ _ Hsc) as C176.
  run 4%nat NoDirs [RVal (EVar 35); RVal (EVar 36)] NoPins [(35%nat, 259); (36%nat, 2 ^ 32)] [ds_match_length X; ds_match_start X] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
 
 

 
Definition hash_st (X : deflate_state) : deflate_state :=
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  set_prev_length (set_prev_match (set_match_length (set_ins_h
    (set_head (set_prev X (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))) h) 2)
    (ds_match_start X)) (ds_match_length X).

Definition hash_pc (X : deflate_state) (str hh : Z) : word :=
  if hh =? 0 then ((waddr! (AddrPS.f_deflate_slow + 0x1d8)) : word)
  else if ds_max_lazy_match X <=? ds_match_length X then ((waddr! (AddrPS.f_deflate_slow + 0x1d4)) : word)
  else if wrap32 (str - hh) <=? ws - 262 then ((waddr! AddrPS.f_longest_match) : word) else ((waddr! (AddrPS.f_deflate_slow + 0x1d4)) : word).

Lemma hash_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 12 = zw (ds_match_length X) -> getr regs 13 = zw (szwrap 32 (ds_match_start X)) ->
  0 <= ds_strstart X -> ds_strstart X + 3 <= 2 * ws ->
  0 <= ds_ins_h X < 2 ^ 31 -> ds_hash_mask X = hs - 1 -> ds_w_mask X = ws - 1 -> 0 <= ds_hash_shift X < 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256) ->
  (forall j, 0 <= j < hs -> 0 <= arr_get (ds_head X) j < 65536) ->
  0 <= ds_match_length X <= 258 -> 0 <= ds_match_start X < 2 ^ 32 -> 0 <= ds_max_lazy_match X < 2 ^ 31 ->
  let str := ds_strstart X in
  let h := update_hash X (ds_ins_h X) (arr_get (ds_window X) (str + 2)) in
  let hh := arr_get (ds_head X) h in
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate_slow + 0xf4)) : word) m s6p_rom) (mkst R (hash_pc X str hh) M s6p_rom)
    /\ DI m1 M (hash_st X)
    /\ HREGS R /\ getr R 11 = zw hh
    /\ (hash_pc X str hh = ((waddr! AddrPS.f_longest_match) : word) -> getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate_slow + 0x194)) : word))
    /\ (hash_pc X str hh <> ((waddr! AddrPS.f_longest_match) : word) -> getr R 10 = zw 2)
    /\ (hh = 0 -> getr R 12 = zw (ds_match_length X))
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [1; 5; 6; 10; 11; 12; 13; 14; 15; 16; 17]%bv = false -> getr R r = getr regs r).
Proof using HWF.
  intros regs m1 m X HDI HRG Q12 Q13 Hs0 Hs3 Hih Hhm Hwm Hsh Hwb Hhb Hml Hms0 Hlz str h hh.
  open_di HDI. open_hregs HRG.
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
  pose proof (ds6p_strstart _ _ _ _ Hsc) as C172. pose proof (ds6p_window _ _ _ _ Hsc) as C96.
  pose proof (ds6p_hash_shift _ _ _ _ Hsc) as C144. pose proof (ds6p_ins_h _ _ _ _ Hsc) as C128.
  pose proof (ds6p_hash_mask _ _ _ _ Hsc) as C140. pose proof (ds6p_w_mask _ _ _ _ Hsc) as C88.
  pose proof (ds6p_head _ _ _ _ Hsc) as C120. pose proof (ds6p_prev _ _ _ _ Hsc) as C112.
  pose proof (ds6p_w_size _ _ _ _ Hsc) as C80. pose proof (ds6p_max_lazy_match _ _ _ _ Hsc) as C192.
  rewrite Hhm in C140. rewrite Hwm in C88. rewrite Ews in C80.
  set (hx := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1)).
  assert (Ehx : hx = h).
  { subst hx h. rewrite (wb_get (ds_window X) ltac:(intros j Hj; apply Hwb; rewrite <- Lw; exact Hj)) by (rewrite Lw; lia).
    rewrite <- Hhm. apply update_hash_sllw; try reflexivity; lia. }
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h X) (ds_hash_shift X)) (wb (ds_window X) (str + 2))) (hs - 1) ltac:(lia)) as Rhx.
  fold hx in Rhx.
  set (Y := Z.land (ws - 1) str).
  assert (RY : 0 <= Y <= ws - 1) by (subst Y; rewrite Z.land_comm; apply land_mask_range; lia).
  assert (Rhh : 0 <= hh < 65536) by (subst hh; apply Hhb; rewrite <- Ehx; lia).
  assert (Epb : pb (ds_head X) hx = hh) by (subst hh; rewrite <- Ehx; apply pb_get; [intros j Hj; apply Hhb; rewrite <- Lh; exact Hj | rewrite Lh; lia]).
  apartF 1%nat 3%nat A13. apartF 1%nat 4%nat A14.
  unfold hash_pc.
  Local Ltac hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y :=
    clear_aparts; rewrite ?dfF_0, ?dfF_1, ?dfF_2, ?dfF_3 in Hms; norm_sx Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end)
      [KPrev Y (arr_get (ds_head X) hx); KHead hx (wrap16 str); KInsH; KMatchLength; KPrevMatch; KPrevLength];
    lazymatch type of Hms with msteps _ _ (mkst ?R _ ?M _) => exists R, M end;
    split; [exact Hms|];
    split;
    [ lazymatch goal with H : DeflSlow6_1pE.DI _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end;
      change (hash_st X) with (set_prev_length (set_prev_match (set_match_length (set_ins_h
         (set_head (set_prev X (arr_set (ds_prev X) (Z.land str (ds_w_mask X)) hh)) (arr_set (ds_head X) h (wrap16 str))) h) 2)
         (ds_match_start X)) (ds_match_length X));
      subst hh; rewrite <- Ehx; st_close ltac:(first [subst hx; reflexivity | rewrite Hwm; apply Z.land_comm])
    | split; [hregs_via HRG Hfr|];
      split; [reg1 HR Hfr|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; discriminate HX | split; reg1 HR Hfr]|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; apply HX; reflexivity | reg1 HR Hfr]|];
      split; [let HX := fresh "HX" in intros HX; first [exfalso; lia | reg1 HR Hfr]|];
      split; [reg1 HR Hfr | fr_weak Hfr] ].
  destruct (Z.eqb_spec hh 0) as [Hz|Hnz].
  -  
    runO 50%nat [true]
      [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
       RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43)]
      [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
      [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
       (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
      [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; 0; 0; ds_match_length X; ds_match_start X]
      X.
    5: ob_sok_a.
    14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
    4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
    11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
    8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
    hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
  - assert (Hc1 : szwrap 32 (ws + -262) mod 2 ^ 64 = ws - 262) by (rewrite (szwrap_small 32) by lia; rewrite Z.mod_small by lia; lia).
    assert (Hc2 : szwrap 32 (str - pb (ds_head X) hx) mod 2 ^ 64 <= ws - 262 <-> wrap32 (str - hh) <= ws - 262)
      by (rewrite Epb; apply szwrap32_u64_le; lia).
    destruct (Z.leb_spec (ds_max_lazy_match X) (ds_match_length X)) as [Hlazy|Hlazy].
    + runO 50%nat [false; true]
        [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
         RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44)]
        [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
        [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
         (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
        [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
        X.
      5: ob_sok_a.
      14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
      4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
      15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
      9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
      hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
    + destruct (Z.leb_spec (wrap32 (str - hh)) (ws - 262)) as [Hnear|Hfar].
      * runO 50%nat [false; false; false]
          [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
          [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
           (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
          [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
          X.
        5: ob_sok_a.
        14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
        17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
        9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
        hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
      * runO 50%nat [false; false; true]
          [RVal (EVar 37); RVal (EVar 35); RVal (EVar 36); RVal (EVar 42); RVal (EVar 41); RVal (EVar 38);
           RVal (EApp1 0%nat (EAdd (EVar 35) (ELit 2))); RVal (EVar 39); RVal (EVar 40); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
          [(12, EVar 46%nat); (13, ESx 32 (EVar 47%nat))]
          [(35%nat, 65537); (36%nat, 2 ^ 63); (37%nat, 32); (38%nat, 2 ^ 31); (39%nat, 65536); (40%nat, 65536);
           (41%nat, 2 ^ 63); (42%nat, 2 ^ 63); (43%nat, 65536); (44%nat, 2 ^ 31); (45%nat, 65536); (46%nat, 259); (47%nat, 2 ^ 32)]
          [str; W; ds_hash_shift X; ds_ins_h X; hs - 1; ws - 1; HD; PV; pb (ds_head X) hx; ds_max_lazy_match X; ws; ds_match_length X; ds_match_start X]
          X.
        5: ob_sok_a.
        14: ob_sok_b. 13: ob_sok_b. 12: ob_sok_b. 11: ob_sok_b. 10: ob_sok_b. 9: ob_sok_b. 8: ob_sok_b. 7: ob_sok_b. 6: ob_sok_b. 5: ob_sok_b.
        4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc_a.
        17: ob_sc_b. 16: ob_sc_b. 15: ob_sc_b. 14: ob_sc_b. 13: ob_sc_b. 12: ob_sc_b. 11: ob_sc_b. 10: ob_sc_b. 9: ob_sc_b. 8: ob_sc_b. 7: ob_sc_b. 6: ob_sc_b. 5: ob_sc_b. 4: ob_sc_b. 3: ob_sc_b. 2: ob_sc_b. 1: ob_sc_b.
        9: side_left. 8: side_left. 7: side_left. 6: side_left. 5: side_left. 4: side_left. 3: side_left. 2: side_left. 1: side_left.
        hash_fin HDI Hms HRG HR Hfr X str h hh hx Ehx Hwm Y.
Qed.

End Walk.
End FXG.
