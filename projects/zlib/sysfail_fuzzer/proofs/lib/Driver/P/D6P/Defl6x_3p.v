(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_3p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/Defl6_4.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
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
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4 ZChkAdl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Defl6x_2np.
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

 

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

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

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPSImg.psegsS _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).



Definition dfCx3p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrPS.f_deflate + 0x73c)); (addr! (AddrPS.f_deflate + 0x76c)); (addr! (AddrPS.f_deflate + 0x78c));
       (addr! (AddrPS.f_deflate + 0x7b4)); (addr! (AddrPS.f_deflate + 0x7fc)); (addr! (AddrPS.f_deflate + 0x810));
       (addr! (AddrPS.f_deflate + 0x82c)); (addr! (AddrPS.f_deflate + 0x854)); (addr! (AddrPS.f_deflate + 0x874));
       (addr! (AddrPS.f_deflate + 0x89c)); (addr! (AddrPS.f_deflate + 0x8e4)); (addr! (AddrPS.f_deflate + 0x8f8));
       (addr! (AddrPS.f_deflate + 0x908)); (addr! (AddrPS.f_deflate + 0x91c)); (addr! (AddrPS.f_deflate + 0x950));
       (addr! (AddrPS.f_deflate + 0x968)); (addr! (AddrPS.f_deflate + 0xd98));
       AddrPS.f_crc32_z; AddrPS.f__tr_flush_bits; AddrPS.f_memcpy; AddrPS.f_flush_pending] [].

Local Ltac runx pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dfCx3p fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Ltac run_side :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac stA cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      let scsr := eval vm_compute in (rev scs) in
      assert (W5sc : scs_denot segs mem EE scsr);
      [ unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ] | ]
    end
  end.
Local Ltac stB := lazymatch goal with |- @ex _ _ => idtac | |- _ => symex_cbn; symex_auto end.
Local Ltac stC cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      let Hsc0 := fresh "Hsc0" in
      lazymatch goal with Hw : scs_denot _ _ _ _ |- _ =>
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hw |- *; apply Forall_of_rev; exact Hw);
        clear Hw
      end;
      assert (W5pins : pins_ok EE regs pinsv);
      [ cbn [pins_ok];
        repeat match goal with
               | |- context [reg_of_nat (Z.to_nat ?z)] =>
                   let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                   change (reg_of_nat (Z.to_nat z)) with n
               end;
        symex_cbn;
        repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
      | assert (W5vb : vb_goals EE vb);
        [ cbn [vb_goals]; symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
        | let fbv := eval vm_compute in (c_fb C) in
          assert (W5fb : fb_goals EE fbv);
          [ cbn [fb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I;
            try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto
          | ] ] ]
    end
  end.
Local Ltac stD1 cf pins fuel dirs rds vbx pvx :=
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      assert (W5sok : rg_goals segs mem EE sok);
      [ cbn [rg_goals];
        repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I
      | ]
    end
  end.
Local Ltac stE :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ =>
    unfold rg_goal; cbn [fst snd]; symex_cbn;
    repeat match goal with
           | |- context [Z.to_nat ?e] =>
               let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
           end;
    try (split; [lia|]); try (split; [lia|]); symex_auto
  end.
Local Ltac stEp :=
  lazymatch goal with
  | |- rg_goal _ _ _ _ =>
    unfold rg_goal; cbn [fst snd]; symex_cbn;
    repeat match goal with
           | |- context [Z.to_nat ?e] =>
               let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
           end;
    try (split; [lia|]); try (split; [lia|])
  | |- _ => idtac
  end.
Local Ltac stEs :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- rg_goal _ _ _ _ => idtac
  | |- _ => first [ apply symex_store_ok | idtac ]
  end.
Local Ltac stF :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- rg_goal _ _ _ _ => idtac
  | |- _ =>
    first [ lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx;
            match goal with
            | W : forall y : word, _ -> ?m y <> None |- ?m' x <> None => apply W; lia
            | W : _ |- _ => apply W; lia
            end
          | symex_auto ]
  end.
Local Ltac stD2 cf pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let Hinv := fresh "Hinv" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let segs := constr:(DPSImg.psegsS) in let C := constr:(cf) in let decl := constr:(NoRegions) in
  let rvals := constr:(NoVals) in
  symex_closed C; symex_closed dirs; symex_closed rdv; symex_closed pinsv; symex_closed vb; symex_closed decl;
  lazymatch goal with |- context [mkst ?regs ?pcw ?mem s6p_rom] =>
    let rom := constr:(s6p_rom) in
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pv in
    let sok := symex_decl2 segs C fuel dirs rdv pinsv vb decl nv pcz in
    let ss0 := constr:(entry_state pcz pinsv vb nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rdv ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let EE := constr:(mkE regs (pv ++ rvals) F0 F0') in
      lazymatch goal with
      | H1 : scs_denot _ _ _ _, H2 : pins_ok _ _ _, H3 : vb_goals _ _, H4 : fb_goals _ _, H5 : rg_goals _ _ _ _ |- _ =>
        destruct (symex_sound segs C fuel dirs rdv pinsv vb sok regs pv rvals F0 F0' pcz pcw mem rom
                    ss1 scs
                    ltac:(vm_compute; reflexivity)
                    ltac:(reflexivity)
                    ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                    H1 H2 H3 H4 H5)
          as (R & HR & Hfr & Hinv & Hms);
        clear H1 H2 H3 H4 H5
      end;
      let ch := eval vm_compute in (changed (sr_pins pinsv sr_id) (s_regs ss1)) in
      change (changed (sr_pins pinsv sr_id) (s_regs ss1)) with ch in Hfr;
      cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
      symex_cbn_in Hms; symex_pc_lit_in Hms
    end
  end.
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_pending := (DeflKit6p.DI_st_pending ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p HH).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Abbreviation SI := (Defl6x_2np.SI ds).
Local Abbreviation SI_adler := (Defl6x_2np.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2np.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2np.SI_s ds).
Local Abbreviation fp_pre6 := (Defl6x_2np.fp_pre6 ds).
Local Abbreviation fp_pre_HI := (Defl6x_2np.fp_pre_HI ds).
Local Abbreviation call_crc_pbop := (Defl6x_2np.call_crc_pbop ROM mem S p zp ds flush ra sp HF).

 

 
Definition ex_trip (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state :=
  let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Fixpoint extra_loopm (fuel : nat) (gzh : gz_header) (s : deflate_state) (beg lft : Z)
  : (deflate_state * Z * Z) + deflate_state :=
  match fuel with
  | O => inl (s, beg, lft)
  | Datatypes.S f =>
      if ds_pending_buf_size s <? ds_pending s + lft then
        let x := flush_pending (ex_trip gzh s beg) in
        if negb (ds_pending x =? 0) then inr x
        else extra_loopm f gzh x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
      else inl (s, beg, lft)
  end.

Lemma extra_loopm_eq : forall n gzh s beg lft,
  extra_loop n gzh s beg lft
  = match extra_loopm n gzh s beg lft with inl t => inl t | inr x => inr (set_last_flush x (-1)) end.
Proof using .
  induction n as [|n IH]; intros gzh s beg lft; [reflexivity|].
  cbn [extra_loop extra_loopm]. unfold ex_trip.
  destruct (ds_pending_buf_size s <? ds_pending s + lft); [|reflexivity]. cbv zeta.
  match goal with |- context [if negb ?c then _ else _] => destruct (negb c) end; [reflexivity | apply IH].
Qed.

Definition gzx_extra (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_extra h with
  | None => (set_status X NAME_STATE, false)
  | Some _ =>
      let lft := wrap32 (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) in
      match extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat lft))) h X (ds_pending X) lft with
      | inl (s1, beg1, lft1) =>
          let s1 := copy_extra h s1 lft1 in
          let s1 := set_pending s1 (ds_pending s1 + lft1) in
          (set_status (set_gzindex (hcrc_update h s1 beg1) 0) NAME_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_extra_eq : forall h X, ds_status X = EXTRA_STATE ->
  deflate_extra_state h X = let '(st, b) := gzx_extra h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof using .
  intros h X Hs. unfold deflate_extra_state, gzx_extra. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_extra h) as [l|]; [|reflexivity]. cbv zeta. rewrite extra_loopm_eq.
  destruct (extra_loopm _ h X _ _) as [[[s1 beg1] lft1]|x]; reflexivity.
Qed.

 

Lemma wrap32_small : forall x, 0 <= x < 2 ^ 32 -> wrap32 x = x.
Proof using . intros x Hx. rewrite wrap32_mod. apply Z.mod_small. exact Hx. Qed.

Lemma land65535 : forall x, Z.land x 65535 = x mod 2 ^ 16.
Proof using . intros x. change 65535 with (Z.ones 16). apply Z.land_ones. lia. Qed.

Lemma cell_low2of4 : forall segs m a v, cell segs m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 -> cell segs m a 2 v.
Proof using .
  intros segs m a v H Ha Ha4. unfold cell in *.
  pose proof (rdn_firstn segs m 4 (zw a) _ 2 H ltac:(lia)) as H2. exact H2.
Qed.

 
Lemma gz_extra_cells : forall m1 m X G E N C h l,
  DI m1 m X -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  cells DPSImg.psegsS m E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l)
  /\ (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256)
  /\ 0 < E /\ E + Z.land (gzh_extra_len h) 65535 < 2 ^ 64.
Proof using .
  intros m1 m X G E N C h l HDI GC GA EX.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (E0 & E1 & Cs & Bs).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  split; [| split; [exact Bs | lia]].
  intros i Hi. pose proof (Cs i Hi) as Ci.
  apply (gzx_cell_m m1 m X) in Ci; [exact Ci | exact HDI | eapply Defl6x_1p.disj_sub; [exact AE | lia | cbn; lia] | lia | cbn; lia].
Qed.

 
Lemma DI_pb_upd : forall m1 m X i (vs : list Z) (bs : list byte),
  DI m1 m X -> length bs = length vs -> (forall j, (j < length vs)%nat -> ZChkAdl.bnth bs j = nth j vs 0) ->
  0 <= i -> i + Z.of_nat (length vs) <= PBL ->
  DI m1 (wbytes m (zw (PB + i)) bs) (set_pending_buf X (arr_upd (ds_pending_buf X) i vs)).
Proof using HH.
  intros m1 m X i vs bs (HB & HR & HS3) Hlen Hnth Hi0 Hin.
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HSr & HPBr & Hdisj & HF40 & HF5936 & HF5940 & HFPB).
  split.
  2: { split; [dsred; eapply (DeflKit6p.RZ_st_PB _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite Hlen; lia]
             | dsred; exact HS3]. }
  pose proof HB as (A & B & Cc & D & Ee & Gg & H1 & I1 & J1). unfold BitsLib.BR. unfold dsl_SIZE in *.
  split.
  { apply (proj2 (scalars_set_pending_buf _ _ _ _ _ _ _ _ _)).
    apply dsl_scalars_frame; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact A. }
  split.
  { unfold ds6p_arrays in *.
    change (dsl_arrays DPSImg.psegsS ?M S (set_pending_buf X ?x)) with (dsl_arrays DPSImg.psegsS M S X).
    apply arrays_write_other; rewrite ?Hlen; unfold dsl_SIZE; try lia. exact B. }
  split; [unfold tree_lens in *; cbn; exact Cc|].
  split.
  { change (ds_pending_buf (set_pending_buf X ?x)) with x.
    pose proof (cells_wbytes_bytes DPSImg.psegsS m PB PBL (arr_get (ds_pending_buf X)) i bs D
                  ltac:(lia) ltac:(rewrite Hlen; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros j Hj. cbn beta.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Ee, Hlen. unfold zlength.
    destruct (Z.leb_spec i j), (Z.ltb_spec j (i + Z.of_nat (length vs))), (Z.leb_spec 0 j), (Z.ltb_spec j PBL);
      cbn [andb]; try reflexivity; try lia.
    apply Hnth. lia. }
  split; [change (ds_pending_buf (set_pending_buf X ?x)) with x; rewrite arr_len_upd; exact Ee|].
  split; [apply agree_out_wbytes; rewrite ?Hlen; try lia; [exact Gg|]; intros x Hx; apply HFPB; lia|].
  split; [apply mapped_wbytes; exact H1|]. split; [apply mapped_wbytes; exact I1|].
  intros x Hx. apply wbytes_grows. exact (J1 x Hx).
Qed.

Lemma nth_map_seq0 : forall (f : nat -> Z) k j d, (j < k)%nat -> nth j (map f (seq 0 k)) d = f j.
Proof using .
  intros f k j d Hj. rewrite (nth_indep _ d (f O)) by (rewrite length_map, length_seq; exact Hj).
  rewrite map_nth, seq_nth by exact Hj. reflexivity.
Qed.

 
Lemma call_mcxp : forall regs m1 m X G E N C h l off (ra' : word),
  DI m1 m X -> getr regs 1 = ra' -> ret_ok ra' ->
  getr regs 10 = zw (PB + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) -> getr regs 12 = zw off ->
  Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  0 <= ds_gzindex X -> ds_gzindex X + off <= Z.land (gzh_extra_len h) 65535 ->
  0 <= ds_pending X -> ds_pending X + off <= PBL -> 0 <= off ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_memcpy) : word) m s6p_rom) (mkst R ra' M s6p_rom)
    /\ DI m1 M (copy_extra h X off)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X G E N C h l off ra' HDI P1 Hret P10 P11 P12 GC GA EX Hg0 Hg1 Hp0 Hp1 Ho.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (Ce & Be & E0 & E1).
  pose proof GA as (_ & AE & _). specialize (AE ltac:(lia)).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  assert (Hdj : PB + ds_pending X + off <= E + ds_gzindex X \/ E + ds_gzindex X + off <= PB + ds_pending X).
  { destruct (Z.eq_dec off 0) as [->|Ne]; [lia|].
    pose proof (gzx_apart3 E _ AE ltac:(lia) ltac:(lia)) as (_ & AEP & _). lia. }
  set (bs := fbytes (buf_get l) (ds_gzindex X) (Z.to_nat off)).
  assert (Hrd : rdn DPSImg.psegsS m (zw (E + ds_gzindex X)) (Z.to_nat off) = Some bs).
  { subst bs. apply (cells_rdn DPSImg.psegsS m E (Z.land (gzh_extra_len h) 65535)); [exact Ce | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  pose proof HDI as (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & _ & _ & MP & _).
  destruct (MEMCPY m regs (PB + ds_pending X) (E + ds_gzindex X) (Z.to_nat off) bs ra' Hrd
              ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia) ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(eapply mapped_sub; [exact MP | lia | rewrite Z2Nat.id by lia; lia])
              Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & B10 & Hfr).
  exists R, (wbytes m (zw (PB + ds_pending X)) bs). symex_pc_lit_in Hms. split; [exact Hms|].
  split; [| exact Hfr].
  unfold copy_extra. rewrite EX. cbv beta iota zeta.
  assert (Lt : length (buf_take l (ds_gzindex X) off) = Z.to_nat off) by (unfold buf_take; rewrite length_map, length_seq; reflexivity).
  apply DI_pb_upd; [exact HDI | subst bs; rewrite fbytes_length, Lt; reflexivity | | lia | rewrite Lt, Z2Nat.id by lia; lia].
  intros j Hj. rewrite Lt in Hj. subst bs.
  rewrite fbytes_nth by (try lia; intros i Hi; apply Be; rewrite Z2Nat.id in Hi by lia; lia).
  unfold buf_take. rewrite nth_map_seq0 by exact Hj. reflexivity.
Qed.

 

 
Local Ltac gz_ext_cells GC GA HDI m1 m X G h CE RE CL :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  let CL4 := fresh "CL4" in let RL := fresh "RL" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & CE & RE & CL4 & RL & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in CE; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia];
  apply (gzx_cell_m m1 m X) in CL4; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia];
  apply cell_low2of4 in CL4; [| lia | lia];
  assert (CL : cell DPSImg.psegsS m (G + 32) 2 (Z.land (gzh_extra_len h) 65535))
    by (eapply (SymAux.cell_mod DPSImg.psegsS); [exact CL4|]; rewrite land65535; change (8 * Z.of_nat 2) with 16; apply Z.mod_mod; lia);
  clear CL4.

 
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

 
Lemma ex_nonep : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = None ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (set_status X NAME_STATE) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA EX.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. cbn in Bx. subst E.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
    [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [exact HDI | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. (fr_weak Hfr).
Qed.



Definition ex_some_pc (X : deflate_state) (lft : Z) : word :=
  if ds_pending_buf_size X <? ds_pending X + lft then ((waddr! AddrPS.f_memcpy) : word)
  else ((waddr! (AddrPS.f_deflate + 0x908)) : word).

Lemma ex_somep : forall regs m1 m X G E N C h l lft,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l ->
  0 <= ds_pending X <= ds_pending_buf_size X -> ds_pending_buf_size X < 2 ^ 31 ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 -> lft = Z.land (gzh_extra_len h) 65535 - ds_gzindex X ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) m s6p_rom) (mkst R (ex_some_pc X lft) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 19 = zw (ds_pending X) /\ getr R 18 = zw lft
    /\ (ds_pending_buf_size X < ds_pending X + lft ->
        getr R 1 = ((waddr! (AddrPS.f_deflate + 0x73c)) : word) /\ getr R 10 = zw (PB + ds_pending X)
        /\ getr R 11 = zw (E + ds_gzindex X) /\ getr R 12 = zw (ds_pending_buf_size X - ds_pending X)
        /\ getr R 20 = zw (ds_pending_buf_size X - ds_pending X))
    /\ (ds_pending X + lft <= ds_pending_buf_size X -> getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h l lft HDI HRG EG GC GA EX Hp Hpb Hgz Hlft.
  gz_ext_cells GC GA HDI m1 m X G h CE RE CL.
  destruct (gz_extra_cells m1 m X G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16.
  unfold ex_some_pc. destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 200%nat
      [false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 63)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X; PB].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. split; [intros Hc; lia|]. (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 200%nat
      [false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 16); (39%nat, 2 ^ 16); (40%nat, 2 ^ 31); (41%nat, 2 ^ 31)]
      [G; E; Z.land (gzh_extra_len h) 65535; ds_gzindex X; ds_pending X; ds_pending_buf_size X].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
    split; [intros Hc; lia|]. split; [intros _; split; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.



Definition t1a_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) then ((waddr! AddrPS.f_crc32_z) : word)
  else ((waddr! AddrPS.f__tr_flush_bits) : word).

Lemma t1_ap : forall regs m1 m Y beg c G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw c -> getr regs 19 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending_buf_size Y -> ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x73c)) : word) m s6p_rom) (mkst R (t1a_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = true ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x76c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending_buf_size Y - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending_buf_size Y) = false ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x78c)) : word) /\ getr R 10 = zw S /\ getr R 19 = zw S)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg c G E N C h HDI HRG P20 P19 EG GC GA Hb Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56.
  apartF 1%nat 6%nat A16.
  unfold t1a_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 39); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 16)]
      [c; beg; ds_pending_buf_size Y; G; ds_gzindex Y].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 39); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 16)]
      [c; beg; ds_pending_buf_size Y; G; ds_gzindex Y].
    stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 39); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 16)]
      [c; beg; ds_pending_buf_size Y; G; ds_gzindex Y].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 39); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 16)]
      [c; beg; ds_pending_buf_size Y; G; ds_gzindex Y].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; discriminate Hc'|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            repeat split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending_buf_size Y)) as [Lb|Lb]; cbn [andb].
    + stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [c; beg; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [c; beg; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [c; beg; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [c; beg; ds_pending_buf_size Y; G; hc32; PB; cs_adler (ds_strm Y)].
      all: run_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
      split; [intros Hc'; discriminate Hc'|]. (fr_weak Hfr).
    + stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 32)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 16)]
        [c; beg; ds_pending_buf_size Y; G; hc32; ds_gzindex Y].
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 32)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 16)]
        [c; beg; ds_pending_buf_size Y; G; hc32; ds_gzindex Y].
      stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 32)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 16)]
        [c; beg; ds_pending_buf_size Y; G; hc32; ds_gzindex Y].
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 39); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 32)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64 - 79); (40%nat, 2 ^ 32); (41%nat, 2 ^ 16)]
        [c; beg; ds_pending_buf_size Y; G; hc32; ds_gzindex Y].
      all: run_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc'; discriminate Hc'|].
      split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
              repeat split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
Qed.



Lemma t1_crcretp : forall regs m1 m Y v c,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> getr regs 20 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x76c)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrPS.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw S /\ getr R 19 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x78c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v c HDI HRG P10 P20 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat); (20, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38); RVal (EVar 32)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.




Local Ltac fc_fin R Hms HRG HR Hfr :=
  exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
  split; [reg1 HR Hfr|];
  split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
  split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].



Lemma fc1_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x78c)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrPS.f_deflate + 0x7fc)) : word) ((waddr! AddrPS.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 19 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 21 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x7b4)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P19 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
Qed.

 
Lemma fc2_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x874)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrPS.f_deflate + 0x8e4)) : word) ((waddr! AddrPS.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 20 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 21 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x89c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X HDI HRG P20 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      fc_fin R Hms HRG HR Hfr.
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fc_fin R Hms HRG HR Hfr.
Qed.

Local Ltac fd_fin R Hms HRG HR Hfr :=
  rewrite ?le_bytes_sx32 in Hms;
  exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr | fr_weak Hfr].



Lemma fd1_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw S -> getr regs 21 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x7b4)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x7fc)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q19 Q21 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat); (21, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 32%nat); (21, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
Qed.

 
Lemma fd2_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw S -> getr regs 21 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x89c)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x8e4)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q20 Q21 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat); (21, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 32%nat); (21, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fd_fin R Hms HRG HR Hfr.
Qed.



Definition FL1_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 21; 28; 29; 30; 31]%bv.
Definition FL2_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 21; 28; 29; 30; 31]%bv.



Lemma fl1p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw S -> getr regs 19 = zw S ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate + 0x78c)) : word) -> fp_pre6 X ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_flush_bits) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x7fc)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r FL1_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG A10 A19 A1 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH regs m1 m X ((waddr! (AddrPS.f_deflate + 0x78c)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R2) by (hregs_via HRG Hfr2).
  assert (B19 : getr R2 19 = zw S) by (rewrite (Hfr2 19%bv eq_refl); exact A19).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (fc1_blk R2 m1 M2 X1 HDI2 HRG2 B19 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C19 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B21 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrPS.f_deflate + 0x7b4)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (fd1_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 19%bv eq_refl); exact C19)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

 
Lemma fl2p : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw S -> getr regs 20 = zw S ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate + 0x874)) : word) -> fp_pre6 X ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f__tr_flush_bits) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x8e4)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r FL2_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG A10 A20 A1 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH regs m1 m X ((waddr! (AddrPS.f_deflate + 0x874)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R2) by (hregs_via HRG Hfr2).
  assert (B20 : getr R2 20 = zw S) by (rewrite (Hfr2 20%bv eq_refl); exact A20).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (fc2_blk R2 m1 M2 X1 HDI2 HRG2 B20 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C20 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - exists R3, M2. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B21 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrPS.f_deflate + 0x89c)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (fd2_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 20%bv eq_refl); exact C20)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.



Definition fret_pc (Y : deflate_state) (lft : Z) : word :=
  if negb (ds_pending Y =? 0) then ((waddr! (AddrPS.f_deflate + 0xd98)) : word)
  else if ds_pending_buf_size Y <? lft then ((waddr! (AddrPS.f_deflate + 0x810)) : word)
  else ((waddr! (AddrPS.f_deflate + 0x8f8)) : word).

Lemma t1_fretp : forall regs m1 m Y c lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 20 = zw c -> getr regs 18 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x7fc)) : word) m s6p_rom) (mkst R (fret_pc Y (lft - c)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (ds_pending Y = 0 -> getr R 18 = zw (lft - c) /\ getr R 19 = zw (ds_pending_buf_size Y))
    /\ (forall r : reg, reg_in r [10; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y c lft HDI HRG P20 P18 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (20, EVar 36%nat); (18, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.

Lemma lp_fretp : forall regs m1 m Y c lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw c -> getr regs 18 = zw lft ->
  0 <= c < lft -> lft < 2 ^ 16 -> 0 <= ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x8e4)) : word) m s6p_rom) (mkst R (fret_pc Y (lft - c)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (ds_pending Y = 0 -> getr R 18 = zw (lft - c) /\ getr R 19 = zw (ds_pending_buf_size Y))
    /\ (forall r : reg, reg_in r [10; 18; 19]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y c lft HDI HRG P19 P18 Hc Hl Hp Hpb.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  unfold fret_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz]; cbn [negb].
  - rewrite Hz in C40.
    destruct (Z.ltb_spec (ds_pending_buf_size Y) (lft - c)) as [Lt|Ge].
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; true] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; repeat split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
    + runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
        100%nat [false; false] [RVal (ELit 0); RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)]
        [c; lft; ds_pending_buf_size Y].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; repeat split; (reg1 HR Hfr)|].
      (fr_weak Hfr).
  - runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat); (18, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31)] [c; lft; ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.



Lemma lp_copyp : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw (ds_pending_buf_size Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  ds_pending Y = 0 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrPS.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x82c)) : word) /\ getr R 10 = zw (PB + ds_pending Y)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw (ds_pending_buf_size Y)
    /\ getr R 19 = zw (ds_pending_buf_size Y)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y G E N C h l HDI HRG P19 EG GC GA EX Hp0 Hgz Hpb.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  assert (Hland : Z.land (ds_pending_buf_size Y) (2 ^ 32 - 1) = ds_pending_buf_size Y)
    by (change (2 ^ 32 - 1) with (Z.ones 32); rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending_buf C16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)]
    100%nat (@nil bool) [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 16); (39%nat, 2 ^ 64); (40%nat, 2 ^ 63)]
    [ds_pending_buf_size Y; G; ds_gzindex Y; E; PB].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.



Definition lpa_pc (h : gz_header) : word :=
  if negb (gzh_hcrc h =? 0) then ((waddr! AddrPS.f_crc32_z) : word) else ((waddr! AddrPS.f__tr_flush_bits) : word).

Lemma lp_ap : forall regs m1 m Y c G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 19 = zw c ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 < ds_pending_buf_size Y < 2 ^ 31 -> 0 <= c < 2 ^ 31 -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x82c)) : word) m s6p_rom) (mkst R (lpa_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (gzh_hcrc h <> 0 ->
        DI m1 M (set_pending Y (ds_pending_buf_size Y))
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x854)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + 0) /\ getr R 12 = zw (ds_pending_buf_size Y - 0))
    /\ (gzh_hcrc h = 0 ->
        DI m1 M (set_gzindex (set_pending Y (ds_pending_buf_size Y)) (ds_gzindex Y + c))
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x874)) : word) /\ getr R 10 = zw S /\ getr R 20 = zw S)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y c G E N C h HDI HRG P19 EG GC GA Hpb Hc Hgz Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56.
  apartF 1%nat 6%nat A16.
  unfold lpa_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16)]
      [c; G; ds_pending_buf_size Y; ds_gzindex Y].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16)]
      [c; G; ds_pending_buf_size Y; ds_gzindex Y].
    stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16)]
      [c; G; ds_pending_buf_size Y; ds_gzindex Y].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [true] [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 39); RVal (EVar 32)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16)]
      [c; G; ds_pending_buf_size Y; ds_gzindex Y].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; exfalso; exact (Hc' H0)|].
    split; [intros _; split; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]|];
            repeat split; (reg1 HR Hfr)|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
      [c; G; ds_pending_buf_size Y; hc32; cs_adler (ds_strm Y); PB].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
      [c; G; ds_pending_buf_size Y; hc32; cs_adler (ds_strm Y); PB].
    stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
      [c; G; ds_pending_buf_size Y; hc32; cs_adler (ds_strm Y); PB].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (19, EVar 36%nat)] 100%nat
      [false; false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64 - 79); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
      [c; G; ds_pending_buf_size Y; hc32; cs_adler (ds_strm Y); PB].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
    split; [intros Hc'; lia|]. (fr_weak Hfr).
Qed.



Lemma lp_crcretp : forall regs m1 m Y v c,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> getr regs 19 = zw c -> 0 <= v < 2 ^ 64 -> 0 <= c < 2 ^ 31 ->
  0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x854)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrPS.f__tr_flush_bits) : word) M s6p_rom)
    /\ DI m1 M (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) (ds_gzindex Y + c)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw S /\ getr R 20 = zw S /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x874)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 20]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v c HDI HRG P10 P19 Hv Hc Hgz.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  zs_cell Zs (@zsl_adler) Z96. zs_cell Zs (@zsl_state) Z56. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat); (19, EVar 37%nat)]
    100%nat (@nil bool) [RVal (EVar 38); RVal (EVar 32)] [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 16)] [v; c; ds_gzindex Y].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.



Lemma fin_a0p : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> 0 <= ds_gzindex Y < 2 ^ 16 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x8f8)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x908)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex Y) /\ getr R 19 = zw 0
    /\ (forall r : reg, reg_in r [10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX Hgz.
  gz_ext_cells GC GA HDI m1 m Y G h CE RE CL.
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & _ & E0 & E1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
    (@nil bool) [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
    [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 16); (38%nat, 2 ^ 64)] [G; ds_gzindex Y; E].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.



Lemma fin_ap : forall regs m1 m Y beg lft E,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 11 = zw E -> getr regs 12 = zw (ds_gzindex Y) -> getr regs 19 = zw beg ->
  getr regs 18 = zw lft ->
  0 <= beg < 2 ^ 31 -> 0 <= lft < 2 ^ 16 -> 0 <= ds_gzindex Y < 2 ^ 16 -> 0 <= E < 2 ^ 64 -> E + ds_gzindex Y < 2 ^ 64 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x908)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrPS.f_memcpy) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x91c)) : word) /\ getr R 10 = zw (PB + beg)
    /\ getr R 11 = zw (E + ds_gzindex Y) /\ getr R 12 = zw lft
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg lft E HDI HRG P11 P12 P19 P18 Hb Hl Hgz HE HEg.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending_buf C16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
        (19, EVar 38%nat); (18, EVar 39%nat)] 100%nat
    (@nil bool) [RVal (EVar 40)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 16); (38%nat, 2 ^ 31); (39%nat, 2 ^ 16); (40%nat, 2 ^ 63)]
    [E; ds_gzindex Y; beg; lft; PB].
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  repeat (split; [(reg1 HR Hfr)|]). (fr_weak Hfr).
Qed.



Definition finb_pc (h : gz_header) (Y : deflate_state) (beg lft : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) then ((waddr! AddrPS.f_crc32_z) : word)
  else ((waddr! (AddrPS.f_deflate + 0x968)) : word).

Lemma fin_bp : forall regs m1 m Y beg lft G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 18 = zw lft -> getr regs 19 = zw beg ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y + lft < 2 ^ 31 -> 0 <= lft -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x91c)) : word) m s6p_rom) (mkst R (finb_pc h Y beg lft) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = true ->
        DI m1 M (set_pending Y (ds_pending Y + lft))
        /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x950)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y + lft - beg))
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft) = false ->
        DI m1 M (set_status (set_gzindex (set_pending Y (ds_pending Y + lft)) 0) NAME_STATE) /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg lft G E N C h HDI HRG P18 P19 EG GC GA Hb Hp Hl Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold finb_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [lft; beg; G; ds_pending Y].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [lft; beg; G; ds_pending Y].
    stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [lft; beg; G; ds_pending Y].
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    1: stEp.
    1: stEs.
    1: stF.
    1: stF.
    1: stF.
    1: stF.
    stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
      100%nat [true] [RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [lft; beg; G; ds_pending Y].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc'; discriminate Hc'|].
    split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]
                                                   | reflexivity] | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc'; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y + lft)) as [Lb|Lb]; cbn [andb].
    + stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [lft; beg; G; ds_pending Y; hc32; PB; cs_adler (ds_strm Y)].
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [lft; beg; G; ds_pending Y; hc32; PB; cs_adler (ds_strm Y)].
      stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [lft; beg; G; ds_pending Y; hc32; PB; cs_adler (ds_strm Y)].
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; false]
        [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [lft; beg; G; ds_pending Y; hc32; PB; cs_adler (ds_strm Y)].
      all: run_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_pending; [exact HDI | reflexivity]|]; repeat split; (reg1 HR Hfr)|].
      split; [intros Hc'; discriminate Hc'|]. (fr_weak Hfr).
    + stA dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [lft; beg; G; ds_pending Y; hc32].
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      1: stB.
      stC dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [lft; beg; G; ds_pending Y; hc32].
      stD1 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [lft; beg; G; ds_pending Y; hc32].
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      1: stEp.
      1: stEs.
      1: stF.
      1: stF.
      1: stF.
      1: stF.
      stD2 dfCx3p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 36%nat); (19, EVar 37%nat)]
        100%nat [false; true] [RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [lft; beg; G; ds_pending Y; hc32].
      all: run_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc'; discriminate Hc'|].
      split; [intros _; split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_pending; [exact HDI | reflexivity] | reflexivity]
                                                     | reflexivity] | (reg1 HR Hfr)]|].
      (fr_weak Hfr).
Qed.



Lemma fin_cp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x950)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_gzindex (set_strm Y (cset_adler (ds_strm Y) v)) 0) NAME_STATE) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runx [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_gzindex; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]
                               | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma SI_gz : forall Y beg v, SI Y beg -> SI (set_gzindex Y v) beg.
Proof using . intros Y beg v H. destruct Y. exact H. Qed.

 
Lemma SI_cx : forall h l Y beg c, gzh_extra h = Some l -> SI Y beg ->
  (forall i, 0 <= i < Z.land (gzh_extra_len h) 65535 -> 0 <= buf_get l i < 256) ->
  0 <= ds_gzindex Y -> ds_gzindex Y + c <= Z.land (gzh_extra_len h) 65535 -> 0 <= c -> ds_pending Y + c <= PBL ->
  SI (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg.
Proof using .
  intros h l Y beg c EX (HY & Hb & Hp & Hpbs & Had & Hby & Hlen) Bs Hg0 Hg1 Hc Hpc.
  unfold Defl6x_2np.SI, copy_extra. rewrite EX. cbv beta iota zeta.
  split; [clear - HY; destruct Y; exact HY|].
  dsred. rewrite arr_len_upd.
  repeat match goal with |- _ /\ _ => split end; try lia; try assumption.
  intros i Hi. rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Hlen.
  unfold buf_take, zlength. rewrite length_map, length_seq, Z2Nat.id by lia.
  destruct (Z.leb_spec (ds_pending Y) i), (Z.ltb_spec i (ds_pending Y + c)), (Z.leb_spec 0 i), (Z.ltb_spec i PBL);
    cbn [andb]; try (apply Hby; lia); try lia.
  rewrite nth_map_seq0 by lia. cbv beta. apply Bs. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma ex_trip_eq : forall h Y beg c, c = ds_pending_buf_size Y - ds_pending Y -> 0 <= c < 2 ^ 32 ->
  ex_trip h Y beg
  = set_gzindex (hcrc_update h (set_pending (copy_extra h Y c) (ds_pending Y + c)) beg) (ds_gzindex Y + c).
Proof using .
  intros h Y beg c Ec Hc. unfold ex_trip. rewrite <- Ec, (wrap32_small c Hc). cbv zeta.
  assert (E1 : ds_pending_buf_size (copy_extra h Y c) = ds_pending Y + c) by (unfold copy_extra; dsred; lia).
  rewrite E1. f_equal.
  unfold hcrc_update; match goal with |- context [if ?b then _ else _] => destruct b end;
    unfold crc_pending, copy_extra; dsred; reflexivity.
Qed.

Lemma extra_loopm_S : forall n h s beg lft, extra_loopm (Datatypes.S n) h s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let x := flush_pending (ex_trip h s beg) in
    if negb (ds_pending x =? 0) then inr x
    else extra_loopm n h x 0 (wrap32 (lft - wrap32 (ds_pending_buf_size s - ds_pending s)))
  else inl (s, beg, lft).
Proof using . reflexivity. Qed.

Lemma extra_loopm_stop : forall n h s beg lft, ds_pending s + lft <= ds_pending_buf_size s ->
  extra_loopm n h s beg lft = inl (s, beg, lft).
Proof.
  intros [|n] h s beg lft H; [reflexivity|]. rewrite extra_loopm_S, (proj2 (Z.ltb_ge _ _) H). reflexivity.
Qed.

 
Definition ex_fin (h : gz_header) (Y : deflate_state) (beg lft : Z) : deflate_state :=
  let s1 := copy_extra h Y lft in
  let s1 := set_pending s1 (ds_pending s1 + lft) in
  set_status (set_gzindex (hcrc_update h s1 beg) 0) NAME_STATE.



Definition EX_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 28; 29; 30; 31]%bv.


Definition T1_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 21; 28; 29; 30; 31]%bv.
Definition LP_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 20; 21; 28; 29; 30; 31]%bv.
Definition FIN_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 28; 29; 30; 31]%bv.

 

Lemma t1_gop : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y (ds_pending Y) -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (PBL - ds_pending Y) <= Z.land (gzh_extra_len h) 65535 ->
  getr regs 1 = ((waddr! (AddrPS.f_deflate + 0x73c)) : word) -> getr regs 10 = zw (PB + ds_pending Y) ->
  getr regs 11 = zw (E + ds_gzindex Y) -> getr regs 12 = zw (PBL - ds_pending Y) ->
  getr regs 20 = zw (PBL - ds_pending Y) -> getr regs 19 = zw (ds_pending Y) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_memcpy) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x7fc)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y (ds_pending Y))) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_trip h Y (ds_pending Y)) (ds_pending Y) /\ ds_pending (ex_trip h Y (ds_pending Y)) = PBL
    /\ ds_gzhead (ex_trip h Y (ds_pending Y)) = G
    /\ ds_gzindex (ex_trip h Y (ds_pending Y)) = ds_gzindex Y + (PBL - ds_pending Y)
    /\ (forall r : reg, reg_in r T1_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hg0 Hg1 P1 P10 P11 P12 P20 P19.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y (ds_pending Y) (PBL - ds_pending Y) ltac:(lia) ltac:(lia)).
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL by lia.
  destruct (call_mcxp regs m1 m Y G E N C h l (PBL - ds_pending Y) _ HDI P1 ltac:(apply ret_ok_even; reflexivity)
              P10 P11 P12 GC GA EX Hg0 Hg1 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG Hfr1).
  pose proof (SI_cx h l Y (ds_pending Y) (PBL - ds_pending Y) EX HSI Be Hg0 Hg1 ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending Y + (PBL - ds_pending Y)) with PBL in SIx by lia.
  set (Y1 := copy_extra h Y (PBL - ds_pending Y)) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (t1_ap R1 m1 M1 Y1 (ds_pending Y) (PBL - ds_pending Y) G E N C h HDI1 HRG1
              ltac:(rewrite (Hfr1 20%bv eq_refl); exact P20) ltac:(rewrite (Hfr1 19%bv eq_refl); exact P19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold t1a_pc in Hms2. rewrite K1b in Hms2, Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  unfold hcrc_update. change (ds_pending X2) with PBL.
  destruct (negb (gzh_hcrc h =? 0) && (ds_pending Y <? PBL)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & A1 & A10 & A11 & A12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 (ds_pending Y) _ HDI2 HRG2 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (t1_crcretp R3 m1 M3 X2 _ (PBL - ds_pending Y) HDI3 HRG3 B10
                ltac:(rewrite (Hfr3 20%bv eq_refl), (Hfr2 20%bv eq_refl), (Hfr1 20%bv eq_refl); exact P20) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C19 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 (ds_pending Y)))))
                  = crc_pending X2 (ds_pending Y)).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 (ds_pending Y)) (ds_pending Y)) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 (ds_pending Y)) (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y))
      by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (fl1p R4 m1 M4 _ HDI4 HRG4 C10 C19 C1 (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & A1 & A10 & A19).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + (PBL - ds_pending Y))) (ds_pending Y)) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (fl1p R2 m1 M2 _ HDI2 HRG2 A10 A19 A1 (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

Lemma lp_gop : forall regs m1 m Y G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + PBL <= Z.land (gzh_extra_len h) 65535 -> getr regs 19 = zw PBL ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x8e4)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending (ex_trip h Y 0)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_trip h Y 0) 0 /\ ds_pending (ex_trip h Y 0) = PBL /\ ds_gzhead (ex_trip h Y 0) = G
    /\ ds_gzindex (ex_trip h Y 0) = ds_gzindex Y + PBL
    /\ (forall r : reg, reg_in r LP_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 Hg1 P19.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & _ & _).
  rewrite (ex_trip_eq h Y 0 PBL ltac:(lia) ltac:(lia)), Hp0, Z.add_0_l.
  destruct (lp_copyp regs m1 m Y G E N C h l HDI HRG ltac:(rewrite Hpbs; exact P19) EG GC GA EX Hp0 ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & A19 & Hfr0).
  rewrite Hpbs in A12, A19.
  destruct (call_mcxp R0 m1 m Y G E N C h l PBL _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG0 Hfr1).
  pose proof (SI_cx h l Y 0 PBL EX HSI Be Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  set (Y1 := copy_extra h Y PBL) in *.
  assert (K1 : ds_pending_buf_size Y1 = PBL /\ ds_gzindex Y1 = ds_gzindex Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1b & K1g & K1h & K1s).
  destruct (lp_ap R1 m1 M1 Y1 PBL G E N C h HDI1 HRG1 ltac:(rewrite (Hfr1 19%bv eq_refl); exact A19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  rewrite K1b in Hcr, Hnc. rewrite K1g in Hnc.
  set (X2 := set_pending Y1 PBL) in *.
  assert (E0P : (0 <? ds_pending X2) = true) by (apply Z.ltb_lt; unfold X2; dsred; lia).
  unfold hcrc_update. rewrite E0P, andb_true_r.
  unfold lpa_pc in Hms2. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb] in Hms2 |- *.
  - destruct (Hnc H0) as (HDI2 & A21 & A210 & A220).
    assert (SIt : SI (set_gzindex X2 (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIx).
    pose proof SIt as (HYt & _).
    destruct (fl2p R2 m1 M2 _ HDI2 HRG2 A210 A220 A21 (fp_pre_HI _ HYt ltac:(unfold X2; dsred; lia) HPL))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hfr3).
    exists R3, M3.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
            eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact SIt|].
    split; [unfold X2; dsred; reflexivity|]. split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hcr H0) as (HDI2 & A21 & A210 & A211 & A212).
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 0 _ HDI2 HRG2 A21 ltac:(apply ret_ok_even; reflexivity) UPB A210 A211 A212
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B10 & Hfr3 & Rcr).
    destruct (lp_crcretp R3 m1 M3 X2 _ PBL HDI3 HRG3 B10
                ltac:(rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); exact A19) ltac:(lia) ltac:(lia)
                ltac:(unfold X2; dsred; rewrite K1g; lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & C10 & C20 & C1 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 0)))) = crc_pending X2 0).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (Eg2 : ds_gzindex X2 = ds_gzindex Y) by (unfold X2; dsred; exact K1g).
    rewrite Eg2 in HDI4.
    assert (SIc : SI (crc_pending X2 0) 0) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    assert (SIt : SI (set_gzindex (crc_pending X2 0) (ds_gzindex Y + PBL)) 0) by (apply SI_gz; exact SIc).
    pose proof SIt as (HYt & _).
    destruct (fl2p R4 m1 M4 _ HDI4 HRG4 C10 C20 C1 (fp_pre_HI _ HYt ltac:(unfold crc_pending, X2; dsred; lia) HPL))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact SIt|].
    split; [unfold crc_pending, X2; dsred; reflexivity|]. split; [unfold crc_pending, X2; dsred; exact K1h|].
    split; [dsred; reflexivity|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

 

Lemma fin_gop : forall regs m1 m Y beg lft G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 11 = zw E -> getr regs 12 = zw (ds_gzindex Y) -> getr regs 19 = zw beg ->
  getr regs 18 = zw lft ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_extra h = Some l ->
  SI Y beg -> ds_pending Y = beg -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> ds_pending Y + lft <= PBL -> 0 <= lft ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x908)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x968)) : word) M s6p_rom)
    /\ DI m1 M (ex_fin h Y beg lft) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ SI (ex_fin h Y beg lft) (ds_pending (ex_fin h Y beg lft)) /\ ds_gzhead (ex_fin h Y beg lft) = G
    /\ ds_gzindex (ex_fin h Y beg lft) = 0 /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r FIN_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY.
  intros regs m1 m Y beg lft G E N C h l HDI HRG P11 P12 P19 P18 EG GC GA EX HSI Ep HPL UPB Hg0 Hgl Hpl Hl0.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  destruct (gz_extra_cells m1 m Y G E N C h l HDI GC GA EX) as (_ & Be & E0 & E1).
  unfold ex_fin. cbv zeta.
  destruct (fin_ap regs m1 m Y beg lft E HDI HRG P11 P12 P19 P18 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & A1 & A10 & A11 & A12 & Hfr0).
  rewrite <- Ep in A10.
  destruct (call_mcxp R0 m1 m Y G E N C h l lft _ HDI A1 ltac:(apply ret_ok_even; reflexivity) A10 A11 A12 GC GA EX
              Hg0 ltac:(lia) ltac:(lia) Hpl Hl0)
    as (R1 & M1 & Hms1 & HDI1 & Hfr1).
  assert (HRG1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R1) by (hregs_via HRG0 Hfr1).
  pose proof (SI_cx h l Y beg lft EX HSI Be Hg0 ltac:(lia) Hl0 Hpl) as SIx.
  set (Y1 := copy_extra h Y lft) in *.
  assert (K1 : ds_pending Y1 = ds_pending Y /\ ds_gzhead Y1 = G /\ ds_strm Y1 = ds_strm Y)
    by (subst Y1; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K1 as (K1p & K1h & K1s).
  rewrite K1p.
  destruct (fin_bp R1 m1 M1 Y1 beg lft G E N C h HDI1 HRG1
              ltac:(rewrite (Hfr1 18%bv eq_refl), (Hfr0 18%bv eq_refl); exact P18)
              ltac:(rewrite (Hfr1 19%bv eq_refl), (Hfr0 19%bv eq_refl); exact P19)
              ltac:(rewrite K1h; reflexivity) GC GA ltac:(lia) ltac:(lia) Hl0 ltac:(rewrite K1s; exact Had))
    as (R2 & M2 & Hms2 & HRG2 & Hcr & Hnc & Hfr2).
  unfold finb_pc in Hms2. rewrite K1p in Hms2, Hcr, Hnc.
  set (X2 := set_pending Y1 (ds_pending Y + lft)) in *.
  unfold hcrc_update. change (ds_pending X2) with (ds_pending Y + lft).
  destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y + lft)) eqn:Ec.
  - destruct (Hcr eq_refl) as (HDI2 & B1 & B10 & B11 & B12).
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    pose proof SIx as (HYx & Hbx & Hpx & Hpbsx & Hadx & Hbyx & Hlenx).
    destruct (call_crc_pbop R2 m1 M2 X2 beg _ HDI2 HRG2 B1 ltac:(apply ret_ok_even; reflexivity) UPB B10 B11 B12
                ltac:(unfold X2; dsred; lia) ltac:(unfold X2; dsred; lia) Hadx Hbyx)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3 & Rcr).
    destruct (fin_cp R3 m1 M3 X2 _ HDI3 HRG3 C10 ltac:(lia)) as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
    assert (Ecp : set_strm X2 (cset_adler (ds_strm X2) (cs_adler (ds_strm (crc_pending X2 beg)))) = crc_pending X2 beg).
    { unfold crc_pending. dsred. destruct (ds_strm X2). reflexivity. }
    rewrite Ecp in HDI4.
    assert (SIc : SI (crc_pending X2 beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact SIx | lia]).
    exists R4, M4.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|].
    split; [eapply SI_s; apply SI_gz; exact SIc|].
    split; [unfold crc_pending, X2; dsred; exact K1h|]. split; [dsred; reflexivity|]. split; [exact D10|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
  - destruct (Hnc eq_refl) as (HDI2 & D10). exists R2, M2.
    split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HDI2|]. split; [exact HRG2|].
    split; [eapply SI_s; apply SI_gz; exact SIx|].
    split; [unfold X2; dsred; exact K1h|]. split; [dsred; reflexivity|]. split; [exact D10|].
    intros r0 Hr. frx Hfr2. frx Hfr1. frx Hfr0. reflexivity.
Qed.

 

Definition ex_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrPS.f_deflate + 0x908)) : word) | inr _ => ((waddr! (AddrPS.f_deflate + 0xd98)) : word) end.
Definition ex_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
 
Definition ex_res_post (G E n : Z) (R : bvmap 5 word) (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 11 = zw E /\ getr R 12 = zw (ds_gzindex s1) /\ getr R 19 = zw beg1 /\ getr R 18 = zw lft1
      /\ ds_pending s1 = beg1 /\ SI s1 beg1 /\ ds_gzhead s1 = G
      /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n /\ ds_pending s1 + lft1 <= PBL /\ 0 <= lft1
  | inr _ => True
  end.

Lemma ex_loopp : forall n regs m1 m Y G E N C h l lft,
  DI m1 m Y -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI Y 0 -> ds_pending Y = 0 -> PBL < 2 ^ 31 -> 0 < PB -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft = Z.land (gzh_extra_len h) 65535 -> PBL < lft ->
  getr regs 19 = zw PBL -> getr regs 18 = zw lft -> lft < Z.of_nat n ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x810)) : word) m s6p_rom)
                       (mkst R (ex_res_pc (extra_loopm n h Y 0 lft)) M s6p_rom)
    /\ DI m1 M (ex_res_st (extra_loopm n h Y 0 lft)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ ex_res_post G E (Z.land (gzh_extra_len h) 65535) R (extra_loopm n h Y 0 lft)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y G E N C h l lft HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 Hgl Hlt P19 P18 Hfu.
  { pose proof (wf_lbs _ HWF). lia. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  rewrite extra_loopm_S, Hpbs, Hp0, (proj2 (Z.ltb_lt PBL (0 + lft)) ltac:(lia)), Z.sub_0_r, (wrap32_small PBL),
          (wrap32_small (lft - PBL)) by lia.
  cbv beta iota zeta.
  destruct (lp_gop regs m1 m Y G E N C h l HDI HRG EG GC GA EX HSI Hp0 HPL UPB Hg0 ltac:(lia) P19)
    as (R1 & M1 & Hms1 & HDI1 & HRG1 & SIt & Ept & EGt & Egt & Hfr1).
  set (t := ex_trip h Y 0) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (lp_fretp R1 m1 M1 (flush_pending t) PBL lft HDI1 HRG1
              ltac:(rewrite (Hfr1 19%bv eq_refl); exact P19) ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R2 & Hms2 & HRG2 & Hz & Hfr2).
  unfold fret_pc in Hms2.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms2 |- *.
  2: { exists R2, M1. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI1|]. split; [exact HRG2|].
       split; [exact I|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B18 & B19).
  pose proof (SI_flush0 t 0 SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms2, B19.
  destruct (Z.ltb_spec PBL (lft - PBL)) as [Lt|Ge].
  - destruct (IH R2 m1 M1 (flush_pending t) G E N C h l (lft - PBL) HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0
                HPL UPB ltac:(rewrite Kz, Egt; lia) ltac:(rewrite Kz, Egt; lia) Lt B19 B18 ltac:(lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & Hpost & Hfr3).
    exists R3, M3. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop n h (flush_pending t) 0 (lft - PBL) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    destruct (fin_a0p R2 m1 M1 (flush_pending t) G E N C h l HDI1 HRG2 ltac:(rewrite Kg; exact EGt) GC GA EX
                ltac:(rewrite Kz, Egt; lia))
      as (R3 & Hms3 & HRG3 & C11 & C12 & C19 & Hfr3).
    exists R3, M1. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI1|]. split; [exact HRG3|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact C11 | exact C12 | exact C19 | rewrite (Hfr3 18%bv eq_refl); exact B18 | exact Z0 | exact SIx
                  | rewrite Kg; exact EGt | rewrite Kz, Egt; lia | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

Lemma ex_prep : forall regs m1 m X G E N C h l,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  gzh_extra h = Some l -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) m s6p_rom)
      (mkst R (ex_res_pc (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))) M s6p_rom)
    /\ DI m1 M (ex_res_st (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
                            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ ex_res_post G E (Z.land (gzh_extra_len h) 65535) R
         (extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))))
            h X (ds_pending X) (Z.land (gzh_extra_len h) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hgz.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  remember (Z.land (gzh_extra_len h) 65535 - ds_gzindex X) as lft eqn:Hlft.
  destruct (ex_somep regs m1 m X G E N C h l lft HDI HRG EG GC GA EX ltac:(lia) ltac:(lia) Hgz Hlft)
    as (R1 & Hms1 & HRG1 & A19 & A18 & Atr & Ano & Hfr1).
  unfold ex_some_pc in Hms1.
  destruct (Z.ltb_spec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  2: { rewrite (extra_loopm_stop _ h X (ds_pending X) lft ltac:(lia)).
       destruct (Ano ltac:(lia)) as (A11 & A12).
       exists R1, m. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [exact Hms1|]. split; [exact HDI|]. split; [exact HRG1|].
       split; [repeat match goal with |- _ /\ _ => split end;
               first [exact A11 | exact A12 | exact A19 | exact A18 | reflexivity | exact HSI | exact EG | lia]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Atr Lt) as (B1 & B10 & B11 & B12 & B20).
  rewrite Hpbs in B12, B20, Lt.
  destruct (t1_gop R1 m1 m X G E N C h l HDI HRG1 EG GC GA EX HSI HPL UPB ltac:(lia) ltac:(lia) B1 B10 B11 B12 B20 A19)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SIt & Ept & EGt & Egt & Hfr2).
  rewrite extra_loopm_S, Hpbs, (proj2 (Z.ltb_lt _ _) Lt), (wrap32_small (PBL - ds_pending X)),
          (wrap32_small (lft - (PBL - ds_pending X))) by lia.
  cbv beta iota zeta.
  set (t := ex_trip h X (ds_pending X)) in *.
  pose proof SIt as (HYt & _ & _ & Hpbst & _).
  pose proof (fp_counts t HYt ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (t1_fretp R2 m1 M2 (flush_pending t) (PBL - ds_pending X) lft HDI2 HRG2
              ltac:(rewrite (Hfr2 20%bv eq_refl); exact B20) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Kb; lia))
    as (R3 & Hms3 & HRG3 & Hz & Hfr3).
  unfold fret_pc in Hms3.
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb] in Hms3 |- *.
  2: { exists R3, M2. cbn [ex_res_pc ex_res_st ex_res_post].
       split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
       split; [exact HDI2|]. split; [exact HRG3|]. split; [exact I|].
       intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity. }
  destruct (Hz Z0) as (B18' & B19').
  pose proof (SI_flush0 t _ SIt HPL Z0) as SIx.
  rewrite Kb, Hpbst in Hms3, B19'.
  destruct (Z.ltb_spec PBL (lft - (PBL - ds_pending X))) as [Lt2|Ge2].
  - destruct (ex_loopp (Datatypes.S (Z.to_nat lft)) R3 m1 M2 (flush_pending t) G E N C h l (lft - (PBL - ds_pending X))
                HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX SIx Z0 HPL UPB ltac:(rewrite Kz, Egt; lia)
                ltac:(rewrite Kz, Egt; lia) Lt2 B19' B18' ltac:(lia))
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & Hpost & Hfr4).
    exists R4, M4. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                           eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - rewrite (extra_loopm_stop _ h (flush_pending t) 0 (lft - (PBL - ds_pending X)) ltac:(rewrite Z0, Kb, Hpbst; lia)).
    destruct (fin_a0p R3 m1 M2 (flush_pending t) G E N C h l HDI2 HRG3 ltac:(rewrite Kg; exact EGt) GC GA EX
                ltac:(rewrite Kz, Egt; lia))
      as (R4 & Hms4 & HRG4 & C11 & C12 & C19 & Hfr4).
    exists R4, M2. cbn [ex_res_pc ex_res_st ex_res_post].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI2|]. split; [exact HRG4|].
    split; [repeat match goal with |- _ /\ _ => split end;
            first [exact C11 | exact C12 | exact C19 | rewrite (Hfr4 18%bv eq_refl); exact B18' | exact Z0 | exact SIx
                  | rewrite Kg; exact EGt | rewrite Kz, Egt; lia | rewrite Z0; lia | lia]|].
    intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

 

 
Lemma extra_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (gzh_extra h <> None -> 0 <= ds_gzindex X <= Z.land (gzh_extra_len h) 65535) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_extra h X)) ((waddr! (AddrPS.f_deflate + 0x968)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_extra h X)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_3p.FXG.Walk.HREGS R
    /\ (snd (gzx_extra h X) = false ->
        SI (fst (gzx_extra h X)) (ds_pending (fst (gzx_extra h X))) /\ ds_gzhead (fst (gzx_extra h X)) = G
        /\ ds_gzindex (fst (gzx_extra h X)) = match gzh_extra h with Some _ => 0 | None => ds_gzindex X end
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r EX_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  unfold gzx_extra. destruct (gzh_extra h) as [l|] eqn:EX.
  2: { destruct (ex_nonep regs m1 m X G E N C h HDI HRG EG GC GA EX) as (R & M & Hms & HDI' & HRG' & Hfr).
       exists R, M. cbn [fst snd ret_pc]. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG|];
               split; [dsred; reflexivity | rewrite (Hfr 10%bv eq_refl); exact P10]|].
       intros r0 Hr. frx Hfr. reflexivity. }
  pose proof (Hgz ltac:(discriminate)) as Hgz0.
  assert (Rn : 0 <= Z.land (gzh_extra_len h) 65535 < 2 ^ 16) by (rewrite land65535; apply Z.mod_pos_bound; lia).
  cbv zeta. rewrite (wrap32_small (Z.land (gzh_extra_len h) 65535 - ds_gzindex X)) by lia.
  destruct (ex_prep regs m1 m X G E N C h l HDI HRG EG GC GA EX HSI HPL UPB Hgz0) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hpost & Hfr1).
  destruct (extra_loopm _ h X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  2: { exists R1, M1. cbn [fst snd ret_pc ex_res_pc ex_res_st] in Hms1, HDI1 |- *.
       split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|]. split; [intros Hc; discriminate Hc|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  cbn [ex_res_pc ex_res_st ex_res_post] in Hms1, HDI1, Hpost.
  destruct Hpost as (B11 & B12 & B19 & B18 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0).
  destruct (fin_gop R1 m1 M1 s1 beg1 lft1 G E N C h l HDI1 HRG1 B11 B12 B19 B18 EG1 GC GA EX SI1 Ep HPL UPB Hg1 Hgl Hpl Hl0)
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & SI2 & EG2 & Eg2 & D10 & Hfr2).
  exists R2, M2. cbn [fst snd ret_pc].
  split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  split; [intros _; split; [exact SI2|]; split; [exact EG2|]; split; [exact Eg2 | exact D10]|].
  intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
