(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate Defl6x_1p to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/Defl6u_3.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12: use the shared wide checksum contract. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require WidePlain.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Crc6p Defl6w_4p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader DeflateGz.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.



Module Crc6pZ.
Import OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Frame OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.RefMemcpyLib
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FuzzMem.
Section FXGz. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition crc32z_run6p (ROM : (word -> option byte) -> Prop) : Prop :=
  forall (mem : word -> option byte) (regs : bvmap 5 word) (crc P : Z) (d : list byte) (usp : Z) (ra : word),
    rdn DPSImg.psegsS mem (zw P) (length d) = Some d ->
    0 <= crc < 2 ^ 64 -> 1 <= P -> P + Z.of_nat (length d) < 2 ^ 64 -> Z.of_nat (length d) < 2 ^ 32 ->
    Crc6p.CRC_FR6P <= usp -> usp < 2 ^ 63 -> mapped mem (usp - Crc6p.CRC_FR6P) Crc6p.CRC_FR6P ->
    (1 <= Z.of_nat (length d) -> P + Z.of_nat (length d) <= usp - Crc6p.CRC_FR6P \/ usp <= P) ->
    ROM mem -> ret_ok ra ->
    reg_get regs 1 = ra -> reg_get regs 2 = zw usp ->
    reg_get regs 10 = zw crc -> reg_get regs 11 = zw P -> reg_get regs 12 = zw (Z.of_nat (length d)) ->
    exists regs' mem',
      msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_crc32_z) : word) mem s6p_rom) (mkst regs' ra mem' s6p_rom)
      /\ reg_get regs' 10 = zw (crc32_upd crc (map (fun b : byte => bv_unsigned b) d))
      /\ reg_get regs' 2 = zw usp
      /\ (forall r : reg, reg_in r c_clob = false -> getr regs' r = getr regs r)
      /\ agree_out [(usp - Crc6p.CRC_FR6P, Crc6p.CRC_FR6P)] mem mem'
      /\ (forall x, mem x <> None -> mem' x <> None).

Theorem crc32z_run6p_ok : forall ROM : (word -> option byte) -> Prop,
  (forall m, ROM m -> CkStmtDP.img_okDP m) -> crc32z_run6p ROM.
Proof using .
  intros ROM HRI. unfold crc32z_run6p.
  intros mem regs crc P d usp ra Hrd Hc HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold Crc6p.CRC_FR6P in *.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn DPSImg.psegsS mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at DPSImg.psegsS mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
  destruct (Contracts.Checksum.WidePlain.crc32_z (fx := fx) regs mem s6p_rom ra usp crc P len H1 Hret H2 H10 H11 H12
              Hc HP ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia])
              Hbelow (HRI mem HROM) Hrd1)
    as (r & m' & Hms & Hv & Hk & Hfm).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - exact Hms.
  - unfold DPSImg.psegsS in Hmap'.
    rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. subst len. rewrite Nat2Z.id, <- Hmap'.
    rewrite (CkZAgree.crc32_z_agree P crc _ (Crc6p.bytes_of_bZ d)). reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. change (Z_to_bv 64 (usp - 80)) with (zw (usp - 80)). rewrite u_zw_small by lia. cbn in Hx. lia.
  - exact (proj2 Hfm).
Qed.

Theorem crc32z_run6p_rl : forall ROM : (word -> option byte) -> Prop, rom_local6p ROM -> crc32z_run6p ROM.
Proof using .
  intros ROM HRL. apply crc32z_run6p_ok. intros m Hm i Hi. apply (proj2 HRL m Hm).
  unfold CkStmtDP.DP_RO_LO, CkStmtDP.DP_RO_HI in Hi.
  change (bv_unsigned (Z_to_bv 64 i)) with (bv_unsigned (zw i)). rewrite u_zw_small by lia. exact Hi.
Qed.

End FXGz.
End Crc6pZ.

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
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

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

 
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

 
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

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

 
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

 
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

 
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

 
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

 
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPSImg.psegsS _ _ _ _ _ Zs) as C.

 
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

 
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

 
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

 
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

 
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.







Definition dfCx1p : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrPS.f_deflate + 0x5ac)); (addr! (AddrPS.f_deflate + 0x630)); (addr! (AddrPS.f_deflate + 0x6fc));
       AddrPS.f_flush_pending] [].

 
Definition dfCx1pc : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrPS.f_deflate + 0x5ac)); (addr! (AddrPS.f_deflate + 0x630)); (addr! (AddrPS.f_deflate + 0x6fc));
       AddrPS.f_crc32; AddrPS.f_crc32_z; AddrPS.f_flush_pending] [].

Local Ltac runw_cfg cf pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPSImg.psegsS cf fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac runw pins fuel dirs rds vbx pvx := runw_cfg dfCx1p pins fuel dirs rds vbx pvx.
Local Ltac runwc pins fuel dirs rds vbx pvx := runw_cfg dfCx1pc pins fuel dirs rds vbx pvx.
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

 

 
Fixpoint nul_len (l : list Z) : nat :=
  match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_len l') end.

 
Definition gzx_buf (o : option (list Z)) (E n : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => E = 0
  | Some l => 0 < E /\ E + n < 2 ^ 64 /\ cells DPSImg.psegsS m E 1 1 n (buf_get l)    
              /\ (forall i, 0 <= i < n -> 0 <= buf_get l i < 256)
  end.

 
Definition gzx_str (o : option (list Z)) (P : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => P = 0
  | Some l => 0 < P /\ P + Z.of_nat (nul_len l) + 1 < 2 ^ 64    
              /\ cells DPSImg.psegsS m P 1 1 (Z.of_nat (nul_len l) + 1) (buf_get l)
              /\ (forall i, 0 <= i <= Z.of_nat (nul_len l) -> 0 <= buf_get l i < 256)
  end.



Definition gzx_cells (m : word -> option byte) (G E N C : Z) (h : gz_header) : Prop :=
  0 < G /\ G + 80 <= 2 ^ 64 /\ G mod 8 = 0    
  /\ cell DPSImg.psegsS m G 4 (gzh_text h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_text h < 2 ^ 31
  /\ cell DPSImg.psegsS m (G + 8) 8 (gzh_time h) /\ 0 <= gzh_time h < 2 ^ 64
  /\ cell DPSImg.psegsS m (G + 20) 4 (gzh_os h mod 2 ^ 32)
  /\ cell DPSImg.psegsS m (G + 24) 8 E /\ 0 <= E < 2 ^ 64
  /\ cell DPSImg.psegsS m (G + 32) 4 (gzh_extra_len h) /\ 0 <= gzh_extra_len h < 2 ^ 32
  /\ cell DPSImg.psegsS m (G + 40) 8 N /\ 0 <= N < 2 ^ 64
  /\ cell DPSImg.psegsS m (G + 56) 8 C /\ 0 <= C < 2 ^ 64
  /\ cell DPSImg.psegsS m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_hcrc h < 2 ^ 31
  /\ gzx_buf (gzh_extra h) E (Z.land (gzh_extra_len h) 65535) m
  /\ gzx_str (gzh_name h) N m /\ gzx_str (gzh_comment h) C m.

 
Definition gzx_regions : franges :=
  [(sp - DEFL_K6p, DEFL_K6p - DEFL_FR6p); (S, ds6p_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (PB, PBL);
   (strm, zsl_SIZE); (OUTB, OLEN0 + AV0)].



Definition gzx_rcells : list (Z * Z) := [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)].

Definition gzx_apart (G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) gzx_rcells -> disj_franges gzx_regions (G + o) w)    
  /\ (E <> 0 -> disj_franges gzx_regions E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l -> disj_franges gzx_regions N (Z.of_nat (nul_len l) + 1))
  /\ (forall l, gzh_comment h = Some l -> disj_franges gzx_regions C (Z.of_nat (nul_len l) + 1)).

 
Lemma gzx_cell_m : forall m1 m X a w v,
  DI m1 m X -> disj_franges gzx_regions a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell DPSImg.psegsS m1 a w v -> cell DPSImg.psegsS m a w v.
Proof using .
  intros m1 m X a w v HDI Hd Ha Haw Hc.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & HC).
  pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  apply (cell_agree_out DPSImg.psegsS _ m1 m a w v HAG); [| exact Ha | exact Haw | exact Hc].
  intros x Hx Hin. apply (Hd x Hx). unfold DeflKit6p.GDo in Hin. unfold gzx_regions. cbn [in_franges] in Hin |- *. lia.
Qed.

 
Lemma cell_byte0 : forall m a v, cell DPSImg.psegsS m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 -> cell DPSImg.psegsS m a 1 (v mod 2 ^ 8).
Proof using .
  intros m a v H Ha Ha4. unfold cell in *.
  pose proof (rdn_firstn DPSImg.psegsS m 4 (zw a) _ 1 H ltac:(lia)) as H1. rewrite H1.
  f_equal. change (firstn 1 (Z_to_le_bytes 4 v)) with (Z_to_le_bytes 1 v).
  apply Z_to_le_bytes_mod_eq. change (8 * Z.of_nat 1) with 8. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma cell_byte1 : forall m a v, cell DPSImg.psegsS m a 4 v -> 0 <= a -> a + 4 <= 2 ^ 64 ->
  cell DPSImg.psegsS m (a + 1) 1 (Z.shiftr v 8 mod 2 ^ 8).
Proof using .
  intros m a v H Ha Ha4. unfold cell in *.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.rdn_sub DPSImg.psegsS 1 4 (zw a) m _ 1 H ltac:(lia)) as H1.
  replace (zw (a + 1)) with (zw a + nat_to_word 1)%bv by (rewrite <- (zw_add_nat a 1); reflexivity).
  rewrite H1. f_equal. change (firstn 1 (skipn 1 (Z_to_le_bytes 4 v))) with (Z_to_le_bytes 1 (Z.shiftr v 8)).
  apply Z_to_le_bytes_mod_eq. change (8 * Z.of_nat 1) with 8. rewrite Z.mod_mod by lia. reflexivity.
Qed.

 

Definition gzx_flags (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end) + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

 
Definition gzx1_st (h : gz_header) (X : deflate_state) : deflate_state :=
  put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte (put_byte
    (set_strm X (cset_adler (ds_strm X) crc32_init)) 31) 139) 8) (gzx_flags h)) (Z.land (gzh_time h) 255))
    (Z.land (Z.shiftr (gzh_time h) 8) 255)) (Z.land (Z.shiftr (gzh_time h) 16) 255))
    (Z.land (Z.shiftr (gzh_time h) 24) 255).

 
Definition gzx2_st (h : gz_header) (X : deflate_state) : deflate_state :=
  let s := put_byte (put_byte X (Defl6w_4p.gz_xfl X)) (Z.land (gzh_os h) 255) in
  match gzh_extra h with
  | Some _ => put_byte (put_byte s (Z.land (gzh_extra_len h) 255)) (Z.land (Z.shiftr (gzh_extra_len h) 8) 255)
  | None => s
  end.

 
Definition gzx3_st (h : gz_header) (X : deflate_state) : deflate_state :=
  set_gzindex (set_status (if negb (gzh_hcrc h =? 0) then crc_pending X 0 else X) EXTRA_STATE) 0.

Definition gzx_st (h : gz_header) (X : deflate_state) : deflate_state := gzx3_st h (gzx2_st h (gzx1_st h X)).

Lemma status_gzindex_comm : forall Y v w, set_status (set_gzindex Y w) v = set_gzindex (set_status Y v) w.
Proof. intros Y v w. destruct Y. reflexivity. Qed.

Lemma gzx_st_eq : forall h X, ds_gzhead X <> 0 -> deflate_gzip_header_g h X = (gzx_st h X, None).
Proof using .
  intros h X Hg. unfold deflate_gzip_header_g. rewrite (proj2 (Z.eqb_neq _ _) Hg). cbv zeta.
  unfold gzx_st, gzx3_st, gzx2_st, gzx1_st, gzx_flags, Defl6w_4p.gz_xfl.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
          DeflateSetters.strategy_set_strm, status_gzindex_comm.
  destruct (gzh_extra h); reflexivity.
Qed.

 

Lemma disj_sub : forall F a n b k, disj_franges F a n -> a <= b -> b + k <= a + n -> disj_franges F b k.
Proof using . intros F a n b k H H1 H2 x Hx. apply H. lia. Qed.

 
Lemma disj_head : forall lo len F a n, disj_franges ((lo, len) :: F) a n -> 0 < n -> 0 < len ->
  a + n <= lo \/ lo + len <= a.
Proof using .
  intros lo len F a n H Hn Hl.
  destruct (Z_le_gt_dec (a + n) lo); [left; lia|]. destruct (Z_le_gt_dec (lo + len) a); [right; lia|].
  exfalso. apply (H (Z.max a lo)); [lia | cbn [in_franges]; left; lia].
Qed.

Lemma disj_tl : forall e F a n, disj_franges (e :: F) a n -> disj_franges F a n.
Proof using . intros [lo len] F a n H x Hx Hin. apply (H x Hx). cbn [in_franges]. right. exact Hin. Qed.

 
Lemma gzx_apart3 : forall a n, disj_franges gzx_regions a n -> 0 < n -> 0 < PBL ->
  (a + n <= S \/ S + ds6p_SIZE <= a) /\ (a + n <= PB \/ PB + PBL <= a) /\ (a + n <= strm \/ strm + zsl_SIZE <= a).
Proof using .
  intros a n H Hn Hp. unfold gzx_regions in H.
  split; [apply (disj_head S ds6p_SIZE _ a n (disj_tl _ _ _ _ H) Hn); unfold ds6p_SIZE; lia|].
  do 4 apply disj_tl in H.
  split; [apply (disj_head PB PBL _ a n (disj_tl _ _ _ _ H) Hn Hp)|].
  do 2 apply disj_tl in H. apply (disj_head strm zsl_SIZE _ a n H Hn). unfold zsl_SIZE; lia.
Qed.

 
Lemma gzx_cell_ap : forall G E N C h o w a, gzx_apart G E N C h -> In (o, w) gzx_rcells -> a = G + o ->
  disj_franges gzx_regions a w.
Proof using . intros G E N C h o w a (AG & _) Hin ->. exact (AG o w Hin). Qed.

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

Lemma gzx_cell3 : forall G E N C h o w, gzx_apart G E N C h -> In (o, w) gzx_rcells -> 0 < w -> 0 < PBL ->
  (G + o + w <= S \/ S + ds6p_SIZE <= G + o) /\ (G + o + w <= PB \/ PB + PBL <= G + o)
  /\ (G + o + w <= strm \/ strm + zsl_SIZE <= G + o).
Proof using .
  intros G E N C h o w GA Hin Hw Hp.
  exact (gzx_apart3 (G + o) w (gzx_cell_ap G E N C h o w (G + o) GA Hin eq_refl) Hw Hp).
Qed.



Lemma hull8 : forall G R n, 9 <= n ->
  (G + 0 + 4 <= R \/ R + n <= G + 0) -> (G + 8 + 8 <= R \/ R + n <= G + 8) -> (G + 20 + 4 <= R \/ R + n <= G + 20) ->
  (G + 24 + 8 <= R \/ R + n <= G + 24) -> (G + 32 + 4 <= R \/ R + n <= G + 32) ->
  (G + 40 + 8 <= R \/ R + n <= G + 40) -> (G + 56 + 8 <= R \/ R + n <= G + 56) ->
  (G + 68 + 4 <= R \/ R + n <= G + 68) -> G + 72 <= R \/ R + n <= G.
Proof using .
  intros G R n Hn H0 H1 H2 H3 H4 H5 H6 H7.
  destruct (Z_le_gt_dec (R + n) G) as [L|L]; [right; exact L | left].
  assert (K0 : G + 4 <= R) by (destruct H0 as [H|H]; [clear - H; lia | clear - L H; lia]).
  assert (K1 : G + 16 <= R) by (destruct H1 as [H|H]; [clear - H; lia | clear - Hn K0 H; lia]).
  assert (K2 : G + 24 <= R) by (destruct H2 as [H|H]; [clear - H; lia | clear - Hn K1 H; lia]).
  assert (K3 : G + 32 <= R) by (destruct H3 as [H|H]; [clear - H; lia | clear - Hn K2 H; lia]).
  assert (K4 : G + 36 <= R) by (destruct H4 as [H|H]; [clear - H; lia | clear - Hn K3 H; lia]).
  assert (K5 : G + 48 <= R) by (destruct H5 as [H|H]; [clear - H; lia | clear - Hn K4 H; lia]).
  assert (K6 : G + 64 <= R) by (destruct H6 as [H|H]; [clear - H; lia | clear - Hn K5 H; lia]).
  destruct H7 as [H|H]; [clear - H; lia | clear - Hn K6 H; lia].
Qed.

Lemma gzx_apart_hull : forall G E N C h, gzx_apart G E N C h ->
  (G + 72 <= S \/ S + ds6p_SIZE <= G) /\ (G + 72 <= strm \/ strm + zsl_SIZE <= G)
  /\ (9 <= PBL -> G + 72 <= PB \/ PB + PBL <= G).
Proof using HWF.
  intros G E N C h GA. pose proof (wf_lbs _ HWF) as Wl. assert (P0L : 0 < PBL) by lia. clear Wl.
  assert (L1 : 9 <= ds6p_SIZE) by (unfold ds6p_SIZE; lia). assert (L2 : 9 <= zsl_SIZE) by (unfold zsl_SIZE; lia).
  pose proof (gzx_cell3 G E N C h 0 4 GA ltac:(rcin) eq_refl P0L) as (S0 & P0 & Z0).
  pose proof (gzx_cell3 G E N C h 8 8 GA ltac:(rcin) eq_refl P0L) as (S1 & P1 & Z1).
  pose proof (gzx_cell3 G E N C h 20 4 GA ltac:(rcin) eq_refl P0L) as (S2 & P2 & Z2).
  pose proof (gzx_cell3 G E N C h 24 8 GA ltac:(rcin) eq_refl P0L) as (S3 & P3 & Z3).
  pose proof (gzx_cell3 G E N C h 32 4 GA ltac:(rcin) eq_refl P0L) as (S4 & P4 & Z4).
  pose proof (gzx_cell3 G E N C h 40 8 GA ltac:(rcin) eq_refl P0L) as (S5 & P5 & Z5).
  pose proof (gzx_cell3 G E N C h 56 8 GA ltac:(rcin) eq_refl P0L) as (S6 & P6 & Z6).
  pose proof (gzx_cell3 G E N C h 68 4 GA ltac:(rcin) eq_refl P0L) as (S7 & P7 & Z7).
  split; [apply (hull8 G S ds6p_SIZE); assumption|]. split; [apply (hull8 G strm zsl_SIZE); assumption|].
  intros H9. apply (hull8 G PB PBL); assumption.
Qed.

 

Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).

Lemma land255_mod : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

 
Lemma snez32 : forall v x, x = v mod 2 ^ 32 -> -2 ^ 31 <= v < 2 ^ 31 -> (0 <? szwrap 32 x mod 2 ^ 64) = negb (v =? 0).
Proof using .
  intros v x -> Hv. unfold szwrap. change (32 - 1) with 31.
  destruct (Z.ltb_spec 0 (((v mod 2 ^ 32 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 64)) as [H|H];
    destruct (Z.eqb_spec v 0) as [E|E]; cbn [negb]; try reflexivity; exfalso;
    revert H; Z.div_mod_to_equations; lia.
Qed.

 
Lemma xfl_val : forall X, ds_level X <> 9 ->
  Defl6w_4p.gz_xfl X = Z.lor (if ds_level X <? 2 then 1 else 0) (Z.lxor (if ds_strategy X <? 2 then 1 else 0) 1) * 2 ^ 2.
Proof using .
  intros X H9. unfold Defl6w_4p.gz_xfl, Z_HUFFMAN_ONLY. rewrite (proj2 (Z.eqb_neq _ _) H9).
  destruct (Z.ltb_spec (ds_level X) 2), (Z.leb_spec 2 (ds_strategy X)), (Z.ltb_spec (ds_strategy X) 2);
    cbn [orb]; first [lia | reflexivity].
Qed.

 
Lemma gzx_buf_nz : forall o E n m, gzx_buf o E n m -> 0 <= E ->
  (0 <? E) = match o with Some _ => true | None => false end.
Proof using . intros [l|] E n m H HE; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst E; reflexivity]. Qed.

Lemma gzx_str_nz : forall o P m, gzx_str o P m -> 0 <= P ->
  (0 <? P) = match o with Some _ => true | None => false end.
Proof using . intros [l|] P m H HP0; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst P; reflexivity]. Qed.

 
Lemma gzx_flags_mach : forall h E N C hc32 tx32,
  hc32 = gzh_hcrc h mod 2 ^ 32 -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  tx32 = gzh_text h mod 2 ^ 32 -> -2 ^ 31 <= gzh_text h < 2 ^ 31 ->
  (0 <? E) = match gzh_extra h with Some _ => true | None => false end ->
  (0 <? N) = match gzh_name h with Some _ => true | None => false end ->
  (0 <? C) = match gzh_comment h with Some _ => true | None => false end ->
  gzx_flags h mod 2 ^ 8 =
  Z.lor (Z.lor (Z.lor ((if 0 <? szwrap 32 hc32 mod 2 ^ 64 then 1 else 0) * 2 ^ 1)
                      (if 0 <? szwrap 32 tx32 mod 2 ^ 64 then 1 else 0))
               (Z.lor ((if 0 <? E then 1 else 0) * 2 ^ 2) ((if 0 <? N then 1 else 0) * 2 ^ 3)))
        ((if 0 <? C then 1 else 0) * 2 ^ 4) mod 2 ^ 8.
Proof using .
  intros h E N C hc32 tx32 H1 R1 H2 R2 HE HN HC.
  rewrite (snez32 _ _ H1 R1), (snez32 _ _ H2 R2), HE, HN, HC. unfold gzx_flags.
  destruct (gzh_text h =? 0), (gzh_hcrc h =? 0), (gzh_extra h), (gzh_name h), (gzh_comment h); reflexivity.
Qed.

 
Lemma szwrap_low8 : forall x, szwrap 32 x mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. unfold szwrap. change (32 - 1) with 31. Z.div_mod_to_equations. lia. Qed.

Lemma low8_of32 : forall v, (v mod 2 ^ 32) mod 2 ^ 8 = v mod 2 ^ 8.
Proof using . intros v. Z.div_mod_to_equations. lia. Qed.

Local Ltac gx1sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite land255_mod; reflexivity
        | solve [eapply gzx_flags_mach; eassumption]
        | solve [ rewrite land255_mod, szwrap_low8;
                  first [ reflexivity
                        | match goal with Ex : ?x = ?v mod 2 ^ 32 |- context [?x mod 2 ^ 8] =>
                            rewrite Ex; symmetry; apply low8_of32 end ] ]
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Local Ltac gx1_di HDI :=
  unfold gzx1_st;
  do 8 (eapply DI_put_byte; [| gx1sc | gx1sc | gx1sc | gx1sc | gx1sc]);
  eapply DI_st_adler; [exact HDI | lia | unfold crc32_init; lia].

Lemma gzx1p_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 13 = zw 57 ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> 0 <= ds_pending X -> ds_pending X + 8 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x334)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x5ac)) : word) M s6p_rom)
    /\ DI m1 M (gzx1_st h X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R /\ getr R 11 = zw (Defl6w_4p.gz_xfl X) /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG P13 EG GC GA Hlv Hsg Hp0 Hp8 HP9.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  pose proof (gzx_buf_nz _ _ _ _ Bx ltac:(lia)) as NZE. pose proof (gzx_str_nz _ _ _ Sn ltac:(lia)) as NZN.
  pose proof (gzx_str_nz _ _ _ Sc ltac:(lia)) as NZC. clear Bx Sn Sc.
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_m m1 m X) in Ct; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 0 4); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Ctm; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 8 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Ce; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Cn; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 40 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Cc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 56 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Cos Cxl.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  pose proof (Z.mod_pos_bound (gzh_text h) (2 ^ 32) ltac:(lia)) as Rt32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32. remember (gzh_text h mod 2 ^ 32) as tx32 eqn:Etx32.
  open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_level C196. sc_cell Hsc ds6p_strategy C200.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  destruct (Z.eq_dec (ds_level X) 9) as [L9|L9].
  - rewrite L9 in C196.
    stA dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h].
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
    1: stB.
    1: stB.
    1: stB.
    stC dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h].
    stD1 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h].
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    stD2 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (ELit 9)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(gx1_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    replace (Defl6w_4p.gz_xfl X) with 2 by (unfold Defl6w_4p.gz_xfl; rewrite L9; reflexivity).
    split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - stA dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31); (46%nat, 2 ^ 31)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h; ds_level X; ds_strategy X].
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
    1: stB.
    1: stB.
    1: stB.
    stC dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31); (46%nat, 2 ^ 31)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h; ds_level X; ds_strategy X].
    stD1 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31); (46%nat, 2 ^ 31)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h; ds_level X; ds_strategy X].
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    stD2 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (13, ELit 57)] 400%nat
      [false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
       RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 32); (40%nat, 2 ^ 32); (41%nat, 2 ^ 64);
       (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 31); (46%nat, 2 ^ 31)]
      [PB; ds_pending X; G; hc32; tx32; E; N; C; gzh_time h; ds_level X; ds_strategy X].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(gx1_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [symex_reg HR (11%bv : reg) as A11; rewrite A11; f_equal; symmetry; exact (xfl_val X L9)|].
    split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.




Lemma xfl_range : forall X, 0 <= Defl6w_4p.gz_xfl X < 2 ^ 8.
Proof using .
  intros X. unfold Defl6w_4p.gz_xfl. destruct (ds_level X =? 9); [lia|].
  destruct (Z.leb Z_HUFFMAN_ONLY (ds_strategy X) || Z.ltb (ds_level X) 2); lia.
Qed.

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | solve [ repeat match goal with Ex : ?x = ?e |- context [?x] => is_var x; rewrite Ex end;
                  rewrite ?land255_mod, ?Z.mod_mod by lia; rewrite ?low8_of32; reflexivity ]
        | match goal with |- ?g => fail 100 "SIDE" g end ].

Local Ltac gx2_di HDI :=
  unfold gzx2_st;
  repeat (eapply DI_put_byte; [| gx2sc | gx2sc | gx2sc | gx2sc | gx2sc]);
  exact HDI.

Lemma gzx2p_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 11 = zw (Defl6w_4p.gz_xfl X) ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X -> ds_pending X + 4 <= PBL -> 9 <= PBL ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x5ac)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x630)) : word) M s6p_rom)
    /\ DI m1 M (gzx2_st h X)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R /\ getr R 11 = zw G
    /\ (forall r : reg, reg_in r [11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG P11 EG GC GA Hp0 Hp4 HP9.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  pose proof (gzx_buf_nz _ _ _ _ Bx ltac:(lia)) as NZE. clear Bx Sn Sc.
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_m m1 m X) in Cos; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 20 4); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Ce; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 24 8); [exact GA | rcin | lia] | lia | cbn; lia].
  apply (gzx_cell_m m1 m X) in Cxl; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 32 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Ct Ctm Cn Cc Chc.
  pose proof (cell_byte0 _ _ _ Cos ltac:(lia) ltac:(lia)) as Cos1.
  pose proof (cell_byte0 _ _ _ Cxl ltac:(lia) ltac:(lia)) as Cxl0.
  pose proof (cell_byte1 _ _ _ Cxl ltac:(lia) ltac:(lia)) as Cxl1. replace (G + 32 + 1) with (G + 33) in Cxl1 by lia.
  clear Cos Cxl.
  pose proof (Z.mod_pos_bound (gzh_os h mod 2 ^ 32) (2 ^ 8) ltac:(lia)) as Ros8.
  pose proof (Z.mod_pos_bound (gzh_extra_len h) (2 ^ 8) ltac:(lia)) as Rxl0.
  pose proof (Z.mod_pos_bound (Z.shiftr (gzh_extra_len h) 8) (2 ^ 8) ltac:(lia)) as Rxl1.
  remember ((gzh_os h mod 2 ^ 32) mod 2 ^ 8) as os8 eqn:Eos8.
  remember (gzh_extra_len h mod 2 ^ 8) as xl0 eqn:Exl0.
  remember (Z.shiftr (gzh_extra_len h) 8 mod 2 ^ 8) as xl1 eqn:Exl1.
  pose proof (xfl_range X) as Rxf.
  open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  pose proof (fields_nth DPSImg.psegsS m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  unfold gzx2_st. destruct (gzh_extra h) as [xl|] eqn:EX.
  - apply Z.ltb_lt in NZE.
    stA dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (40%nat, 2 ^ 64); (41%nat, 2 ^ 8);
       (42%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; E; xl0; xl1; Defl6w_4p.gz_xfl X].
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
    stC dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (40%nat, 2 ^ 64); (41%nat, 2 ^ 8);
       (42%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; E; xl0; xl1; Defl6w_4p.gz_xfl X].
    stD1 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (40%nat, 2 ^ 64); (41%nat, 2 ^ 8);
       (42%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; E; xl0; xl1; Defl6w_4p.gz_xfl X].
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    stD2 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [false]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (40%nat, 2 ^ 64); (41%nat, 2 ^ 8);
       (42%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; E; xl0; xl1; Defl6w_4p.gz_xfl X].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(gx2_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - apply Z.ltb_ge in NZE. replace E with 0 in * by lia.
    stA dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; 0; 0; 0; Defl6w_4p.gz_xfl X].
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
    stC dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; 0; 0; 0; Defl6w_4p.gz_xfl X].
    stD1 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; 0; 0; 0; Defl6w_4p.gz_xfl X].
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    stD2 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 43%nat)] 200%nat
      [true]
      [RVal (EVar 37); RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0)]
      [(36%nat, 2 ^ 63); (37%nat, 2 ^ 62); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 8); (43%nat, 2 ^ 8)]
      [PB; ds_pending X; G; os8; 0; 0; 0; Defl6w_4p.gz_xfl X].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(gx2_di HDI)|].
    split; [(hregs_via HRG Hfr)|].
    split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma dsl_upd_gzindex6p : forall mem0 S0 p0 ds0 v,
  dsl_scalars DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc mem0 S0 p0 ds0 ->
  0 <= S0 -> S0 + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc
    (wbytes mem0 (zw (S0 + 64)) (Z_to_le_bytes 8 v)) S0 p0 (set_gzindex ds0 v).
Proof.
  intros mem0 S0 p0 ds0 v H HS0 HS1.
  exact (fields_write_field DPSImg.psegsS mem0 S0 _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

 
Local Ltac scalar_head UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (HFS_d S p zp ds sp DEFL_K6p); cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_gzindex : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof using HH. scalar_head dsl_upd_gzindex6p. Qed.

Lemma DI_st_gzindex : forall m1 m X v a, DI m1 m X -> a = S + 64 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof using HH.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindex; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia] | dsred; exact HS3 ] ].
Qed.

 

Lemma DI_scratch6p : forall m1 m m' X (Fc : franges),
  DI m1 m X -> agree_out Fc m m' -> (forall x, in_franges Fc x -> sp - DEFL_K6p <= x < SP) ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof using HWF.
  intros m1 m m' X Fc HDI Hag HFc HGR'.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6p, DEFL_FR6p in Hsp, MF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (HFM : forall x : word, in_franges Fc (bv_unsigned x) -> m x <> None).
  { intros x Hx. apply MF. pose proof (HFc _ Hx). unfold DEFL_K6p in *. lia. }
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 0%nat 4%nat A04.
  apartF 0%nat 5%nat A05. apartF 0%nat 6%nat A06. apartF 0%nat 7%nat A07. apartF 0%nat 8%nat A08.
  split.
  { unfold BR. split.
    { eapply (dsl_scalars_agree DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc Fc m m');
        [exact Hsc | exact Hag | | lia | unfold dsl_SIZE; lia].
      intros x Hx Hin. pose proof (HFc _ Hin). unfold dsl_SIZE, DEFL_K6p in *. lia. }
    split.
    { unfold ds6p_arrays in *. eapply (TreeMem.arrays_agree_out DPSImg.psegsS Fc m m');
        [exact Har | exact Hag | | | | lia | unfold dsl_SIZE; lia];
        intros x Hx Hin; pose proof (HFc _ Hin); unfold DEFL_K6p in *; lia. }
    split; [exact Hlens|].
    split.
    { unfold dsl_pendA in *. rewrite Epbl in Hpend. rewrite ?Epbl. eapply cells_agree_out; [exact Hag | | cbn; lia | lia | lia | exact Hpend].
      intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia. }
    split; [exact Epbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag |]];
           intros x Hx; apply DeflKit6p.in_Fd; pose proof (HFc _ Hx); unfold DEFL_K6p in *; lia|].
    split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
    intros x Hx. apply HGR'. apply HGR0. exact Hx. }
  split; [| exact (conj Ews (conj Ehs Elbs))].
  eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ Fc HR Hag); try exact HGR'.
  - intros x Hx. apply DeflKit6p.in_GDo. pose proof (HFc _ Hx). unfold DEFL_K6p, DEFL_FR6p in *. lia.
  - exact HFM.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
  - intros x Hx Hin. pose proof (HFc _ Hin). unfold DEFL_K6p in *. lia.
Qed.




Lemma call_crc_pbp : forall regs m1 m X (ra' : word),
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 1 = ra' -> ret_ok ra' -> 0 < PB ->
  getr regs 10 = zw (cs_adler (ds_strm X)) -> getr regs 11 = zw PB -> getr regs 12 = zw (ds_pending X) ->
  0 <= ds_pending X <= PBL -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  (forall i, 0 <= i < ds_pending X -> 0 <= arr_get (ds_pending_buf X) i < 256) ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_crc32_z) : word) m s6p_rom) (mkst R ra' M s6p_rom)
    /\ DI m1 M X /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r)
    /\ 0 <= crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)) < 2 ^ 32.
Proof using HWF.
  intros regs m1 m X ra' HDI HRG P1 Hret UPB1 P10 P11 P12 Hp Had Hb. pose proof HRG as (P8 & P2 & P9 & P20).
  assert (Esl : arr_slice (ds_pending_buf X) 0 (ds_pending X)
                = map (fun b : byte => bv_unsigned b) (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { unfold arr_slice. symmetry. apply bZ_fbytes_slice. intros i Hi. apply Hb. lia. }
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DEFL_K6p, DEFL_FR6p in Hsp, MF.
  apartF 0%nat 5%nat A05.
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hrd : rdn DPSImg.psegsS m (zw PB) (length (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))))
                = Some (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X)))).
  { rewrite fbytes_length. replace PB with (PB + 0) by lia.
    apply (cells_rdn DPSImg.psegsS m PB PBL); [exact Hpb | lia | rewrite Z2Nat.id by lia; lia | lia | lia]. }
  rewrite fbytes_length in Hrd.
  destruct (Crc6pZ.crc32z_run6p_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs (cs_adler (ds_strm X)) PB
              (fbytes (arr_get (ds_pending_buf X)) 0 (Z.to_nat (ds_pending X))) SP ra'
              ltac:(rewrite fbytes_length; exact Hrd) Had ltac:(lia) ltac:(rewrite fbytes_length; lia)
              ltac:(rewrite fbytes_length; lia) ltac:(unfold Crc6p.CRC_FR6P; lia) ltac:(lia)
              ltac:(unfold Crc6p.CRC_FR6P; intros x Hx; apply MF; lia)
              ltac:(rewrite fbytes_length; unfold Crc6p.CRC_FR6P; intros _; lia)
              HRD Hret P1 P2 P10 P11 ltac:(rewrite fbytes_length, Z2Nat.id by lia; exact P12))
    as (R & M & Hms & A10 & A2 & Hfr & Hag & HGR').
  exists R, M. symex_pc_lit_in Hms. split; [exact Hms|].
  split; [eapply (DI_scratch6p m1 m M X _ HDI Hag); [| exact HGR']; unfold Crc6p.CRC_FR6P, DEFL_K6p; intros x Hx; cbn in Hx; lia|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1p.HREGS. rewrite (Hfr 8%bv eq_refl), (Hfr 9%bv eq_refl), (Hfr 22%bv eq_refl). repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (arr_slice (ds_pending_buf X) 0 (ds_pending X)))).
    rewrite A10, Esl. reflexivity. }
  split; [exact Hfr|].
  rewrite Esl. apply crc32_upd_range. intros b Hb'. apply in_map_iff in Hb' as (x & <- & _).
  pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia.
Qed.

 

Definition gzx3p_pc (h : gz_header) : word :=
  if gzh_hcrc h =? 0 then ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) else ((waddr! AddrPS.f_crc32_z) : word).

Lemma gzx3p_blk : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 11 = zw G -> getr regs 10 = zw strm ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h -> 0 <= ds_pending X < 2 ^ 31 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x630)) : word) m s6p_rom) (mkst R (gzx3p_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R
    /\ (gzh_hcrc h = 0 -> DI m1 M (gzx3_st h X) /\ getr R 10 = zw strm)
    /\ (gzh_hcrc h <> 0 -> M = m /\ getr R 1 = ((waddr! (AddrPS.f_deflate + 0x648)) : word)
                         /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw PB /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG P11 P10 EG GC GA Hp Had.
  pose proof GC as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & _).
  pose proof GA as (AG & _).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia].
  clear Ct Ctm Cos Ce Cxl Cn Cc.
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32.
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 5%nat A15. apartF 1%nat 6%nat A16.
  unfold gzx3p_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    stA dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 36%nat)] 100%nat
      [true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    1: stB.
    stC dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 36%nat)] 100%nat
      [true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    stD1 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 36%nat)] 100%nat
      [true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    1: stE.
    stD2 dfCx1p [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 36%nat)] 100%nat
      [true] [RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: run_side.
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split.
    { intros _. split.
      - unfold gzx3_st. rewrite (proj2 (Z.eqb_eq _ _) H0). cbv [negb].
        eapply DI_st_gzindex; [| reflexivity]. eapply DI_st_status; [exact HDI | reflexivity].
      - (reg1 HR Hfr). }
    split; [intros Hc; exfalso; exact (Hc H0)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    pose proof (cell_low4 DPSImg.psegsS m (S + 40) (ds_pending X) C40 ltac:(lia) ltac:(lia)) as C40w.
    runwc [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat); (11, EVar 36%nat)] 100%nat
      [false] [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31)]
      [G; hc32; cs_adler (ds_strm X); PB; ds_pending X].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; exfalso; exact (H0 Hc)|].
    split; [intros _; split; [reflexivity|]; repeat (split; [(reg1 HR Hfr)|]); (reg1 HR Hfr)|].
    (fr_weak Hfr).
Qed.

 

Lemma gzx4p_blk : forall regs m1 m X v,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x648)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) M s6p_rom)
    /\ DI m1 M (set_gzindex (set_status (set_strm X (cset_adler (ds_strm X) v)) EXTRA_STATE) 0)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  runw [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split.
  { eapply DI_st_gzindex; [| reflexivity]. eapply DI_st_status; [| reflexivity].
    eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]. }
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

 

Lemma pb_put : forall s c,
  (forall i, 0 <= i < ds_pending s -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
  0 <= ds_pending s < arr_len (ds_pending_buf s) ->
  forall i, 0 <= i < ds_pending (put_byte s c) -> 0 <= arr_get (ds_pending_buf (put_byte s c)) i < 256.
Proof using .
  intros s c Hb Hr i Hi. rewrite DeflateSetters.pending_put_byte in Hi. rewrite DeflateSetters.pending_buf_put_byte.
  destruct (Z.eq_dec i (ds_pending s)) as [->|Ne].
  - rewrite arr_get_set_same by lia. pose proof (wrap8_range c). lia.
  - rewrite arr_get_set_other by lia. apply Hb. lia.
Qed.

Lemma pblen_put : forall s c, arr_len (ds_pending_buf (put_byte s c)) = arr_len (ds_pending_buf s).
Proof using . intros s c. rewrite DeflateSetters.pending_buf_put_byte. apply arr_len_set. Qed.

Lemma gzx_pb_bytes : forall h X, ds_pending X = 0 -> 12 <= arr_len (ds_pending_buf X) ->
  forall i, 0 <= i < ds_pending (gzx2_st h (gzx1_st h X)) ->
  0 <= arr_get (ds_pending_buf (gzx2_st h (gzx1_st h X))) i < 256.
Proof using .
  intros h X H0 HLn. unfold gzx2_st, gzx1_st. cbv zeta.
  destruct (gzh_extra h);
    repeat (apply pb_put;
            [| rewrite ?DeflateSetters.pending_put_byte, ?pblen_put, ?DeflateSetters.pending_set_strm,
                       ?DeflateSetters.pending_buf_set_strm; lia]);
    rewrite ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_buf_set_strm; intros i Hi; lia.
Qed.

 

Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

Lemma gzx_hdr_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS regs -> getr regs 13 = zw 57 ->
  ds_gzhead X = G -> gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 -> ds_pending X = 0 -> 12 <= PBL -> 0 < PB ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x334)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) M s6p_rom)
    /\ DI m1 M (gzx_st h X) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6x_1p.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r (1%bv :: c_clob) = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG P13 EG GC GA Hlv Hsg Hp0 Hpl UPB1.
  pose proof HDI as (HB0 & _). pose proof HB0 as (_ & _ & _ & _ & Epbl & _).
  destruct (gzx1p_blk regs m1 m X G E N C h HDI HRG P13 EG GC GA Hlv Hsg ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HRG3 & C11 & C10 & Hfr3).
  assert (EG1 : ds_gzhead (gzx1_st h X) = G)
    by (unfold gzx1_st; rewrite !DeflateSetters.gzhead_put_byte, DeflateSetters.gzhead_set_strm; exact EG).
  assert (Ex1 : Defl6w_4p.gz_xfl (gzx1_st h X) = Defl6w_4p.gz_xfl X)
    by (unfold Defl6w_4p.gz_xfl, gzx1_st; rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte,
          DeflateSetters.level_set_strm, DeflateSetters.strategy_set_strm; reflexivity).
  assert (Hp1 : ds_pending (gzx1_st h X) = ds_pending X + 8)
    by (unfold gzx1_st; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  rewrite <- Ex1 in C11.
  destruct (gzx2p_blk R3 m1 M3 (gzx1_st h X) G E N C h HDI3 HRG3 C11 EG1 GC GA ltac:(lia) ltac:(lia) ltac:(lia))
    as (R4 & M4 & Hms4 & HDI4 & HRG4 & D11 & Hfr4).
  assert (D10 : getr R4 10 = zw strm) by (rewrite (Hfr4 10%bv eq_refl); exact C10).
  assert (EG2 : ds_gzhead (gzx2_st h (gzx1_st h X)) = G)
    by (unfold gzx2_st; destruct (gzh_extra h); rewrite !DeflateSetters.gzhead_put_byte; exact EG1).
  assert (Hp2 : ds_pending (gzx2_st h (gzx1_st h X)) = ds_pending (gzx1_st h X) + match gzh_extra h with Some _ => 4 | None => 2 end)
    by (unfold gzx2_st; destruct (gzh_extra h); rewrite !DeflateSetters.pending_put_byte; lia).
  assert (Hpx : 10 <= ds_pending (gzx2_st h (gzx1_st h X)) <= 12) by (rewrite Hp2, Hp1; destruct (gzh_extra h); lia).
  assert (Had2 : cs_adler (ds_strm (gzx2_st h (gzx1_st h X))) = 0)
    by (unfold gzx2_st, gzx1_st; destruct (gzh_extra h); rewrite !DeflateSetters.strm_put_byte, DeflateSetters.strm_set_strm;
        reflexivity).
  destruct (gzx3p_blk R4 m1 M4 (gzx2_st h (gzx1_st h X)) G E N C h HDI4 HRG4 D11 D10 EG2 GC GA ltac:(lia)
              ltac:(rewrite Had2; lia))
    as (R5 & M5 & Hms5 & HRG5 & H5a & H5b & Hfr5).
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0].
  - replace (gzx3p_pc h) with ((waddr! (AddrPS.f_deflate + 0x6fc)) : word) in Hms5
      by (unfold gzx3p_pc; rewrite (proj2 (Z.eqb_eq _ _) H0); reflexivity).
    destruct (H5a H0) as (HDI5 & E10).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact E10|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - replace (gzx3p_pc h) with ((waddr! AddrPS.f_crc32_z) : word) in Hms5
      by (unfold gzx3p_pc; rewrite (proj2 (Z.eqb_neq _ _) H0); reflexivity).
    destruct (H5b H0) as (EM5 & E1 & E10 & E11 & E12). subst M5.
    destruct (call_crc_pbp R5 m1 M4 (gzx2_st h (gzx1_st h X)) _ HDI4 HRG5 E1 ltac:(apply ret_ok_even; reflexivity) UPB1
                E10 E11 E12 ltac:(lia) ltac:(rewrite Had2; lia)
                (gzx_pb_bytes h X Hp0 ltac:(lia)))
      as (R6 & M6 & Hms6 & HDI6 & HRG6 & F10 & Hfr6 & Hcr).
    destruct (gzx4p_blk R6 m1 M6 (gzx2_st h (gzx1_st h X)) _ HDI6 HRG6 F10 ltac:(lia))
      as (R7 & M7 & Hms7 & HDI7 & HRG7 & G10 & Hfr7).
    exists R7, M7.
    split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|];
            eapply msteps_trans; [exact Hms6 | exact Hms7]|].
    split.
    { eapply DI_eqst; [exact HDI7|]. unfold gzx_st, gzx3_st. rewrite (proj2 (Z.eqb_neq _ _) H0). cbv [negb].
      unfold crc_pending. rewrite Z.sub_0_r. reflexivity. }
    split; [exact HRG7|]. split; [exact G10|].
    intros r Hr. frx Hfr7. frx Hfr6. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
Qed.

End Walk.
End FXG.
