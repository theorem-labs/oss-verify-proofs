(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflEarly6pE to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflateEnd1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1pE DeflSlow6_2pE DeflSlow6_4pE DeflSlow6_6pE DeflKit6pE Defl6ApipE Defl6_1pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Defl6p_E8E Defl6p_E8ME Defl6x_1pE Defl6xApipE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition dstat_any (st : Z) : Prop :=
  st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.



Definition dearly (ds : deflate_state) (f : Z) : Prop :=
  dstat_any (ds_status ds)
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 /\ cs_next_in (ds_strm ds) = 0 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ (   Z_BLOCK < f < 2 ^ 31                                                        
      \/ (0 <= f <= Z_BLOCK /\ ds_status ds = FINISH_STATE /\ f <> Z_FINISH)        
      \/ (0 <= f <= Z_BLOCK /\ (ds_status ds <> FINISH_STATE \/ f = Z_FINISH)
          /\ cs_avail_out (ds_strm ds) = 0)).                                        

Definition SAFEE (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := DWF ds /\ dearly ds f.

 
Definition deflate_run6pge (ROM : (word -> option byte) -> Prop) (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
    ZRH6pE DEFL_K6p mem S sp p zp ds -> rom_clear mem AddrPS.img_lo AddrPS.a___init_ssp_1 -> DPTRS S p (zin0 zp) ->
    0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrPS.d_lit_zerr_stream_error ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrPS.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6p mem S p zp ds -> ROM mem ->
    (ds_gzhead ds <> 0 -> Defl6x_1pE.gzx_cells mem (ds_gzhead ds) E N C gzh
                          /\ Defl6xApipE.gzx_apart6p S p zp ds sp (ds_gzhead ds) E N C gzh
                          /\ 0 < p_pending_buf p) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPSImg.psegsS (mkst regs (zw A6P_DEFLATE) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
      /\ rod6p m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ getr R 1 = ra.

 
Lemma early_core_g : forall gzh ds f, dearly ds f ->
  deflate_core_g gzh ds f =
    if Z_BLOCK <? f then (ds, Z_STREAM_ERROR)
    else if (ds_status ds =? FINISH_STATE) && negb (f =? Z_FINISH) then err_return ds Z_STREAM_ERROR
    else err_return ds Z_BUF_ERROR.
Proof using .
  intros gzh ds f (Hst & _ & _ & _ & Hc). unfold deflate_core_g.
  replace (deflateStateCheck ds) with false
    by (unfold deflateStateCheck; destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity).
  cbn [orb].
  destruct (Z.ltb_spec Z_BLOCK f) as [Hlt|Hge]; [reflexivity|].
  destruct (Z.ltb_spec f 0) as [Hn|Hn]; [exfalso; destruct Hc as [Ha|[Hb|Hc]]; unfold Z_BLOCK in *; lia|].
  cbn [orb]. destruct ((ds_status ds =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:EB; [reflexivity|].
  destruct Hc as [Ha|[(_ & Es & Ef)|(_ & _ & Eo)]]; [unfold Z_BLOCK in *; lia| |].
  - exfalso. rewrite Es, Z.eqb_refl in EB. cbn [andb] in EB. apply Bool.negb_false_iff, Z.eqb_eq in EB. exact (Ef EB).
  - rewrite Eo. reflexivity.
Qed.
End FXG.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Lemma errmsg4_cell : forall m, rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1 -> cell DPSImg.psegsS m (0 + (AddrPS.d_z_errmsg + 32)) 8 AddrPS.d_lit_zerr_stream_error.
Proof using .
  intros m HR. unfold cell.
  rewrite (rdn_ext DPSImg.psegsS 8 m (fun _ => None) (zw (0 + (AddrPS.d_z_errmsg + 32)))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

 
Definition dVBe : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 31); (35%nat, 2 ^ 63)].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (f0 : Z) (ra : word) (sp : Z).
Variable flush : Z.    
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
Hypothesis HF : DFH ROM mem S p zp ds f0 ra sp.
Let HH : DKH ROM mem S p zp ds f0 ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p (zin0 zp) := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6pE.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPSImg.psegsS AddrPS.d_static_l_desc AddrPS.d_static_d_desc AddrPS.d_static_bl_desc (DeflKit6pE.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6pE.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6pE.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1pE.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1pE.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p (zin0 zp) ds := ZRH6pE_L _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HIN64 : 0 <= zp_in zp < 2 ^ 64 := ZRH6pE_IN _ _ _ _ _ _ _ (dsh_L _ _ _ _ _ _ _ _ _ _ _ HH).

Local Abbreviation dVB := dVBe.
Local Abbreviation FRM_keep := (Defl6_1pE.FRM_keep ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation mask_cell := Defl6_1pE.mask_cell.
Local Abbreviation epi_blk := (Defl6_1pE.epi_blk ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation DI_st_msg := (Defl6p_E8E.DI_st_msg ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation got_errmsg_cell := Defl6p_E8E.got_errmsg_cell.
Local Abbreviation errmsg7_cell := Defl6p_E8E.errmsg7_cell.
Local Abbreviation DI_fin := (Defl6p_E8ME.DI_fin ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8ME.KEEP.
Local Abbreviation reg_frame_fin := Defl6p_E8ME.reg_frame_fin.

 
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.Defl6_1pE.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  cbn [zin0 zp_in zp_zalloc zp_zfree] in Pin, Pza, Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd zin0 zp_in zp_out] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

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
          | H1 : DeflKit6pE.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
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
      | H1 : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
Local Ltac the_DI := lazymatch goal with H : DeflKit6pE.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

 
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
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P.DeflKit6pE.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.



 

 
Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

 

 
Local Ltac pro_m st :=
  run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
    [false; false; false; false; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].

Local Ltac symex_cbn_inF H :=
  cbv beta iota delta [sc_denot br_ok flat_ok dj_ok sok_ok r_s r_lo r_hi] in H;
  cbn [r_s r_lo r_hi e_s e_k e_w e_v
       ed vv vf1 vf2 mkE reg_of_nat F0 F0'
       Nat.ltb Nat.leb Nat.sub nth app
       mem_denot msize_bytes] in H;
  rewrite ?Z.add_0_r in H.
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
              symex_cbn_inF Hms; symex_pc_lit_in Hms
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
Local Ltac ob_fb_a :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_pre :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]).
Local Ltac ob_sc_a :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac run_genO pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_open DPSImg.psegsS dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end.
Local Ltac sto0 W :=
  ob_sok_pre; apply symex_store_ok;
  [lia | lia | lia | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; apply W; clear - Hx; lia].
Local Ltac ob_sok_b :=
  ob_sok_pre; symex_auto.
Local Ltac sc_rd := symex_cbn; symex_read_auto.
Local Ltac sc_ar := symex_cbn; (lazymatch goal with |- ?G => symex_arith_prop G end); lia.
Local Ltac pro_mO st :=
  run_genO [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
    [false; false; false; false; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
Lemma pro_e_a : forall regs,
  (ds_status ds = 42 \/ ds_status ds = 57) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrPS.img_lo AddrPS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|E]; rewrite E in *.
  - run_genO [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
      [false; false; false; false; false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 42)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_mO 57.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_e_b : forall regs,
  (ds_status ds = 69 \/ ds_status ds = 73) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrPS.img_lo AddrPS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|E]; rewrite E in *.
  - pro_mO 69.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_mO 73.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_e_c : forall regs,
  (ds_status ds = 91 \/ ds_status ds = 103) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrPS.img_lo AddrPS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|E]; rewrite E in *.
  - pro_mO 91.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - pro_mO 103.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_e_d : forall regs,
  (ds_status ds = 113 \/ ds_status ds = 666) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrPS.img_lo AddrPS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|E]; rewrite E in *.
  - pro_mO 113.
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
  - run_genO [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
      [false; false; false; false; false; true; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 666)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    5: (ob_sok_a; [> ob_sok_b | ob_sok_b | ob_sok_b | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF | sto0 MF ]).
    4: ob_fb_a.
    3: ob_vb.
    2: ob_pins.
    1: (ob_sc_a; [> sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_ar | sc_rd | sc_ar | sc_rd | sc_ar | sc_ar ]).
    clear A01 A06.
    di_top HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end).
    ex2.
    split; [exact Hms|].
    split; [the_DI|].
    split; [unfold FRM; repeat split; frame_cells|].
    split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes; [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|].
    repeat (split; [reg1 HR Hfr|]).
    try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.
Qed.

Lemma pro_e : forall regs,
  dstat_any (ds_status ds) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrPS.img_lo AddrPS.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst. destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]].
  - exact (pro_e_a regs (or_introl E)).
  - exact (pro_e_a regs (or_intror E)).
  - exact (pro_e_b regs (or_introl E)).
  - exact (pro_e_b regs (or_intror E)).
  - exact (pro_e_c regs (or_introl E)).
  - exact (pro_e_c regs (or_intror E)).
  - exact (pro_e_d regs (or_introl E)).
  - exact (pro_e_d regs (or_intror E)).
Qed.

 
Lemma ea_blk : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 5 < flush < 2 ^ 31 ->
  exists R,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0xda4)) : word) m s6p_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [14]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m P2 P11 Hf. open_min.
  run_gen [(2, EVar 33%nat); (11, EVar 34%nat)] 6%nat [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

 
Lemma eb_blk : forall regs m1 m,
  DI m1 m ds -> rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> flush <> 4 -> ds_status ds = 666 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  (cs_avail_in (ds_strm ds) <> 0 -> 0 < INP) ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrPS.d_lit_zerr_stream_error ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_STREAM_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [9; 10; 11; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HL HP HIN64.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hs Hai Hni Hil HIN0 HMSG. open_di HDI.
  assert (HI63 : INP < 2 ^ 64) by exact (proj2 HIN64).
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg4_cell m HR0) as CE.
  let a' := eval vm_compute in (AddrPS.d_z_errmsg + 32) in
  change (cell DPSImg.psegsS m (0 + a') 8 AddrPS.d_lit_zerr_stream_error) in CE.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO. cbn [zin0 zp_out] in HO.
  rewrite Hs in P13.
  Local Ltac eb_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msg _ M0 ds (MSG_ERR Z_STREAM_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz].
  - rewrite Hz in C8.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, ELit 666)] 40%nat
      [false; false; true; false; false]
      [RVal (EVar 36); RVal (ELit 0); RVal (ELit AddrPS.d_z_errmsg); RVal (ELit AddrPS.d_lit_zerr_stream_error)]
      [(36%nat, 2 ^ 64)] [OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    eb_fin HDI HR Hfr Hms HMSG.
  - pose proof (HIN0 Hnz) as HI0.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, ELit 666)] 40%nat
      [false; false; false; false; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit AddrPS.d_z_errmsg); RVal (ELit AddrPS.d_lit_zerr_stream_error)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64)]
      [OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    eb_fin HDI HR Hfr Hms HMSG.
Qed.

 
Lemma ec_blk : forall regs m1 m,
  DI m1 m ds -> rom_clear m AddrPS.img_lo AddrPS.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status ds <> 666) -> 0 <= ds_status ds < 2 ^ 31 ->
  cs_avail_out (ds_strm ds) = 0 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  (cs_avail_in (ds_strm ds) <> 0 -> 0 < INP) ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrPS.d_lit_zerr_buffer_error ->
  exists R M,
    msteps DPSImg.psegsS (mkst regs ((waddr! (AddrPS.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrPS.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_BUF_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HL HP HIN64.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hst Hao0 Hai Hni Hil HIN0 HMSG. open_di HDI.
  assert (HI63 : INP < 2 ^ 64) by exact (proj2 HIN64).
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  zs_cell Zs (@zsl_avail_out) C32. rewrite Hao0 in C32.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg7_cell m HR0) as CE.
  let a' := eval vm_compute in (AddrPS.d_z_errmsg + 56) in
  change (cell DPSImg.psegsS m (0 + a') 8 AddrPS.d_lit_zerr_buffer_error) in CE.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO. cbn [zin0 zp_out] in HO.
  Local Ltac ec_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msg _ M0 ds (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz];
    [rewrite Hz in C8 | pose proof (HIN0 Hnz) as HI0];
    (destruct (Z.eq_dec flush 4) as [Ef|Ef]; [| pose proof (Hf4 Ef) as Hs6]).
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrPS.d_z_errmsg); RVal (ELit AddrPS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; false; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrPS.d_z_errmsg); RVal (ELit AddrPS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; false; false; true; true]
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0); RVal (ELit AddrPS.d_z_errmsg);
       RVal (ELit AddrPS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64)]
      [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; false; false; false; true; true]
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0); RVal (ELit AddrPS.d_z_errmsg);
       RVal (ELit AddrPS.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 64)]
      [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    ec_fin HDI HR Hfr Hms HMSG.
Qed.

 
Theorem early_run : forall regs (gzh : gz_header),
  dearly ds flush ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrPS.d_lit_zerr_stream_error ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrPS.d_lit_zerr_buffer_error ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6p m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof using HL HP.
  intros regs gzh HE HMS HMB P10 P11 P2 P1.
  rewrite (early_core_g gzh ds flush HE).
  pose proof HE as (Hst & Hai & Hni & Hil & Hc).
  assert (Hfl : 0 <= flush < 2 ^ 31) by (destruct Hc as [Ha|[Hb|Hc]]; unfold Z_BLOCK in *; lia).
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31)
    by (destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; lia).
  assert (HIN0 : cs_avail_in (ds_strm ds) <> 0 -> 0 < INP)
    by (intros Hnz; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [H|H]; [exact H | exfalso; exact (Hnz H)]).
  destruct (pro_e regs Hst Hfl P10 P11 P2 P1)
    as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold KEEP; repeat split; apply Hfr1; reflexivity).
   
  assert (BLK : forall (X : deflate_state) (rc : Z),
             (exists R2 M2, msteps DPSImg.psegsS (mkst R1 ((waddr! (AddrPS.f_deflate + 0x70)) : word) M1 s6p_rom)
                                   (mkst R2 ((waddr! (AddrPS.f_deflate + 0xda4)) : word) M2 s6p_rom)
                            /\ DI M1 M2 X /\ KEEP regs R2 /\ getr R2 12 = zw rc /\ getr R2 2 = zw SP) ->
             exists R m',
               msteps DPSImg.psegsS (mkst regs ((waddr! AddrPS.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
               /\ ZR6p m' S p zp X /\ getr R 10 = zw rc /\ getr R 2 = zw sp
               /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
               /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m'
               /\ rod6p m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds X /\ getr R 1 = ra).
  { intros X rc (R2 & M2 & Hms2 & HDI2 & HK2 & B12 & B2).
    destruct (epi_blk R2 regs M1 M2 X HDI2 (FRM_keep M1 M2 X regs HDI2 HFRM) P1 B2)
      as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
    destruct (DI_fin M1 M2 X HDI2 Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
    split; [apply (reg_frame_fin R9 R2 regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK2]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
    split; [exact Hk | rewrite Hrest by reflexivity; exact P1]. }
  destruct Hc as [Ha|[(Hb0 & Hbs & Hbf)|(Hc0 & Hcs & Hco)]].
  -  
    replace (Z_BLOCK <? flush) with true by (symmetry; apply Z.ltb_lt; exact (proj1 Ha)). cbn [fst snd].
    apply BLK.
    destruct (ea_blk R1 M1 A2 A11 ltac:(unfold Z_BLOCK in Ha; lia)) as (R2 & Hms2 & B2 & B12 & Hfr2).
    exists R2, M1. split; [exact Hms2|]. split; [exact HDI1|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  -  
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hb0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with true
      by (rewrite Hbs, Z.eqb_refl; cbn [andb]; symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact Hbf).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (eb_blk R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hb0; lia)
                ltac:(unfold Z_FINISH in Hbf; exact Hbf) ltac:(unfold FINISH_STATE in Hbs; exact Hbs) Hai Hni Hil HIN0 HMS)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  -  
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hc0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with false
      by (destruct Hcs as [Hn|Hn];
          [ rewrite (proj2 (Z.eqb_neq _ _) Hn); reflexivity
          | rewrite Hn; cbn [negb]; destruct (ds_status ds =? FINISH_STATE); reflexivity ]).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (ec_blk R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hc0; lia)
                ltac:(intros Hn4; destruct Hcs as [Hn|Hn]; [unfold FINISH_STATE in Hn; exact Hn | unfold Z_FINISH in Hn; exfalso; exact (Hn4 Hn)])
                Hst31 Hco Hai Hni Hil HIN0 HMB)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [exact B12 | exact B2].
Qed.
End Walk.

 
Theorem deflate_run6pge_early : forall ROM, rom_local6p ROM -> deflate_run6pge ROM SAFEE.
Proof.
  intros ROM HRL. unfold deflate_run6pge.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI HMS HMB Hret HZR HROM _ [HWF HE] P10 P11 P2 P1.
  assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
  assert (Hf0 : 0 <= 0 <= 5) by lia.
  destruct (early_run ROM mem S p zp ds 0 ra sp flush
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hf0; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              regs gzh HE HMS HMB P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6P_DEFLATE. replace (zw AddrPS.f_deflate) with ((waddr! AddrPS.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

Theorem deflate_run6pge_P6 : deflate_run6pge ROM6p SAFEE.
Proof. exact (deflate_run6pge_early ROM6p rom_local6p_ok). Qed.
End FXG.
