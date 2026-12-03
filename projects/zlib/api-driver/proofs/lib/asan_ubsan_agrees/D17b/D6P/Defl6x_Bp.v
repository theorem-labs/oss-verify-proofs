(*         (Part D, unit E, E15 W4,           ): the P twin of              on the dsl PLAIN image (D6P):
   Defl6p_E8M's block part (the block test onward: reach_bt / reach_bc64 / reach_call / reach_trailer) restated over
   the state Y at the block test, in place of X4g ds flush, with Defl6x_G.bsafe_f. [bsafe_of_dsafe6h] gives it at
   X4g ds flush. The proofs are Defl6p_E8M's text under the Y names (                       P). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1 RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p Defl6_3p Defl6_4p Defl6_5p Defl6_5bp Defl6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6p_calls TrAlign6p Defl6w_1p Defl6w_2p Defl6w_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6w_4p Defl6w_5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Hypothesis TALIGN : tr_align_run6p.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

(* [comment removed for export] *)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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

(* [comment removed for export] *)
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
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
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.

(* ===== Defl6p_E8M's names this file reuses ===== *)
Local Abbreviation REACH := (Defl6p_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8M.KEEP.
Local Abbreviation KEEP_via := Defl6p_E8M.KEEP_via.
Local Abbreviation reach_x30 := (Defl6p_E8M.reach_x30 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_xec := (Defl6p_E8M.reach_xec ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_xe8 := (Defl6p_E8M.reach_xe8 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation t2_st_pe := Defl6p_E8M.t2_st_pe.
Local Abbreviation trl_st_pe := Defl6p_E8M.trl_st_pe.
Local Abbreviation pend_pc_eq := Defl6p_E8M.pend_pc_eq.
Local Abbreviation fpa_pc_eq := Defl6p_E8M.fpa_pc_eq.
Local Abbreviation avail_pc_eq := Defl6p_E8M.avail_pc_eq.
Local Abbreviation avail_out_bst := Defl6p_E8M.avail_out_bst.
Local Abbreviation bd_st_eq := Defl6p_E8M.bd_st_eq.
Local Abbreviation lookahead_sh2 := Defl6p_E8M.lookahead_sh2.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* the stages, G7 and bsafe at this call's flush, PBL and block functions (Defl6x_G) *)
Local Abbreviation X5y := (X5f flush).
Local Abbreviation BSy := (BSf flush).
Local Abbreviation X6y := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f flush).
Local Abbreviation X6dy := (X6df flush).
Local Abbreviation X6fy := (X6ff flush).
Local Abbreviation X7y := (X7f flush).
Local Abbreviation X8y := (X8f flush).
Local Abbreviation G7y := (G7f flush).
Local Abbreviation bsafe := (bsafe_f SSAFE ds flush).

(* dsafe6h gives bsafe at X4g ds flush: the block part over Y covers Defl6p_E8M's own use of it *)
Lemma bsafe_of_dsafe6h : dsafe6h SSAFE ds flush -> G4h ds flush -> bsafe (X4g ds flush).
Proof.
  intros HS HG4.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  pose proof (proj1 (proj1 HG4)) as HG3.
  split; [exact Hf|]. split; [exact (Hai4 HG3)|]. split; [exact (Hlk4 HG3)|]. split; [exact (Hst4 HG3)|]. split; [exact (Hlv4 HG3)|].
  split; [exact (Hsg4 HG3)|]. split; [exact (Hblk HG4)|].
  intros HG7. exact (Htl (conj HG4 HG7)).
Qed.


Lemma reach_trailerY : forall Y regs0 R M0 M X,
  bsafe Y -> G7y Y ->
  DI M0 M X -> X = X7y Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xe4c)) : word) M M0 (live_tailg flush X).
Proof.
  intros Y regs0 R M0 M X HS HG7 HDI EX HRG HK P10 P11. subst X.
  destruct HS as (Hf & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hblk & Htl).
  destruct (Htl HG7) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr). clear Htl.
  set (X := X7y Y) in *.
  assert (EX8 : X8y Y = flush_pending (trl_stg X)) by reflexivity.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [destruct (Z.eq_dec flush 4) as [Ef|Ef]|].
  { (* E14: wrap 2 at FINISH: the gzip trailer (crc32, total_in), flush_pending, wrap := -2 *)
    destruct (Htr Ef ltac:(lia)) as (Hfp & Hw8 & Hp8 & Hti & H2). destruct (H2 W2) as (Hp78 & Hti64).
    assert (ET : trl_stg X = tb_post X) by (unfold trl_stg; rewrite W2; reflexivity).
    rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
    destruct (Defl6w_5p.t1_blk2p _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 Ef W2 Ha7 ltac:(lia) Hp7 Hp78)
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R1 M0 M1 (tb_post X) ((waddr! (AddrP.f_deflate + 0xfcc)) : word) HDI1 HRG1 A10 A1
                ltac:(apply ret_ok_even; reflexivity) Hfp) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B1 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    destruct (Defl6w_5p.t2_blk2p _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (flush_pending (tb_post X)) HDI2 HRG2 ltac:(rewrite Hw8; exact W2) Hp8)
      as (R3 & M3 & Hms3 & HDI3 & C2 & C12 & Hfr3).
    unfold live_tailg. rewrite (proj2 (Z.eqb_eq _ _) Ef). cbn [negb].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbv beta iota zeta. rewrite ET.
    exists R3, M3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    rewrite t2_st_pe in HDI3.
    split; [exact HDI3|]. split; [keep_via HK2 Hfr3|]. split; [| exact C2].
    rewrite C12. cbn [snd]. unfold Z_STREAM_END, Z_OK. reflexivity. }
  { (* E14: wrap 2 below FINISH: no trailer, +0xeb4 *)
    destruct (Defl6w_5p.t1_blknp _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 (or_introl W2) ltac:(intros E; exfalso; exact (Ef E)))
      as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold Defl6_6p.t1_pc in Hms1.
    replace (flush =? 4) with false in Hms1 |- * by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_xec regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  destruct (Z.eq_dec (ds_wrap X) (-2)) as [Wm2|Wm2].
  { (* E14: wrap -2 (the gzip trailer written): +0xfb0 at FINISH, else +0xeb4 *)
    destruct (Defl6w_5p.t1_blknp _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 (or_intror Wm2) ltac:(intros _; exact Wm2))
      as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold Defl6_6p.t1_pc in Hms1.
    destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb] in Hms1 |- *.
    - replace (ds_wrap X <=? 0) with true in Hms1 |- * by (symmetry; apply Z.leb_le; lia).
      pose proof (reach_xe8 regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    - pose proof (reach_xec regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  (* wraps -1 .. 1: D6S's trailer (E16 / E9d) *)
  assert (Hw7' : -1 <= ds_wrap X <= 1) by lia.
  assert (ET : trl_stg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.Defl6_6_free.trl_st X)
    by (unfold trl_stg; rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  destruct (t1_blkw _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 Hw7' Hp7 Hp74 Ha7) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  unfold live_tailg. rewrite ET. unfold t1_pc, t1_st in Hms1, HDI1.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef].
  - replace (flush =? 4) with true in Hms1, HDI1 by (symmetry; apply Z.eqb_eq; exact Ef). cbn [negb] in Hms1, HDI1 |- *.
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw].
    + replace (ds_wrap X <=? 0) with true in Hms1, HDI1 by (symmetry; apply Z.leb_le; exact Hw). cbn [negb] in Hms1, HDI1.
      pose proof (reach_xe8 regs0 R1 M0 M1 X HDI1 (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + replace (ds_wrap X <=? 0) with false in Hms1, HDI1 by (symmetry; apply Z.leb_gt; exact Hw). cbn [negb] in Hms1, HDI1.
      destruct (Htr Ef Hw) as (Hfp & Hw8 & Hp8 & Hti & _). rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
      destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R1 M0 M1 (trl_st X) ((waddr! (AddrP.f_deflate + 0xfcc)) : word) HDI1 HRG1 A10 (A1 Ef Hw)
                  ltac:(apply ret_ok_even; reflexivity) Hfp) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B1 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_6p.t2_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.Defl6_6_free.trl_st X)) HDI2 HRG2
                  ltac:(rewrite Hw8; lia) Hp8) as (R3 & M3 & Hms3 & HDI3 & C2 & C12 & Hfr3).
      exists R3, M3. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
      rewrite t2_st_pe in HDI3. rewrite ?trl_st_pe in HDI3.
      split; [exact HDI3|]. split; [keep_via HK2 Hfr3|]. split; [| exact C2].
      rewrite C12. cbn [snd]. unfold Z_STREAM_END, Z_OK. reflexivity.
  - replace (flush =? 4) with false in Hms1, HDI1 by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1, HDI1 |- *.
    pose proof (reach_xec regs0 R1 M0 M1 X HDI1 (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition BLKy (Y : deflate_state) : deflate_state * Z :=
  match BSy Y with
  | finish_done => live_tailg flush (X6y Y)
  | block_done => (if cs_avail_out (ds_strm (X6fy Y)) =? 0 then set_last_flush (X6fy Y) (-1) else X6fy Y, Z_OK)
  | _ => (if cs_avail_out (ds_strm (X6y Y)) =? 0 then set_last_flush (X6y Y) (-1) else X6y Y, Z_OK)
  end.

Lemma reach_callY : forall Y regs0 R M0 M X,
  bsafe Y ->
  DI M0 M X -> X = Y -> blocks_cond Y flush = true ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xcd4)) : word) M M0 (BLKy Y).
Proof.
  intros Y regs0 R M0 M X HS HDI EX Hbc HRG HK P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hf & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hblk & Htl).
  destruct (Hblk Hbc) as (HSF & Hao5 & Hbd).
  (* the dispatch at +0xd34, the block function deflate() picks, and the hop back to +0xda4 *)
  destruct (call_stratp _ _ _ _ _ _ _ _ _ HF STS FAS SLS HUS RLS R M0 M Y AST AFA ASL AHU ARL HDI HRG P11 Hlv4 Hsg4 HSF HR0)
    as (R2 & M2 & Hms2 & HDI2 & B10 & HRG2 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (fst (run_compress_func Y flush)) with (X5y Y) in HDI2.
  change (snd (run_compress_func Y flush)) with (BSy Y) in B10.
  unfold BLKy.
  assert (A6 : forall bs, cs_avail_out (ds_strm (bst_st (X5y Y) bs)) = cs_avail_out (ds_strm (X5y Y))) by (intros bs; apply avail_out_bst).
  destruct (BSy Y) eqn:EBS.
  - (* [comment removed for export] *)
    destruct (bst_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) need_more HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5y Y) need_more) with (X6y Y) in HDI3 by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f; rewrite EBS; reflexivity).
    unfold bst_pc in Hms3. replace (cs_avail_out (ds_strm (X6y Y))) with (cs_avail_out (ds_strm (X5y Y))) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f; rewrite EBS; symmetry; apply A6).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X5y Y))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X5y Y)) =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact Hz).
      pose proof (reach_x30 regs0 R3 M0 M3 (X6y Y) HDI3 HRG3 HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
    + replace (cs_avail_out (ds_strm (X5y Y)) =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact Hz).
      pose proof (reach_xec regs0 R3 M0 M3 (X6y Y) HDI3 (proj1 (proj2 HRG3)) HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
  - (* block_done: the marker deflate_blocks writes for this flush, flush_pending (+0xe94), then +0xe9c *)
    destruct (Hbd eq_refl) as ((Hf0 & Hf4) & Hta & Htsb & Hfp6 & Hao6 & H3).
    pose proof Hf as Hfl.
    assert (PRE : exists R8 M8,
      msteps DPImg.psegs (mkst R ((waddr! (AddrP.f_deflate + 0xcd4)) : word) M s6p_rom) (mkst R8 ((waddr! (AddrP.f_deflate + 0xe3c)) : word) M8 s6p_rom)
      /\ DI M0 M8 (X6fy Y) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R8 /\ KEEP regs0 R8).
    { destruct (Z.eq_dec flush 1) as [F1|F1]; [|destruct (Z.eq_dec flush 5) as [F5|F5]; [|destruct (Z.eq_dec flush 3) as [F3|F3]]].
      - (* PARTIAL: _tr_align *)
        destruct (Hta F1) as (HBI5 & Hroom5).
        destruct (Defl6p_E8.bd1_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) HDI2 HRG2 B10 F1) as (R3 & Hms3 & HRG3 & C10 & C1 & Hfr3).
        assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
        destruct (Defl6p_E8.call_ta _ _ _ _ _ _ _ _ _ HF TALIGN R3 M0 M2 (X5y Y) ((waddr! (AddrP.f_deflate + 0xd8c)) : word) HDI2
                    ltac:(apply ret_ok_even; reflexivity) HBI5 Hroom5 C10 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q20). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        destruct (Defl6p_E8.bd1b_blk _ _ _ _ _ _ _ _ _ HF R4 M4 HRG4) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
        assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
        assert (EXd : tr_align (X5y Y) = X6dy Y) by (unfold X6df, bd_stg; rewrite F1; reflexivity).
        rewrite EXd in HDI4.
        destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R5 M0 M4 (X6dy Y) ((waddr! (AddrP.f_deflate + 0xe3c)) : word) HDI4 HRG5 D10 D1
                    ltac:(apply ret_ok_even; reflexivity) Hfp6) as (R8 & M8 & Hms8 & HDI8 & HRG8 & F1' & Hfr8).
        change (flush_pending (X6dy Y)) with (X6fy Y) in HDI8.
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                               eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5 | exact Hms8]|].
        split; [exact HDI8|]. split; [exact HRG8 | keep_via HK5 Hfr8].
      - (* BLOCK: no marker *)
        destruct (Defl6p_E8.bd5_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) HDI2 HRG2 B10 F5) as (R3 & Hms3 & HRG3 & C10 & C1 & Hfr3).
        assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
        assert (EXd : X5y Y = X6dy Y) by (unfold X6df, bd_stg; rewrite F5; reflexivity).
        rewrite EXd in HDI2.
        destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R3 M0 M2 (X6dy Y) ((waddr! (AddrP.f_deflate + 0xe3c)) : word) HDI2 HRG3 C10 C1
                    ltac:(apply ret_ok_even; reflexivity) Hfp6) as (R8 & M8 & Hms8 & HDI8 & HRG8 & F1' & Hfr8).
        change (flush_pending (X6dy Y)) with (X6fy Y) in HDI8.
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms8]|].
        split; [exact HDI8|]. split; [exact HRG8 | keep_via HK3 Hfr8].
      - (* FULL: the stored marker and CLEAR_HASH (         's walk) *)
        destruct (Htsb F1 F5) as (HBI5 & Hroom5). pose proof (H3 F3) as Hlk5.
        pose proof HDI2 as (_ & _ & (_ & Ehs5 & _)).
        destruct (bd_a _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) HDI2 HRG2 B10 F3) as (R3 & Hms3 & HRG3 & C10 & C11 & C12 & C13 & C2 & C1 & Hfr3).
        assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
        destruct (call_tsb _ _ _ _ _ _ _ _ _ HF MEMCPY TSB R3 M0 M2 (X5y Y) ((waddr! (AddrP.f_deflate + 0xde4)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                    HBI5 Hroom5 C10 C11 C12 C13 C2 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q20). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        set (X5' := tr_stored_block (X5y Y) None 0 0) in *.
        destruct (bd_bgp _ _ _ _ _ _ _ _ _ HF R4 M0 M4 X5' HDI4 HRG4 F3) as (R5 & M5 & Hms5 & HDI5 & HRG5 & D10 & D11 & D12 & D2 & D18 & D1 & Hfr5).
        assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
        destruct (call_msgp _ _ _ _ _ _ _ _ _ HF MEMSET R5 M0 M5 _ HDI5 D10 D11 D12 D1) as (R6p & M6 & Hms6 & HDI6 & Hcl6 & Hfr6).
        assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
        assert (HRG6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R6p).
        { destruct HRG5 as (Q8 & Q2 & Q9 & Q20). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS. rewrite !Hfr6 by reflexivity. repeat split; assumption. }
        set (Xc := set_head (set_head X5' (arr_set (ds_head X5') (hs - 1) 0)) (arr_fill (ds_head (set_head X5' (arr_set (ds_head X5') (hs - 1) 0))) 0 (hs - 1) 0)) in *.
        assert (Hlkc : 0 <= ds_lookahead Xc < 2 ^ 31).
        { subst Xc X5'. rewrite lookahead_sh2, Defl6_5bp.tsb0_lookahead. exact Hlk5. }
        destruct (bd_c _ _ _ _ _ _ _ _ _ HF R6p M0 M6 Xc HDI6 HRG6 ltac:(rewrite (Hfr6 18%bv eq_refl); exact D18) Hlkc) as (R7 & M7 & Hms7 & HDI7 & HRG7 & E10 & E1 & Hfr7).
        assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
        assert (EXd : Defl6_5bp.bd_reset (set_slid Xc 0) = X6dy Y).
        { unfold X6df, bd_stg. rewrite (proj2 (Z.eqb_neq flush 1) F1), (proj2 (Z.eqb_neq flush 5) F5), (proj2 (Z.eqb_eq flush 3) F3).
          subst Xc X5'. symmetry. apply bd_st_eq. rewrite Defl6_5bp.tsb0_hash_size. congruence. }
        rewrite EXd in HDI7.
        destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R7 M0 M7 (X6dy Y) ((waddr! (AddrP.f_deflate + 0xe3c)) : word) HDI7 HRG7 E10 E1
                    ltac:(apply ret_ok_even; reflexivity) Hfp6) as (R8 & M8 & Hms8 & HDI8 & HRG8 & F1' & Hfr8).
        change (flush_pending (X6dy Y)) with (X6fy Y) in HDI8.
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|];
                               eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|]; eapply msteps_trans; [exact Hms7 | exact Hms8]|].
        split; [exact HDI8|]. split; [exact HRG8 | keep_via HK7 Hfr8].
      - (* SYNC (any other flush but NO / FINISH): the stored marker alone *)
        assert (F2 : flush = 2) by lia.
        destruct (Htsb F1 F5) as (HBI5 & Hroom5).
        destruct (Defl6p_E8.bd2_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) HDI2 HRG2 B10 F2) as (R3 & Hms3 & HRG3 & C10 & C11 & C12 & C13 & C2 & C1 & Hfr3).
        assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
        destruct (call_tsb _ _ _ _ _ _ _ _ _ HF MEMCPY TSB R3 M0 M2 (X5y Y) ((waddr! (AddrP.f_deflate + 0xde4)) : word) HDI2 ltac:(apply ret_ok_even; reflexivity)
                    HBI5 Hroom5 C10 C11 C12 C13 C2 C1) as (R4 & M4 & Hms4 & HDI4 & Hcl4 & Hfr4).
        assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
        assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R4).
        { destruct HRG3 as (Q8 & Q2 & Q9 & Q20). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
        destruct (Defl6p_E8.bd2b_blk _ _ _ _ _ _ _ _ _ HF R4 M4 HRG4 F2) as (R5 & Hms5 & HRG5 & D10 & D1 & Hfr5).
        assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
        assert (EXd : tr_stored_block (X5y Y) None 0 0 = X6dy Y) by (unfold X6df, bd_stg; rewrite F2; reflexivity).
        rewrite EXd in HDI4.
        destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R5 M0 M4 (X6dy Y) ((waddr! (AddrP.f_deflate + 0xe3c)) : word) HDI4 HRG5 D10 D1
                    ltac:(apply ret_ok_even; reflexivity) Hfp6) as (R8 & M8 & Hms8 & HDI8 & HRG8 & F1' & Hfr8).
        change (flush_pending (X6dy Y)) with (X6fy Y) in HDI8.
        exists R8, M8. split; [eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                               eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5 | exact Hms8]|].
        split; [exact HDI8|]. split; [exact HRG8 | keep_via HK5 Hfr8]. }
    destruct PRE as (R8 & M8 & Hms18 & HDI8 & HRG8 & HK8).
    destruct (Z.eq_dec (cs_avail_out (ds_strm (X6fy Y))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X6fy Y)) =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hz). cbv iota.
      destruct (bd_d0 _ _ _ _ _ _ _ _ _ HF R8 M0 M8 (X6fy Y) HDI8 HRG8 Hz) as (R9 & Hms9 & HRG9 & G10 & G11 & G12 & G2 & Hfr9).
      assert (HK9 : KEEP regs0 R9) by keep_via HK8 Hfr9.
      destruct (x34_blk _ _ _ _ _ _ _ _ _ HF R9 M0 M8 (X6fy Y) HDI8 HRG9 G12) as (R10 & M10 & Hms10 & HDI10 & H2 & H12 & Hfr10).
      exists R10, M10. split; [eapply msteps_trans; [exact Hms18 | eapply msteps_trans; [exact Hms9 | exact Hms10]]|].
      split; [exact HDI10|]. split; [keep_via HK9 Hfr10|]. split; [exact H12 | exact H2].
    + replace (cs_avail_out (ds_strm (X6fy Y)) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hz). cbv iota.
      destruct (bd_d1 _ _ _ _ _ _ _ _ _ HF R8 M0 M8 (X6fy Y) HDI8 HRG8 Hao6 Hz) as (R9 & Hms9 & HRG9 & G10 & G11 & G12 & G2 & Hfr9).
      assert (HK9 : KEEP regs0 R9) by keep_via HK8 Hfr9.
      destruct (Defl6p_E8.bd_e8 _ _ _ _ _ _ _ _ _ HF R9 M8 G2 G11 Hfl Hf4) as (R10 & Hms10 & H2 & Hfr10).
      assert (HK10 : KEEP regs0 R10) by keep_via HK9 Hfr10.
      pose proof (reach_xec regs0 R10 M0 M8 (X6fy Y) HDI8 H2 HK10).
      pose proof (msteps_trans _ _ _ _ Hms18 (msteps_trans _ _ _ _ Hms9 Hms10)) as Hms1_10. reach_step Hms1_10.
  - (* [comment removed for export] *)
    destruct (bst_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) finish_started HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5y Y) finish_started) with (X6y Y) in HDI3 by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f; rewrite EBS; reflexivity).
    unfold bst_pc in Hms3. replace (cs_avail_out (ds_strm (X6y Y))) with (cs_avail_out (ds_strm (X5y Y))) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f; rewrite EBS; symmetry; apply A6).
    destruct (Z.eqb_spec (cs_avail_out (ds_strm (X5y Y))) 0) as [Hz|Hz].
    + replace (cs_avail_out (ds_strm (X5y Y)) =? 0) with true in Hms3 by (symmetry; apply Z.eqb_eq; exact Hz).
      pose proof (reach_x30 regs0 R3 M0 M3 (X6y Y) HDI3 HRG3 HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
    + replace (cs_avail_out (ds_strm (X5y Y)) =? 0) with false in Hms3 by (symmetry; apply Z.eqb_neq; exact Hz).
      pose proof (reach_xec regs0 R3 M0 M3 (X6y Y) HDI3 (proj1 (proj2 HRG3)) HK3). pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
  - (* [comment removed for export] *)
    destruct (bst_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (X5y Y) finish_done HDI2 HRG2 B10 ltac:(discriminate) Hao5) as (R3 & M3 & Hms3 & HDI3 & HRG3 & Bfd & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    replace (bst_st (X5y Y) finish_done) with (X6y Y) in HDI3 by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U.Defl6x_G.X6f; rewrite EBS; reflexivity).
    unfold bst_pc in Hms3.
    destruct (Bfd eq_refl) as (C11 & C10).
    assert (E7 : X6y Y = X7y Y) by (unfold X7f; rewrite Hbc; cbv beta iota; reflexivity).
    pose proof (reach_trailerY Y regs0 R3 M0 M3 (X6y Y) HS0 (or_intror (conj Hbc EBS)) HDI3 E7 HRG3 HK3 C10 C11).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms123; reach_step Hms123.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition AFTER4y (Y : deflate_state) : deflate_state * Z :=
  if blocks_cond Y flush then BLKy Y
  else if flush =? 0 then (Y, Z_OK) else live_tailg flush Y.

Lemma reach_bc64Y : forall Y regs0 R M0 M X,
  bsafe Y ->
  DI M0 M X -> X = Y -> cs_avail_in (ds_strm Y) = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xccc)) : word) M M0 (AFTER4y Y).
Proof.
  intros Y regs0 R M0 M X HS HDI EX Hai0 HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hf & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hblk & Htl).
  destruct (bc64_blk _ _ _ _ _ _ _ _ _ HF R M0 M Y HDI HRG P10 P11 Hlk4 Hst4) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  unfold AFTER4y. rewrite (blocks_cond_eq flush Y), Hai0. cbn [Z.eqb negb orb].
  unfold bc64_pc in Hms1.
  destruct (bc64_cond flush Y) eqn:Ebc.
  - pose proof (reach_callY Y regs0 R1 M0 M Y HS0 HDI eq_refl ltac:(rewrite blocks_cond_eq, Hai0; exact Ebc) HRG1 HK1 A11 HR0).
    reach_step Hms1.
  - destruct (Z.eqb_spec flush 0) as [Ef|Ef].
    + pose proof (reach_xec regs0 R1 M0 M Y HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + assert (E7 : Y = X7y Y) by (unfold X7f; rewrite blocks_cond_eq, Hai0, Ebc; cbn [Z.eqb negb orb]; reflexivity).
      assert (Hbcf : blocks_cond Y flush = false) by (rewrite blocks_cond_eq, Hai0, Ebc; reflexivity).
      pose proof (reach_trailerY Y regs0 R1 M0 M Y HS0 (or_introl (conj Hbcf Ef)) HDI E7 HRG1 HK1 A10 A11). reach_step Hms1.
Qed.

Lemma reach_btY : forall Y regs0 R M0 M X,
  bsafe Y ->
  DI M0 M X -> X = Y ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Bp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xcc4)) : word) M M0 (AFTER4y Y).
Proof.
  intros Y regs0 R M0 M X HS HDI EX HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hf & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hblk & Htl).
  destruct (bc_blk _ _ _ _ _ _ _ _ _ HF R M0 M Y HDI HRG P10 Hai4) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P11 in A11.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm Y)) 0) as [Hz|Hz].
  - pose proof (reach_bc64Y Y regs0 R1 M0 M Y HS0 HDI eq_refl Hz HRG1 HK1 A10 A11 HR0). reach_step Hms1.
  - assert (Hbc : blocks_cond Y flush = true) by (rewrite blocks_cond_eq; rewrite (proj2 (Z.eqb_neq _ _) Hz); reflexivity).
    unfold AFTER4y. rewrite Hbc.
    pose proof (reach_callY Y regs0 R1 M0 M Y HS0 HDI eq_refl Hbc HRG1 HK1 A11 HR0). reach_step Hms1.
Qed.

End Walk.
End FXG.
