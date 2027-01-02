(*         (Part D, unit E, E15 W4,           ): the P twin of              on the dsl PLAIN image (D6P): deflate()
   with a gzip header in progress (status 57 with a non-NULL gzhead, or EXTRA / NAME / COMMENT / HCRC), against
   DeflateGz.deflate_core_g split by Defl6x_G.core_livex, under Defl6x_G.dsafe6x.
   - [reach_frontxp]: Defl6p_E8M.reach_front's text, ending in the header part [HCH] (a Section hypothesis);
   - [deflate_runxp]: Defl6p_E8M.deflate_run's text (prologue Defl6w_4p.pro_a57p / Defl6x_0p.pro_axp).
   The proofs are Defl6p_E8M's text under these names (                      ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M Defl6x_0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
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
Local Abbreviation fpa_pc_eq := Defl6p_E8M.fpa_pc_eq.
Local Abbreviation avail_pc_eq := Defl6p_E8M.avail_pc_eq.
Local Abbreviation fp_tail_avail := Defl6p_E8M.fp_tail_avail.
Local Abbreviation DI_fin := (Defl6p_E8M.DI_fin ROM mem S p zp ds sp).
Local Abbreviation reg_frame_fin := Defl6p_E8M.reg_frame_fin.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* ===== the header record and the header part of the walk ===== *)
Variable gzh : gz_header.

(* what the walk computes from +0x1b0 on: the header states (HX), then the block part, or a return from them *)
Definition HXR : deflate_state * Z :=
  match HX gzh ds flush with (s, Some rc) => (s, rc) | (s, None) => live_blk flush s end.

(* the record's facts in DI's reference memory, and that they hold in any memory that agrees with the call's outside
   deflate()'s 80-byte frame (the memory after the prologue) *)
Variable RECM : (word -> option byte) -> Prop.
Hypothesis RECM_pro : forall M, agree_out [(sp - 64, 64)] mem M -> RECM M.

(* the header part from +0x1b0 at X3 (W1 / W2's P twins and the block part over Y, Defl6x_Bp; discharged in the file
   that proves deflate_run6pg) *)
Hypothesis HCH : forall regs0 R M0 M X,
  G3 ds flush -> DI M0 M X -> X = X3 ds flush ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Mp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 -> RECM M0 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 HXR.

(* ===== +0x78 -> +0xda4: the front (Defl6p_E8M.reach_front's text), then the header part; and entry to return ===== *)

Lemma reach_frontxp : forall regs0 R M1,
  dsafe6x SSAFE gzh ds flush ->
  DI M1 M1 ds -> rom_clear M1 AddrP.img_lo AddrP.a___init_ssp_1 -> RECM M1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0x70)) : word) M1 M1 (live_corex gzh ds flush).
Proof.
  intros regs0 R M1 HS HDI HR1 HRC1 P8 P2 P10 P11 P13 HK.
  destruct HS as (Hlive & Hf2 & _ & Hlf & Hrk & Hil).
  pose proof Hlive as (Hf & Hstat & Hao & Hai & Hf666 & H666 & H42 & _ & _ & _ & _ & Hpd & Hni & _). clear Hlive.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31) by (unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hstat; lia).
  (* the entry checks for any flush 0..5 (Defl6p_E8.prob_blkh): a5 = the old last_flush *)
  destruct (Defl6p_E8.prob_blkh _ _ _ _ _ _ _ _ _ HF R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf
              ltac:(intros En4 E666; exact (En4 (Hf666 E666))) Hst31 Hai Hao ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)]) ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A12 & A13 & A10 & A11 & A14 & A15 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  - (* nothing pending: the RANK test (+0x1a8 -> +0x4c4) when there is no input *)
    rewrite Hq0 in A12. rewrite <- K1st in A14, Hai.
    assert (HRK : cs_avail_in (ds_strm (X1 ds flush)) = 0 -> flush <> 4 -> RANK (ds_last_flush ds) < RANK flush).
    { intros Ha0 Hf4. rewrite K1st in Ha0. unfold rank_err in Hrk.
      rewrite (proj2 (Z.eqb_eq _ _) Hq0), (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_neq _ _) Hf4) in Hrk.
      cbn [andb negb] in Hrk. rewrite andb_true_r in Hrk. apply Z.leb_gt in Hrk. exact Hrk. }
    destruct (Defl6p_E8.pend0h_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) (ds_last_flush ds) HDI2 HRG2 A12 A11 A14 A15 Hai Hlf HRK)
      as (R3 & Hms3 & HRG3 & B12 & B11 & B10 & B13 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3. rewrite A10 in B10. rewrite A13 in B13.
    assert (EX3 : X1 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hq0); reflexivity).
    assert (HG3 : G3 ds flush) by (intros P; exfalso; exact (P Hq0)).
    pose proof (HCH regs0 R3 M1 M2 (X1 ds flush) HG3 HDI2 EX3 HRG3 HK3 B13 B10 B11 HR1 HRC1) as H.
    replace (live_corex gzh ds flush) with HXR by (unfold live_corex, HXR; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk; cbn [negb andb]; reflexivity).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms. reach_step Hms.
  - (* [comment removed for export] *)
    destruct (Hf2 Hq0) as ((HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav1 & Htot1) & Hav2 & Hst2 & Est2 & Eai2).
    rewrite <- K1p in A12.
    destruct (pendnz_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) HDI2 HRG2 A12 ltac:(lia)) as (R3 & Hms3 & HRG3 & B10 & B1 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R3 M1 M2 (X1 ds flush) ((waddr! (AddrP.f_deflate + 0xf0)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) B10 B1) as (R4 & M4 & Hms4 & HDI4 & Hfr4 & Hag4).
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Mp.FXG.Walk.HREGS R4) by hregs_via HRG3 Hfr4.
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    unfold X2 in Hav2, Hst2, Est2, Eai2. rewrite DeflM.flush_pending_eq in Hav2, Hst2, Est2, Eai2. cbv zeta in Hav2, Hst2, Est2, Eai2.
    set (X1' := tr_flush_bits (X1 ds flush)) in *.
    destruct (fpc_blk _ _ _ _ _ _ _ _ _ HF R4 M1 M4 X1' HDI4 HRG4 ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & C10 & C11z & Cnz & Hfr5).
    assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
    rewrite fpa_pc_eq in Hms5.
    pose proof (DeflSlow6_6p.fp_len_eq X1' ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    destruct (Z.eq_dec (DeflM.fp_len X1') 0) as [Efl|Efl].
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_eq _ _) Efl) in C10, Hav2, Hst2, Est2, Eai2, Hms5. cbv beta iota in C10, Hav2, Hst2, Est2, Eai2, Hms5.
      destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R5 M1 M4 X1' HDI4 HRG5 (C11z Efl) C10 ltac:(lia) ltac:(lia)) as (R6p & Hms6 & HRG6 & D10 & Dnz & Hfr6).
      assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
      rewrite avail_pc_eq in Hms6.
      pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5 Hms6)))) as Hms.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm X1')) 0) as [Hz|Hnz].
      * pose proof (reach_x30 regs0 R6p M1 M4 X1' HDI4 HRG6 HK6) as H.
        replace (live_corex gzh ds flush) with (set_last_flush X1' (-1), Z_OK)
          by (unfold live_corex, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
        reach_step Hms.
      * destruct (Dnz Hnz) as (D13 & D11). rewrite Est2 in D13.
        assert (EX3 : X1' = X3 ds flush)
          by (unfold X3, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); cbv beta iota; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; reflexivity).
        assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
        pose proof (HCH regs0 R6p M1 M4 X1' HG3 HDI4 EX3 HRG6 HK6 D13 D10 D11 HR1 HRC1) as H.
        replace (live_corex gzh ds flush) with HXR
          by (unfold live_corex, HXR, X2, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
        reach_step Hms.
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_neq _ _) Efl) in C10, Hav2, Hst2, Est2, Eai2, Hms5. cbv beta iota in C10, Hav2, Hst2, Est2, Eai2, Hms5.
      destruct (Cnz Efl) as (C11 & C12 & C18 & C1).
      remember (Z.to_nat (DeflM.fp_len X1')) as n eqn:En. assert (EL : DeflM.fp_len X1' = Z.of_nat n) by lia.
      rewrite EL in C12, C18, Hav2, Hst2, Est2, Eai2, Hfl1, Hfl2. clear En.
      destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R5 M1 M4 X1' n ((waddr! (AddrP.f_deflate + 0x11c)) : word) HDI4 ltac:(apply ret_ok_even; reflexivity)
                  ltac:(lia) ltac:(lia) ltac:(lia) C1 C10 C11 C12) as (R6p & Hms6 & E10 & Hfr6).
      set (M5 := wbytes M4 _ _) in Hms6.
      assert (HDI5 : DI M5 M5 X1').
      { subst M5. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH M1 M4 X1' _ HDI4). rewrite fbytes_length. lia. }
      assert (HRG6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Mp.FXG.Walk.HREGS R6p) by hregs_via HRG5 Hfr6.
      assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
      destruct (fpd_blk _ _ _ _ _ _ _ _ _ HF R6p M5 M5 X1' (Z.of_nat n) HDI5 HRG6
                  ltac:(rewrite (Hfr6 18%bv eq_refl); exact C18)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R7 & Hms7 & HRG7 & F11 & F10 & Hfr7).
      assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
      assert (HDI7 : DI M1 (Defl6_2p.fp_tower S p zp M5 X1' (Z.of_nat n)) (DeflM.fp_tail X1' (Z.of_nat n))).
      { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH M1 M4 X1' n (cs_total_out (ds_strm X1') + Z.of_nat n) HDI4
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
        cbv zeta in HD6. subst M5. unfold Defl6_2p.fp_tower. cbv zeta. exact HD6. }
      set (X2' := DeflM.fp_tail X1' (Z.of_nat n)) in *.
      assert (F11' : getr R7 11 = zw (cs_avail_out (ds_strm X2'))) by (rewrite F11; subst X2'; rewrite fp_tail_avail; reflexivity).
      destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R7 M1 _ X2' HDI7 HRG7 F11' F10 Hav2 Hst2) as (R8 & Hms8 & HRG8 & G10 & Gnz & Hfr8).
      assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
      rewrite avail_pc_eq in Hms8.
      pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5
                   (msteps_trans _ _ _ _ Hms6 (msteps_trans _ _ _ _ Hms7 Hms8)))))) as Hms.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm X2')) 0) as [Hz|Hnz].
      * pose proof (reach_x30 regs0 R8 M1 _ X2' HDI7 HRG8 HK8) as H.
        replace (live_corex gzh ds flush) with (set_last_flush X2' (-1), Z_OK)
          by (unfold live_corex, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; fold X2';
              rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
        reach_step Hms.
      * destruct (Gnz Hnz) as (D13 & D11). rewrite Est2 in D13.
        assert (EX3 : X2' = X3 ds flush)
          by (unfold X3, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); cbv beta iota; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; reflexivity).
        assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
        pose proof (HCH regs0 R8 M1 _ X2' HG3 HDI7 EX3 HRG8 HK8 D13 G10 D11 HR1 HRC1) as H.
        replace (live_corex gzh ds flush) with HXR
          by (unfold live_corex, HXR, X2, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; fold X2';
              rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
        reach_step Hms.
Qed.

Theorem deflate_runxp : forall regs,
  dsafe6x SSAFE gzh ds flush ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6p m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs HS P10 P11 P2 P1.
  rewrite (core_livex gzh ds flush (hsafe_of_dsafe6x _ _ _ _ HS)).
  pose proof HS as (Hlive & _). pose proof Hlive as (_ & Hstat & _).
  assert (PRO : exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Mp.FXG.Walk.FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M).
  { unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hstat.
    destruct Hstat as [E57|Hst];
      [exact (Defl6w_4p.pro_a57p _ _ _ _ _ _ _ _ _ HF regs E57 P10 P11 P2 P1) | exact (Defl6x_0p.pro_axp _ _ _ _ _ _ _ _ _ HF regs Hst P10 P11 P2 P1)]. }
  destruct PRO as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold Defl6p_E8M.KEEP; repeat split; apply Hfr1; reflexivity).
  destruct (reach_frontxp regs R1 M1 HS HDI1 HR1 (RECM_pro M1 Hag1) A8 A2 A10 A11 A13 HK1) as (R' & M' & Hms & HDI' & HK' & B12 & B2).
  revert HDI' B12. generalize (live_corex gzh ds flush). intros [X code] HDI' B12. cbn [fst snd] in HDI', B12 |- *.
  destruct (epi_blk _ _ _ _ _ _ _ _ _ HF R' regs M1 M' X HDI' (FRM_keep _ _ _ _ _ _ _ _ _ HF M1 M' X regs HDI' HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_fin M1 M' X HDI' Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_fin R9 R' regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK']|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.
End FXG.
