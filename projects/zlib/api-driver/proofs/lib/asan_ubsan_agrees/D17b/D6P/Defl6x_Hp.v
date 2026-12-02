(*         (Part D, unit E, E15 W3,           ): the P twin of              on the dsl PLAIN image (D6P): the header
   part of deflate() from the status dispatch at +0x1b0 to the call's REACH, over the header states' walks as Section
   hypotheses in W1 / W2's shape (each a (state, returned) pair: body (a0 = strm) to the next body, or to the early
   return +0xdf8; HCRC's next is the block test +0xd24 with a0 = strm, a1 = flush):
   - [chain_H] / [chain_C] / [chain_N] / [chain_E] (reach_x30 for a return, Defl6x_Bp.reach_btY after HCRC);
   - [reach_hdrp]: GZIP_STATE with a record (Defl6w_4p.d57p_blk, then W1-P) or a header state (Defl6x_0p's
     dispatch), into the chain; the model side is Defl6x_G.hdr_x. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8M Defl6x_0p Defl6x_Bp Defl6w_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6x_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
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

(* ===== Defl6p_E8M's, Defl6x_0p's, Defl6x_Bp's and E14's names this file reuses ===== *)
Local Abbreviation REACH := (Defl6p_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8M.KEEP.
Local Abbreviation KEEP_via := Defl6p_E8M.KEEP_via.
Local Abbreviation reach_x30 := (Defl6p_E8M.reach_x30 ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reach_btY := (Defl6x_Bp.reach_btY ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS
                                   AST AFA ASL AHU ARL MEMSET TSB TALIGN).
Local Abbreviation bsafe := (bsafe_f SSAFE ds flush).
Local Abbreviation dhx_blkp := (Defl6x_0p.dhx_blkp ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hd_blkp := (Defl6x_0p.hd_blkp ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d57p_blk := (Defl6w_4p.d57p_blk ROM mem S p zp ds flush ra sp HF).

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* the end of a header state's lemma: its next state's body, or the early return (+0xdf8) *)
Definition rpcp (b : bool) (pc0 : word) : word := if b then ((waddr! (AddrP.f_deflate + 0xd98)) : word) else pc0.

(* ===== the header record and the header states' walks, as W1 / W2's P twins give them ===== *)
Variable gzh : gz_header.

(* each header state as a (state, returned) pair, with the model's state function in its terms and the status it
   leaves when it does not return (the same model as on U) *)
Variables (FE FN FC FH : deflate_state -> deflate_state * bool).
Hypothesis FE_eq : forall X, ds_status X = EXTRA_STATE ->
  deflate_extra_state gzh X = let '(st, b) := FE X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FN_eq : forall X, ds_status X = NAME_STATE ->
  deflate_name_state gzh X = let '(st, b) := FN X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FC_eq : forall X, ds_status X = COMMENT_STATE ->
  deflate_comment_state gzh X = let '(st, b) := FC X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FH_eq : forall X, ds_status X = HCRC_STATE ->
  deflate_hcrc_state gzh X = let '(st, b) := FH X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Hypothesis FE_st : forall X, ds_status X = EXTRA_STATE -> snd (FE X) = false -> ds_status (fst (FE X)) = NAME_STATE.
Hypothesis FN_st : forall X, ds_status X = NAME_STATE -> snd (FN X) = false -> ds_status (fst (FN X)) = COMMENT_STATE.
Hypothesis FC_st : forall X, ds_status X = COMMENT_STATE -> snd (FC X) = false -> ds_status (fst (FC X)) = HCRC_STATE.

(* each walk's own precondition, over DI's reference memory and the state *)
Variables (PG PE PN PC PH : (word -> option byte) -> deflate_state -> Prop).

(* W1-P: +0x344 (status 57, gzhead <> 0) to EXTRA_STATE's body, a0 = strm there *)
Hypothesis SG : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PG m1 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x334)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x6fc)) : word) M s6p_rom)
    /\ DI m1 M (Defl6x_1.gzx_st gzh X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).

(* W2-P and HCRC-P: each state's body (a0 = strm) to the next body (a0 = strm), or to the early return; HCRC's next
   is the block test (a0 = strm, a1 = flush). When the state does not return, its walk gives the next walk's
   precondition. The frame is the widest one of the four walks; none of KEEP's or HREGS's registers is in it.
                     , zlib 1.4: plain deflate keeps flush in s6 (HREGS) and saves only s0 .. s6, so the frame is
   s2 .. s5 (EXTRA's 1.4 walk: s3 = left, s4 = beg, s5 = copy; NAME / COMMENT: s2 = state, s3 = len); 1.3.1's was
   s2 s3 s5 s6 s7 s8 with flush in s4 *)
Definition STEPP (pc_in pc_out : word) (F : deflate_state -> deflate_state * bool)
    (P Pn : (word -> option byte) -> deflate_state -> Prop) (st : Z) (a1 : bool) : Prop :=
  forall regs m1 m X, DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_status X = st -> P m1 X ->
    exists R M,
      msteps DPImg.psegs (mkst regs pc_in m s6p_rom) (mkst R (rpcp (snd (F X)) pc_out) M s6p_rom)
      /\ DI m1 M (fst (F X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R
      /\ (snd (F X) = false -> getr R 10 = zw strm /\ (a1 = true -> getr R 11 = zw flush) /\ Pn m1 (fst (F X)))
      /\ (forall r : reg,
            reg_in r (1%bv :: 18%bv :: 19%bv :: 20%bv :: 21%bv :: c_clob) = false ->
            getr R r = getr regs r).
Hypothesis SE : STEPP ((waddr! (AddrP.f_deflate + 0x6fc)) : word) ((waddr! (AddrP.f_deflate + 0x968)) : word) FE PE PN EXTRA_STATE false.
Hypothesis SN : STEPP ((waddr! (AddrP.f_deflate + 0x968)) : word) ((waddr! (AddrP.f_deflate + 0xad4)) : word) FN PN PC NAME_STATE false.
Hypothesis SC : STEPP ((waddr! (AddrP.f_deflate + 0xad4)) : word) ((waddr! (AddrP.f_deflate + 0xc28)) : word) FC PC PH COMMENT_STATE false.
Hypothesis SH : STEPP ((waddr! (AddrP.f_deflate + 0xc28)) : word) ((waddr! (AddrP.f_deflate + 0xcc4)) : word) FH PH (fun _ _ => True) HCRC_STATE true.

(* ===== the chain: each state's walk, then the next state's, ending in the block part or a return ===== *)

Definition res (r : deflate_state * option Z) : deflate_state * Z :=
  match r with (s, Some rc) => (s, rc) | (s, None) => live_blk flush s end.

(* each state's step: a return ends the call's REACH (+0xdf8, reach_x30), otherwise the next state's chain goes on;
   after HCRC, the block part over the state the header states leave (Defl6x_Bp.reach_btY), whose bsafe the caller
   gives through the model *)
Lemma chain_H : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = HCRC_STATE -> PH M0 Y ->
  (forall Yf, deflate_hcrc_state gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xc28)) : word) M M0 (res (deflate_hcrc_state gzh Y)).
Proof using AFA AHU ARL ASL AST FH_eq HF MEMCPY MEMSET SH TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  rewrite (FH_eq Y Hst) in HB |- *.
  destruct (SH R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  destruct (FH Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *; unfold res.
  - pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & G11 & _).
    pose proof (reach_btY st regs0 R1 M0 M1 st (HB st eq_refl) HDI1 eq_refl HRG1 HK1 G10 (G11 eq_refl) HR0). reach_step Hms1.
Qed.

Lemma chain_C : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = COMMENT_STATE -> PC M0 Y ->
  (forall Yf, from_comment gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xad4)) : word) M M0 (res (from_comment gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FH_eq HF MEMCPY MEMSET SC SH TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_comment in HB |- *. rewrite (FC_eq Y Hst) in HB |- *.
  destruct (SC R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FC_st Y Hst) as Est.
  destruct (FC Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_H regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

Lemma chain_N : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = NAME_STATE -> PN M0 Y ->
  (forall Yf, from_name gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x968)) : word) M M0 (res (from_name gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_name in HB |- *. rewrite (FN_eq Y Hst) in HB |- *.
  destruct (SN R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FN_st Y Hst) as Est.
  destruct (FN Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_C regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

Lemma chain_E : forall regs0 R M0 M Y,
  DI M0 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> getr R 10 = zw strm -> KEEP regs0 R -> ds_status Y = EXTRA_STATE -> PE M0 Y ->
  (forall Yf, from_extra gzh Y = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x6fc)) : word) M M0 (res (from_extra gzh Y)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FE_eq FE_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SE SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M Y HDI HRG P10 HK Hst HPr HB HR0.
  unfold from_extra in HB |- *. rewrite (FE_eq Y Hst) in HB |- *.
  destruct (SE R M0 M Y HDI HRG P10 Hst HPr) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hrg & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  pose proof (FE_st Y Hst) as Est.
  destruct (FE Y) as [st b] eqn:EF. cbn [fst snd] in *.
  destruct b; unfold rpcp in Hms1; cbv iota in HB |- *.
  - unfold res. pose proof (reach_x30 regs0 R1 M0 M1 st HDI1 HRG1 HK1). reach_step Hms1.
  - destruct (Hrg eq_refl) as (G10 & _ & HPn).
    pose proof (chain_N regs0 R1 M0 M1 st HDI1 HRG1 G10 HK1 (Est eq_refl) HPn HB HR0). reach_step Hms1.
Qed.

(* ===== +0x1b0: the entry status's way into the chain ===== *)

Definition HOK (m1 : word -> option byte) (X : deflate_state) : Prop :=
  (ds_status X = GZIP_STATE -> PG m1 X /\ PE m1 (Defl6x_1.gzx_st gzh X))
  /\ (ds_status X = EXTRA_STATE -> PE m1 X) /\ (ds_status X = NAME_STATE -> PN m1 X)
  /\ (ds_status X = COMMENT_STATE -> PC m1 X) /\ (ds_status X = HCRC_STATE -> PH m1 X).

Lemma reach_hdrp : forall regs0 R M0 M X,
  DI M0 M X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_Hp.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status X) -> getr R 10 = zw strm ->
  hstat (ds_status X) -> (ds_status X = GZIP_STATE -> ds_gzhead X <> 0) -> HOK M0 X ->
  (forall Yf, hdr_x gzh X = (Yf, None) -> bsafe Yf) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 (res (hdr_x gzh X)).
Proof using AFA AHU ARL ASL AST FC_eq FC_st FE_eq FE_st FH_eq FN_eq FN_st HF MEMCPY MEMSET SC SE SG SH SN TALIGN TFBITS TSB.
  intros regs0 R M0 M X HDI HRG HK P13 P10 Hst Hg (HG & HE & HN & HC & HH0) HB HR0.
  unfold hdr_x in HB |- *.
  destruct (Z.eqb_spec (ds_status X) GZIP_STATE) as [E57|N57].
  - (* GZIP_STATE with a record: +0x344, W1-P, then EXTRA_STATE's chain *)
    rewrite (Defl6x_1.gzx_st_eq gzh X (Hg E57)) in HB |- *. cbv iota beta in HB |- *.
    destruct (HG E57) as (HPG & HPE).
    rewrite E57 in P13. unfold GZIP_STATE in P13.
    destruct (d57p_blk R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (SG R1 M0 M X HDI HRG1 A13 A10 HPG) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (Es : ds_status (Defl6x_1.gzx_st gzh X) = EXTRA_STATE) by reflexivity.
    pose proof (chain_E regs0 R2 M0 M2 _ HDI2 HRG2 B10 HK2 Es HPE HB HR0).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12. reach_step Hms12.
  - (* a header state: +0x1b0 -> +0x6f0 -> the state's body, then its chain *)
    cbv iota beta in HB |- *.
    assert (Hx : Defl6x_0p.hst (ds_status X)).
    { unfold hstat, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE in Hst, N57.
      unfold Defl6x_0p.hst. lia. }
    destruct (dhx_blkp R M (ds_status X) HRG P13 Hx) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10.
    destruct (hd_blkp R1 M (ds_status X) HRG1 A13 Hx) as (R2 & Hms2 & HRG2 & B13 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    assert (B10 : getr R2 10 = zw strm) by (rewrite (Hfr2 10%bv eq_refl); exact A10).
    pose proof (msteps_trans _ _ _ _ Hms1 Hms2) as Hms12.
    unfold Defl6x_0p.hd_pcp in Hms12.
    unfold Defl6x_0p.hst in Hx. destruct Hx as [E|[E|[E|E]]]; rewrite E in Hms12; cbn [Z.eqb Pos.eqb] in Hms12.
    + pose proof (chain_E regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HE E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_N regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HN E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_C regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HC E) HB HR0). reach_step Hms12.
    + unfold from_extra in HB |- *. rewrite (extra_other gzh X ltac:(rewrite E; unfold EXTRA_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_name in HB |- *. rewrite (name_other gzh X ltac:(rewrite E; unfold NAME_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      unfold from_comment in HB |- *. rewrite (comment_other gzh X ltac:(rewrite E; unfold COMMENT_STATE; lia)) in HB |- *.
      cbv iota beta in HB |- *.
      pose proof (chain_H regs0 R2 M0 M X HDI HRG2 B10 HK2 E (HH0 E) HB HR0). reach_step Hms12.
Qed.

End Walk.
End FXG.
