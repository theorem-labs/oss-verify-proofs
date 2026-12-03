(*         (ZD2_P, DFACTS's front class (C),          ): the P twin of                  deflate() on the dsl plain image
   (D6P) at the calls whose entry flush fills the output: pending bytes, flush_pending leaves avail_out = 0, and deflate()
   returns Z_OK with last_flush := -1 before the status dispatch, at any status deflateStateCheck passes (no FINISH_STATE
   misuse). The run:        's DeflEarly6p.pro_e, Defl6p_E8.prob_blkh (+ 0x78 .. + 0xec), the pending part of
   Defl6x_Mp.reach_frontxp ending in reach_x30, Defl6_1p.epi_blk; the post Defl6p_E8M.DI_fin. The statement is        's
   deflate_run6pge at SAFEF. The kit preamble is Defl6x_Mp's, copied, as in DeflRank6p. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflEarly6p Defl6xApip Defl6x_1p CalleeKits6p TrFlushBits6p.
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


(* =====          the front's Z_OK return ===== *)
Local Abbreviation pro_e := (DeflEarly6p.pro_e ROM mem S p zp ds flush ra sp flush HF).

(** + 0x78 .. + 0xda4 when the entry flush fills the output: prob_blkh, the pending part of Defl6x_Mp.reach_frontxp, its
    Z_OK return (reach_x30) *)
Lemma reach_front_ok : forall regs0 R M1,
  0 <= flush <= 5 -> (ds_status ds = 666 -> flush = 4) -> 0 <= ds_status ds < 2 ^ 31 ->
  0 < cs_avail_out (ds_strm ds) < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> 0 < ds_pending ds < 2 ^ 63 ->
  cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) -> - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 ->
  fp_pre6 PBL (X1 ds flush) -> 0 <= ds_status (X2 ds flush) < 2 ^ 31 -> cs_avail_out (ds_strm (X2 ds flush)) = 0 ->
  DI M1 M1 ds -> rom_clear M1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0x70)) : word) M1 M1 (set_last_flush (X2 ds flush) (-1), Z_OK).
Proof.
  intros regs0 R M1 Hf H666 Hst31 Hao Hai Hpd Hni Hil Hlf Hfp Hst2 Hz HDI HR1 P8 P2 P10 P11 P13 HK.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (Defl6p_E8.prob_blkh _ _ _ _ _ _ _ _ _ HF R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf
              ltac:(intros E4 E666; exact (E4 (H666 E666))) Hst31 Hai Hao ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)])
              ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A12 & A13 & A10 & A11 & A14 & A15 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  assert (Hq0 : ds_pending ds <> 0) by lia.
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq|_]; [exfalso; exact (Hq0 Hq)|].
  destruct Hfp as (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav1 & Htot1).
  rewrite <- K1p in A12.
  destruct (pendnz_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) HDI2 HRG2 A12 ltac:(lia)) as (R3 & Hms3 & HRG3 & B10 & B1 & Hfr3).
  assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R3 M1 M2 (X1 ds flush) ((waddr! (AddrP.f_deflate + 0xf0)) : word) HDI2
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) B10 B1) as (R4 & M4 & Hms4 & HDI4 & Hfr4 & Hag4).
  assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflFront6p.FXG.Walk.HREGS R4) by hregs_via HRG3 Hfr4.
  assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
  unfold X2 in Hst2, Hz. rewrite DeflM.flush_pending_eq in Hst2, Hz. cbv zeta in Hst2, Hz.
  set (X1' := tr_flush_bits (X1 ds flush)) in *.
  destruct (fpc_blk _ _ _ _ _ _ _ _ _ HF R4 M1 M4 X1' HDI4 HRG4 ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & C10 & C11z & Cnz & Hfr5).
  assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
  rewrite fpa_pc_eq in Hms5.
  pose proof (DeflSlow6_6p.fp_len_eq X1' ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (Z.eq_dec (DeflM.fp_len X1') 0) as [Efl|Efl].
  - (* the flush copied nothing *)
    rewrite (proj2 (Z.eqb_eq _ _) Efl) in C10, Hst2, Hz, Hms5. cbv beta iota in C10, Hst2, Hz, Hms5.
    destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R5 M1 M4 X1' HDI4 HRG5 (C11z Efl) C10 ltac:(lia) ltac:(lia)) as (R6p & Hms6 & HRG6 & D10 & Dnz & Hfr6).
    assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
    rewrite avail_pc_eq in Hms6.
    pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5 Hms6)))) as Hms.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X1')) 0) as [_|Hnz]; [|exfalso; exact (Hnz Hz)].
    pose proof (reach_x30 regs0 R6p M1 M4 X1' HDI4 HRG6 HK6) as H.
    replace (set_last_flush (X2 ds flush) (-1), Z_OK) with (set_last_flush X1' (-1), Z_OK)
      by (unfold X2; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1'; rewrite (proj2 (Z.eqb_eq _ _) Efl); reflexivity).
    reach_step Hms.
  - (* the flush copied len > 0 bytes *)
    rewrite (proj2 (Z.eqb_neq _ _) Efl) in C10, Hst2, Hz, Hms5. cbv beta iota in C10, Hst2, Hz, Hms5.
    destruct (Cnz Efl) as (C11 & C12 & C18 & C1).
    remember (Z.to_nat (DeflM.fp_len X1')) as n eqn:En. assert (EL : DeflM.fp_len X1' = Z.of_nat n) by lia.
    rewrite EL in C12, C18, Hst2, Hz, Hfl1, Hfl2. clear En.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R5 M1 M4 X1' n ((waddr! (AddrP.f_deflate + 0x11c)) : word) HDI4 ltac:(apply ret_ok_even; reflexivity)
                ltac:(lia) ltac:(lia) ltac:(lia) C1 C10 C11 C12) as (R6p & Hms6 & E10 & Hfr6).
    set (M5 := wbytes M4 _ _) in Hms6.
    assert (HDI5 : DI M5 M5 X1').
    { subst M5. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH M1 M4 X1' _ HDI4). rewrite fbytes_length. lia. }
    assert (HRG6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflFront6p.FXG.Walk.HREGS R6p) by hregs_via HRG5 Hfr6.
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
    destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R7 M1 _ X2' HDI7 HRG7 F11' F10 ltac:(lia) Hst2) as (R8 & Hms8 & HRG8 & G10 & Gnz & Hfr8).
    assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
    rewrite avail_pc_eq in Hms8.
    pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5
                 (msteps_trans _ _ _ _ Hms6 (msteps_trans _ _ _ _ Hms7 Hms8)))))) as Hms.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X2')) 0) as [_|Hnz]; [|exfalso; exact (Hnz Hz)].
    pose proof (reach_x30 regs0 R8 M1 _ X2' HDI7 HRG8 HK8) as H.
    replace (set_last_flush (X2 ds flush) (-1), Z_OK) with (set_last_flush X2' (-1), Z_OK)
      by (unfold X2; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1'; rewrite (proj2 (Z.eqb_neq _ _) Efl);
          cbv beta iota; rewrite EL; reflexivity).
    reach_step Hms.
Qed.

(** entry to return, through a REACH from + 0x78 (DeflRank6p's, copied) *)
Lemma run_of_reach : forall regs (e : deflate_state * Z),
  DeflEarly6p.dstat_any (ds_status ds) -> 0 <= flush <= 5 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  (forall R1 M1, DI M1 M1 ds -> rom_clear M1 AddrP.img_lo AddrP.a___init_ssp_1 ->
     getr R1 8 = zw S -> getr R1 2 = zw SP -> getr R1 10 = zw strm -> getr R1 11 = zw flush ->
     getr R1 13 = zw (ds_status ds) -> KEEP regs R1 ->
     REACH regs R1 ((waddr! (AddrP.f_deflate + 0x70)) : word) M1 M1 e) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst e) /\ getr R 10 = zw (snd e) /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst e)))))) mem m'
    /\ rod6p m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds (fst e) /\ getr R 1 = ra.
Proof.
  intros regs [X rc] Hst Hf P10 P11 P2 P1 HRE. cbn [fst snd].
  destruct (pro_e regs Hst ltac:(lia) P10 P11 P2 P1)
    as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold Defl6p_E8M.KEEP; repeat split; apply Hfr1; reflexivity).
  destruct (HRE R1 M1 HDI1 HR1 A8 A2 A10 A11 A13 HK1) as (R2 & M2 & Hms2 & HDI2 & HK2 & B12 & B2).
  cbn [fst snd] in HDI2, B12.
  destruct (epi_blk _ _ _ _ _ _ _ _ _ HF R2 regs M1 M2 X HDI2 (FRM_keep _ _ _ _ _ _ _ _ _ HF M1 M2 X regs HDI2 HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_fin M1 M2 X HDI2 Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_fin R9 R2 regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK2]|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.

(* ===================================================================== *)
(** ** The model at the front class, and the contract *)
(* ===================================================================== *)

(** the front's Z_OK return: pending bytes and the entry flush leaves no output room *)
Lemma core_front : forall gzh ds f,
  DeflEarly6p.dstat_any (ds_status ds) -> (ds_status ds = FINISH_STATE -> f = Z_FINISH) -> 0 <= f <= 5 ->
  cs_avail_out (ds_strm ds) <> 0 -> ds_pending ds <> 0 -> cs_avail_out (ds_strm (X2 ds f)) = 0 ->
  deflate_core_g gzh ds f = (set_last_flush (X2 ds f) (-1), Z_OK).
Proof.
  intros gzh ds f Hst H666 Hf Hao Hq Hz.
  rewrite deflate_core_g_front.
  assert (E1 : f1_spec ds f = None).
  { unfold f1_spec.
    replace (deflateStateCheck ds) with false
      by (unfold deflateStateCheck; destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity).
    replace (Z_BLOCK <? f) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (f <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    replace ((ds_status ds =? FINISH_STATE) && negb (f =? Z_FINISH)) with false
      by (destruct (Z.eqb_spec (ds_status ds) FINISH_STATE) as [E|E];
          [rewrite (H666 E), Z.eqb_refl; reflexivity | reflexivity]).
    replace (cs_avail_out (ds_strm ds) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hao). reflexivity. }
  unfold front_spec_g. rewrite E1.
  unfold f2_spec. fold (X1 ds f). change (ds_pending (X1 ds f)) with (ds_pending ds). fold (X2 ds f).
  case_eq (ds_pending ds =? 0); intros EQ; [exfalso; apply Z.eqb_eq in EQ; exact (Hq EQ)|].
  cbn [negb andb].
  case_eq (cs_avail_out (ds_strm (X2 ds f)) =? 0); intros EO; [| exfalso; apply Z.eqb_neq in EO; exact (EO Hz)].
  cbn [negb andb]. peq.
Qed.

(** deflate()'s precondition at the front class *)
Definition front_case (ds : deflate_state) (f : Z) : Prop :=
  DeflEarly6p.dstat_any (ds_status ds) /\ (ds_status ds = FINISH_STATE -> f = Z_FINISH) /\ 0 <= f <= 5
  /\ 0 < cs_avail_out (ds_strm ds) < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31
  /\ 0 < ds_pending ds < 2 ^ 63 /\ cs_next_in (ds_strm ds) = 0 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30
  /\ fp_pre6 (ds_lit_bufsize ds * 4) (X1 ds f) /\ 0 <= ds_status (X2 ds f) < 2 ^ 31
  /\ cs_avail_out (ds_strm (X2 ds f)) = 0.

Definition SAFEF (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := DWF ds /\ front_case ds f.

(** the contract:        's deflate_run6pge at SAFEF, at any local ROM *)
Theorem deflate_run6pge_front : forall ROM, memcpy_run6p -> tr_flush_bits_run6p -> rom_local6p ROM ->
  DeflEarly6p.deflate_run6pge ROM SAFEF.
Proof.
  intros ROM MEMCPY TFBITS HRL. unfold DeflEarly6p.deflate_run6pge.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI HMS HMB Hret HZR HROM _ [HWF HC] P10 P11 P2 P1.
  assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
  destruct HC as (Hst & H666 & Hfl & Hao & Hai & Hpd & Hni & Hil & Hlf & Hfp & Hst2 & Hz).
  pose (HF := {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF;
                             dsh_rom := HROM; dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}).
  rewrite (core_front gzh ds flush Hst H666 Hfl ltac:(lia) ltac:(lia) Hz). cbn [fst snd].
  destruct (run_of_reach ROM mem S p zp ds flush ra sp HF regs (set_last_flush (X2 ds flush) (-1), Z_OK) Hst Hfl P10 P11 P2 P1
              ltac:(intros R1 M1 HDI1 HR1 A8 A2 A10 A11 A13 HK1;
                    exact (reach_front_ok ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs R1 M1 Hfl
                             ltac:(intros E666; exact (H666 E666))
                             ltac:(destruct Hst as [Es|[Es|[Es|[Es|[Es|[Es|[Es|Es]]]]]]]; rewrite Es; lia)
                             Hao Hai Hpd Hni Hil Hlf Hfp Hst2 Hz HDI1 HR1 A8 A2 A10 A11 A13 HK1)))
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  cbn [fst snd] in *.
  exists R, m'. unfold A6P_DEFLATE. replace (zw AddrP.f_deflate) with ((waddr! AddrP.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

(** at ROM6p, the instance DRG's twin *)
Theorem deflate_run6pge_front_P6 : DeflEarly6p.deflate_run6pge CalleeKits6p.ROM6p SAFEF.
Proof.
  exact (deflate_run6pge_front CalleeKits6p.ROM6p CalleeKits6p.memcpy_run6p_ok TrFlushBits6p.tr_flush_bits_run6p_ok
           CalleeKits6p.rom_local6p_ok).
Qed.
End FXG.
