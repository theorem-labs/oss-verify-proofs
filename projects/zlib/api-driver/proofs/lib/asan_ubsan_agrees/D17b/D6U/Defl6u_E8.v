(*                SPEED edition (             ,           ) of this       text: proof-only (    ): each `etransitivity; [vm_compute; reflexivity|].` (a ROM cell read, 28-29 s) becomes `match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end.`, the same middle term (the vm normal form of the left side) computed first, so vm_compute never runs on a goal holding an evar (                    ); statements unchanged. *)
(*         (Part D, unit E, E8b,           ): deflate()'s post-block branches for Z_PARTIAL_FLUSH (_tr_align),
   Z_SYNC_FLUSH (_tr_stored_block without CLEAR_HASH) and Z_BLOCK (straight to flush_pending), and the
   DI-level _tr_align call. Kit: Defl6u_4b's section (         ), copied up to its cfg. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_4_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u CalleeKits6u TreesRod6u TreesApi6u TrApi6u
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3 TrAlign6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_4b.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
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
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS6u S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).

Let HL : ZRH6u DEFL_K6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLN : adler32_null_run6u.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6u ROM SSAFE.
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.

(* [comment removed for export] *)
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation HREGS_via := (Defl6u_1.HREGS_via S p flush sp).
Local Abbreviation HPINS := Defl6u_1.HPINS.
Local Abbreviation dVB := Defl6u_1.dVB.
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_1.FRM sp).
Local Abbreviation FRM_keep := (Defl6u_1.FRM_keep ROM mem S p zp ds flush ra sp HF).
Local Abbreviation img_DI := (Defl6u_1.img_DI ROM mem S p zp ds flush ra sp HF).
Local Abbreviation frame_img := (Defl6u_1.frame_img ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_last_flush := (Defl6u_1.DI_st_last_flush ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6u_1.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_wrap := (Defl6u_1.DI_st_wrap ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6u_1.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation cset_adler_io := Defl6u_1.cset_adler_io.
Local Abbreviation mask_cell := Defl6u_1.mask_cell.
Local Abbreviation dstat_live := Defl6u_1.dstat_live.
Local Abbreviation pro_a := (Defl6u_1.pro_a ROM mem S p zp ds flush ra sp HF).
Local Abbreviation le_bytes4_m1 := Defl6u_1.le_bytes4_m1.
Local Abbreviation x64_blk := (Defl6u_1.x64_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation x38_blk := (Defl6u_1.x38_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation xf0c_blk := (Defl6u_1.xf0c_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation reg_in_true_In := Defl6u_1.reg_in_true_In.
Local Abbreviation epi_blk := (Defl6u_1.epi_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation prob_pc := Defl6u_2.prob_pc.
Local Abbreviation prob_blk := (Defl6u_2.prob_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation pend0_blk := (Defl6u_2.pend0_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret_blk := (Defl6u_2.fpret_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d42_blk := (Defl6u_2.d42_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d113_blk := (Defl6u_2.d113_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation d666_blk := (Defl6u_2.d666_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Abbreviation DI_scratch := (Defl6u_3.DI_scratch ROM mem S p zp ds flush ra sp HF).
Local Abbreviation psm_st := Defl6u_3.psm_st.
Local Abbreviation psm_blk := (Defl6u_3.psm_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation init_blk := (Defl6u_3.init_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation hdr2_blk := (Defl6u_3.hdr2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation call_adl := (Defl6u_3.call_adl ROM mem S p zp ds flush ra sp HF ADLN).
Local Abbreviation hdr_st_eq := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Defl6u_3.hdr_st_eq.
Local Abbreviation adl_blk := (Defl6u_3.adl_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation fpret2_blk := (Defl6u_3.fpret2_blk ROM mem S p zp ds flush ra sp HF).
Local Abbreviation g_blk := (Defl6u_3.g_blk ROM mem S p zp ds flush ra sp HF).
(* [comment removed for export] *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via _ _ _ HRG Hfr); reflexivity.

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
            | apply even_plus_shl1; [assumption | lia | lia]
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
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
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfCu fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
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
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6u in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dpu_S _ _ _ HP) as PS; pose proof (dpu_strm _ _ _ HP) as Pstrm; pose proof (dpu_in _ _ _ HP) as Pin;
  pose proof (dpu_za _ _ _ HP) as Pza; pose proof (dpu_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof frame_img as FRI;
  let US8 := fresh "US8" in let UST8 := fresh "UST8" in let UPB1 := fresh "UPB1" in let UO := fresh "UO" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  unfold DEFL_FR6u in MF, Hsp.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DEFL_K6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P18 := fresh "P18" in
  pose proof HRG as (P8 & P2 & P9 & P18).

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6u; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6u; lia)) as H2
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
      | H1 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6u; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.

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
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dpu_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
Hypothesis TALIGN : tr_align_run6u.

(* Defl6u_4b's cfg with _tr_align as one more stop *)
Definition dfC8 : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x84)); (addr! (AddrU.f_deflate + 0x110)); (addr! (AddrU.f_deflate + 0x14c)); (addr! (AddrU.f_deflate + 0x150)); (addr! (AddrU.f_deflate + 0x174)); (addr! (AddrU.f_deflate + 0x204)); (addr! (AddrU.f_deflate + 0x23c)); (addr! (AddrU.f_deflate + 0x250)); (addr! (AddrU.f_deflate + 0x260));
       (addr! (AddrU.f_deflate + 0xe2c)); (addr! (AddrU.f_deflate + 0xe3c)); (addr! (AddrU.f_deflate + 0xe44)); (addr! (AddrU.f_deflate + 0xec8)); (addr! (AddrU.f_deflate + 0xf1c)); (addr! (AddrU.f_deflate + 0xf20)); (addr! (AddrU.f_deflate + 0xf28)); (addr! (AddrU.f_deflate + 0xfec)); (addr! (AddrU.f_deflate + 0xff4)); (addr! (AddrU.f_deflate + 0x11c8)); (addr! (AddrU.f_deflate + 0x11e0)); (addr! (AddrU.f_deflate + 0x11ec)); (addr! (AddrU.f_deflate + 0x11f4));
       AddrU.f_flush_pending; AddrU.f_putShortMSB; AddrU.f_adler32; AddrU.f_deflate_slow; (addr! (AddrU.f_deflate + 0x1224)); AddrU.f__tr_stored_block; AddrU.f_memset;
       AddrU.f__tr_align] [].
Local Ltac run8 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfC8 fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* ------------------------------------------------------------------ *)
(* +0xef8 (the block function returned block_done), by flush           *)
(* ------------------------------------------------------------------ *)

(* Z_BLOCK: no marker block, straight to flush_pending *)
Lemma bd5_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 5 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf5. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf5 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 5); (10, ELit 1)] 20%nat
    [true; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_PARTIAL_FLUSH: _tr_align *)
Lemma bd1_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 1 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_align) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xf10)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf1. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf1 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 1); (10, ELit 1)] 20%nat
    [true; false; false; false; false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_align: on to flush_pending *)
Lemma bd1b_blk : forall regs m,
  HREGS regs ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf10)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG. open_min. open_hregs HRG.
  run8 HPINS 8%nat NoDirs NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* Z_SYNC_FLUSH: the empty stored block, as Defl6u_4b.bd_a for Z_FULL_FLUSH *)
Lemma bd2_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 2 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xf64)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf2. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf2 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 2); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* after _tr_stored_block, Z_SYNC_FLUSH: no CLEAR_HASH, on to flush_pending *)
Lemma bd2b_blk : forall regs m,
  HREGS regs -> flush = 2 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf64)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m HRG Hf2. open_min. open_hregs HRG. rewrite Hf2 in P18.
  run8 [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 2)] 10%nat [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* +0x1018 for any flush but Z_FINISH: return Z_OK *)
Lemma bd_e8 : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 0 <= flush <= 5 -> flush <> 4 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xff4)) : word) m s6u_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hfl Hf4. open_min.
  run8 [(2, EVar 33%nat); (11, EVar 34%nat)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* the _tr_align call at the DI level (as Defl6u_4b.call_tsb; a leaf, no frame) *)
(* ------------------------------------------------------------------ *)

Lemma ta_keeps : forall X,
  ds_window (tr_align X) = ds_window X /\ ds_prev (tr_align X) = ds_prev X /\ ds_head (tr_align X) = ds_head X
  /\ ds_strm (tr_align X) = ds_strm X /\ ds_w_size (tr_align X) = ds_w_size X /\ ds_hash_size (tr_align X) = ds_hash_size X
  /\ ds_lit_bufsize (tr_align X) = ds_lit_bufsize X.
Proof.
  intros X. rewrite tr_align_eq.
  assert (K : forall s v l, ds_window (send_bits s v l) = ds_window s /\ ds_prev (send_bits s v l) = ds_prev s
                /\ ds_head (send_bits s v l) = ds_head s /\ ds_strm (send_bits s v l) = ds_strm s
                /\ ds_w_size (send_bits s v l) = ds_w_size s /\ ds_hash_size (send_bits s v l) = ds_hash_size s
                /\ ds_lit_bufsize (send_bits s v l) = ds_lit_bufsize s).
  { intros s v l. destruct (Z.ltb_spec (Buf_size - l) (ds_bi_valid s)) as [T|T];
      [rewrite send_bits_flush_eq by exact T | rewrite send_bits_keep_eq by lia]; repeat split; reflexivity. }
  assert (KB : forall s, ds_window (bi_flush s) = ds_window s /\ ds_prev (bi_flush s) = ds_prev s
                /\ ds_head (bi_flush s) = ds_head s /\ ds_strm (bi_flush s) = ds_strm s
                /\ ds_w_size (bi_flush s) = ds_w_size s /\ ds_hash_size (bi_flush s) = ds_hash_size s
                /\ ds_lit_bufsize (bi_flush s) = ds_lit_bufsize s).
  { intros s. unfold bi_flush, put_short, put_byte. cbv zeta.
    destruct (ds_bi_valid s =? 16); [|destruct (8 <=? ds_bi_valid s)]; repeat split; reflexivity. }
  destruct (KB (send_bits (send_bits X 2 3) 0 7)) as (B1 & B2 & B3 & B4 & B5 & B6 & B7).
  destruct (K (send_bits X 2 3) 0 7) as (C1 & C2 & C3 & C4 & C5 & C6 & C7).
  destruct (K X 2 3) as (D1 & D2 & D3 & D4 & D5 & D6 & D7).
  repeat split; congruence.
Qed.

Definition Fta : franges := [(S, ds6_SIZE); (PB, PBL)].

Lemma call_ta : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_align X) <= PBL ->
  getr regs 10 = zw S -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_align) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DI m1 m' (tr_align X)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r FB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' HDI Hret HBI Hroom P10 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6u in Hsp.
  unfold mapped, DEFL_K6u, DEFL_FR6u in MF.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  assert (HBRH : BRH Fta S p PBL).
  { unfold BRH, Fta, ds6_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  destruct (TALIGN Fta m m S p PBL X ra' regs HBRH Hret (BR_self s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc _ Fta _ _ _ _ _ _ HB)
              HBI Hroom (DeflKit6u.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) P10 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6U_TR_ALIGN in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DEFL_K6u) Fta mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fta, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_Fd; unfold DEFL_K6u; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Fta (bv_unsigned x) -> m x <> None).
  { unfold Fta, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx]. }
  destruct (ta_keeps X) as (Kw & Kp & Kh & Ks & Kws & Khs & Klb).
  split.
  { split; [exact HB2|].
    split; [| rewrite Kws, Khs, Klb; exact (conj Ews (conj Ehs Elbs))].
    rewrite Kw, Kp, Kh, Ks.
    eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ Fta HR Hag); try exact HGR'; try exact HFM.
    - unfold Fta, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[]]]; cbn in Hx; apply in_GDo; unfold DEFL_K6u, DEFL_FR6u; lia.
    - apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6u_segs Fta m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Fta, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[]]]; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* the prologue's checks (+0x88) for any flush 0..5 and no input        *)
(* (Defl6u_2.prob_blk, which asks flush in {0, 3, 4} and no input -> FINISH) *)
(* ------------------------------------------------------------------ *)

Lemma prob_blkh : forall regs m1 m X,
  DI m1 m X ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status X) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status X <> 666) ->
  0 <= ds_status X < 2 ^ 31 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> 0 < cs_avail_out (ds_strm X) < 2 ^ 31 -> 0 <= ds_pending X < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> INP + cs_next_in (ds_strm X) < 2 ^ 63 ->
  (cs_avail_in (ds_strm X) <> 0 -> 0 < INP) ->
  - 2 ^ 31 <= ds_last_flush X < 2 ^ 31 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x84)) : word) m s6u_rom) (mkst R (Defl6u_2.prob_pc X) M s6u_rom)
    /\ DI m1 M (set_last_flush X flush)
    /\ HREGS R /\ getr R 13 = zw (ds_status X)
    /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 14 = zw (cs_avail_in (ds_strm X))
    /\ getr R 12 = zw (ds_last_flush X)
    /\ (ds_pending X <> 0 -> getr R 1 = ((waddr! (AddrU.f_deflate + 0x110)) : word))
    /\ (forall r : reg, reg_in r [1; 9; 12; 14; 15; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI P8 P2 P10 P11 P13 Hf Hf0 Hst Hai Hao Hpd Hni0 Hni1 HIN0 Hlf. open_di HDI. assert (UINP1 : cs_avail_in (ds_strm X) = 0 \/ 0 < INP) by (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [UZ|UZ]; [left; exact UZ | right; exact (HIN0 UZ)]).
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  zs_cell Zs (@zsl_avail_out) C32.
  sc_cell Hsc ds6u_pending C40. sc_cell Hsc ds6u_last_flush C76.
  assert (RD76 : exists bs, rdn s6u_segs m (zw (S + 76)) 4 = Some bs /\ bytes_le_to_Z bs = ds_last_flush X mod 2 ^ 32)
    by exact (cell_read_at s6u_segs m (S + 76) 4 _ _ C76 eq_refl).
  pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 32) ltac:(lia)) as Hlfm.
  pose proof (Defl6u_2.sx32_of_mod (ds_last_flush X) Hlf) as Hsx.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO.
  apartF 1%nat 6%nat A16.
  unfold Defl6u_2.prob_pc.
  Local Ltac pro_b_finh Hms HDI HR Hfr Hsx :=
    clear_aparts; rewrite ?le_bytes_sx32 in Hms;
    di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush];
    ex2; split; [exact Hms|]; split; [the_DI|];
    split; [unfold HREGS; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; rewrite Hsx; reflexivity|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    fr_weak Hfr.
  destruct (Z.eq_dec flush 4) as [Ef|Ef4].
  - (* FINISH: the 666 test is skipped *)
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hp0|Hpn]; [rewrite Hp0 in *|];
      (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|]).
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; true; false; true]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; false; false; true; false; true]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; true; false; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; false; false; true; false; false]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
  - (* not FINISH: status <> 666 *)
    pose proof (Hf0 Ef4) as Hs6.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hp0|Hpn]; [rewrite Hp0 in *|];
      (destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz]; [rewrite Hz in *|]).
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; false; true; false; true]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; false; false; false; true; false; true]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (ELit 0); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); 0; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; true; false; true; false; false]
        [RVal (EVar 37); RVal (ELit 0); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); 0; 0; cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 36%nat
        [false; false; false; false; false; true; false; false]
        [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63); (40%nat, 2 ^ 31); (41%nat, 2 ^ 63); (42%nat, 2 ^ 32)]
        [ds_status X; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X);
         cs_avail_out (ds_strm X); ds_pending X; ds_last_flush X mod 2 ^ 32].
      pro_b_finh Hms HDI HR Hfr Hsx.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x150 (pending = 0): the RANK test when it lets the call go on      *)
(* (Defl6u_2.pend0_blk, which asks no input -> FINISH)                  *)
(* ------------------------------------------------------------------ *)

(* the code's RANK of the old flush (with UBSan's overflow checks) and of the new one (the compiler knows flush <= 5) *)
Lemma rank_code_lf : forall lf, - 2 ^ 30 <= lf < 2 ^ 30 ->
  szwrap 64 (szwrap 32 (lf mod 2 ^ 64 * 2 ^ 1 - Z.land ((if szwrap 64 (lf mod 2 ^ 64) <? 5 then 1 else 0) + -1) 9)) = RANK lf.
Proof.
  intros lf H. rewrite szwrap_mod by lia. rewrite (szwrap64_small lf) by lia.
  set (c := Z.land ((if lf <? 5 then 1 else 0) + -1) 9).
  assert (Hc : (lf < 5 /\ c = 0) \/ (5 <= lf /\ c = 9)) by (subst c; destruct (Z.ltb_spec lf 5); [left | right]; split; first [lia | reflexivity]).
  rewrite (Defl6u_2.szwrap_congr 32 (lf mod 2 ^ 64 * 2 ^ 1 - c) (lf * 2 - c)) by
    (try lia; exists (- (lf / 2 ^ 64) * 2 ^ 33); pose proof (Z.div_mod lf (2 ^ 64) ltac:(lia)); nia).
  rewrite szwrap32_small by lia. rewrite szwrap64_small by lia.
  unfold RANK. destruct (Z.ltb_spec 4 lf); lia.
Qed.

Lemma rank_code_f : forall f, 0 <= f <= 5 ->
  szwrap 64 (szwrap 32 (Z.land ((if 0 <? (f + -5) mod 2 ^ 64 then 1 else 0) + -1) (-9) + f * 2 ^ 1)) = RANK f.
Proof.
  intros f H. assert (E : f = 0 \/ f = 1 \/ f = 2 \/ f = 3 \/ f = 4 \/ f = 5) by lia.
  destruct E as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity.
Qed.

Lemma pend0h_blk : forall regs m X,
  HREGS regs -> getr regs 14 = zw (cs_avail_in (ds_strm X)) -> getr regs 12 = zw (ds_last_flush X) -> getr regs 11 = zw flush ->
  0 <= flush <= 5 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 31 -> - 2 ^ 30 <= ds_last_flush X < 2 ^ 30 ->
  (cs_avail_in (ds_strm X) = 0 -> flush <> 4 -> RANK (ds_last_flush X) < RANK flush) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x150)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = getr regs 10 /\ getr R 11 = getr regs 11 /\ getr R 13 = getr regs 13
    /\ (forall r : reg, reg_in r [12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m X HRG P14 P12 P11 Hf Hai Hlf Hrk. open_min. open_hregs HRG.
  destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [Hz|Hnz].
  - rewrite Hz in P14.
    rewrite <- zw_mod in P12.
    pose proof (Z.mod_pos_bound (ds_last_flush X) (2 ^ 64) ltac:(lia)) as Hlb.
    destruct (Z.eq_dec flush 4) as [Ef|Ef4].
    + run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
        [true; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
      1: apply Defl6u_2.rank_chk1; exact Hlf.
      1: apply Defl6u_2.rank_chk2; exact Hlf.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
    + pose proof (Hrk Hz Ef4) as Hr.
      run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 24%nat
        [true; false; false; false; true] NoReads [(36%nat, 2 ^ 64)] [ds_last_flush X mod 2 ^ 64].
      1: apply Defl6u_2.rank_chk1; exact Hlf.
      1: apply Defl6u_2.rank_chk2; exact Hlf.
      1: rewrite (rank_code_lf _ Hlf), (rank_code_f _ Hf); exact Hr.
      ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (14, EVar 36%nat)] 4%nat
      [false] NoReads [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)].
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* the RANK test's Z_BUF_ERROR: strm->msg = z_errmsg[7], return -5      *)
(* ------------------------------------------------------------------ *)

(* the GOT slot deflate loads z_errmsg's address from, and z_errmsg[2 - Z_BUF_ERROR] ("buffer error") *)
Lemma got_errmsg_cell : forall m, rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> cell s6u_segs m (0 + AddrU.a_deflate_2) 8 AddrU.d_z_errmsg.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + AddrU.a_deflate_2))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma errmsg7_cell : forall m, rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> cell s6u_segs m (0 + (AddrU.d_z_errmsg + 56)) 8 AddrU.d_lit_zerr_buffer_error.
Proof.
  intros m HR. unfold cell.
  rewrite (rdn_ext s6u_segs 8 m (fun _ => None) (zw (0 + (AddrU.d_z_errmsg + 56)))); [| rewrite u_zw_small by lia; lia |].
  - match goal with |- ?l = _ => let v := eval vm_compute in l in transitivity v; [vm_compute; reflexivity|] end. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

Lemma zsl_upd_msg : forall mem' strm' p' S' st v,
  zsl_scalars s6u_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6u_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof.
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6u_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_io : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msg : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_io (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msg m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* +0x150 with pending = 0, no input, flush <> FINISH and RANK(flush) <= RANK(old flush): ERR_RETURN(strm, Z_BUF_ERROR) *)
Lemma rerr_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 14 = zw 0 -> getr regs 12 = zw (ds_last_flush ds) -> getr regs 11 = zw flush ->
  0 <= flush <= 5 -> flush <> 4 -> - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 -> RANK flush <= RANK (ds_last_flush ds) ->
  rom_clear m AddrU.img_lo AddrU.a___init_ssp_1 -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrU.d_lit_zerr_buffer_error ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x14c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)))
    /\ HREGS R /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P14 P12 P11 Hf Hf4 Hlf Hrk HR0 HMSG. open_di HDI. open_hregs HRG.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg7_cell m HR0) as CE.
  (* the symex reads at a literal address: fold the table sum *)
  let a' := eval vm_compute in (AddrU.d_z_errmsg + 56) in
  change (cell s6u_segs m (0 + a') 8 AddrU.d_lit_zerr_buffer_error) in CE.
  rewrite <- zw_mod in P12.
  pose proof (Z.mod_pos_bound (ds_last_flush ds) (2 ^ 64) ltac:(lia)) as Hlb.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (11, EVar 34%nat); (12, EVar 36%nat); (14, ELit 0)] 48%nat
    [true; false; false; false; false; true] [RVal (ELit AddrU.d_z_errmsg); RVal (ELit AddrU.d_lit_zerr_buffer_error)]
    [(36%nat, 2 ^ 64)] [ds_last_flush ds mod 2 ^ 64].
  1: apply Defl6u_2.rank_chk1; exact Hlf.
  1: apply Defl6u_2.rank_chk2; exact Hlf.
  1: rewrite (rank_code_lf _ Hlf), (rank_code_f _ Hf); exact Hrk.
  lazymatch type of Hms with
  | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
      pose proof (DI_st_msg m1 M0 X (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1
  end.
  rewrite HMSG in HD1.
  ex2. split; [exact Hms|]. split; [exact HD1|]. split; [hregs_via HRG Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
