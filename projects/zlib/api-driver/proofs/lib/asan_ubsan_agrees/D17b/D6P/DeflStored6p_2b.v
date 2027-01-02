(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the inlined
   read_buf(strm, next_out, len) of the copy loop (rb1 .. rb4: the avail_in store and the memcpy, the checksum at wrap 1,
   next_in / total_in) and the emit after it (b7: next_out / avail_out / total_out). Kit from DeflStored6p_1
   (                  ). NEW.
              (          , zlib 1.4,                         ): the same blocks on the 1.4 code. len is in s1 (x9) and
   the inlined read_buf keeps strm in s6 (x22); read_buf starts at +0x30c; the emit reloads s6 / s3 at +0xd0 and
   starts at +0xd8. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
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
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register and frame invariants (set by the prologue) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: SP+32 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: SP+48 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_1.FRM ds flush sp).
Local Abbreviation FRM_keep := (DeflStored6p_1.FRM_keep ROM mem S p zp ds flush ra sp HH).
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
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
            | apply even_plus_shl1; [assumption | lia | nf; lia]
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
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

(* the frame cells in m, from FRM on the DI base *)
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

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
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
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

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.


Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* the bytes the inlined read_buf moves: n = min(avail_in, len) *)
Definition rb_nP (X : deflate_state) (len : Z) : Z :=
  if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X).

Definition rb_io (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Lemma ss_ss : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof using . intros [] a b. reflexivity. Qed.

(* a 4-byte store of a value equal mod 2^32 *)
Lemma le4_eqm : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof using . intros a b E. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). exact E. Qed.

(* ------------------------------------------------------------------ *)
(* +0x30c (1.4; len <> 0, len in s1): s6 = strm, n = s5 = min(avail_in (lw), len), s3 = next_out; avail_in == 0 ?
   +0xd8 : avail_in -= n, memcpy(next_out, next_in, n) ret +0x348 (s4 = zext n) *)
(* ------------------------------------------------------------------ *)

Definition rb1_pc (X : deflate_state) (len : Z) : word :=
  if rb_nP X len =? 0 then ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) else ((waddr! AddrP.f_memcpy) : word).

Lemma rb1_blk : forall regs m1 m X len,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> 0 < len < 65536 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_nP X len <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x30c)) : word) m s6p_rom) (mkst R (rb1_pc X len) M s6p_rom)
    /\ DI m1 M (if rb_nP X len =? 0 then X
                else set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - rb_nP X len)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 9 = zw len /\ getr R 22 = zw strm
    /\ getr R 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 21 = zw (rb_nP X len)
    /\ (rb_nP X len <> 0 ->
        getr R 20 = zw (rb_nP X len) /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
        /\ getr R 11 = zw (INP + cs_next_in (ds_strm X)) /\ getr R 12 = zw (rb_nP X len)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x348)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len HDI HRG P9 Hl Hai Hni Hnl. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (wf_ao _ HWF) as Wao. rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  unfold rb1_pc, rb_nP in *.
  Local Ltac rb1_run dirs len X :=
    run 20%nat dirs [RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)] [(9, EVar 34%nat)]
      [(34%nat, 65536); (35%nat, 2 ^ 63); (36%nat, 2 ^ 32); (37%nat, 2 ^ 63 + 1); (38%nat, 2 ^ 63)]
      [len; strm; cs_avail_in (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); INP + cs_next_in (ds_strm X)] X.
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) len) as [T1|T1].
  - replace (if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X)) with (cs_avail_in (ds_strm X)) in *
      by (destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [T2|T2].
    + rb1_run [true; true] len X.
      ex2. split; [exact Hms|]. split; [the_DI|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
      split; [intros Hc; exfalso; lia | fr_weak Hfr].
    + rb1_run [true; false] len X.
      rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
      lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
        pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                      (cset_avail_in (ds_strm X) v) 8 4%nat v HDI
                      (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) v Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                      ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa
      end.
      ex2. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDIa | f_equal; f_equal; lia]|].
      split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
      split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
  - replace (if len <? cs_avail_in (ds_strm X) then len else cs_avail_in (ds_strm X)) with len in *
      by (destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    rewrite (proj2 (Z.eqb_neq len 0)) by lia.
    (* avail_in is loaded with lw: its unsigned 64-bit view is >= len and nonzero *)
    pose proof (DeflSlow6_2p.sx32_u64_ge (cs_avail_in (ds_strm X)) len ltac:(lia) ltac:(lia) ltac:(lia)) as Hsx1.
    pose proof (DeflSlow6_2p.sx32_u64_nz (cs_avail_in (ds_strm X)) ltac:(lia)) as Hsx2.
    rb1_run [false; false] len X.
    rewrite ?DeflSlow6_2p.le_bytes_sx32 in Hms. clear_aparts.
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?v)) _) =>
      try (rewrite (le4_eqm v (cs_avail_in (ds_strm X) - len)) in Hms
             by (rewrite ?szwrap_mod; rewrite ?Zminus_mod_idemp_l; rewrite <- ?Zminus_mod; try reflexivity;
                 apply szwrap_eqm'; lia))
    end.
    pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X
                  (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - len)) 8 4%nat (cs_avail_in (ds_strm X) - len) HDI
                  (zsl_upd_avail_in DPImg.psegs m strm zp S (ds_strm X) (cs_avail_in (ds_strm X) - len) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDIa.
    ex2. split; [exact Hms|]. split; [exact HDIa|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]).
    split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x348 (memcpy returned; 1.4: strm in s6): wrap (state->wrap) == 2 ? the crc32 branch +0xa4 :
   wrap == 1 ? adler32(strm->adler, next_out, n) ret +0x370 : +0xb8 (wrap 0) *)
(* ------------------------------------------------------------------ *)

Definition rbb_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrP.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! (AddrP.f_deflate_stored + 0xa4)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word).

(*         (E14c-P): and wrap 2: `beq wrap, 2` taken, to the crc32 branch at +0xa4 (a stop of dsCp) *)
Lemma rb2_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 19 = zw buf -> getr regs 21 = zw n ->
  0 <= ds_wrap X <= 2 -> 0 <= buf < 2 ^ 63 -> 0 < n < 65536 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x348)) : word) m s6p_rom) (mkst R (rbb_pc X) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw buf /\ getr R 21 = zw n
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x370)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P19 P21 Hw Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) C56. zs_cell Zs (@zsl_adler) C96. pose proof (ds6p_wrap _ _ _ _ Hsc) as C48.
  unfold rbb_pc.
  Local Ltac rbb_run dirs rds buf n X :=
    run 12%nat dirs rds [(22, EVar 34%nat); (19, EVar 35%nat); (21, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 65536); (37%nat, 3); (38%nat, 2 ^ 64)]
      [strm; buf; n; ds_wrap X; cs_adler (ds_strm X)] X.
  Local Ltac rbb_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]);
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_wrap X) 1) as [T|T]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [T2|T2]].
  - rbb_run [false; false] [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)] buf n X. rbb_fin HRG Hms HR Hfr.
  - rbb_run [true] [RVal (EVar 32); RVal (EVar 37)] buf n X. rbb_fin HRG Hms HR Hfr.
  - rbb_run [false; true] [RVal (EVar 32); RVal (EVar 37)] buf n X. rbb_fin HRG Hms HR Hfr.
Qed.

(*         (E14c-P): +0xa4: a0 := strm->adler, a1 := next_out, a2 := n, jal crc32 (ra := +0xb4) *)
Lemma rb2c_blk : forall regs m1 m X buf n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 19 = zw buf -> getr regs 21 = zw n ->
  0 <= buf < 2 ^ 63 -> 0 < n < 65536 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xa4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_crc32) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw buf /\ getr R 21 = zw n
    /\ getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw n
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0xb4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X buf n HDI HRG P9 P19 P21 Hbuf Hn Had. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) C96.
  run 6%nat NoDirs [RVal (EVar 37)] [(22, EVar 34%nat); (19, EVar 35%nat); (21, EVar 36%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 65536); (37%nat, 2 ^ 64)]
    [strm; buf; n; cs_adler (ds_strm X)] X.
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x370 (adler32 returned): j +0xb4, strm->adler := a0; on to +0xb8 *)
(* ------------------------------------------------------------------ *)

(*         (E14c-P): +0xb4 (crc32 returned): strm->adler := a0; on to +0xb8 *)
Lemma rb3c_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xb4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X A HDI HRG P9 P10 HA. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(22, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler DPImg.psegs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

Lemma rb3_blk : forall regs m1 m X A,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x370)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6p_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  (* 1.4: +0xb4 is a stop of dsCp, so the j stops there and rb3c_blk does the store *)
  intros regs m1 m X A HDI HRG P9 P10 HA. pose proof HDI as HDI0. open_di HDI. open_hregs HRG.
  run 4%nat NoDirs NoReads [(22, EVar 34%nat); (10, EVar 35%nat)] [(34%nat, 2 ^ 63); (35%nat, 2 ^ 64)] [strm; A] X.
  assert (HRG1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R) by (hregs_via HRG Hfr).
  assert (Q22 : getr R 22 = zw strm) by (reg1 HR Hfr).
  assert (Q10 : getr R 10 = zw A) by (reg1 HR Hfr).
  destruct (rb3c_blk R m1 m X A HDI0 HRG1 Q22 Q10 HA) as (R2 & Hms2 & HDI2 & HRG2 & Hfr2).
  exists R2. split; [eapply msteps_trans; [exact Hms | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
  intros r Hr. rewrite (Hfr2 r Hr). apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xb8: next_in += n, total_in += n (s4 = zext n); +0xd0 (1.4): s6 = strm, s3 = next_out (reloaded); on to +0xd8 *)
(* ------------------------------------------------------------------ *)

Lemma rb4_blk : forall regs m1 m X n,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 22 = zw strm -> getr regs 20 = zw n -> 0 < n < 65536 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  let M := wbytes (wbytes m (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + n))))
                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + n))) in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xb8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (rb_io (ds_strm X) n))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R /\ getr R 22 = zw strm /\ getr R 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
    /\ (forall r : reg, reg_in r [10; 11; 19; 22]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X n HDI HRG P9 P20 Hn Hni Hnl Hti M. subst M. open_di HDI. open_hregs HRG.
  pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16. zs_cell Zs (@zsl_next_out) C24.
  rewrite Ein in Hnl. apartF 1%nat 6%nat A16.
  run 12%nat NoDirs [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 38)] [(22, EVar 34%nat); (20, EVar 35%nat)]
    [(34%nat, 2 ^ 63); (35%nat, 65536); (36%nat, 2 ^ 63); (37%nat, 2 ^ 64); (38%nat, 2 ^ 63 + 1)]
    [strm; n; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))] X.
  replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm X) + n) with (INP + (cs_next_in (ds_strm X) + n)) in Hms by lia.
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + n) (wrap64 (cs_total_in (ds_strm X) + n))) in Hms
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + n))
                0 8%nat (INP + (cs_next_in (ds_strm X) + n)) HDI
                (zsl_upd_next_in DPImg.psegs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + n) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 _ _ (rb_io (ds_strm X) n)
                16 8%nat (wrap64 (cs_total_in (ds_strm X) + n)) HDI1
                (zsl_upd_total_in DPImg.psegs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + n)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  ex1. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDI2 | rewrite ss_ss; reflexivity]|].
  split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0xd8 (the copied bytes at next_out = s3; 1.4: len in s1, zero-extended in place): next_out += len,
   avail_out -= len, total_out += len (the emit, DeflStoredCall6p.emit_finish); on to the loop test +0x100 *)
(* ------------------------------------------------------------------ *)

Lemma b7_blk : forall regs m1 m X len (src : arr) (so : Z),
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> getr regs 22 = zw strm ->
  getr regs 19 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  0 < len < 65536 -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  cells DPImg.psegs m (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) 1 1 len
    (fun i => bnth (fbytes (arr_get src) so (Z.to_nat len)) (Z.to_nat i)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0xd8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x100)) : word) M s6p_rom)
    /\ DI m1 M (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) (arr_slice src so len)) (cs_avail_out (ds_strm X) - len))
                                           (wrap64 (cs_total_out (ds_strm X) + len))))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_2b.FXG.Walk.HREGS R
    /\ (forall r : reg, reg_in r [9; 10; 11; 19]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len src so HDI HRG P27 P9 P19 Hl Hla Hso Htot Hcl. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_out) C32. zs_cell Zs (@zsl_total_out) C40.
  pose proof (wf_ao _ HWF) as Wao.
  run 16%nat NoDirs [RVal (EVar 37); RVal (EVar 38)] [(9, EVar 34%nat); (22, EVar 35%nat); (19, EVar 36%nat)]
    [(34%nat, 65536); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63 + 1); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64)]
    [len; strm; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); cs_avail_out (ds_strm X); cs_total_out (ds_strm X)] X.
  rewrite DeflSlow6_2p.le_bytes_sx32 in Hms.
  pose proof (DeflStoredCall6p.emit_finish ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH m1 m X src so (Z.to_nat len)
                (cs_total_out (ds_strm X) + len) HDI) as HE.
  cbv zeta in HE. rewrite !Z2Nat.id in HE by lia.
  specialize (HE Hcl ltac:(lia) ltac:(lia) Hso ltac:(lia) eq_refl).
  ex2. split; [exact Hms|]. split; [exact HE|]. split; [hregs_via HRG Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
