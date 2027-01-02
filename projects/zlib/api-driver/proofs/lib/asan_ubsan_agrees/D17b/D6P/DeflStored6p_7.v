(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the model's
   deflate_stored_mid up to deflate_stored_fin's high_water step: +0x484 -> +0x608, as D6U/DeflStored6u_A. [MID2] /
   [MRD] / [SL3] name deflate_stored_mid's and deflate_stored_slide's lets ([mid_split], [slide_split] by the kernel's
   conversion at Qed); the slide (memcpy through DeflStoredCall6p.call_mcwin), have = MIN(have, avail_in), and the
   INLINED read_buf into the window (DeflStored6p_6's m3_rd .. m9: the copy through call_mcwin, adler32 through the
   adler32_run6p contract on the 32-byte callee frame;        's E14c: at wrap 2, crc32 through Crc6p.crc32_run6p_rl on
   crc32_z's 80-byte frame). Kit from DeflStored6p_1 (                  ). NEW. *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2b DeflStored6p_3 DeflStored6p_4 DeflStored6p_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Crc6p.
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
Proof. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof. destruct (flush =? 4); lia. Qed.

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
Proof. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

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

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation call_mcwin := (DeflStoredCall6p.call_mcwin ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH).
Local Abbreviation rdn_window := (DeflStoredCall6p.rdn_window ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).
Local Abbreviation rdn_input := (DeflStoredCall6p.rdn_input ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).
Local Abbreviation DI_agree_frame := (DeflStoredCall6p.DI_agree_frame ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p HH).
Local Abbreviation m1_noslide := (DeflStored6p_6.m1_noslide ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m1_slide_blk := (DeflStored6p_6.m1_slide_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m2_blk := (DeflStored6p_6.m2_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m3_zero := (DeflStored6p_6.m3_zero ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m3_rd := (DeflStored6p_6.m3_rd ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m6_blk := (DeflStored6p_6.m6_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m7_blk := (DeflStored6p_6.m7_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m8_blk := (DeflStored6p_6.m8_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m9_blk := (DeflStored6p_6.m9_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation m5_blk := (DeflStored6p_6.m5_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation e9_st := DeflStored6p_4.e9_st.
Local Abbreviation e3_st := DeflStored6p_4.e3_st.
Local Abbreviation mhave := DeflStored6p_6.mhave.
Local Abbreviation m3_have := DeflStored6p_6.m3_have.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(* ------------------------------------------------------------------ *)
(* read_buf into the window, as the code does it (D6U/ReadBuf6u.read_buf_win_eq on P's names) *)
(* ------------------------------------------------------------------ *)

Lemma read_buf_win_eqP : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if DeflStored6p_2b.rb_nP X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (DeflStored6p_2b.rb_nP X size))))
          (DeflStored6p_3.rbx_cs (ds_strm X) (ds_wrap X) (DeflStored6p_2b.rb_nP X size)),
   DeflStored6p_2b.rb_nP X size).
Proof.
  intros X off size Hw. unfold read_buf, DeflStored6p_2b.rb_nP, DeflStored6p_3.rbx_cs, DeflStored6p_2b.rb_io. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

Lemma sws_sw : forall X a w b, set_strm (set_window (set_strm X a) w) b = set_strm (set_window X w) b.
Proof. intros [] a w b. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* deflate_stored_mid and deflate_stored_slide through names (D6U/DeflStored6u_A's text) *)
(* ------------------------------------------------------------------ *)

Definition MRD (s : deflate_state) (have : Z) : deflate_state :=
  if negb (Z.eqb have 0) then
    let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
    let s := set_strstart s (ds_strstart s + have) in
    set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s)))
  else s.

Definition MSC (s : deflate_state) : bool := Z.ltb (mhave s) (cs_avail_in (ds_strm s)) && Z.leb (ds_w_size s) (ds_block_start s).

Definition MID2 (s : deflate_state) : deflate_state * block_state :=
  let '(s, have) := if MSC s then deflate_stored_slide s (mhave s) else (s, mhave s) in
  let have := if Z.ltb (cs_avail_in (ds_strm s)) have then cs_avail_in (ds_strm s) else have in
  deflate_stored_fin (MRD s have) flush.

(* the state deflate_stored_fin starts from *)
Definition MIDS (s : deflate_state) : deflate_state :=
  let '(s, have) := if MSC s then deflate_stored_slide s (mhave s) else (s, mhave s) in
  MRD s (m3_have s have).

Lemma mid_split : forall s, deflate_stored_mid s flush = MID2 s.
Proof. intros s. kref. Qed.

Lemma mid2_fin : forall s, MID2 s = deflate_stored_fin (MIDS s) flush.
Proof.
  intros s. unfold MID2, MIDS. destruct (MSC s); [destruct (deflate_stored_slide s (mhave s)) |]; reflexivity.
Qed.

Definition SL3 (s : deflate_state) : deflate_state :=
  let s := set_block_start s (ds_block_start s - ds_w_size s) in
  let s := set_strstart s (ds_strstart s - ds_w_size s) in
  set_window s (arr_blit (ds_window s) 0 (ds_window s) (ds_w_size s) (ds_strstart s)).
Definition SLM (s : deflate_state) : deflate_state := if Z.ltb (ds_matches s) 2 then set_matches s (ds_matches s + 1) else s.

Lemma slide_split : forall s h, deflate_stored_slide s h = (e3_st (SL3 s), wrap32 (h + ds_w_size (SLM (SL3 s)))).
Proof. intros s h. kref. Qed.

Lemma slm_ws : forall s, ds_w_size (SLM s) = ds_w_size s.
Proof. intros s. unfold SLM. destruct (_ <? _); reflexivity. Qed.

Lemma blit_get' : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_blit w off a src n) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; lia.
Qed.

Lemma upd_slice_get' : forall (w a : arr) off src n i, 0 <= n -> 0 <= i < arr_len w ->
  arr_get (arr_upd w off (arr_slice a src n)) i = if (off <=? i) && (i <? off + n) then arr_get a (src + (i - off)) else arr_get w i.
Proof.
  intros w a off src n i Hn Hi. rewrite (arr_get_upd _ _ _ _ 0). rewrite arr_slice_length. unfold arr_inb.
  destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.max 0 n)), (Z.ltb_spec i (off + n)), (Z.leb_spec 0 i), (Z.ltb_spec i (arr_len w));
    cbn [andb]; try reflexivity; try lia.
  unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia.
Qed.

Lemma e3_keep' : forall {A} (f : deflate_state -> A), (forall X v, f (set_matches X v) = f X) -> (forall X v, f (set_insert X v) = f X) ->
  forall X, f (e3_st X) = f X.
Proof.
  intros A f Hm Hi X. unfold DeflStored6p_4.e3_st. cbv zeta.
  destruct (ds_matches X <? 2); destruct (_ <? _); rewrite ?Hi, ?Hm; reflexivity.
Qed.

Lemma e3_ins' : forall X, 0 <= ds_insert X <= 2 * ws -> 0 <= ds_strstart X -> 0 <= ds_insert (e3_st X) <= 2 * ws.
Proof.
  intros X Hi Hs. unfold DeflStored6p_4.e3_st. cbv zeta.
  destruct (ds_matches X <? 2);
    [ destruct (Z.ltb_spec (ds_strstart (set_matches X (ds_matches X + 1))) (ds_insert (set_matches X (ds_matches X + 1))))
    | destruct (Z.ltb_spec (ds_strstart X) (ds_insert X)) ]; cbn [ds_strstart ds_insert set_matches set_insert] in *; lia.
Qed.

Lemma m3_have_le : forall X h, 0 <= h -> 0 <= cs_avail_in (ds_strm X) -> 0 <= m3_have X h <= h /\ m3_have X h <= cs_avail_in (ds_strm X).
Proof. intros X h H0 H1. unfold DeflStored6p_6.m3_have. destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia. Qed.

(* the read_buf facts the read part needs, for the state it reads into *)
Definition RBOK (X : deflate_state) (n : Z) : Prop :=
  0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X))
  /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
  /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256).

(* ------------------------------------------------------------------ *)
(* +0x4f4 -> +0x608: have = MIN(have, avail_in), the inlined read_buf into the window, strstart, insert, high_water *)
(* ------------------------------------------------------------------ *)

Lemma mid_read_run : forall regs m1 m X h ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS regs -> getr regs 18 = zw h -> getr regs 11 = zw (ds_strstart X) ->
  0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X -> ds_strstart X + m3_have X h <= 2 * ws ->
  0 <= ds_insert X <= 2 * ws -> ds_w_size X = ws -> 0 <= ds_high_water X < 2 ^ 63 -> (m3_have X h <> 0 -> RBOK X (m3_have X h)) ->
  exists R M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x568)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) M s6p_rom)
    /\ DI m1 M (e9_st (MRD X (m3_have X h))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart (MRD X (m3_have X h)))
    /\ getr R 11 = zw (ds_strstart (MRD X (m3_have X h))) /\ getr R 16 = zw flush)
    /\ K34 regs R.
Proof.
  intros regs m1 m X h ln HDI HFR HRG P18 P11 Hh Hai Hss Hsh Hins Ews Hhw HRB.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  pose proof (m3_have_le X h ltac:(lia) ltac:(lia)) as (Hh2a & Hh2b).
  destruct (Z.eq_dec (m3_have X h) 0) as [Z0|Z0].
  - destruct (m3_zero regs m1 m X h HDI HRG P18 Hh Hai Z0) as (R1 & Hms1 & HRG1 & Hfr1).
    assert (EM : MRD X (m3_have X h) = X) by (rewrite Z0; reflexivity).
    rewrite EM.
    destruct (m5_blk R1 m1 m X ln HDI HFR HRG1 ltac:(rewrite (Hfr1 11%bv eq_refl); exact P11) Hhw ltac:(lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & A10 & A16 & Hfr5).
    exists R5, M5. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|]. split; [exact HDI5|]. split; [exact HRG5|]. split; [exact A10|]. split; [rewrite (Hfr5 11%bv eq_refl), (Hfr1 11%bv eq_refl); exact P11 | exact A16].
  - destruct (HRB Z0) as (Hni & Hnl & Hw & Hcan & Had & Hti & Hib).
    pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
    pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
    unfold DSTORED_FRAME6p in Hsp.
    apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
    assert (Hnl' : cs_next_in (ds_strm X) + m3_have X h <= arr_len (cs_input (ds_strm ds))) by (rewrite <- Ein; exact Hnl).
    destruct (m3_rd regs m1 m X h HDI HRG P18 P11 Hh Hai ltac:(lia) Hsh Hni Hnl Z0)
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A9 & A18 & A19 & A20 & A10 & A11 & A12 & A1 & Hfr1).
    set (X1 := set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - m3_have X h))) in *.
    assert (Lw1 : arr_len (ds_window X1) = 2 * ws) by exact Lw.
    destruct (call_mcwin R1 m1 M1 X1 (ds_strstart X) (INP + cs_next_in (ds_strm X)) (arr_get (cs_input (ds_strm X)))
                (cs_next_in (ds_strm X)) (m3_have X h) ((waddr! (AddrP.f_deflate_stored + 0x5ac)) : word)
                (arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (m3_have X h)))
                HDI1 ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 A12
                (rdn_input m1 M1 X1 (cs_next_in (ds_strm X)) (m3_have X h) HDI1 Hni ltac:(lia) Hnl)
                ltac:(lia) ltac:(lia) ltac:(lia) Hss ltac:(lia) Hsh
                ltac:(intros j Hj; apply Hib; lia)
                ltac:(rewrite arr_len_upd; reflexivity)
                ltac:(intros i Hi; apply upd_slice_get'; lia))
      as (R2 & Hms2 & HDI2 & Hfr2).
    assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat (m3_have X h))) in *.
    assert (Hlb : length bs = Z.to_nat (m3_have X h)) by (subst bs; apply fbytes_length).
    set (X2 := set_window X1 (arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (m3_have X h)))) in *.
    set (M2 := wbytes M1 (zw (W + ds_strstart X)) bs) in *.
    destruct (m6_blk R2 m1 M2 X2 (W + ds_strstart X) (m3_have X h) HDI2 HRG2
                ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20)
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) Hw ltac:(lia) ltac:(lia) Had)
      as (R3 & Hms3 & HRG3 & C9 & C20 & C18 & Hadl & Hfr3).
    unfold DeflStored6p_6.m6_pc in Hms3. change (ds_wrap X2) with (ds_wrap X) in Hms3, Hadl.
    assert (C19 : getr R3 19 = zw (m3_have X h)) by (rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl); exact A19).
    assert (Hrn : DeflStored6p_2b.rb_nP X (m3_have X h) = m3_have X h)
      by (unfold DeflStored6p_2b.rb_nP; destruct (Z.ltb_spec (m3_have X h) (cs_avail_in (ds_strm X))); lia).
    assert (Erw := read_buf_win_eqP X (ds_strstart X) (m3_have X h) Hw).
    rewrite Hrn, (proj2 (Z.eqb_neq _ 0) Z0) in Erw.
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (m3_have X h)).
    { subst bs. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
    + (* wrap 1: adler32 over the window bytes just copied *)
      try rewrite (proj2 (Z.eqb_eq _ _) W1) in Hms3.
      destruct (Hadl W1) as (D10 & D11 & D12 & D1).
      pose proof HRG3 as (_ & Q2 & _).
      pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & (_ & HRD2 & _ & MF2 & _) & _) & _). unfold mapped in MF2.
      assert (Hrd0 : rdn DPImg.psegs M2 (zw (W + ds_strstart X)) (length bs) = Some bs).
      { subst M2. pose proof (rdn_wbytes_hit DPImg.psegs bs M1 (zw (W + ds_strstart X))) as H.
        rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
      assert (Ha0 : 0 <= cs_adler (ds_strm X) < 2 ^ 64) by lia.
      assert (Hb1 : 1 <= W + ds_strstart X) by lia.
      assert (Hb2 : W + ds_strstart X + Z.of_nat (length bs) < 2 ^ 64) by (rewrite Hlb; lia).
      assert (Hb3 : Z.of_nat (length bs) < 2 ^ 32) by (rewrite Hlb; lia).
      assert (Hf1 : ADLER_FR6p <= SP) by (unfold ADLER_FR6p; lia).
      assert (Hf2 : SP < 2 ^ 63) by lia.
      assert (Hf3 : mapped M2 (SP - ADLER_FR6p) ADLER_FR6p).
      { unfold mapped, ADLER_FR6p. intros x Hx. apply MF2. unfold DSTORED_FRAME6p. lia. }
      assert (Hf4 : 1 <= Z.of_nat (length bs) -> W + ds_strstart X + Z.of_nat (length bs) <= SP - ADLER_FR6p \/ SP <= W + ds_strstart X)
        by (unfold ADLER_FR6p; rewrite Hlb; lia).
      assert (Hret4 : ret_ok ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word)) by (apply ret_ok_even; reflexivity).
      assert (D12' : reg_get R3 12 = zw (Z.of_nat (length bs))) by (rewrite Hlb, Z2Nat.id by lia; exact D12).
      destruct (ADLER M2 R3 (cs_adler (ds_strm X)) (W + ds_strstart X) bs SP ((waddr! (AddrP.f_deflate_stored + 0x5d4)) : word)
                  Hrd0 Ha0 (Hcan W1) Hb1 Hb2 Hb3 Hf1 Hf2 Hf3 Hf4 HRD2 Hret4 D1 Q2 D10 D11 D12')
        as (R4 & m4 & Hms4 & E10 & E2 & Hfr4 & Hag4 & Hgr4).
      symex_pc_lit_in Hms4.
      unfold ADLER_FR6p in Hag4. replace (SP - 32) with (sp - 192) in Hag4 by lia.
      pose proof (DI_agree_frame m1 M2 m4 _ (sp - 192) 32 HDI2 Hag4 ltac:(unfold DSTORED_FRAME6p; lia)
                    ltac:(unfold DSTORED_FR6p; lia) ltac:(lia) Hgr4) as HDI4.
      set (A := adler32_upd (cs_adler (ds_strm X)) (bZ bs)).
      assert (EA : getr R4 10 = zw A).
      { change (reg_get R4 10 = zw A). rewrite E10. unfold A, adler32_upd.
        rewrite (adler32_z_spec_canon _ (W + ds_strstart X) bs (Hcan W1)) by lia. reflexivity. }
      assert (HA : 0 <= A < 2 ^ 64).
      { pose proof (adler32_model_canon (cs_adler (ds_strm X)) (bZ bs)) as ((Hn0 & Hn1) & _ & _). unfold A, adler32_upd. lia. }
      assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R4) by (apply (HREGS_via3 _ _ _ HRG3 Hfr4); reflexivity).
      destruct (m7_blk R4 m1 m4 X2 HDI4 HRG4) as (R5 & Hms5 & HRG5 & Hfr5).
      destruct (m8_blk R5 m1 m4 X2 A HDI4 HRG5 ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact C9)
                  ltac:(rewrite (Hfr5 10%bv eq_refl); exact EA) HA)
        as (R6 & Hms6 & HDI6 & HRG6 & Hfr6).
      set (X3 := set_strm X2 (cset_adler (ds_strm X2) A)) in *.
      destruct (m9_blk R6 m1 _ X3 (m3_have X h) HDI6 HRG6
                  ltac:(rewrite (Hfr6 9%bv eq_refl), (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact C9)
                  ltac:(rewrite (Hfr6 19%bv eq_refl), (Hfr5 19%bv eq_refl), (Hfr4 19%bv eq_refl); exact C19)
                  ltac:(rewrite (Hfr6 18%bv eq_refl), (Hfr5 18%bv eq_refl), (Hfr4 18%bv eq_refl); exact C18)
                  ltac:(lia) Hni Hnl Hti Hss ltac:(change (ds_strstart X + m3_have X h < 2 ^ 31); lia) Hins)
        as (R7 & M7 & Hms7 & HDI7 & HRG7 & E11 & Hfr7).
      destruct (m5_blk R7 m1 M7 _ ln HDI7 HFR HRG7 E11 Hhw ltac:(change (0 <= ds_strstart X + m3_have X h < 2 ^ 31); lia))
        as (R8 & M8 & Hms8 & HDI8 & HRG8 & F10 & F16 & Hfr8).
      assert (EM : MRD X (m3_have X h) = DeflStored6p_6.m9_st ds X3 (m3_have X h)).
      { unfold MRD. rewrite (proj2 (Z.eqb_neq _ 0) Z0). cbn [negb]. rewrite Erw.
        unfold DeflStored6p_6.m9_st, DeflStored6p_4.e5_ins, X3, X2, X1.
        rewrite DeflStored6p_2b.ss_ss, sws_sw. unfold DeflStored6p_3.rbx_cs. rewrite W1, Z.eqb_refl.
        unfold A. rewrite EbZ. rewrite <- Ews. kref. }
      rewrite EM.
      exists R8, M8. split; [| k34_chain].
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
              eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|];
              eapply msteps_trans; [exact Hms7 | exact Hms8]|].
      split; [exact HDI8|]. split; [exact HRG8|]. split; [exact F10|]. split; [rewrite (Hfr8 11%bv eq_refl); exact E11 | exact F16].
    + (*         (E14c-P): wrap 2: +0x5a0, crc32 over the window bytes just copied (Crc6p.crc32_run6p_rl from the DKH's
         rom_local6p; crc32_z's 80 bytes below SP = sp - 240 = sp - K), back at +0x5b0 *)
      try rewrite (proj2 (Z.eqb_neq _ _) W1) in Hms3.
      try rewrite (proj2 (Z.eqb_eq _ _) W2) in Hms3.
      destruct (DeflStored6p_6.m6c_blk ROM mem S p zp ds flush ra sp HH HMB R3 m1 M2 X2 (W + ds_strstart X) (m3_have X h) HDI2 HRG3
                  C9 C20 C18 ltac:(lia) ltac:(lia) Had)
        as (R3c & Hms3c & HRG3c & G9 & G20 & G18 & D10 & D11 & D12 & D1 & Hfr3c).
      pose proof HRG3c as (_ & Q2 & _).
      pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & (_ & HRD2 & _ & MF2 & _) & _) & _). unfold mapped in MF2.
      assert (Hrd0 : rdn DPImg.psegs M2 (zw (W + ds_strstart X)) (length bs) = Some bs).
      { subst M2. pose proof (rdn_wbytes_hit DPImg.psegs bs M1 (zw (W + ds_strstart X))) as H.
        rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
      assert (Ha0 : 0 <= cs_adler (ds_strm X) < 2 ^ 64) by lia.
      assert (Hb1 : 1 <= W + ds_strstart X) by lia.
      assert (Hb2 : W + ds_strstart X + Z.of_nat (length bs) < 2 ^ 64) by (rewrite Hlb; lia).
      assert (Hb3 : Z.of_nat (length bs) < 2 ^ 32) by (rewrite Hlb; lia).
      assert (Hf1 : Crc6p.CRC_FR6P <= SP) by (unfold Crc6p.CRC_FR6P; lia).
      assert (Hf2 : SP < 2 ^ 63) by lia.
      assert (Hf3 : mapped M2 (SP - Crc6p.CRC_FR6P) Crc6p.CRC_FR6P).
      { unfold mapped, Crc6p.CRC_FR6P. intros x Hx. apply MF2. unfold DSTORED_FRAME6p. lia. }
      assert (Hf4 : 1 <= Z.of_nat (length bs) -> W + ds_strstart X + Z.of_nat (length bs) <= SP - Crc6p.CRC_FR6P \/ SP <= W + ds_strstart X)
        by (unfold Crc6p.CRC_FR6P; rewrite Hlb; lia).
      assert (Hret4 : ret_ok ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word)) by (apply ret_ok_even; reflexivity).
      assert (D12' : reg_get R3c 12 = zw (Z.of_nat (length bs))) by (rewrite Hlb, Z2Nat.id by lia; exact D12).
      destruct (Crc6p.crc32_run6p_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) M2 R3c (cs_adler (ds_strm X)) (W + ds_strstart X) bs SP
                  ((waddr! (AddrP.f_deflate_stored + 0x5e8)) : word)
                  Hrd0 Ha0 Hb1 Hb2 Hb3 Hf1 Hf2 Hf3 Hf4 HRD2 Hret4 D1 Q2 D10 D11 D12')
        as (R4 & m4 & Hms4 & E10 & E2 & Hfr4 & Hag4 & Hgr4).
      symex_pc_lit_in Hms4.
      unfold Crc6p.CRC_FR6P in Hag4. replace (SP - 80) with (sp - 240) in Hag4 by lia.
      pose proof (DI_agree_frame m1 M2 m4 _ (sp - 240) 80 HDI2 Hag4 ltac:(unfold DSTORED_FRAME6p; lia)
                    ltac:(unfold DSTORED_FR6p; lia) ltac:(lia) Hgr4) as HDI4.
      set (A := crc32_upd (cs_adler (ds_strm X)) (bZ bs)).
      assert (EA : getr R4 10 = zw A) by (change (reg_get R4 10 = zw A); rewrite E10; reflexivity).
      assert (HA : 0 <= A < 2 ^ 64).
      { assert (Hbb : forall b, In b (bZ bs) -> 0 <= b < 256).
        { intros b Hb. try unfold bZ in Hb. apply in_map_iff in Hb as (x & <- & _).
          pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia. }
        pose proof (crc32_upd_range (cs_adler (ds_strm X)) (bZ bs) Hbb). unfold A. lia. }
      assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R4) by (apply (HREGS_via3 _ _ _ HRG3c Hfr4); reflexivity).
      destruct (m8_blk R4 m1 m4 X2 A HDI4 HRG4 ltac:(rewrite (Hfr4 9%bv eq_refl); exact G9) EA HA)
        as (R6 & Hms6 & HDI6 & HRG6 & Hfr6).
      set (X3 := set_strm X2 (cset_adler (ds_strm X2) A)) in *.
      destruct (m9_blk R6 m1 _ X3 (m3_have X h) HDI6 HRG6
                  ltac:(rewrite (Hfr6 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact G9)
                  ltac:(rewrite (Hfr6 19%bv eq_refl), (Hfr4 19%bv eq_refl), (Hfr3c 19%bv eq_refl); exact C19)
                  ltac:(rewrite (Hfr6 18%bv eq_refl), (Hfr4 18%bv eq_refl); exact G18)
                  ltac:(lia) Hni Hnl Hti Hss ltac:(change (ds_strstart X + m3_have X h < 2 ^ 31); lia) Hins)
        as (R7 & M7 & Hms7 & HDI7 & HRG7 & E11 & Hfr7).
      destruct (m5_blk R7 m1 M7 _ ln HDI7 HFR HRG7 E11 Hhw ltac:(change (0 <= ds_strstart X + m3_have X h < 2 ^ 31); lia))
        as (R8 & M8 & Hms8 & HDI8 & HRG8 & F10 & F16 & Hfr8).
      assert (EM : MRD X (m3_have X h) = DeflStored6p_6.m9_st ds X3 (m3_have X h)).
      { unfold MRD. rewrite (proj2 (Z.eqb_neq _ 0) Z0). cbn [negb]. rewrite Erw.
        unfold DeflStored6p_6.m9_st, DeflStored6p_4.e5_ins, X3, X2, X1.
        rewrite DeflStored6p_2b.ss_ss, sws_sw. unfold DeflStored6p_3.rbx_cs.
        rewrite (proj2 (Z.eqb_neq _ _) W1), W2, Z.eqb_refl.
        unfold A. rewrite EbZ. rewrite <- Ews. kref. }
      rewrite EM.
      exists R8, M8. split; [| k34_chain].
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
              eapply msteps_trans; [exact Hms3c|]; eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms6|];
              eapply msteps_trans; [exact Hms7 | exact Hms8]|].
      split; [exact HDI8|]. split; [exact HRG8|]. split; [exact F10|]. split; [rewrite (Hfr8 11%bv eq_refl); exact E11 | exact F16].
    + (* wrap 0: no checksum *)
      try rewrite (proj2 (Z.eqb_neq _ _) W1) in Hms3.
      try rewrite (proj2 (Z.eqb_neq _ _) W2) in Hms3.
      destruct (m9_blk R3 m1 M2 X2 (m3_have X h) HDI2 HRG3 C9 C19 C18
                  ltac:(lia) Hni Hnl Hti Hss ltac:(change (ds_strstart X + m3_have X h < 2 ^ 31); lia) Hins)
        as (R7 & M7 & Hms7 & HDI7 & HRG7 & E11 & Hfr7).
      destruct (m5_blk R7 m1 M7 _ ln HDI7 HFR HRG7 E11 Hhw ltac:(change (0 <= ds_strstart X + m3_have X h < 2 ^ 31); lia))
        as (R8 & M8 & Hms8 & HDI8 & HRG8 & F10 & F16 & Hfr8).
      assert (EM : MRD X (m3_have X h) = DeflStored6p_6.m9_st ds X2 (m3_have X h)).
      { unfold MRD. rewrite (proj2 (Z.eqb_neq _ 0) Z0). cbn [negb]. rewrite Erw.
        unfold DeflStored6p_6.m9_st, DeflStored6p_4.e5_ins, X2, X1.
        rewrite sws_sw. unfold DeflStored6p_3.rbx_cs. rewrite (proj2 (Z.eqb_neq _ _) W1), (proj2 (Z.eqb_neq _ _) W2).
        rewrite <- Ews. kref. }
      rewrite EM.
      exists R8, M8. split; [| k34_chain].
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
              eapply msteps_trans; [exact Hms7 | exact Hms8]|].
      split; [exact HDI8|]. split; [exact HRG8|]. split; [exact F10|]. split; [rewrite (Hfr8 11%bv eq_refl); exact E11 | exact F16].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x484 -> +0x608                                                    *)
(* ------------------------------------------------------------------ *)

(* the count the read part reads *)
Definition MIDN (X : deflate_state) : Z :=
  m3_have (if MSC X then e3_st (SL3 X) else X) (if MSC X then mhave X + ds_w_size X else mhave X).

Definition MPRE (X : deflate_state) : Prop :=
  ds_window_size X = 2 * ws /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X <= 2 * ws
  /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32
  /\ 0 <= ds_insert X <= 2 * ws /\ 0 <= ds_matches X < 2 ^ 31 /\ 0 <= ds_high_water X < 2 ^ 63
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window X) j < 256)
  /\ 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= arr_len (cs_input (ds_strm X))
  /\ 0 <= ds_wrap X <= 2 /\ (MIDN X <> 0 -> ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
  /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256).

Lemma mid_run : forall regs m1 m X ln,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart X) -> MPRE X ->
  exists R M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x4f8)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) M s6p_rom)
    /\ DI m1 M (e9_st (MIDS X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R /\ getr R 10 = zw (ds_strstart (MIDS X))
    /\ getr R 11 = zw (ds_strstart (MIDS X)) /\ getr R 16 = zw flush)
    /\ K34 regs R.
Proof.
  intros regs m1 m X ln HDI HFR HRG P11 (Hwsz & Hbs & Hss & Hai & Hins & Hmt & Hhw & Hwb & Hni & Hnl & Hw & Hcan & Had & Hti & Hib).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _)) & (Ews & _ & _)).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  assert (Emh : mhave X = 2 * ws - ds_strstart X) by (unfold DeflStored6p_6.mhave; rewrite Hwsz, wrap32_mod, Z.mod_small by lia; reflexivity).
  unfold MIDS. destruct (MSC X) eqn:Hsc.
  - (* the slide *)
    pose proof Hsc as Hsc'. unfold MSC in Hsc'. apply andb_prop in Hsc'. destruct Hsc' as [Hs1 Hs2].
    apply Z.ltb_lt in Hs1. apply Z.leb_le in Hs2. rewrite Ews in Hs2.
    destruct (m1_slide_blk regs m1 m X HDI HRG P11 ltac:(lia) ltac:(lia) Hai ltac:(lia)
                ltac:(unfold DeflStored6p_6.m1_slide; unfold MSC in Hsc; rewrite Ews in Hsc; exact Hsc))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A18 & A10 & A11 & A12 & A1 & Hfr1).
    set (X1 := set_strstart (set_block_start X (ds_block_start X - ws)) (ds_strstart X - ws)) in *.
    destruct (call_mcwin R1 m1 M1 X1 0 (W + ws) (arr_get (ds_window X)) ws (ds_strstart X - ws)
                ((waddr! (AddrP.f_deflate_stored + 0x53c)) : word)
                (arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws))
                HDI1 ltac:(apply ret_ok_even; reflexivity) A1 ltac:(rewrite Z.add_0_r; exact A10) A11 A12
                (rdn_window m1 M1 X1 ws (ds_strstart X - ws) HDI1 ltac:(lia) ltac:(lia) ltac:(lia))
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros j Hj; apply Hwb; lia)
                ltac:(rewrite arr_len_blit; reflexivity)
                ltac:(intros i Hi; apply (blit_get' (ds_window X)); lia))
      as (R2 & Hms2 & HDI2 & Hfr2).
    assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_7.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
    set (X2 := set_window X1 (arr_blit (ds_window X) 0 (ds_window X) ws (ds_strstart X - ws))) in *.
    destruct (m2_blk R2 m1 _ X2 (mhave X) HDI2 HRG2 ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(lia) ltac:(lia)
                Hmt ltac:(change (0 <= ds_insert X < 2 ^ 31); lia) ltac:(change (0 <= ds_strstart X - ws < 2 ^ 31); lia))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & B18 & B11 & Hfr3).
    assert (ESL : SL3 X = X2) by (unfold SL3, X2, X1; rewrite <- Ews; kref).
    rewrite slide_split, ESL, slm_ws.
    assert (Ess : ds_strstart (e3_st X2) = ds_strstart X - ws) by (rewrite (e3_keep' ds_strstart (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    assert (Estrm : ds_strm (e3_st X2) = ds_strm X) by (rewrite (e3_keep' ds_strm (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    assert (Ews2 : ds_w_size (e3_st X2) = ws) by (rewrite (e3_keep' ds_w_size (fun _ _ => eq_refl) (fun _ _ => eq_refl)); exact Ews).
    assert (Ehw : ds_high_water (e3_st X2) = ds_high_water X) by (rewrite (e3_keep' ds_high_water (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    assert (Ewr : ds_wrap (e3_st X2) = ds_wrap X) by (rewrite (e3_keep' ds_wrap (fun _ _ => eq_refl) (fun _ _ => eq_refl)); reflexivity).
    pose proof (e3_ins' X2 ltac:(change (0 <= ds_insert X <= 2 * ws); lia) ltac:(change (0 <= ds_strstart X - ws); lia)) as Hins'.
    change (ds_w_size X2) with (ds_w_size X). rewrite Ews.
    rewrite wrap32_mod, (Z.mod_small (mhave X + ws)) by lia.
    pose proof (m3_have_le (e3_st X2) (mhave X + ws) ltac:(lia) ltac:(rewrite Estrm; lia)) as (Hh2a & Hh2b).
    rewrite Estrm in Hh2b.
    destruct (mid_read_run R3 m1 M3 (e3_st X2) (mhave X + ws) ln HDI3 HFR HRG3 B18 ltac:(rewrite Ess; exact B11)
                ltac:(lia) ltac:(rewrite Estrm; lia) ltac:(rewrite Ess; lia) ltac:(rewrite Ess; lia)
                Hins' Ews2 ltac:(rewrite Ehw; exact Hhw)
                ltac:(intros Hnz; unfold RBOK; rewrite ?Estrm, ?Ewr;
                      refine (conj _ (conj _ (conj _ (conj (Hcan ltac:(unfold MIDN; rewrite Hsc, ESL, Ews; exact Hnz)) (conj _ (conj _ Hib)))))); lia))
      as (R4 & M4 & (Hms4 & HDI4 & HRG4 & C10 & C11 & C16) & K4).
    exists R4, M4. split; [| k34_chain].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HDI4|]. split; [exact HRG4|]. split; [exact C10|]. split; [exact C11 | exact C16].
  - (* no slide *)
    destruct (m1_noslide regs m1 m X HDI HRG P11 ltac:(lia) ltac:(lia) Hai ltac:(lia)
                ltac:(unfold DeflStored6p_6.m1_slide; unfold MSC in Hsc; rewrite Ews in Hsc; exact Hsc))
      as (R1 & Hms1 & HRG1 & A18 & A11 & Hfr1).
    pose proof (m3_have_le X (mhave X) ltac:(lia) ltac:(lia)) as (Hh2a & Hh2b).
    destruct (mid_read_run R1 m1 m X (mhave X) ln HDI HFR HRG1 A18 A11 ltac:(lia) Hai ltac:(lia) ltac:(lia) Hins Ews Hhw
                ltac:(intros Hnz; unfold RBOK;
                      refine (conj _ (conj _ (conj _ (conj (Hcan ltac:(unfold MIDN; rewrite Hsc; exact Hnz)) (conj _ (conj _ Hib)))))); lia))
      as (R4 & M4 & (Hms4 & HDI4 & HRG4 & C10 & C11 & C16) & K4).
    exists R4, M4. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|]. split; [exact HDI4|]. split; [exact HRG4|]. split; [exact C10|]. split; [exact C11 | exact C16].
Qed.

End Walk.
End FXG.
