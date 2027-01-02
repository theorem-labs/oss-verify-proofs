(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the whole function:
   prologue (_A) -> the copy loop (DeflStored6p_3b.loop_run) -> the last block's 0 store into SP+16 (+0x354, a rebased
   DI) -> deflate_stored_used (_5) -> the two early returns (_4.e10_run) or the mid part (_7) and the fin (_9) ->
   epilogue (_A), against the model's deflate_stored, and the lz contract [deflate_stored_run6p_ok] at frame
   DSTORED_FRAME6p under [stored_safe6p] (the model facts the walk needs, stated on the loop's end state and the states
   after it), as D6U/DeflStored6u_B. Kit from DeflStored6p_1 (                  ). NEW.
              (          , zlib 1.4): the used part starts at ustart brk (+0x3a0 when the loop left by its break test,
   else +0x37c), joins at +0x4c0 with flush in a3; the last-block return stores bi_used (e10_run's memory); flush is in
   a6 for the fin. SPRE and stored_safe6p read as before. *)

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
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2 DeflStored6p_2b DeflStored6p_3 DeflStored6p_3b DeflStored6p_4 DeflStored6p_5 DeflStored6p_7 DeflStored6p_8 DeflStored6p_9 DeflStored6p_A.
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
Hypothesis TFBITS : tr_flush_bits_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation NF := (Z.to_nat (cs_avail_out (ds_strm ds) + 1)).
Local Abbreviation pro_blk := (DeflStored6p_A.pro_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation epi_blk := (DeflStored6p_A.epi_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation FRMS := (DeflStored6p_A.FRMS sp).
Local Abbreviation SR := (DeflStored6p_3.SR mem S p zp ds sp).
Local Abbreviation TOPC := (DeflStored6p_3.TOPC sp).
Local Abbreviation FRM_TOPC := (DeflStored6p_3.FRM_TOPC ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation lpre := (DeflStored6p_3b.lpre ds flush).
Local Abbreviation b8b_blk := (DeflStored6p_2.b8b_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation DI_top2 := (DeflStored6p_4.DI_top2 ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRM_st16 := (DeflStored6p_4.FRM_st16 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation used_run := (DeflStored6p_5.used_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY).
Local Abbreviation UPRE := (DeflStored6p_5.UPRE ds).
Local Abbreviation e10_run := (DeflStored6p_4.e10_run ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation mid_run := (DeflStored6p_7.mid_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY ADLER).
Local Abbreviation MPRE := (DeflStored6p_7.MPRE ds).
Local Abbreviation MIDS := DeflStored6p_7.MIDS.
Local Abbreviation fin_run := (DeflStored6p_9.fin_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS).
Local Abbreviation FIN2 := (DeflStored6p_9.FIN2 flush).
Local Abbreviation FCOND := (DeflStored6p_9.FCOND flush).
Local Abbreviation FTSB := (DeflStored6p_9.FTSB flush).
Local Abbreviation FLEN := DeflStored6p_9.FLEN.
Local Abbreviation fp_pre := (DeflStored6p_3.fp_pre ds).
Local Abbreviation HREGSF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_8.HREGSF S sp).
Local Abbreviation e9_st := DeflStored6p_4.e9_st.
Local Abbreviation e3_st := DeflStored6p_4.e3_st.
Local Abbreviation K34 := DeflStoredCall6p.K34.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(* ------------------------------------------------------------------ *)
(* the output only grows after the loop                                *)
(* ------------------------------------------------------------------ *)

Lemma uslide_strm : forall X, ds_strm (DeflStored6p_5.USLIDE X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6p_5.USLIDE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma used_strm : forall X u, ds_strm (deflate_stored_used X u) = ds_strm X.
Proof.
  intros X u. rewrite DeflStored6p_5.dsu_split. unfold DeflStored6p_5.DSU, DeflStored6p_4.e9_st, DeflStored6p_5.SBS.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | exact (uslide_strm X)].
Qed.

Lemma e9_strm : forall X, ds_strm (e9_st X) = ds_strm X.
Proof. intros X. unfold DeflStored6p_4.e9_st. destruct (_ <? _); reflexivity. Qed.

Lemma e3_strm : forall X, ds_strm (e3_st X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6p_4.e3_st. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma e3_wrap : forall X, ds_wrap (e3_st X) = ds_wrap X.
Proof.
  intros X. unfold DeflStored6p_4.e3_st. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma mrd_out : forall Z0 h, 0 <= ds_wrap Z0 <= 2 -> cs_out_rev (ds_strm (DeflStored6p_7.MRD Z0 h)) = cs_out_rev (ds_strm Z0).
Proof.
  intros Z0 h Hw. unfold DeflStored6p_7.MRD. destruct (negb (h =? 0)); [| reflexivity].
  rewrite (DeflStored6p_7.read_buf_win_eqP Z0 (ds_strstart Z0) h Hw).
  destruct (DeflStored6p_2b.rb_nP Z0 h =? 0); cbv beta iota zeta; [reflexivity|].
  cbn [ds_strm set_insert set_strstart set_strm set_window]. exact (proj2 (proj2 (DeflStored6p_3.rbx_cs_out _ _ _))).
Qed.

Lemma mids_out : forall X, 0 <= ds_wrap X <= 2 -> cs_out_rev (ds_strm (MIDS X)) = cs_out_rev (ds_strm X).
Proof.
  intros X Hw. unfold DeflStored6p_7.MIDS. destruct (DeflStored6p_7.MSC X).
  - rewrite DeflStored6p_7.slide_split. cbv beta iota.
    rewrite mrd_out by (rewrite e3_wrap; exact Hw). rewrite e3_strm. reflexivity.
  - cbv beta iota. apply mrd_out. exact Hw.
Qed.

Lemma emit_len' : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_mono' : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1p.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1p.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_len', E; lia.
Qed.

Lemma fin2_out : forall Y, (length (cs_out_rev (ds_strm Y)) <= length (cs_out_rev (ds_strm (fst (FIN2 Y)))))%nat.
Proof.
  intros Y. unfold DeflStored6p_9.FIN2. destruct (DeflStored6p_9.FCOND flush Y); cbn [fst]; [| lia].
  unfold DeflStored6p_9.FBLK.
  pose proof (fp_out_mono' (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y))) as F.
  cbn [ds_strm set_block_start] in F. unfold DeflStored6p_9.FTSB in F. rewrite DeflStoredCall6p.tsbg_strm in F. exact F.
Qed.

(* ------------------------------------------------------------------ *)
(* the frame, the base memory, the registers at the end                *)
(* ------------------------------------------------------------------ *)

Lemma FRMS_TOPC : forall m0 m1 regs0, FRMS m0 regs0 -> TOPC m0 m1 -> FRMS m1 regs0.
Proof.
  intros m0 m1 regs0 HF HT.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold DeflStored6p_A.FRMS in *.
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  repeat split; (apply HT; [unfold DSTORED_FR6p; lia | cbn; lia | eassumption]).
Qed.

Lemma FRMS_keep : forall b M X regs0, FRMS b regs0 -> DI b M X -> FRMS M regs0.
Proof.
  intros b M X regs0 HF HDI.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold DeflStored6p_A.FRMS in *.
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  repeat split;
    (eapply (DeflKit6p.top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DSTORED_FR6p; lia | cbn; lia]).
Qed.

Lemma FRMS_st16 : forall M regs0 v, FRMS M regs0 -> FRMS (wbytes M (zw (SP + 16)) (Z_to_le_bytes 8 v)) regs0.
Proof.
  intros M regs0 v HF.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold DeflStored6p_A.FRMS in *.
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  repeat split; (apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); eassumption).
Qed.

Lemma DI_fin_st : forall m1 m X olen,
  DI m1 m X -> agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds olen) mem m1 -> olen <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  ZR6p m S p zp X /\ agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6p m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X olen (HB & HR & HS3) Hag1 Hol1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo, ZRFo, DSTORED_FRAME6p, DSTORED_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq7 : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits7 :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq7 r k z H eq_refl); clear H end.

Lemma reg_frame_fin7 : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr R3 r) ->
  K34 regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof.
  intros R4 R3 regs H2 Hrest Hfr [K3 K4] r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits7. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* the whole function                                                  *)
(* ------------------------------------------------------------------ *)

(* the model facts the walk needs, on the loop's end state and after it *)
Definition SPRE : Prop :=
  5 <= ds_pending_buf_size ds < 2 ^ 31 /\ 0 <= A0 < 2 ^ 32
  /\ lpre NF ds
  /\ let XL := fst (deflate_stored_loop NF ds flush MINB) in
     let lst := negb (snd (deflate_stored_loop NF ds flush MINB) =? 0) in
     let XU := deflate_stored_used XL A0 in
     let YF := e9_st (MIDS XU) in
     UPRE XL
     /\ 0 <= ds_strstart XU < 2 ^ 31 /\ 0 <= cs_avail_in (ds_strm XU) < 2 ^ 32 /\ 0 <= ds_block_start XU < 2 ^ 63
     /\ (DeflStored6p_4.e10_ret flush XU lst = false ->
          MPRE XU
          /\ 0 <= ds_bi_valid YF <= 64 /\ 14 <= ds_pending_buf_size YF < 2 ^ 31
          /\ 0 <= ds_block_start YF <= ds_strstart YF /\ ds_strstart YF <= 2 * ws
          /\ 0 <= cs_avail_in (ds_strm YF) < 2 ^ 32
          /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window YF) j < 256)
          /\ (FCOND YF = true -> BINV PBL YF /\ ds_pending (FTSB YF) <= PBL
                                /\ fp_pre (set_block_start (FTSB YF) (ds_block_start (FTSB YF) + FLEN YF)))).

Theorem deflate_stored_run : forall regs,
  SPRE -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_stored) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_stored ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_stored ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_stored ds flush))))))) mem m'
    /\ rod6p m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_stored ds flush)).
Proof.
  intros regs HS P10 P11 P2 P1.
  destruct HS as (Hpbs & HA0 & Hlp & HS). cbv zeta in HS.
  (* the model, through the loop's result *)
  assert (EM : forall XL last, deflate_stored_loop NF ds flush MINB = (XL, last) ->
            deflate_stored ds flush =
            if negb (last =? 0) then (deflate_stored_used XL A0, finish_done)
            else if negb (flush =? 0) && negb (flush =? 4) && (cs_avail_in (ds_strm (deflate_stored_used XL A0)) =? 0)
                    && (ds_strstart (deflate_stored_used XL A0) =? ds_block_start (deflate_stored_used XL A0))
                 then (deflate_stored_used XL A0, block_done)
                 else FIN2 (e9_st (MIDS (deflate_stored_used XL A0)))).
  { intros XL last EL. unfold deflate_stored. rewrite EL.
    rewrite (DeflStored6p_7.mid_split flush), (DeflStored6p_7.mid2_fin flush), (DeflStored6p_9.fin_split flush). kref. }
  destruct (deflate_stored_loop NF ds flush MINB) as [XL last] eqn:EL. cbn [fst snd] in HS.
  rewrite (EM XL last eq_refl). clear EM.
  destruct HS as (HU & Hss & Hai & Hbs & Hmid).
  pose proof (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH) as HWF0. pose proof (DeflSlow6_1p.wf_wsz _ HWF0) as Wws.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  (* prologue, loop *)
  destruct (pro_blk regs P10 P11 P2 P1 Hpbs HA0) as (R0 & M0 & Hms0 & HDI0 & HFS0 & HF0 & HRG0 & Hfr0 & Hag0).
  assert (HSR0 : SR M0 M0 ds).
  { split; [| intros a w v _ _ Hc; exact Hc].
    eapply agree_out_weaken; [exact Hag0|]. unfold ZRFo, DSTORED_FRAME6p. cbn [in_franges]. intros x Hx. lia. }
  destruct (DeflStored6p_3b.loop_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS ADLER M0 HF0 NF R0 M0 M0 ds HDI0 HSR0 HRG0 Hlp)
    as (R1 & m1 & M1 & (Hms1 & HDI1 & HSR1 & HRG1 & B10) & K1).
  rewrite EL in Hms1, HDI1, HSR1, B10. cbn [fst snd] in Hms1, HDI1, HSR1, B10.
  pose proof HSR1 as (Hag1 & HT1).
  pose proof (FRM_TOPC M0 1 m1 HF0 HT1) as HF1.
  pose proof (FRMS_TOPC M0 m1 regs HFS0 HT1) as HFS1.
  (* the exit: a base b with DI b M XL, the frame and the agreement with mem on b, at the used part's entry (1.4: +0x37c,
     or +0x3a0 when the loop left by its break test) with a0 = strm *)
  set (brk := if negb (last =? 0) then false else DeflStored6p_3b.lexit ds flush NF ds).
  assert (EXIT : exists b R M,
            msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_stored) : word) mem s6p_rom)
                   (mkst R (DeflStored6p_5.ustart brk) M s6p_rom)
            /\ DI b M XL /\ agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm XL))))) mem b
            /\ FRMS b regs /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_B.FXG.Walk.FRM (if negb (last =? 0) then 0 else 1) b /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_B.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ K34 regs R).
  { unfold brk. destruct (Z.eq_dec last 0) as [L0|L0].
    - try rewrite (proj2 (Z.eqb_eq last 0) L0) in Hms1. try rewrite (proj2 (Z.eqb_eq last 0) L0). cbn [negb].
      exists m1, R1, M1. split; [eapply msteps_trans; [exact Hms0 | exact Hms1]|].
      split; [exact HDI1|]. split; [exact Hag1|]. split; [exact HFS1|]. split; [exact HF1|]. split; [exact HRG1|].
      split; [exact (B10 L0) | k34_chain].
    - try rewrite (proj2 (Z.eqb_neq last 0) L0) in Hms1. try rewrite (proj2 (Z.eqb_neq last 0) L0). cbn [negb].
      destruct (b8b_blk R1 m1 M1 XL HDI1 HRG1) as (R1' & Hms1' & HRG1' & C10 & Hfr1').
      pose proof (DI_top2 m1 M1 XL (SP + 16) (Z_to_le_bytes 8 0) HDI1 ltac:(unfold DSTORED_FR6p; lia)
                    ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HDI1'.
      set (M1' := wbytes M1 (zw (SP + 16)) (Z_to_le_bytes 8 0)) in *.
      exists M1', R1', M1'. split; [eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1 | exact Hms1']|].
      split; [exact HDI1'|].
      split.
      { pose proof HDI1 as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAG & _ & _) & _) & _).
        subst M1'. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; cbn; lia |].
        - eapply agree_out_trans; [exact Hag1|]. eapply agree_out_weaken; [exact HAG|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo, ZRFo, DSTORED_FRAME6p, DSTORED_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia.
        - unfold ZRFo. apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; unfold DSTORED_FRAME6p; lia. }
      split; [subst M1'; apply FRMS_st16; exact (FRMS_keep m1 M1 XL regs HFS1 HDI1)|].
      split; [subst M1'; apply FRM_st16 with (ln := 1); [exact (FRM_keep 1 m1 M1 XL HDI1 HF1) | lia]|].
      split; [exact HRG1'|]. split; [exact C10 | k34_chain]. }
  destruct EXIT as (b & R2 & M2 & Hms2 & HDI2 & Hagb & HFSb & HFb & HRG2 & C10 & K2).
  (* used, then the early-return test *)
  destruct (used_run R2 b M2 XL _ brk HDI2 HFb HRG2 C10 HU) as (R3 & M3 & (Hms3 & HDI3 & HRG3 & D10 & D11 & D13) & K3).
  set (XU := deflate_stored_used XL A0) in *.
  destruct (e10_run R3 b M3 XU (negb (last =? 0)) HDI3 HFb HRG3 D10 D13 Hss Hai Hbs)
    as (R4 & M4 & Hms4 & HDI4 & EM4 & HRG4 & E10 & E11 & Hfr4).
  unfold DeflStored6p_4.e10_pc2 in Hms4.
  assert (Hout0 : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm XU))))
    by (unfold XU; rewrite used_strm; lia).
  (* the epilogue, from +0x774 *)
  assert (FIN : forall R M X (code : Z),
            DI b M X -> K34 regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_stored) : word) mem s6p_rom)
                   (mkst R ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M s6p_rom) ->
            Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
            exists R' m',
              msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate_stored) : word) mem s6p_rom) (mkst R' ra m' s6p_rom)
              /\ ZR6p m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DSTORED_FRAME6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6p m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms Hol.
    destruct (epi_blk R regs b M X HDI (FRMS_keep b M X regs HFSb HDI) P1 A2)
      as (R9 & Hms9 & B2 & B10' & Hrest & Hfr9).
    destruct (DI_fin_st b M X _ HDI Hagb Hol) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10'; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_fin7 R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  assert (K4 : K34 regs R4) by k34_chain.
  revert Hms4 E10. destruct (DeflStored6p_4.e10_ret flush XU (negb (last =? 0))) eqn:Hret; intros Hms4 E10.
  - (* the early returns: finish_done (last <> 0) or block_done *)
    pose proof HRG4 as (_ & A2 & _).
    unfold DeflStored6p_4.e10_ret in Hret.
    destruct (negb (last =? 0)) eqn:Hl; cbn [orb] in Hret.
    + destruct (FIN R4 M4 XU 3 HDI4 K4 (E10 eq_refl) A2 ltac:(eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
    + rewrite Hret.
      destruct (FIN R4 M4 XU 1 HDI4 K4 (E10 eq_refl) A2 ltac:(eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
  - (* the mid part and the fin *)
    destruct (Hmid ltac:(first [exact Hret | reflexivity])) as (HMP & Hbv & Hpbs' & Hbs' & Hss' & Hai' & Hwb & Hblk).
    unfold DeflStored6p_4.e10_ret in Hret. apply Bool.orb_false_elim in Hret. destruct Hret as [Hl Hc].
    rewrite Hl, Hc.
    pose proof (EM4 Hl) as EM4'. subst M4.
    destruct (mid_run R4 b M3 XU _ HDI3 HFb HRG4 ltac:(rewrite (E11 Hl); exact D11) HMP)
      as (R5 & M5 & (Hms5 & HDI5 & HRG5 & F10 & F11 & F16) & K5).
    destruct (fin_run R5 b M5 _ _ HDI5 HFb HRG5 ltac:(rewrite DeflStored6p_5.e9_ss; exact F11) F16 Hbv Hpbs' Hbs' Hss' Hai' Hwb Hblk)
      as (R6 & M6 & (Hms6 & HDI6 & G10 & HRG6) & K6).
    assert (K6' : K34 regs R6) by k34_chain.
    assert (Hout : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm (fst (FIN2 (e9_st (MIDS XU)))))))).
    { pose proof (fin2_out (e9_st (MIDS XU))) as F. rewrite e9_strm, mids_out in F.
      - assert (EX : ds_strm XU = ds_strm XL) by (unfold XU; apply used_strm). rewrite EX in F. lia.
      - destruct HMP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hw & _). exact Hw. }
    destruct HRG6 as (G2 & _).
    destruct (FIN R6 M6 _ _ HDI6 K6' G10 G2
                ltac:(eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4|];
                      eapply msteps_trans; [exact Hms5 | exact Hms6]) Hout)
      as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    exists R', m'. repeat (split; [assumption|]). assumption.
Qed.

End Walk.

(* ------------------------------------------------------------------ *)
(* The lz contract                                                     *)
(* ------------------------------------------------------------------ *)

Definition stored_safe6p (ds : deflate_state) (flush : Z) : Prop :=
  0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769 /\ SPRE ds flush.

Definition deflate_stored_run6p (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6p ROM AddrP.f_deflate_stored DSTORED_FRAME6p deflate_stored SAFE.

Theorem deflate_stored_run6p_ok :
  forall (ROM : (word -> option byte) -> Prop),
    memcpy_run6p -> tr_flush_bits_run6p -> adler32_run6p ROM -> rom_local6p ROM ->
    deflate_stored_run6p ROM (fun ds flush => DWF ds /\ stored_safe6p ds flush).
Proof.
  intros ROM MEMCPY TFBITS ADLER HRL.
  unfold deflate_stored_run6p, lz_contract6p.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF [HMB HSAFE]] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DSTORED_FR6p <= DSTORED_FRAME6p) by (unfold DSTORED_FRAME6p, DSTORED_FR6p; lia).
  destruct (deflate_stored_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              HMB MEMCPY TFBITS ADLER regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. replace (zw AddrP.f_deflate_stored) with ((waddr! AddrP.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
