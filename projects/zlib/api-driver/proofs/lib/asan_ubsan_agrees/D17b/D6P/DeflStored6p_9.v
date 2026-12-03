(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the model's
   deflate_stored_fin as code: +0x608 -> +0x774 against [FIN2] (deflate_stored_fin's text with its lets under names,
   [fin_split] by the kernel's conversion at Qed), as D6U/DeflStored6u_9: the no-block return (need_more) and the block
   (+0x69c -> _tr_stored_block -> +0x6e0 -> the inlined flush_pending [fin_fp] (_tr_flush_bits, DeflStored6p_8's f6,
   memcpy, f7) -> +0x770). Kit from DeflStored6p_1 (                  ). NEW. *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_3 DeflStored6p_4 DeflStored6p_8.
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

Lemma stored_k32' : DSTORED_FR6p + 32 <= DSTORED_FRAME6p. Proof. unfold DSTORED_FR6p, DSTORED_FRAME6p. lia. Qed.
Lemma stored_fr0' : 0 < DSTORED_FR6p. Proof. unfold DSTORED_FR6p. lia. Qed.

Local Abbreviation call_tsb_g := (DeflStoredCall6p.call_tsb_g ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH stored_k32' stored_fr0').
Local Abbreviation call_bits := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.call_bits ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p TFBITS HH).
Local Abbreviation call_mc := (DeflKit6p.call_mc ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p MEMCPY HH).
Local Abbreviation f1_blk := (DeflStored6p_8.f1_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f2a_blk := (DeflStored6p_8.f2a_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f2b_blk := (DeflStored6p_8.f2b_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f3_blk := (DeflStored6p_8.f3_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f4_blk := (DeflStored6p_8.f4_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f5_blk := (DeflStored6p_8.f5_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f6_blk := (DeflStored6p_8.f6_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f7_blk := (DeflStored6p_8.f7_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation f8_blk := (DeflStored6p_8.f8_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation HREGSF := (DeflStored6p_8.HREGSF S sp).
Local Abbreviation HREGSF_via := (DeflStored6p_8.HREGSF_via S sp).
Local Abbreviation HREGS_F := (DeflStored6p_8.HREGS_F S sp).
Local Abbreviation fp_pre := (DeflStored6p_3.fp_pre ds).
Local Abbreviation e9_st := DeflStored6p_4.e9_st.
Local Abbreviation m6_h := DeflStored6p_8.m6_h.

(* the unifier (reflexivity) can hang comparing the model's let nests; the kernel's lazy conversion at Qed does not *)
Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(* ------------------------------------------------------------------ *)
(* deflate_stored_fin through names (D6U/DeflStored6u_9's text)       *)
(* ------------------------------------------------------------------ *)

Definition FLEFT (s : deflate_state) : Z := wrap32 (ds_strstart s - ds_block_start s).
Definition FCOND (s : deflate_state) : bool :=
  (MIN (m6_h s) (ds_w_size s) <=? FLEFT s)
  || ((negb (FLEFT s =? 0) || (flush =? 4)) && negb (flush =? 0) && (cs_avail_in (ds_strm s) =? 0) && (FLEFT s <=? m6_h s)).
Definition FLEN (s : deflate_state) : Z := MIN (FLEFT s) (m6_h s).
Definition FLAST (s : deflate_state) : Z :=
  if (flush =? 4) && (cs_avail_in (ds_strm s) =? 0) && (FLEN s =? FLEFT s) then 1 else 0.
Definition FTSB (s : deflate_state) : deflate_state := tr_stored_block s (Some (ds_block_start s)) (FLEN s) (FLAST s).
Definition FBLK (s : deflate_state) : deflate_state :=
  flush_pending (set_block_start (FTSB s) (ds_block_start (FTSB s) + FLEN s)).
Definition FIN2 (s : deflate_state) : deflate_state * block_state :=
  if FCOND s then (FBLK s, if negb (FLAST s =? 0) then finish_started else need_more) else (s, need_more).

Lemma fin_split : forall s, deflate_stored_fin s flush = FIN2 (e9_st s).
Proof. intros s. kref. Qed.

Lemma keeps_bs : keeps ds_block_start true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma tsbg_bs : forall s buf len last, ds_block_start (tr_stored_block s buf len last) = ds_block_start s.
Proof. intros. exact (k_tr_stored_block ds_block_start true true keeps_bs eq_refl s buf len last). Qed.

Lemma code_last : forall l, 0 <= l <= 1 -> bs_code (if negb (l =? 0) then finish_started else need_more) = 2 * l.
Proof. intros l Hl. assert (E : l = 0 \/ l = 1) by lia. destruct E as [->| ->]; reflexivity. Qed.

Lemma flast_rng : forall s, 0 <= FLAST s <= 1.
Proof. intros s. unfold FLAST. destruct (_ && _ && _); lia. Qed.

(* ------------------------------------------------------------------ *)
(* the inlined flush_pending of the fin: from the _tr_flush_bits call (ra +0x6fc) to +0x770 (fp_inline of
   DeflStored6p_3 on s4 / s2; s0 is the copy length from +0x718 on) *)
(* ------------------------------------------------------------------ *)

Lemma fin_fp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS regs -> DeflSlow6_6p.FPR S p 20%bv 18%bv regs -> getr regs 10 = zw S ->
  getr regs 1 = ((waddr! (AddrP.f_deflate_stored + 0x720)) : word) -> fp_pre X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x78c)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X)
    /\ HREGSF R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 8; 10; 11; 12; 13; 14; 15; 16; 17; 19; 28; 29; 30; 31]%bv = false ->
          getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG F P10 P1 (HBI & Hp10a & Hp10b & Hpo10 & Hpl10 & Hav10 & Htot10).
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.call_bits regs m1 m X ((waddr! (AddrP.f_deflate_stored + 0x720)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) P10 P1)
    as (R4 & m4 & Hms4 & HDI4 & Hfr4 & _).
  rewrite DeflM.flush_pending_eq. cbv zeta.
  revert Hp10a Hp10b Hpo10 Hpl10 Hav10 Htot10 HDI4. generalize (tr_flush_bits X).
  intros X10 Hp10a Hp10b Hpo10 Hpl10 Hav10 Htot10 HDI4.
  assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS R4) by (apply (HREGS_via3 _ _ _ HRG Hfr4); reflexivity).
  assert (F4 : DeflSlow6_6p.FPR S p 20%bv 18%bv R4).
  { destruct F as [Fa Fb]. split; [rewrite (Hfr4 20%bv eq_refl); exact Fa | rewrite (Hfr4 18%bv eq_refl); exact Fb]. }
  destruct (DeflSlow6_6p.fp_len_eq X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  assert (Hpd10 : 0 <= ds_pending X10 < 2 ^ 31) by lia.
  assert (Hpo10' : 0 <= ds_pending_out X10 <= PBL) by lia.
  destruct (f6_blk R4 m1 m4 X10 HDI4 HRG4 F4 Hpd10 Hav10 Hpo10') as (R5 & Hms5 & HRG5 & F5 & Hcopy & Hfr5).
  unfold DeflSlow6_6p.fpa_pc in Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz].
  - exists R5, m4. split; [eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI4|]. split; [exact HRG5|].
    intros r Hr. rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr4. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (Hcopy Hnz) as (C10 & C11 & C12 & C8 & C1).
    set (n := Z.to_nat (fp_len X10)).
    assert (En : Z.of_nat n = fp_len X10) by (subst n; lia).
    rewrite <- En in C12.
    destruct (call_mc R5 m1 m4 X10 n ((waddr! (AddrP.f_deflate_stored + 0x744)) : word) HDI4
                ltac:(apply ret_ok_even; reflexivity) Hpo10 ltac:(rewrite En; lia) ltac:(rewrite En; lia) C1 C10 C11 C12)
      as (R6 & Hms6 & D10 & Hfr6).
    set (M0 := wbytes m4 (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X10))))) (fbytes (arr_get (ds_pending_buf X10)) (ds_pending_out X10) n)) in *.
    assert (HDI6 : DI M0 M0 X10).
    { subst M0. apply (DeflKit6p.DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1); [exact HDI4|]. rewrite fbytes_length, En. lia. }
    assert (HRG6 : HREGSF R6) by (apply (HREGSF_via _ _ _ HRG5 Hfr6); reflexivity).
    assert (F6 : DeflSlow6_6p.FPR S p 20%bv 18%bv R6).
    { destruct F5 as [Fa Fb]. split; [rewrite (Hfr6 20%bv eq_refl); exact Fa | rewrite (Hfr6 18%bv eq_refl); exact Fb]. }
    assert (C8' : getr R6 8 = zw (fp_len X10)) by (rewrite (Hfr6 8%bv eq_refl); exact C8).
    destruct (f7_blk R6 M0 M0 X10 (fp_len X10) HDI6 HRG6 F6 C8' ltac:(lia) ltac:(lia) ltac:(lia) Hpo10 ltac:(lia) Htot10)
      as (R7 & Hms7 & HRG7 & _ & Hfr7).
    exists R7, (DeflSlow6_6p.fp_tower S p zp M0 X10 (fp_len X10)).
    split; [eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6 | exact Hms7]|].
    split.
    { pose proof (DeflKit6p.fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 m4 X10 n (cs_total_out (ds_strm X10) + fp_len X10) HDI4) as FF.
      cbv zeta in FF. rewrite En in FF. unfold DeflSlow6_6p.fp_tower. subst M0.
      apply FF; lia. }
    split; [exact HRG7|].
    intros r Hr.
    rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    apply Hfr4. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x69c -> +0x774: the stored block of the fin                       *)
(* ------------------------------------------------------------------ *)

Lemma fin_blk_run : forall regs m1 m Y ln,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS regs -> getr regs 12 = zw (ds_block_start Y) -> getr regs 13 = zw (m6_h Y) ->
  getr regs 14 = zw (FLEFT Y) -> getr regs 16 = zw flush ->
  0 <= m6_h Y < 2 ^ 31 -> 0 <= FLEFT Y < 2 ^ 31 -> 0 <= ds_block_start Y -> ds_block_start Y + FLEFT Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  BINV PBL Y -> ds_pending (FTSB Y) <= PBL ->
  fp_pre (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y)) ->
  exists R M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x6c4)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M s6p_rom)
    /\ DI m1 M (FBLK Y) /\ getr R 10 = zw (2 * FLAST Y) /\ HREGSF R)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y ln HDI HFR HRG P12 P13 P14 P16 Hh Hl Hbs Hbl Hai Hwb HBI Hroom Hfp.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (flast_rng Y) as Hlast.
  assert (Hlen : 0 <= FLEN Y <= FLEFT Y) by (unfold FLEN, MIN; destruct (Z.ltb_spec (m6_h Y) (FLEFT Y)); lia).
  destruct (f4_blk regs m1 m Y ln (m6_h Y) (FLEFT Y) HDI HFR HRG P12 P13 P14 P16 Hh Hl Hbs Hbl Hai)
    as (R4 & Hms4 & HRG4 & A9 & A19 & A10 & A11 & A12 & A13 & A1 & Hfr4).
  pose proof HRG4 as (_ & Q2 & _).
  destruct (call_tsb_g R4 m1 m Y ((waddr! (AddrP.f_deflate_stored + 0x704)) : word) (Some (ds_block_start Y)) (W + ds_block_start Y)
              (FLEN Y) (FLAST Y) HDI ltac:(apply ret_ok_even; reflexivity) HBI Hroom Hlast ltac:(lia)
              ltac:(split; [reflexivity|]; split; [exact Hbs|]; split; [lia | intros j Hj; apply Hwb; lia])
              A10 A11 A12 A13 Q2 A1)
    as (R5 & m5 & Hms5 & HDI5 & _ & Hfr5).
  symex_pc_lit_in Hms5.
  assert (HRG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS R5) by (apply (HREGS_via3 _ _ _ HRG4 Hfr5); reflexivity).
  destruct (f5_blk R5 m1 m5 (FTSB Y) (FLEN Y) HDI5 HRG5 ltac:(rewrite (Hfr5 19%bv eq_refl); exact A19) ltac:(lia)
              ltac:(unfold FTSB; rewrite tsbg_bs; lia))
    as (R6 & M6 & Hms6 & HDI6 & HRG6 & F6 & B10 & B1 & Hfr6).
  destruct (fin_fp R6 m1 M6 _ HDI6 HRG6 F6 B10 B1 Hfp) as (R7 & M7 & Hms7 & HDI7 & HRG7 & Hfr7).
  destruct (f8_blk R7 m1 M7 _ (FLAST Y) HDI7 HRG7
              ltac:(rewrite (Hfr7 9%bv eq_refl), (Hfr6 9%bv eq_refl), (Hfr5 9%bv eq_refl); exact A9) Hlast)
    as (R8 & M8 & Hms8 & HDI8 & HRG8 & D10 & Hfr8).
  exists R8, M8. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms4|]; eapply msteps_trans; [exact Hms5|]; eapply msteps_trans; [exact Hms6|];
          eapply msteps_trans; [exact Hms7 | exact Hms8]|].
  split; [exact HDI8|]. split; [exact D10 | exact HRG8].
Qed.

(* ------------------------------------------------------------------ *)
(* +0x608 -> +0x774: deflate_stored_fin after its high_water step      *)
(* ------------------------------------------------------------------ *)

Lemma fin_run : forall regs m1 m Y ln,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.FRM ln m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS regs -> getr regs 11 = zw (ds_strstart Y) -> getr regs 16 = zw flush ->
  0 <= ds_bi_valid Y <= 64 -> 14 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= ds_block_start Y <= ds_strstart Y -> ds_strstart Y <= 2 * ws ->
  0 <= cs_avail_in (ds_strm Y) < 2 ^ 32 ->
  (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window Y) j < 256) ->
  (FCOND Y = true -> BINV PBL Y /\ ds_pending (FTSB Y) <= PBL
                     /\ fp_pre (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y))) ->
  exists R M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) m s6p_rom)
           (mkst R ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M s6p_rom)
    /\ DI m1 M (fst (FIN2 Y)) /\ getr R 10 = zw (bs_code (snd (FIN2 Y))) /\ HREGSF R)
    /\ K34 regs R.
Proof.
  intros regs m1 m Y ln HDI HFR HRG P11 P16 Hbv Hpbs Hbs Hss Hai Hwb Hblk.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  pose proof HDI as (_ & _ & (Ews & _ & _)).
  assert (Hh : 0 <= m6_h Y < 2 ^ 31).
  { unfold DeflStored6p_8.m6_h, DeflStored6p_8.m6_hh, MIN, MAX_STORED. rewrite Z.shiftr_div_pow2 by lia.
    assert (5 <= (ds_bi_valid Y + 42) / 2 ^ 3 <= 14) by (change (2 ^ 3) with 8; split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
    destruct (Z.ltb_spec 65535 (ds_pending_buf_size Y - (ds_bi_valid Y + 42) / 2 ^ 3)); lia. }
  assert (EL : FLEFT Y = ds_strstart Y - ds_block_start Y) by (unfold FLEFT; rewrite wrap32_mod, Z.mod_small by lia; reflexivity).
  set (left := ds_strstart Y - ds_block_start Y) in *.
  assert (Hleft : 0 <= left /\ left <= ds_strstart Y /\ ds_block_start Y + left = ds_strstart Y) by (unfold left; lia).
  set (mb := MIN (m6_h Y) ws).
  assert (Hmb : 0 <= mb <= m6_h Y /\ mb <= ws) by (subst mb; unfold MIN; destruct (Z.ltb_spec ws (m6_h Y)); lia).
  (* the block test and the no-block test against the model's FCOND *)
  assert (EFC1 : mb <= left -> FCOND Y = true)
    by (intros G; unfold FCOND; rewrite EL, Ews; fold mb; rewrite (proj2 (Z.leb_le _ _) G); reflexivity).
  assert (EFC2 : left < mb -> FCOND Y = DeflStored6p_8.f3_go flush Y left).
  { intros G. unfold FCOND, DeflStored6p_8.f3_go. rewrite EL, Ews. fold mb.
    rewrite (proj2 (Z.leb_gt _ _) G), (proj2 (Z.leb_le left (m6_h Y))) by lia. cbn [orb].
    destruct (left =? 0), (flush =? 4), (flush =? 0), (cs_avail_in (ds_strm Y) =? 0); reflexivity. }
  (* f1 + f2: left < min_block ? +0x65c : +0x69c, with a2 = block_start, a3 = have, a4 = left *)
  assert (F12 : exists R2,
            msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) m s6p_rom)
                   (mkst R2 (DeflStored6p_8.f2_pc mb left) m s6p_rom)
            /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS R2 /\ getr R2 11 = zw (ds_strstart Y) /\ getr R2 12 = zw (ds_block_start Y) /\ getr R2 13 = zw (m6_h Y)
            /\ getr R2 14 = zw left /\ getr R2 16 = zw flush /\ K34 regs R2).
  { destruct (f1_blk regs m1 m Y HDI HRG Hbv Hpbs) as (R1 & Hms1 & HRG1 & A13 & A10 & Hfr1).
    unfold DeflStored6p_8.f1_pc in Hms1.
    assert (B11 : getr R1 11 = zw (ds_strstart Y)) by (rewrite (Hfr1 11%bv eq_refl); exact P11).
    destruct (Z.ltb_spec ws (m6_h Y)) as [T|T].
    - assert (Emb : mb = ws) by (subst mb; unfold MIN; rewrite (proj2 (Z.ltb_lt _ _) T); reflexivity).
      rewrite Emb.
      destruct (f2a_blk R1 m1 m Y HDI HRG1 (A10 T) B11 Hbs ltac:(lia)) as (R2 & Hms2 & HRG2 & C12 & C14 & Hfr2).
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HRG2|].
      split; [rewrite (Hfr2 11%bv eq_refl); exact B11|]. split; [exact C12|]. split; [rewrite (Hfr2 13%bv eq_refl); exact A13|].
      split; [exact C14|]. split; [rewrite (Hfr2 16%bv eq_refl), (Hfr1 16%bv eq_refl); exact P16 | k34_chain].
    - assert (Emb : mb = m6_h Y) by (subst mb; unfold MIN; rewrite (proj2 (Z.ltb_ge _ _) T); reflexivity).
      rewrite Emb.
      destruct (f2b_blk R1 m1 m Y (m6_h Y) HDI HRG1 A13 B11 Hh Hbs ltac:(lia)) as (R2 & Hms2 & HRG2 & C12 & C14 & Hfr2).
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HRG2|].
      split; [rewrite (Hfr2 11%bv eq_refl); exact B11|]. split; [exact C12|]. split; [rewrite (Hfr2 13%bv eq_refl); exact A13|].
      split; [exact C14|]. split; [rewrite (Hfr2 16%bv eq_refl), (Hfr1 16%bv eq_refl); exact P16 | k34_chain]. }
  destruct F12 as (R2 & Hms2 & HRG2 & B11 & B12 & B13 & B14 & B16 & K2).
  unfold DeflStored6p_8.f2_pc in Hms2.
  (* the block *)
  assert (BLK : forall R M, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) m s6p_rom)
                                 (mkst R ((waddr! (AddrP.f_deflate_stored + 0x6c4)) : word) M s6p_rom) ->
                  DI m1 M Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_9.FXG.Walk.HREGS R -> getr R 12 = zw (ds_block_start Y) -> getr R 13 = zw (m6_h Y) -> getr R 14 = zw left -> getr R 16 = zw flush ->
                  K34 regs R -> FCOND Y = true ->
                  exists R' M',
                    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x644)) : word) m s6p_rom)
                            (mkst R' ((waddr! (AddrP.f_deflate_stored + 0x7a4)) : word) M' s6p_rom)
                     /\ DI m1 M' (fst (FIN2 Y)) /\ getr R' 10 = zw (bs_code (snd (FIN2 Y))) /\ HREGSF R')
                    /\ K34 regs R').
  { intros R M Hms HDIx HRGx Q12 Q13 Q14 Q16 Kx Hb.
    destruct (Hblk Hb) as (HBI & Hroom & Hfp).
    destruct (fin_blk_run R m1 M Y ln HDIx HFR HRGx Q12 Q13 ltac:(rewrite EL; exact Q14) Q16
                Hh ltac:(rewrite EL; lia) ltac:(lia) ltac:(rewrite EL; lia) Hai Hwb HBI Hroom Hfp)
      as (R' & M' & (Hms' & HDI' & D10 & HRG') & K').
    exists R', M'. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms | exact Hms']|].
    unfold FIN2. rewrite Hb. cbn [fst snd].
    split; [exact HDI'|]. split; [rewrite code_last by apply flast_rng; exact D10 | exact HRG']. }
  revert Hms2. destruct (Z.ltb_spec left mb) as [G|G]; intros Hms2.
  - (* left < min_block: the no-block tests *)
    destruct (f3_blk R2 m1 m Y ln HDI HFR HRG2 B11 B12 B16 Hbs ltac:(lia) Hai) as (R3 & Hms3 & HRG3 & D10 & Hfr3).
    unfold DeflStored6p_8.f3_pc in Hms3. fold left in Hms3, D10.
    revert Hms3 D10. destruct (DeflStored6p_8.f3_go flush Y left) eqn:Hgo; intros Hms3 D10.
    + apply (BLK R3 m ltac:(eapply msteps_trans; [exact Hms2 | exact Hms3]) HDI HRG3
               ltac:(rewrite (Hfr3 12%bv eq_refl); exact B12) ltac:(rewrite (Hfr3 13%bv eq_refl); exact B13)
               ltac:(rewrite (Hfr3 14%bv eq_refl); exact B14) ltac:(rewrite (Hfr3 16%bv eq_refl); exact B16) ltac:(k34_chain) ltac:(rewrite (EFC2 G); first [exact Hgo | reflexivity])).
    + exists R3, m. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      unfold FIN2. rewrite (EFC2 G); try rewrite Hgo. cbn [fst snd].
      split; [exact HDI|]. split; [exact (D10 eq_refl) | exact (HREGS_F _ HRG3)].
  - apply (BLK R2 m Hms2 HDI HRG2 B12 B13 B14 B16 K2 (EFC1 G)).
Qed.

End Walk.
End FXG.
