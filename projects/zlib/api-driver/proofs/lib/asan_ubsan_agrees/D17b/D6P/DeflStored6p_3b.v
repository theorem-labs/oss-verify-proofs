(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the copy loop: the loop
   head and the break test against the model's slen / sbrk / sbrkB / slast (trip_head), one whole trip (trip_run) and
   the loop (loop_run, against DeflateBlk.deflate_stored_loop). The loop leaves at +0x35c (a break: SP+16 still 1) or
   at +0x354 (the last block: the 0 store into SP+16 is the exit part's). Kit from DeflStored6p_1 (                  ).
   NEW.
              (          , zlib 1.4 and model move M1): the loop head is DeflStored6p_1's 1.4 blocks (b2a, b2c, b2b,
   b2d, b2e); the break test's last condition is M1's sall, which is _1's b2_all (sall_b2, hbrk_eq, hlast_eq); the loop
   leaves by the room test (+0x37c), by the break test (+0x3a0; lexit says which) or after the last block (+0x374). *)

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
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl AdlerModel RefDeflStored3 RefDeflStored4 RefDeflStored5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2 DeflStored6p_2b DeflStored6p_3.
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
Variable m0 : word -> option byte.
(* the frame slots the prologue left (SP+16 = 1: not the last block yet) *)
Hypothesis HF0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.FRM 1 m0.

Local Abbreviation SR := (DeflStored6p_3.SR mem S p zp ds sp m0).
Local Abbreviation fp_pre := (DeflStored6p_3.fp_pre ds).
Local Abbreviation FRM_TOPC := (DeflStored6p_3.FRM_TOPC ROM mem S p zp ds flush ra sp HH HMB m0).
Local Abbreviation strip := DeflStored6p_3.strip.
Local Abbreviation trip_core := (DeflStored6p_3.trip_core ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS ADLER m0).

Lemma FRM_SR : forall m1 X, SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.FRM 1 m1.
Proof. intros m1 X [_ HT]. exact (FRM_TOPC 1 m1 HF0 HT). Qed.

(* ------------------------------------------------------------------ *)
(* the loop head and the break test against the model's slen / sall / sbrk / sbrkB / slast (                       zlib
   1.4 and model move M1, where the break test's last condition is sall, zlib 1.4's all) *)
(* ------------------------------------------------------------------ *)

Definition hbrk (X : deflate_state) : bool := if flush =? 4 then sbrkB MINB X else sbrk flush MINB X.
Definition hlast (X : deflate_state) : Z := if flush =? 4 then slast X else 0.
Definition hstop (X : deflate_state) : bool := (cs_avail_out (ds_strm X) <? hdrb X) || hbrk X.

(* 1.4 has two exits from the loop head: the room test (+0x118 -> +0x37c) and the break test (+0x1ac -> +0x3a0) *)
Definition hbx (X : deflate_state) : bool := negb (cs_avail_out (ds_strm X) <? hdrb X).
Definition xpc (b : bool) : word :=
  if b then ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x37c)) : word).

Lemma lh_have_hdrb : forall X, DeflStored6p_1.lh_have X = hdrb X.
Proof. intros X. reflexivity. Qed.

Lemma sl1_eq : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> DeflStored6p_1.b2_l0 X = sL1 X.
Proof.
  intros X Hl Ha. unfold DeflStored6p_1.b2_l0, DeflStored6p_1.b2_l, sL1, MAX_STORED. fold (sleft X).
  destruct (Z.ltb_spec (sleft X) 65535), (Z.ltb_spec (cs_avail_in (ds_strm X)) (65535 - sleft X)),
           (Z.ltb_spec (sleft X + cs_avail_in (ds_strm X)) 65535); cbn [andb]; try lia.
  rewrite wrap32_mod, Z.mod_small by lia. reflexivity.
Qed.

Lemma slen_eq : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) ->
  slen X = if DeflStored6p_1.b2_l0 X <? DeflStored6p_1.b2_hv X then DeflStored6p_1.b2_l0 X else DeflStored6p_1.b2_hv X.
Proof.
  intros X Hl Ha. rewrite (sl1_eq X Hl Ha). unfold slen, DeflStored6p_1.b2_hv. change (DeflStored6p_1.lh_have X) with (hdrb X).
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X) - hdrb X) (sL1 X)), (Z.ltb_spec (sL1 X) (cs_avail_out (ds_strm X) - hdrb X)); cbv iota; lia.
Qed.

Lemma sall_b2 : forall X, sall X = DeflStored6p_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X)).
Proof. intros X. reflexivity. Qed.

Lemma hbrk_eq : forall X,
  hbrk X = (slen X <? MINB) && DeflStored6p_1.b2d_brk flush (slen X) (DeflStored6p_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X. unfold hbrk, sbrk, sbrkB, DeflStored6p_1.b2d_brk, Z_FINISH, Z_NO_FLUSH. rewrite sall_b2.
  destruct (Z.eqb_spec flush 4) as [F4|F4]; [rewrite F4|];
    destruct (slen X <? MINB), (slen X =? 0), (flush =? 0), (DeflStored6p_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X)));
    cbn; reflexivity.
Qed.

Lemma hlast_eq : forall X, hlast X = DeflStored6p_1.b2_last flush (DeflStored6p_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X. unfold hlast, slast, DeflStored6p_1.b2_last. rewrite sall_b2.
  destruct (Z.eqb_spec flush 4) as [F4|F4]; cbn [andb]; reflexivity.
Qed.

Local Abbreviation lh_blk := (DeflStored6p_1.lh_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2a_blk := (DeflStored6p_1.b2a_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_154 := (DeflStored6p_1.b2c_154 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_184 := (DeflStored6p_1.b2c_184 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2b_15c := (DeflStored6p_1.b2b_15c ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2b_188 := (DeflStored6p_1.b2b_188 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2d_194 := (DeflStored6p_1.b2d_194 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2e_1b0 := (DeflStored6p_1.b2e_1b0 ROM mem S p zp ds flush ra sp HH HMB).

(* from b2b_pc (the min_block test) to the exit (+0x3a0) or the _tr_stored_block call *)
Lemma head_after_b2b : forall regs m1 m X len (all : bool),
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> getr regs 11 = zw (if all then 1 else 0) ->
  getr regs 10 = zw strm -> 0 <= len < 65536 ->
  exists R,
    (msteps DPImg.psegs (mkst regs (DeflStored6p_1.b2b_pc ds len) m s6p_rom)
           (mkst R (if (len <? MINB) && DeflStored6p_1.b2d_brk flush len all
                    then ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) else ((waddr! AddrP.f__tr_stored_block) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS R
    /\ ((len <? MINB) && DeflStored6p_1.b2d_brk flush len all = true -> getr R 10 = zw strm)
    /\ ((len <? MINB) && DeflStored6p_1.b2d_brk flush len all = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (DeflStored6p_1.b2_last flush all)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x1cc)) : word) /\ getr R 9 = zw len
        /\ getr R 18 = zw (DeflStored6p_1.b2_last flush all))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r))
    /\ K34 regs R.
Proof.
  intros regs m1 m X len all HDI HSR HRG P9 P11 P10 Hl.
  pose proof (FRM_SR m1 X HSR) as HF1.
  unfold DeflStored6p_1.b2b_pc.
  destruct (Z.ltb_spec len MINB) as [T|T]; cbn [andb].
  - destruct (b2d_194 regs m1 m X 1 len all HDI HF1 HRG P9 P11 ltac:(lia)) as (R1 & Hms1 & HRG1 & A9 & A11 & Hfr1).
    unfold DeflStored6p_1.b2d_pc in Hms1.
    destruct (DeflStored6p_1.b2d_brk flush len all) eqn:EB.
    + exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
      split; [intros _; rewrite (Hfr1 10%bv eq_refl); exact P10|].
      split; [intros Hc; discriminate Hc|].
      intros r Hr. apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + destruct (b2e_1b0 R1 m1 m X 1 len all HDI HF1 HRG1 A9 A11 ltac:(lia))
        as (R2 & Hms2 & HRG2 & E9 & E18 & E10 & E11 & E12 & E13 & E1 & Hfr2).
      exists R2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HRG2|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; repeat (split; [assumption|]); assumption|].
      intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (b2e_1b0 regs m1 m X 1 len all HDI HF1 HRG P9 P11 ltac:(lia))
      as (R2 & Hms2 & HRG2 & E9 & E18 & E10 & E11 & E12 & E13 & E1 & Hfr2).
    exists R2. split; [| k34_chain]. split; [exact Hms2|]. split; [exact HRG2|].
    split; [intros Hc; discriminate Hc|].
    split; [intros _; repeat (split; [assumption|]); assumption|].
    exact Hfr2.
Qed.

(* from b2c_pc (the all test) through the min_block test to the exit or the call *)
Lemma head_after_b2c : forall regs m1 m X len,
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS regs -> getr regs 9 = zw len -> getr regs 21 = zw (sleft X) -> getr regs 10 = zw strm ->
  0 <= len < 65536 -> 0 <= sleft X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  let all := DeflStored6p_1.b2_all len (sleft X) (cs_avail_in (ds_strm X)) in
  exists R,
    (msteps DPImg.psegs (mkst regs (DeflStored6p_1.b2c_pc len (sleft X)) m s6p_rom)
           (mkst R (if (len <? MINB) && DeflStored6p_1.b2d_brk flush len all
                    then ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) else ((waddr! AddrP.f__tr_stored_block) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS R
    /\ ((len <? MINB) && DeflStored6p_1.b2d_brk flush len all = true -> getr R 10 = zw strm)
    /\ ((len <? MINB) && DeflStored6p_1.b2d_brk flush len all = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (DeflStored6p_1.b2_last flush all)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x1cc)) : word) /\ getr R 9 = zw len
        /\ getr R 18 = zw (DeflStored6p_1.b2_last flush all))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r))
    /\ K34 regs R.
Proof.
  intros regs m1 m X len HDI HSR HRG P9 P21 P10 Hl Hsl Hai all.
  pose proof (FRM_SR m1 X HSR) as HF1.
  unfold DeflStored6p_1.b2c_pc. destruct (Z.ltb_spec len (sleft X)) as [T|T].
  - destruct (b2b_188 regs m1 m X 1 len (sleft X) HDI HF1 HRG P9 ltac:(lia) ltac:(lia)) as (R1 & Hms1 & HRG1 & A9 & A11 & Hfr1).
    destruct (head_after_b2b R1 m1 m X len all HDI HSR HRG1 A9 A11 ltac:(rewrite (Hfr1 10%bv eq_refl); exact P10) Hl)
      as (R2 & (Hms2 & HRG2 & B1 & B2 & Hfr2) & K2).
    exists R2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRG2|]. split; [exact B1|]. split; [exact B2|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (b2b_15c regs m1 m X 1 len (sleft X) HDI HF1 HRG P10 P9 P21 ltac:(lia) ltac:(lia) Hai)
      as (R1 & Hms1 & HRG1 & A9 & A11 & Hfr1).
    destruct (head_after_b2b R1 m1 m X len all HDI HSR HRG1 A9 A11 ltac:(rewrite (Hfr1 10%bv eq_refl); exact P10) Hl)
      as (R2 & (Hms2 & HRG2 & B1 & B2 & Hfr2) & K2).
    exists R2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRG2|]. split; [exact B1|]. split; [exact B2|].
    intros r Hr. rewrite (Hfr2 r Hr). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

Lemma szwrap32_rng : forall v, - 2 ^ 31 <= szwrap 32 v < 2 ^ 31.
Proof. intros v. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (v + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. Qed.

(* the loop head: +0x104 -> an exit (+0x37c from the room test, +0x3a0 from the break test) or the _tr_stored_block
   call *)
Lemma trip_head : forall regs m1 m X,
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS regs -> 0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) m s6p_rom)
           (mkst R (if hstop X then xpc (hbx X) else ((waddr! AddrP.f__tr_stored_block) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS R
    /\ (hstop X = true -> getr R 10 = zw strm)
    /\ (hstop X = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (hlast X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x1cc)) : word) /\ getr R 9 = zw (slen X)
        /\ getr R 18 = zw (hlast X) /\ getr R 21 = zw (ds_strstart X - ds_block_start X)
        /\ getr R 22 = zw (ds_strstart X) /\ getr R 27 = zw (ds_block_start X)))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss.
  pose proof (hdrb_range X Hbv) as Hh.
  destruct (lh_blk regs m1 m X HDI HRG ltac:(lia) Hao) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & Hfr1).
  unfold DeflStored6p_1.lh_pc in Hms1. rewrite lh_have_hdrb in Hms1.
  unfold hstop, hbx.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T0|T0]; cbn [orb negb].
  - exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
    split; [intros _; exact A10 | intros Hc; discriminate Hc].
  - assert (Hsl : 0 <= sleft X) by (unfold sleft; lia). assert (Hsl2 : sleft X < 2 ^ 31) by (unfold sleft; lia).
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hsln : 0 <= slen X < 65536) by (unfold MAX_STORED in Rs1; lia).
    rewrite (hbrk_eq X), (hlast_eq X).
    destruct (b2a_blk R1 m1 m X HDI HRG1 A10 A11 A12 Hbs Hss Hai
                ltac:(rewrite lh_have_hdrb; lia) ltac:(rewrite lh_have_hdrb; lia))
      as (R2 & Hms2 & HRG2 & B10 & B12 & B9 & B11 & B21 & B27 & B22 & Hfr2).
    pose proof (slen_eq X Hsl ltac:(lia)) as Esl.
    pose proof (sl1_eq X Hsl ltac:(lia)) as El0.
    assert (Hhv0 : 0 <= DeflStored6p_1.b2_hv X)
      by (unfold DeflStored6p_1.b2_hv; change (DeflStored6p_1.lh_have X) with (hdrb X); lia).
    assert (Hl0 : 0 <= DeflStored6p_1.b2_l0 X < 65536) by (rewrite El0; unfold MAX_STORED in Rs1; lia).
    change (DeflStored6p_1.b2_l X) with (sleft X) in B21.
    Local Ltac th_fin Hms1 Hms2 Hms3 R3 HRG3 C9 C21 C10 B21 B22 B27 Hfr2 Hfr3 :=
      lazymatch goal with HDI : DeflKit6p.DI _ _ _ _ _ _ _ _ _ ?m1 ?m ?X, HSR : DeflStored6p_3.SR _ _ _ _ _ _ _ ?m1 ?X |- _ =>
        destruct (head_after_b2c R3 m1 m X (slen X) HDI HSR HRG3 C9 C21 C10 ltac:(lia) ltac:(lia) ltac:(lia))
          as (R4 & (Hms4 & HRG4 & D1 & D2 & Hfr4) & K4);
        exists R4; split; [| k34_chain]; split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                           eapply msteps_trans; [exact Hms3 | exact Hms4]|];
        split; [exact HRG4|]; split; [exact D1|];
        intros HF; destruct (D2 HF) as (E10 & E11 & E12 & E13 & E1 & E9 & E18);
        repeat (split; [assumption|]);
        split; [rewrite (Hfr4 21%bv eq_refl), (Hfr3 21%bv eq_refl); exact B21|];
        split; [rewrite (Hfr4 22%bv eq_refl), (Hfr3 22%bv eq_refl); exact B22|];
        rewrite (Hfr4 27%bv eq_refl), (Hfr3 27%bv eq_refl); exact B27 end.
    unfold DeflStored6p_1.b2a_pc in Hms2.
    revert Hms2. destruct (Z.ltb_spec (DeflStored6p_1.b2_l0 X) (DeflStored6p_1.b2_hv X)) as [S1|S1]; intros Hms2.
    + (* len kept: slen = b2_l0 *)
      assert (EL : slen X = DeflStored6p_1.b2_l0 X) by (rewrite Esl; destruct (Z.ltb_spec (DeflStored6p_1.b2_l0 X) (DeflStored6p_1.b2_hv X)); cbv iota; lia).
      rewrite <- EL in B9.
      destruct (b2c_184 R2 m1 m X (slen X) (sleft X) HDI HRG2 B9 B21 ltac:(lia) ltac:(lia)) as (R3 & Hms3 & HRG3 & C9 & Hfr3).
      pose proof (eq_trans (Hfr3 21%bv eq_refl) B21) as C21. pose proof (eq_trans (Hfr3 10%bv eq_refl) B10) as C10.
      th_fin Hms1 Hms2 Hms3 R3 HRG3 C9 C21 C10 B21 B22 B27 Hfr2 Hfr3.
    + (* len := have' *)
      assert (EL : slen X = DeflStored6p_1.b2_hv X) by (rewrite Esl; destruct (Z.ltb_spec (DeflStored6p_1.b2_l0 X) (DeflStored6p_1.b2_hv X)); cbv iota; lia).
      assert (Hhv : 0 <= DeflStored6p_1.b2_hv X < 65536) by lia.
      rewrite (szwrap_small 32 (DeflStored6p_1.b2_hv X)) in B11 by lia. rewrite <- EL in B11.
      destruct (b2c_154 R2 m1 m X (slen X) (sleft X) HDI HRG2 B11 B21 ltac:(lia) ltac:(lia)) as (R3 & Hms3 & HRG3 & C9 & Hfr3).
      pose proof (eq_trans (Hfr3 21%bv eq_refl) B21) as C21. pose proof (eq_trans (Hfr3 10%bv eq_refl) B10) as C10.
      th_fin Hms1 Hms2 Hms3 R3 HRG3 C9 C21 C10 B21 B22 B27 Hfr2 Hfr3.
Qed.

(* ------------------------------------------------------------------ *)
(* one whole trip of the copy loop: +0x104 -> +0x104 (on), an exit (+0x37c / +0x3a0) or +0x374 (the last block) *)
(* ------------------------------------------------------------------ *)

(* what the trip after the break test needs of the model, on the trip's intermediate states *)
Definition trip_pre (X : deflate_state) (last : Z) : Prop :=
  forall s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  BINV PBL X /\ 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL
  /\ fp_pre (hdr4 (tr_stored_block X None 0 last) (slen X))
  /\ (sleft X <> 0 -> 0 <= ds_block_start s3 /\ ds_block_start s3 + sL X <= 2 * ws
                      /\ Z.of_nat (length (cs_out_rev (ds_strm s3))) + sL X <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64)
  /\ (len' <> 0 -> len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4)
                   /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
                   /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
                   /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
                   /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)).

Definition trip_pc (X : deflate_state) : word :=
  if hstop X then xpc (hbx X)
  else if hlast X =? 0 then ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x374)) : word).
Definition trip_st (X : deflate_state) : deflate_state := if hstop X then X else strip X (hlast X).

Local Abbreviation b8_blk := (DeflStored6p_2.b8_blk ROM mem S p zp ds flush ra sp HH HMB).

Lemma trip_run : forall regs m1 m X,
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS regs ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  (hstop X = false -> trip_pre X (hlast X)) ->
  exists R m1' M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) m s6p_rom) (mkst R (trip_pc X) M s6p_rom)
    /\ DI m1' M (trip_st X) /\ SR m1' (trip_st X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS R
    /\ (hstop X = true -> getr R 10 = zw strm))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss Hpre.
  destruct (trip_head regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss) as (R1 & (Hms1 & HRG1 & Hst1 & Hgo1) & K1).
  unfold trip_pc, trip_st.
  destruct (hstop X) eqn:EH.
  - exists R1, m1, m. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HDI|]. split; [exact HSR|]. split; [exact HRG1|].
    exact Hst1.
  - destruct (Hgo1 eq_refl) as (A10 & A11 & A12 & A13 & A1 & A9 & A18 & A21 & A22 & A27).
    assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (hdrb_range X Hbv) as Hh.
    assert (Hgo : cs_avail_out (ds_strm X) >= hdrb X).
    { unfold hstop in EH. apply Bool.orb_false_elim in EH. destruct EH as [EH _]. apply Z.ltb_ge in EH. lia. }
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hlast : 0 <= hlast X <= 1) by (unfold hlast; destruct (flush =? 4); [destruct (slast_range X); lia | lia]).
    destruct (Hpre eq_refl _ _ _ eq_refl eq_refl eq_refl) as (HBI & Hroom & Hfp & Hcp & Hrd).
    destruct (trip_core R1 m1 m X (hlast X) _ _ _ HDI HSR HRG1 A10 A11 A12 A13 A1 A9 A18 A21 A22 A27 Hlast
                ltac:(unfold MAX_STORED in Rs1; lia) Hbs Hss HBI Hroom Hfp eq_refl eq_refl eq_refl Hcp Hrd)
      as (R2 & m1' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B18) & K2).
    rewrite (DeflStored6p_3.strip_vars X (hlast X) _ _ _ eq_refl eq_refl eq_refl) in HDI2, HSR2.
    destruct (b8_blk R2 m1' M2 _ (hlast X) HDI2 HRG2 B18 Hlast) as (R3 & Hms3 & HRG3 & Hfr3).
    unfold DeflStored6p_2.b8_pc in Hms3.
    exists R3, m1', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HSR2|]. split; [exact HRG3|].
    intros Hc; discriminate Hc.
Qed.

(* ------------------------------------------------------------------ *)
(* the copy loop: trips until a break or a last block                  *)
(* ------------------------------------------------------------------ *)

(* the model's loop body in the trip's terms *)
Lemma body_eq_h : forall X,
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 32 ->
  deflate_stored_body X flush MINB = if hstop X then (X, 0, true) else (strip X (hlast X), hlast X, false).
Proof.
  intros X Hbs Hss. unfold hstop.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T|T]; cbn [orb].
  - apply body_brkA. exact T.
  - unfold hbrk, hlast. destruct (Z.eqb_spec flush 4) as [F4|F4].
    + assert (E : deflate_stored_body X flush MINB = deflate_stored_body X Z_FINISH MINB) by (rewrite F4; reflexivity).
      rewrite E, (body_eqB MINB X Hbs Hss ltac:(lia)). destruct (sbrkB MINB X); reflexivity.
    + rewrite (body_eqA flush MINB X ltac:(unfold Z_FINISH; exact F4) Hbs Hss ltac:(lia)).
      destruct (sbrk flush MINB X); reflexivity.
Qed.

Definition lbounds (X : deflate_state) : Prop :=
  0 <= ds_bi_valid X <= 16 /\ 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 /\ 0 <= cs_avail_in (ds_strm X) < 2 ^ 32
  /\ 0 <= ds_block_start X <= ds_strstart X /\ ds_strstart X < 2 ^ 31.

(* what the loop needs of the model, trip by trip (the shape of RefDeflStored3.loopA_ok / RefDeflStored5.loopB_ok) *)
Fixpoint lpre (n : nat) (X : deflate_state) : Prop :=
  lbounds X /\
  match n with
  | O => hstop X = true
  | Datatypes.S f => hstop X = false -> trip_pre X (hlast X) /\ (hlast X = 0 -> lpre f (strip X (hlast X)))
  end.

(* 1.4: which of the two exits the loop leaves by (true: the break test's, +0x3a0) *)
Fixpoint lexit (n : nat) (X : deflate_state) : bool :=
  match n with
  | O => hbx X
  | Datatypes.S f => if hstop X then hbx X else if hlast X =? 0 then lexit f (strip X (hlast X)) else false
  end.

Lemma loop_run : forall n regs m1 m X,
  DI m1 m X -> SR m1 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS regs -> lpre n X ->
  exists R m1' M,
    (msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) m s6p_rom)
           (mkst R (if snd (deflate_stored_loop n X flush MINB) =? 0 then xpc (lexit n X)
                    else ((waddr! (AddrP.f_deflate_stored + 0x374)) : word)) M s6p_rom)
    /\ DI m1' M (fst (deflate_stored_loop n X flush MINB)) /\ SR m1' (fst (deflate_stored_loop n X flush MINB))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStored6p_3b.FXG.Walk.HREGS R /\ (snd (deflate_stored_loop n X flush MINB) = 0 -> getr R 10 = zw strm))
    /\ K34 regs R.
Proof.
  induction n as [|f IH]; intros regs m1 m X HDI HSR HRG HLp.
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hst).
    destruct (trip_run regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; rewrite Hst in Hc; discriminate Hc))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop) & K1).
    unfold trip_pc, trip_st in *. rewrite Hst in Hms, HDI', HSR'.
    exists R, m1', M. split; [| k34_chain]. cbn [deflate_stored_loop fst snd Z.eqb lexit].
    split; [exact Hms|]. split; [exact HDI'|]. split; [exact HSR'|]. split; [exact HRG'|]. intros _. exact (Hstop Hst).
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hnext).
    cbn [deflate_stored_loop lexit]. rewrite (body_eq_h X Hbs ltac:(lia)).
    destruct (trip_run regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; exact (proj1 (Hnext Hc))))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop) & K1).
    unfold trip_pc, trip_st in *.
    destruct (hstop X) eqn:EH.
    + exists R, m1', M. split; [| k34_chain]. cbn [fst snd Z.eqb].
      split; [exact Hms|]. split; [exact HDI'|]. split; [exact HSR'|]. split; [exact HRG'|]. intros _. exact (Hstop eq_refl).
    + destruct (Hnext eq_refl) as (_ & Hrec).
      destruct (Z.eqb_spec (hlast X) 0) as [L0|L0].
      * destruct (IH R m1' M _ HDI' HSR' HRG' (Hrec L0)) as (R2 & m1'' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B10) & K2).
        exists R2, m1'', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        repeat (split; [assumption|]); assumption.
      * exists R, m1', M. split; [| k34_chain]. cbn [fst snd].
        replace (hlast X =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0).
        split; [exact Hms|]. split; [exact HDI'|]. split; [exact HSR'|]. split; [exact HRG'|].
        intros Hc; exfalso; exact (L0 Hc).
Qed.

End Walk.
End FXG.
