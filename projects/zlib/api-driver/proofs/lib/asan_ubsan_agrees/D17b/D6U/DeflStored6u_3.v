(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), one trip of the copy
   loop after the break test: from the _tr_stored_block call (+0x158) to the loop's +0xa0, the model's
   stored trip [strip] (DeflInvStored.stripG's shape: the empty stored block, LEN / NLEN, flush_pending, the copy from the
   window, read_buf into next_out). Kit from DeflStored6u_1 (                  ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5 ZChkAdl RefFlushPend1 AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u ReadBuf6u FlushPend6u DeflStored6u_2.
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
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp DSTORED_FRAME6u) mem S p PBL).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6u DSTORED_FR6u).

Let HL : ZRH6u DSTORED_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register invariant (set by the prologue): s0 = S, sp, s1 = flush, s6 = S + 5928 (matches; insert at 4, bi_valid at 12,
   high_water at 16), s7 = used (avail_in at entry, lw: sign-extended), s8 = min_block, s9 = 0xffff,
   s10 = (flush <> 4), s11 = flush ^ 4 *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: s9 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: s6 = (flush == Z_FINISH) *)
Local Abbreviation HREGS := (DeflStored6u_1.HREGS S ds flush sp).
Local Abbreviation HREGS_via3 := (DeflStored6u_1.HREGS_via S ds flush sp).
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
      eapply (length_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6u]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6u s6u_segs m trod_ok6u ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6u]; lia]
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
  let pv := constr:(S :: SP :: flush :: USEDX :: MINB :: NZF :: F4 :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dsCu fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.
Local Ltac runT fuel dirs rds pinsx vbx pvx X := run_gen HPINST fuel dirs rds pinsx vbx pvx X.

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
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6u_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6u s6u_segs _ S 5968 trod_ok6u HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6u s6u_segs _ (p_pending_buf p) PBL trod_ok6u HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6u] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UHD2 := fresh "UHD2" in let UPV2 := fresh "UPV2" in let UI := fresh "UI" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  pose proof (zrh_HD2 _ _ _ _ _ _ _ HL) as UHD2; pose proof (zrh_PV2 _ _ _ _ _ _ _ HL) as UPV2; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6u in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE, DSTORED_FRAME6u, DSTORED_FR6u in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P22 := fresh "P22" in let P23 := fresh "P23" in
  let P24 := fresh "P24" in let P25 := fresh "P25" in let P26 := fresh "P26" in let P27 := fresh "P27" in
  pose proof HRG as (P8 & P2 & P9 & P22 & P23 & P24 & P25 & P26 & P27);
  pose proof NZF_rng; pose proof F4_rng.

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
          | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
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
              | KFrame => pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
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

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in
  destruct RF as (Hsp & HS & _); unfold DSTORED_FRAME6u in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Hypothesis ADLER : adler32_run6u ROM.

Lemma stored_k48 : DSTORED_FR6u + 48 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_k176 : DSTORED_FR6u + 176 <= DSTORED_FRAME6u. Proof. unfold DSTORED_FR6u, DSTORED_FRAME6u. lia. Qed.
Lemma stored_fr0 : 0 < DSTORED_FR6u. Proof. unfold DSTORED_FR6u. lia. Qed.

(* the base memory's link to the entry memory: everything outside the lz footprint (with the output so far) agrees,
   and the own frame's cells (sp - 112 .. sp) are those of [m0] (the memory after the prologue) *)
Variable m0 : word -> option byte.

Definition TOPC (m1 : word -> option byte) : Prop :=
  forall a (w : nat) v, sp - DSTORED_FR6u <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m0 a w v -> cell s6u_segs m1 a w v.

Definition SR (m1 : word -> option byte) (X : deflate_state) : Prop :=
  agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m1 /\ TOPC m1.

(* the model's trip (DeflInvStored.stripG's body) *)
Definition strip (s : deflate_state) (last : Z) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 last in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma ss_ss3 : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

(* read_buf into next_out and the emit, against the model's rbpost *)
Lemma rbpost_eq : forall s n, 0 <= ds_wrap s <= 2 -> 0 < n <= cs_avail_in (ds_strm s) ->
  let X5 := set_strm s (rbx_cs (ds_strm s) (ds_wrap s) n) in
  rbpost s n = set_strm X5 (cset_total_out (cset_avail_out (cs_emit (ds_strm X5) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n))
                                             (cs_avail_out (ds_strm X5) - n))
                                           (wrap64 (cs_total_out (ds_strm X5) + n))).
Proof.
  intros s n Hw Hn X5. subst X5. unfold rbpost, read_buf, rbx_cs, rb_io. cbv zeta.
  replace (if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) with n
    by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1].
  - rewrite !ss_ss3. first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
  - (* E14c: wrap 2 (crc32) or 0 *)
    destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2];
      rewrite !ss_ss3; first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
Qed.

Local Abbreviation call_tsb_g := (DeflStoredCall6u.call_tsb_g ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH stored_k48 stored_fr0).
Local Abbreviation call_fp := (FlushPend6u.call_fp ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH stored_k48 stored_fr0 MEMCPY TFBITS).
Local Abbreviation b3_blk := (DeflStored6u_2.b3_blk ROM mem S p zp ds flush ra sp HH HMB).

Lemma SR_mono : forall m1 X X', SR m1 X ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) <= Z.of_nat (length (cs_out_rev (ds_strm X'))) -> SR m1 X'.
Proof.
  intros m1 X X' [H Ht] Hl. split; [| exact Ht]. eapply agree_out_weaken; [exact H|].
  unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* _tr_stored_block(s, 0, 0, last), LEN / NLEN, flush_pending: from the call to +0x224 *)
(* ------------------------------------------------------------------ *)

Lemma tc_a : forall regs m1 m X last,
  DI m1 m X -> HREGS regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) ->
  getr regs 18 = zw (slen X) -> getr regs 19 = zw last -> getr regs 9 = zw (sleft X) ->
  0 <= last <= 1 -> 0 <= slen X < 65536 -> 0 <= sleft X < 2 ^ 31 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  FlushPend6u.fp_pre ds (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) M s6u_rom)
    /\ DI m1 M (flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)))
    /\ HREGS R /\ getr R 18 = zw (slen X) /\ getr R 19 = zw last /\ getr R 9 = zw (sleft X))
    /\ K34 regs R.
Proof.
  intros regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp.
  pose proof HRG as (_ & P2 & _).
  destruct (call_tsb_g regs m1 m X ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) None 0 0 last HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) Hlast ltac:(lia) (conj eq_refl eq_refl)
              P10 P11 P12 P13 P2 P1)
    as (R1 & m2 & Hms1 & HDI1 & _ & Hfr1).
  symex_pc_lit_in Hms1.
  assert (HRG1 : HREGS R1) by (apply (HREGS_via3 _ _ _ HRG Hfr1); reflexivity).
  destruct (b3_blk R1 m1 m2 (tr_stored_block X None 0 last) (slen X) (sleft X) HDI1 HRG1
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18) ltac:(rewrite (Hfr1 9%bv eq_refl); exact P20)
              Hlen Hleft ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A10 & A1 & A18 & A20 & Hfr2).
  pose proof HRG2 as (_ & Q2 & _).
  destruct (call_fp R2 m1 M2 _ ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) HDI2 A10 Q2 A1
              ltac:(apply ret_ok_even; reflexivity) Hfp)
    as (R3 & M3 & Hms3 & HDI3 & B2 & B1 & Hfr3).
  symex_pc_lit_in Hms3.
  exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|].
  split; [apply (HREGS_via3 _ _ _ HRG2 Hfr3); reflexivity|].
  split; [rewrite (Hfr3 18%bv eq_refl); exact A18|].
  split; [rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl); exact P19|].
  rewrite (Hfr3 9%bv eq_refl); exact A20.
Qed.

(* ------------------------------------------------------------------ *)
(* the copy from the window: +0x224 -> +0x2e8 *)
(* ------------------------------------------------------------------ *)

Local Abbreviation call_mcw := (DeflStoredCall6u.call_mcw ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u MEMCPY HH).
Local Abbreviation b4_zero := (DeflStored6u_2.b4_zero ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b4_copy := (DeflStored6u_2.b4_copy ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b5_blk := (DeflStored6u_2.b5_blk ROM mem S p zp ds flush ra sp HH HMB).

Lemma tc_b : forall regs m1 m X len left,
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 9 = zw left -> 0 <= len < 65536 -> 0 <= left < 2 ^ 31 ->
  (left <> 0 -> 0 <= ds_block_start X /\ ds_block_start X + b4_L len left <= 2 * ws
                /\ Z.of_nat (length (cs_out_rev (ds_strm X))) + b4_L len left <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64) ->
  exists R M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x230)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) M s6u_rom)
    /\ DI m1 M (if negb (left =? 0) then awpost X (b4_L len left) else X)
    /\ HREGS R /\ getr R 18 = zw (if negb (left =? 0) then len - b4_L len left else len) /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X len left HDI HRG P18 P20 Hlen Hleft Hcp.
  destruct (Z.eqb_spec left 0) as [L0|L0]; cbn [negb].
  - subst left. destruct (b4_zero regs m1 m X HDI HRG P20) as (R & Hms & HRG' & Hfr).
    exists R, m. split; [| k34_chain]. split; [exact Hms|]. split; [exact HDI|]. split; [exact HRG'|].
    split; [rewrite (Hfr 18%bv eq_refl); exact P18 | exact (Hfr 19%bv eq_refl)].
  - destruct (Hcp L0) as (Hbs0 & Hbsl & HLo & Htot).
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & EoutB & _ & _)) & _).
    pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as WwsB.
    assert (HLpB : 0 <= b4_L len left) by (unfold b4_L; destruct (Z.ltb_spec len left); lia).
    assert (HLa : b4_L len left <= cs_avail_out (ds_strm X)) by lia.
    assert (Hbs : 0 <= ds_block_start X < 2 ^ 31) by lia.
    assert (HLp : 0 <= b4_L len left <= len) by (unfold b4_L; destruct (Z.ltb_spec len left); lia).
    destruct (b4_copy regs m1 m X len left HDI HRG P18 P20 Hlen ltac:(lia) Hbs)
      as (R1 & Hms1 & HRG1 & A18 & A20 & A10 & A11 & A12 & A1 & Hfr1).
    destruct (call_mcw R1 m1 m X (Z.to_nat (b4_L len left)) ((waddr! (AddrU.f_deflate_stored + 0x288)) : word) HDI
                ltac:(apply ret_ok_even; reflexivity))
      as (R2 & Hms2 & B10 & Hfr2); rewrite ?Z2Nat.id by lia; try lia; try assumption.
    symex_pc_lit_in Hms2.
    assert (HRG2 : HREGS R2) by (apply (HREGS_via3 _ _ _ HRG1 Hfr2); reflexivity).
    destruct (b5_blk R2 m1 m X len (b4_L len left) HDI HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20)
                HLp ltac:(lia) HLa ltac:(lia) Hbsl Htot)
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & C18 & Hfr3).
    exists R3, M3. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|]. split; [exact C18|].
    rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf into next_out and the emit: +0x2e8 -> +0xa0 (DI's base memory moves to the memory after read_buf's copy) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation call_rbo := (ReadBuf6u.call_rbo ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH stored_k176 stored_fr0 MEMCPY ADLER).
Local Abbreviation b6_zero := (DeflStored6u_2.b6_zero ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b6_call := (DeflStored6u_2.b6_call ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b7_blk := (DeflStored6u_2.b7_blk ROM mem S p zp ds flush ra sp HH HMB).

(* read_buf's z_stream changes leave the output side alone (the wrap test inside blocks conversion) *)
Lemma rbx_cs_out : forall st w n,
  cs_avail_out (rbx_cs st w n) = cs_avail_out st /\ cs_total_out (rbx_cs st w n) = cs_total_out st
  /\ cs_out_rev (rbx_cs st w n) = cs_out_rev st.
Proof. intros st w n. unfold rbx_cs, rb_io. cbv zeta. destruct (w =? 1); [|destruct (w =? 2)]; cbn; auto. Qed.

Lemma tc_c : forall regs m1 m X len,
  DI m1 m X -> SR m1 X -> HREGS regs -> getr regs 18 = zw len -> 0 <= len < 65536 ->
  (len <> 0 -> len <= cs_avail_in (ds_strm X) < 2 ^ 32 /\ len <= cs_avail_out (ds_strm X)
               /\ 0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm ds))
               /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
               /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm X) < 2 ^ 64
               /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)) ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x2ec)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DI m1' M (if negb (len =? 0) then rbpost X len else X) /\ SR m1' (if negb (len =? 0) then rbpost X len else X)
    /\ HREGS R /\ getr R 19 = getr regs 19)
    /\ K34 regs R.
Proof.
  intros regs m1 m X len HDI HSR HRG P18 Hlen Hrd.
  destruct (Z.eqb_spec len 0) as [L0|L0]; cbn [negb].
  - subst len. destruct (b6_zero regs m1 m X HDI HRG P18) as (R & Hms & HRG' & Hfr).
    exists R, m1, m. split; [| k34_chain]. split; [exact Hms|]. split; [exact HDI|]. split; [exact HSR|]. split; [exact HRG' | exact (Hfr 19%bv eq_refl)].
  - destruct (Hrd L0) as (Hai & Hla & Hni & Hnl & Hw & Hcan & Had & Hti & Hto & Hib).
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & EinC & _ & _ & _)) & _).
    rewrite <- EinC in Hnl, Hib.
    destruct (b6_call regs m1 m X len HDI HRG P18 ltac:(lia) ltac:(lia))
      as (R1 & Hms1 & HRG1 & A18 & A10 & A11 & A12 & A1 & Hfr1).
    pose proof HRG1 as (Q8 & Q2 & Q9 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27).
    assert (Hrn : rb_n X len = len) by (unfold rb_n; destruct (Z.ltb_spec len (cs_avail_in (ds_strm X))); lia).
    destruct (call_rbo R1 m1 m X len ((waddr! (AddrU.f_deflate_stored + 0x30c)) : word) HDI
                ltac:(apply ret_ok_even; reflexivity) A1 Q2 A10 A11 A12 ltac:(lia) ltac:(lia) ltac:(rewrite Hrn; lia) ltac:(lia)
                Hni ltac:(rewrite Hrn; lia) Hw Hcan Had Hti Hib)
      as (R2 & M & Hms2 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr2 & _ & Hnz).
    rewrite Hrn in Hnz. destruct (Hnz L0) as (M0 & HDI2 & Hag2 & Hcl2).
    assert (HRG2 : HREGS R2).
    { unfold HREGS, DeflStored6u_1.HREGS. rewrite E8, E2.
      rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    destruct (b7_blk R2 M0 M _ len (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) HDI2 HRG2
                ltac:(rewrite E18; exact A18) ltac:(lia) ltac:(cbn [ds_strm set_strm]; rewrite (proj1 (rbx_cs_out _ _ _)); exact Hla) Hni
                ltac:(cbn [ds_strm set_strm]; rewrite (proj1 (proj2 (rbx_cs_out _ _ _))); exact Hto)
                ltac:(cbn [ds_strm set_strm]; rewrite (proj2 (proj2 (rbx_cs_out _ _ _))); exact Hcl2))
      as (R3 & M3 & Hms3 & HDI3 & HRG3 & _ & Hfr3).
    assert (Erb := rbpost_eq X len Hw ltac:(lia)). cbv zeta in Erb.
    exists R3, M0, M3. split; [| k34_chain].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [rewrite Erb; exact HDI3|].
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (ds_strm (rbpost X len)))) = Z.of_nat (length (cs_out_rev (ds_strm X))) + len).
      { rewrite Erb. cbn [ds_strm set_strm]. unfold cs_emit. cbn [cs_out_rev cset_total_out cset_avail_out cset_out_rev].
        rewrite (proj2 (proj2 (rbx_cs_out _ _ _))). rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      destruct HSR as [HSRa HSRt]. unfold SR. rewrite El.
      assert (El2 : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) len))))
                    = Z.of_nat (length (cs_out_rev (ds_strm X))) + len).
      { unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      split.
      - eapply agree_out_trans.
        + eapply agree_out_weaken; [exact HSRa|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
        + eapply agree_out_weaken; [exact Hag2|]. unfold DeflKit6u.GDo, ZRFo. rewrite El2. cbn [in_franges]. unfold DSTORED_FRAME6u, DSTORED_FR6u. intros x Hx. lia.
      - pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Eout & _ & _)) & _).
        pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
        assert (Hsp' : 448 <= sp <= 2 ^ 63) by exact Hsp.
        intros a w v Ha0 Ha1 Hc.
        assert (Ha0' : sp - 112 <= a) by exact Ha0.
        apply (cell_agree_out s6u_segs _ m1 M0 a w v Hag2); [| lia | lia | exact (HSRt a w v Ha0 Ha1 Hc)].
        intros x Hx Hin.
        exact (DeflKit6u.out_GDo ROM mem S p zp ds flush ra sp DSTORED_FRAME6u DSTORED_FR6u HH _ x Hin ltac:(rewrite El2; lia) ltac:(lia)). }
    split; [exact HRG3|].
    rewrite (Hfr3 19%bv eq_refl), E19, (Hfr1 19%bv eq_refl). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* the whole trip after the break test: _tr_stored_block's call -> +0xa0 *)
(* ------------------------------------------------------------------ *)

Lemma emit_len : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_mono : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_len, E; lia.
Qed.

(* generic forms, so the kernel never meets a cbn over the big trip terms *)
Lemma hdr4_strm : forall s len, ds_strm (hdr4 s len) = ds_strm s.
Proof. intros s len. unfold hdr4. cbn [ds_strm set_pending_buf]. reflexivity. Qed.

Lemma awpost_out : forall s L, Z.of_nat (length (cs_out_rev (ds_strm (awpost s L))))
                               = Z.of_nat (length (cs_out_rev (ds_strm s))) + Z.max 0 L.
Proof.
  intros s L. unfold awpost. cbn [ds_strm set_strm set_block_start cs_out_rev cset_avail_out cset_total_out].
  rewrite emit_len. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

Lemma strip_eq : forall X last,
  strip X last =
  (let s3 := flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) in
   let s4 := if negb (sleft X =? 0) then awpost s3 (sL X) else s3 in
   let len' := if negb (sleft X =? 0) then slen X - sL X else slen X in
   if negb (len' =? 0) then rbpost s4 len' else s4).
Proof. intros X last. unfold strip. cbv zeta. destruct (negb (sleft X =? 0)); reflexivity. Qed.

Lemma trip_core : forall regs m1 m X last s3 s4 len',
  DI m1 m X -> SR m1 X -> HREGS regs ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw last ->
  getr regs 1 = ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) ->
  getr regs 18 = zw (slen X) -> getr regs 19 = zw last -> getr regs 9 = zw (sleft X) ->
  0 <= last <= 1 -> 0 <= slen X < 65536 -> 0 <= sleft X < 2 ^ 31 ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL ->
  FlushPend6u.fp_pre ds (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  (sleft X <> 0 -> 0 <= ds_block_start s3 /\ ds_block_start s3 + sL X <= 2 * ws
                   /\ Z.of_nat (length (cs_out_rev (ds_strm s3))) + sL X <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64) ->
  (len' <> 0 -> len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4)
                /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
                /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
                /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
                /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)) ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0xa4)) : word) M s6u_rom)
    /\ DI m1' M (if negb (len' =? 0) then rbpost s4 len' else s4) /\ SR m1' (if negb (len' =? 0) then rbpost s4 len' else s4)
    /\ HREGS R /\ getr R 19 = zw last)
    /\ K34 regs R.
Proof.
  intros regs m1 m X last s3 s4 len' HDI HSR HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp Es3 Es4 El' Hcp Hrd.
  destruct (tc_a regs m1 m X last HDI HRG P10 P11 P12 P13 P1 P18 P19 P20 Hlast Hlen Hleft HBI Hroom Hfp)
    as (R1 & M1 & (Hms1 & HDI1 & HRG1 & A18 & A19 & A20) & K1).
  rewrite <- Es3 in HDI1.
  assert (EL : b4_L (slen X) (sleft X) = sL X) by reflexivity.
  destruct (tc_b R1 m1 M1 s3 (slen X) (sleft X) HDI1 HRG1 A18 A20 Hlen Hleft ltac:(rewrite EL; exact Hcp))
    as (R2 & M2 & (Hms2 & HDI2 & HRG2 & B18 & B19) & K2).
  rewrite EL, <- Es4 in HDI2. rewrite EL, <- El' in B18.
  assert (HSR4 : SR m1 s4).
  { apply (SR_mono m1 X s4 HSR). rewrite Es4, Es3.
    pose proof (fp_out_mono (hdr4 (tr_stored_block X None 0 last) (slen X))) as F.
    rewrite hdr4_strm, tsbg_strm in F.
    destruct (negb (sleft X =? 0)); [| lia].
    rewrite awpost_out. lia. }
  assert (Hl' : 0 <= len' < 65536).
  { rewrite El'. destruct (Z.eqb_spec (sleft X) 0); cbn [negb]; [lia|].
    unfold sL. destruct (Z.ltb_spec (slen X) (sleft X)); lia. }
  destruct (tc_c R2 m1 M2 s4 len' HDI2 HSR4 HRG2 B18 Hl' Hrd)
    as (R3 & m1' & M3 & (Hms3 & HDI3 & HSR3 & HRG3 & C19) & K3).
  exists R3, m1', M3. split; [| k34_chain].
  split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HDI3|]. split; [exact HSR3|]. split; [exact HRG3|].
  rewrite C19, B19. exact A19.
Qed.

(* the trip's end state is the model's stored trip *)
Lemma strip_vars : forall X last s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  (if negb (len' =? 0) then rbpost s4 len' else s4) = strip X last.
Proof. intros X last s3 s4 len' -> -> ->. rewrite strip_eq. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* the loop head and the break test against the model's slen / sbrk / sbrkB / slast *)
(* ------------------------------------------------------------------ *)

Definition hbrk (X : deflate_state) : bool := if flush =? 4 then sbrkB MINB X else sbrk flush MINB X.
Definition hlast (X : deflate_state) : Z := if flush =? 4 then slast X else 0.
Definition hstop (X : deflate_state) : bool := (cs_avail_out (ds_strm X) <? hdrb X) || hbrk X.

Lemma lh_have_hdrb : forall X, DeflStored6u_1.lh_have X = hdrb X.
Proof. intros X. reflexivity. Qed.

(* zlib 1.4 (                  ): the code's blocks (DeflStored6u_1) against the model's slen / sbrk / sbrkB / slast.
   With             's model move M1 (board        /       ; RefDeflStored2.sall) the model's `all` is 1.4's
   `slen >= sleft && slen - sleft == avail_in`, the code's b2_all by definition ([all_model]). The length itself is the
   same as 1.3.1's. *)
Lemma l0_sL1 : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> DeflStored6u_1.b2_l0 X = sL1 X.
Proof.
  intros X Hl Ha. unfold DeflStored6u_1.b2_l0, DeflStored6u_1.b2_l, sL1, MAX_STORED, sleft in *.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) 65535);
    destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) (65535 - (ds_strstart X - ds_block_start X)));
    destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535);
    cbn [andb]; first [lia | rewrite wrap32_mod, Z.mod_small by lia; lia].
Qed.

Lemma slen_code : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) ->
  slen X = (if DeflStored6u_1.b2_l0 X <? DeflStored6u_1.b2_hv X then DeflStored6u_1.b2_l0 X else DeflStored6u_1.b2_hv X).
Proof.
  intros X Hl Ha. rewrite (l0_sL1 X Hl Ha). unfold slen, DeflStored6u_1.b2_hv. change (DeflStored6u_1.lh_have X) with (hdrb X).
  destruct (Z.ltb_spec (sL1 X) (cs_avail_out (ds_strm X) - hdrb X));
    destruct (Z.ltb_spec (cs_avail_out (ds_strm X) - hdrb X) (sL1 X)); lia.
Qed.

Lemma all_model : forall X, sall X = DeflStored6u_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X)).
Proof. intros X. reflexivity. Qed.

Lemma hbrk_code : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= slen X ->
  hbrk X = (slen X <? MINB) && DeflStored6u_1.b2d_brk flush (slen X) (DeflStored6u_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X Hl Ha Hs. unfold hbrk, sbrk, sbrkB, DeflStored6u_1.b2d_brk, Z_FINISH, Z_NO_FLUSH.
  rewrite (all_model X).
  destruct (Z.eqb_spec flush 4) as [F4e|F4e]; [rewrite F4e|];
    destruct (slen X <? MINB), (slen X =? 0), (flush =? 0), (DeflStored6u_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X)));
    cbn; reflexivity.
Qed.

Lemma hlast_code : forall X, 0 <= sleft X -> 0 <= cs_avail_in (ds_strm X) -> 0 <= slen X ->
  hlast X = DeflStored6u_1.b2_last flush (DeflStored6u_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X))).
Proof.
  intros X Hl Ha Hs. unfold hlast, slast, DeflStored6u_1.b2_last.
  rewrite (all_model X).
  destruct (Z.eqb_spec flush 4); cbn [andb]; reflexivity.
Qed.

Local Abbreviation lh_blk := (DeflStored6u_1.lh_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2a_blk := (DeflStored6u_1.b2a_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_10c := (DeflStored6u_1.b2c_10c ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2c_124 := (DeflStored6u_1.b2c_124 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2d_140 := (DeflStored6u_1.b2d_140 ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b2e_154 := (DeflStored6u_1.b2e_154 ROM mem S p zp ds flush ra sp HH HMB).

Local Ltac fr2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity));
  apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* from b2c_pc (the min_block test) to the exit or the _tr_stored_block call *)
Lemma head_after_b2c : forall regs m1 m X len (all : bool),
  DI m1 m X -> HREGS regs -> getr regs 18 = zw len -> getr regs 11 = zw (if all then 1 else 0) -> 0 <= len <= 65535 ->
  exists R,
    (msteps s6u_segs (mkst regs (DeflStored6u_1.b2c_pc ds len) m s6u_rom)
           (mkst R (if (len <? MINB) && DeflStored6u_1.b2d_brk flush len all
                    then ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) else ((waddr! AddrU.f__tr_stored_block) : word)) m s6u_rom)
    /\ HREGS R
    /\ ((len <? MINB) && DeflStored6u_1.b2d_brk flush len all = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (DeflStored6u_1.b2_last flush all)
        /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) /\ getr R 18 = zw len
        /\ getr R 19 = zw (DeflStored6u_1.b2_last flush all))
    /\ ((len <? MINB) && DeflStored6u_1.b2d_brk flush len all = true ->
        forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 19]%bv = false -> getr R r = getr regs r))
    /\ K34 regs R.
Proof.
  intros regs m1 m X len all HDI HRG P18 P11 Hl.
  unfold DeflStored6u_1.b2c_pc.
  destruct (Z.ltb_spec len MINB) as [T|T]; cbn [andb].
  - destruct (b2d_140 regs m1 m X len all HDI HRG P18 P11 Hl) as (R1 & Hms1 & HRG1 & A18 & A11 & Hfr1).
    unfold DeflStored6u_1.b2d_pc in Hms1.
    destruct (DeflStored6u_1.b2d_brk flush len all) eqn:EB.
    + exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _ r Hr; apply Hfr1; eapply reg_in_sub; [| exact Hr]; reflexivity|].
      intros r Hr. apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity.
    + destruct (b2e_154 R1 m1 m X len all HDI HRG1 A18 A11 Hl)
        as (R2 & Hms2 & HRG2 & E18 & E19 & E10 & E11 & E12 & E13 & E1 & Hfr2).
      exists R2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HRG2|].
      split; [intros _; repeat (split; [assumption|]); assumption|].
      split; [intros Hc; discriminate Hc|].
      fr2 Hfr2 Hfr1.
  - destruct (b2e_154 regs m1 m X len all HDI HRG P18 P11 Hl)
      as (R2 & Hms2 & HRG2 & E18 & E19 & E10 & E11 & E12 & E13 & E1 & Hfr2).
    exists R2. split; [| k34_chain]. split; [exact Hms2|]. split; [exact HRG2|].
    split; [intros _; repeat (split; [assumption|]); assumption|].
    split; [intros Hc; discriminate Hc|].
    exact Hfr2.
Qed.

Lemma szwrap32_rng : forall v, - 2 ^ 31 <= szwrap 32 v < 2 ^ 31.
Proof. intros v. unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (v + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. Qed.

(* the loop head at 1.4: +0xa8 -> the exit (+0x370, s3 = 1) or the _tr_stored_block call (left in s1) *)
Lemma trip_head : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  exists R,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) m s6u_rom)
           (mkst R (if hstop X then ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) else ((waddr! AddrU.f__tr_stored_block) : word)) m s6u_rom)
    /\ HREGS R
    /\ (hstop X = true -> getr R 19 = zw 1 /\ getr R 10 = zw strm)
    /\ (hstop X = false ->
        getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (hlast X)
        /\ getr R 1 = ((waddr! (AddrU.f_deflate_stored + 0x16c)) : word) /\ getr R 18 = zw (slen X)
        /\ getr R 19 = zw (hlast X) /\ getr R 9 = zw (sleft X)))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HRG Hbv Hao Hai Hbs Hss.
  pose proof (hdrb_range X Hbv) as Hh.
  destruct (lh_blk regs m1 m X HDI HRG ltac:(lia) Hao) as (R1 & Hms1 & HRG1 & A19 & A10 & A11 & A13 & Hfr1).
  unfold DeflStored6u_1.lh_pc in Hms1. rewrite lh_have_hdrb in Hms1.
  unfold hstop.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (hdrb X)) as [T0|T0]; cbn [orb].
  - exists R1. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HRG1|].
    split; [intros _; split; assumption | intros Hc; discriminate Hc].
  - assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hsln : 0 <= slen X <= 65535) by (unfold MAX_STORED in Rs1; lia).
    pose proof (slen_code X Hsl ltac:(lia)) as Eslen.
    rewrite (hbrk_code X Hsl ltac:(lia) ltac:(lia)), (hlast_code X Hsl ltac:(lia) ltac:(lia)).
    destruct (b2a_blk R1 m1 m X HDI HRG1 A10 A11 A13 A19 Hbs Hss Hai
                ltac:(rewrite lh_have_hdrb; lia) ltac:(rewrite lh_have_hdrb; lia))
      as (R2 & Hms2 & HRG2 & B19 & B10 & B18 & B11 & B9 & B12 & Hfr2).
    assert (Hl0 : 0 <= DeflStored6u_1.b2_l0 X <= 65535)
      by (rewrite (l0_sL1 X Hsl ltac:(lia)); unfold MAX_STORED in Rs1; lia).
    assert (Hhv : 0 <= DeflStored6u_1.b2_hv X) by (unfold DeflStored6u_1.b2_hv; change (DeflStored6u_1.lh_have X) with (hdrb X); lia).
    unfold DeflStored6u_1.b2a_pc in Hms2.
    (* both entries of the min_block test give len = slen X in s2 and the all bit in a1 *)
    assert (HC : exists R3,
               msteps s6u_segs (mkst R2 (if DeflStored6u_1.b2_l0 X <? DeflStored6u_1.b2_hv X
                                         then ((waddr! (AddrU.f_deflate_stored + 0x10c)) : word)
                                         else ((waddr! (AddrU.f_deflate_stored + 0x124)) : word)) m s6u_rom)
                      (mkst R3 (DeflStored6u_1.b2c_pc ds (slen X)) m s6u_rom)
               /\ HREGS R3 /\ getr R3 18 = zw (slen X)
               /\ getr R3 11 = zw (if DeflStored6u_1.b2_all (slen X) (sleft X) (cs_avail_in (ds_strm X)) then 1 else 0)
               /\ (forall r : reg, reg_in r [11; 12; 18]%bv = false -> getr R3 r = getr R2 r)).
    { destruct (Z.ltb_spec (DeflStored6u_1.b2_l0 X) (DeflStored6u_1.b2_hv X)) as [T1|T1].
      - assert (Ec : slen X = DeflStored6u_1.b2_l0 X) by (rewrite Eslen; destruct (Z.ltb_spec (DeflStored6u_1.b2_l0 X) (DeflStored6u_1.b2_hv X)); lia).
        rewrite <- Ec in B18.
        destruct (b2c_10c R2 m1 m X (slen X) HDI HRG2 B18 B9 B12 B10 Hsln ltac:(unfold DeflStored6u_1.b2_l; lia) Hai)
          as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
        exists R3. split; [exact Hms3|]. split; [exact HRG3|]. split; [exact C18|]. split; [exact C11|].
        intros r Hr. apply Hfr3. eapply reg_in_sub; [| exact Hr]; reflexivity.
      - assert (Ec : slen X = DeflStored6u_1.b2_hv X) by (rewrite Eslen; destruct (Z.ltb_spec (DeflStored6u_1.b2_l0 X) (DeflStored6u_1.b2_hv X)); lia).
        rewrite (szwrap_small 32 (DeflStored6u_1.b2_hv X)) in B11 by lia. rewrite <- Ec in B11.
        destruct (b2c_124 R2 m1 m X (slen X) HDI HRG2 B11 B9 B12 B10 Hsln ltac:(unfold DeflStored6u_1.b2_l; lia) Hai)
          as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
        exists R3. split; [exact Hms3|]. split; [exact HRG3|]. split; [exact C18|]. split; [exact C11 | exact Hfr3]. }
    destruct HC as (R3 & Hms3 & HRG3 & C18 & C11 & Hfr3).
    destruct (head_after_b2c R3 m1 m X (slen X) _ HDI HRG3 C18 C11 Hsln) as (R4 & (Hms4 & HRG4 & D0 & D1 & Dfr) & K4).
    exists R4. split; [| k34_chain].
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms4]|].
    split; [exact HRG4|].
    split.
    + intros HB. rewrite HB in D1. specialize (D1 eq_refl).
      rewrite (D1 19%bv eq_refl), (Hfr3 19%bv eq_refl), (D1 10%bv eq_refl), (Hfr3 10%bv eq_refl). split; assumption.
    + intros HB. destruct (D0 HB) as (E10 & E11 & E12 & E13 & E1 & E18 & E19).
      repeat (split; [assumption|]).
      rewrite (Dfr 9%bv eq_refl), (Hfr3 9%bv eq_refl). exact B9.
Qed.

(* ------------------------------------------------------------------ *)
(* one whole trip of the copy loop at 1.4: +0xa8 -> +0xa8 (on, through +0xa4's `bnez s3`) or +0x370 (out) *)
(* ------------------------------------------------------------------ *)

(* what the trip after the break test needs of the model, on the trip's intermediate states *)
Definition trip_pre (X : deflate_state) (last : Z) : Prop :=
  forall s3 s4 len',
  s3 = flush_pending (hdr4 (tr_stored_block X None 0 last) (slen X)) ->
  s4 = (if negb (sleft X =? 0) then awpost s3 (sL X) else s3) ->
  len' = (if negb (sleft X =? 0) then slen X - sL X else slen X) ->
  BINV PBL X /\ 4 <= ds_pending (tr_stored_block X None 0 last) <= PBL
  /\ FlushPend6u.fp_pre ds (hdr4 (tr_stored_block X None 0 last) (slen X))
  /\ (sleft X <> 0 -> 0 <= ds_block_start s3 /\ ds_block_start s3 + sL X <= 2 * ws
                      /\ Z.of_nat (length (cs_out_rev (ds_strm s3))) + sL X <= OLEN0 + AV0 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64)
  /\ (len' <> 0 -> len' <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ len' <= cs_avail_out (ds_strm s4)
                   /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len' <= arr_len (cs_input (ds_strm ds))
                   /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4))) /\ 0 <= cs_adler (ds_strm s4) < 2 ^ 64
                   /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
                   /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256)).

Definition trip_pc (X : deflate_state) : word :=
  if hstop X then ((waddr! (AddrU.f_deflate_stored + 0x370)) : word)
  else if hlast X =? 0 then ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) else ((waddr! (AddrU.f_deflate_stored + 0x370)) : word).
Definition trip_st (X : deflate_state) : deflate_state := if hstop X then X else strip X (hlast X).

Local Abbreviation b8_blk := (DeflStored6u_2.b8_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation b8b_blk := (DeflStored6u_2.b8b_blk ROM mem S p zp ds flush ra sp HH HMB).

Lemma trip_run : forall regs m1 m X,
  DI m1 m X -> SR m1 X -> HREGS regs ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 ->
  (hstop X = false -> trip_pre X (hlast X)) ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) m s6u_rom) (mkst R (trip_pc X) M s6u_rom)
    /\ DI m1' M (trip_st X) /\ SR m1' (trip_st X) /\ HREGS R
    /\ (hstop X = true -> getr R 19 = zw 1 /\ getr R 10 = zw strm)
    /\ (hstop X = false -> hlast X <> 0 -> getr R 19 = zw 0 /\ getr R 10 = zw strm))
    /\ K34 regs R.
Proof.
  intros regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss Hpre.
  destruct (trip_head regs m1 m X HDI HRG Hbv Hao Hai Hbs Hss) as (R1 & (Hms1 & HRG1 & Hst1 & Hgo1) & K1).
  unfold trip_pc, trip_st.
  destruct (hstop X) eqn:EH.
  - exists R1, m1, m. split; [| k34_chain]. split; [exact Hms1|]. split; [exact HDI|]. split; [exact HSR|]. split; [exact HRG1|].
    split; [exact Hst1 | intros Hc; discriminate Hc].
  - destruct (Hgo1 eq_refl) as (A10 & A11 & A12 & A13 & A1 & A18 & A19 & A20).
    assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
    pose proof (hdrb_range X Hbv) as Hh.
    assert (Hgo : cs_avail_out (ds_strm X) >= hdrb X).
    { unfold hstop in EH. apply Bool.orb_false_elim in EH. destruct EH as [EH _]. apply Z.ltb_ge in EH. lia. }
    pose proof (slen_range X Hsl ltac:(lia) ltac:(lia)) as (Rs0 & _).
    pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
    assert (Hlast : 0 <= hlast X <= 1) by (unfold hlast; destruct (flush =? 4); [destruct (slast_range X); lia | lia]).
    destruct (Hpre eq_refl _ _ _ eq_refl eq_refl eq_refl) as (HBI & Hroom & Hfp & Hcp & Hrd).
    destruct (trip_core R1 m1 m X (hlast X) _ _ _ HDI HSR HRG1 A10 A11 A12 A13 A1 A18 A19 A20 Hlast
                ltac:(unfold MAX_STORED in Rs1; lia) ltac:(unfold sleft; lia) HBI Hroom Hfp eq_refl eq_refl eq_refl Hcp Hrd)
      as (R2 & m1' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B19) & K2).
    rewrite (strip_vars X (hlast X) _ _ _ eq_refl eq_refl eq_refl) in HDI2, HSR2.
    destruct (b8_blk R2 m1' M2 _ (hlast X) HDI2 HRG2 B19 Hlast) as (R3 & Hms3 & HRG3 & Hfr3).
    unfold DeflStored6u_2.b8_pc in Hms3.
    destruct (Z.eqb_spec (hlast X) 0) as [L0|L0].
    + exists R3, m1', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      split; [exact HDI2|]. split; [exact HSR2|]. split; [exact HRG3|].
      split; [intros Hc; discriminate Hc | intros _ Hc; exfalso; exact (Hc L0)].
    + destruct (b8b_blk R3 m1' M2 _ HDI2 HRG3) as (R4 & Hms4 & HRG4 & C19 & C10 & Hfr4).
      exists R4, m1', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                                 eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI2|]. split; [exact HSR2|]. split; [exact HRG4|].
      split; [intros Hc; discriminate Hc | intros _ _; split; assumption].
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

Lemma loop_run : forall n regs m1 m X,
  DI m1 m X -> SR m1 X -> HREGS regs -> lpre n X ->
  exists R m1' M,
    (msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0xa8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x370)) : word) M s6u_rom)
    /\ DI m1' M (fst (deflate_stored_loop n X flush MINB)) /\ SR m1' (fst (deflate_stored_loop n X flush MINB))
    /\ HREGS R /\ getr R 19 = zw (if snd (deflate_stored_loop n X flush MINB) =? 0 then 1 else 0) /\ getr R 10 = zw strm)
    /\ K34 regs R.
Proof.
  induction n as [|f IH]; intros regs m1 m X HDI HSR HRG HLp.
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hst).
    destruct (trip_run regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; rewrite Hst in Hc; discriminate Hc))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop & _) & K1).
    unfold trip_pc, trip_st in *. rewrite Hst in Hms, HDI', HSR'.
    destruct (Hstop Hst) as (A19 & A10).
    exists R, m1', M. split; [| k34_chain]. cbn [deflate_stored_loop fst snd]. repeat (split; [assumption|]); assumption.
  - destruct HLp as ((Hbv & Hao & Hai & Hbs & Hss) & Hnext).
    cbn [deflate_stored_loop]. rewrite (body_eq_h X Hbs ltac:(lia)).
    destruct (trip_run regs m1 m X HDI HSR HRG Hbv Hao Hai Hbs Hss ltac:(intros Hc; exact (proj1 (Hnext Hc))))
      as (R & m1' & M & (Hms & HDI' & HSR' & HRG' & Hstop & Hlast) & K1).
    unfold trip_pc, trip_st in *.
    destruct (hstop X) eqn:EH.
    + destruct (Hstop eq_refl) as (A19 & A10).
      exists R, m1', M. split; [| k34_chain]. cbn [fst snd]. repeat (split; [assumption|]); assumption.
    + destruct (Hnext eq_refl) as (_ & Hrec).
      destruct (Z.eqb_spec (hlast X) 0) as [L0|L0].
      * destruct (IH R m1' M _ HDI' HSR' HRG' (Hrec L0)) as (R2 & m1'' & M2 & (Hms2 & HDI2 & HSR2 & HRG2 & B19 & B10) & K2).
        exists R2, m1'', M2. split; [| k34_chain]. split; [eapply msteps_trans; [exact Hms | exact Hms2]|].
        repeat (split; [assumption|]); assumption.
      * destruct (Hlast eq_refl L0) as (A19 & A10).
        exists R, m1', M. split; [| k34_chain]. cbn [fst snd]. replace (hlast X =? 0) with false by (symmetry; apply Z.eqb_neq; exact L0).
        repeat (split; [assumption|]); assumption.
Qed.

End Walk.
End FXG.
