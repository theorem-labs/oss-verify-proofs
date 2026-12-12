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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p DeflStored6p_1 DeflStoredCall6p DeflStored6p_2 DeflStored6p_2b DeflStored6p_3 DeflStored6p_3b DeflStored6p_4 DeflStored6p_5 DeflStored6p_7 DeflStored6p_8 DeflStored6p_9 DeflStored6p_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6p_B () := KReplay.lz_vm "##[cI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3D6P>DeflStored6p_A4FRMS!swn34TOPC!sw`9DeflKit6p<region_facts!tsn1?DSTORED_FRAME6p!t&o<!t&,6p!y425Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!{@>Z!zs?1Z01!t#=add!t`>tC9!v@U2E18DSLayout8p_window!tP=mul!wNW8ZlibSpec6zmodel<DeflateState9ds_w_size!u7c6p_prev!smfhead!u_t<ds_hash!ubh=p_pending_buf!tzt>ds_lit_buf!w`jstrm!sm[Z!sm'zp_out!z^<6of_natC!#8>;lengthI!}6?0!vjt:cs_out_rev!t&t7ds!vx%!zktcs_avail!w7$!w~b5zp_in!trg6ZIface7arr_len!umt8cs_inp!ui\6MemRel4cell!#:P[2DP5DPImg5psegs!#75<subK!{R;3nat!#9a-!sE71C!#C'?;bv_unsignedC8!w0VPropExec4getrK!#D?C1K!#<y64True!sB:3and!#;x=>pow_pos_nonnegI!t,=!#>%<:pow!sf&!{#n6wrap32!sxg:!z~&Blk3MIN!{ytCds!#9a-_size!wS82eq01!#H:;:comparison!w4>7!sL%e!zv<4list01I4!sg&9micromega:ZM!s1';!s|%!ut$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool!#RA-!sF81I!|W;0!tZA=!tZ0C!zb<4fin!#7bW7CatExec6wbytes!#;UY:SymEx2Expr2zw!#Sl:?!s<26BvBase=Z_to_le_!tP_!#=#%@cell_write_other!}oF8!sJF5!sJF!zW=!#V~&!|6F7C!y@78eq_ind_rI!#=~?0!xp_D!#G[$_!wT0!zv9or!#5hG6".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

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
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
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
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_1.HREGS S sp).
Local Abbreviation HREGS_via3 := (DeflStored6p_1.HREGS_via S sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_1.FRM ds flush sp).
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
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
Local Abbreviation HREGSF := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_8.HREGSF S sp).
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
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_B ()) [] "#&:~p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG'pB1!t1$9Q19g002]Q!t4$3IS1:!t'$!s{&;O1S1<Q18O2g003nS1=p,2spf2f0O3g005?!s6%3f2!s6$6Pp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,5flushp,2ra!sa$g007dS1>g009@S1?p,2HHO<g00:YS1@Q1@g00;4S1AQ1>!sX$O2Q1A!sb';Pg00;mS1B!u-/CQ1BQ1:!s%1!sB&DO1S1E!vG'FO2S1GO2O2S1HQ!t>$Q1Ag00<KS1Ip,1S!t=$g00<iS1Jp,1SQ!t:&!s%+:!s+1:Q!vV%KO1S1L!t7%!s$02Q!t@%Q!uU'=FS1MQ1Ig00=bS1Np,1p!sN%AQ1JQ!s7'g00>kS1OQ1Cg00?HS1P!vs$O1O2S1Q!s~2!sc$Ig00@cS1R!sy3!s7&Q!s]=AjS!x+%!s]/!s7&Q!tS'C1!tP+!sn;DOS1T!sn3T!sn+g00E]!sk&!vx$4!ss?G=S1U!ss3!s7&!w^4D!xS'V!s,%W!s|;HDS1X!zc$!s}/!s8'Q1Jg00IKS1Yg00Ikg00JKS1Zg00Jig00LES1[!u}'1O2!wo$M^Q!s;1!tI0!tF&O<S1\!tF-M!tF$!s8'g00PBQ!t6$QU!st:!s$1S1]!t/&HQ1]Q!}c'5f4O3f0!s<'@g00RoS1^g00T2S1_f9!uY%U:S1`!sY$!vi42!{:&aO1S1b!vm%c!s,%dO2S1e!sX1!{l%4O1S1fO1S1g!{b'S1hO2S1ig00UWS1jQ!s%7g00V6O!|D2S1kg00VUS1lQ17g00W?S1mf7g00XAS1nQ1<!tR$3!vW$XdS1oO3S1p!v8$5!v3$^Q!ub&Q!t~32Q!tv%q!t8%r!s,%sO2S1tQ1kQ!tB$Q1mf7Q!t8,5O1S1uQ!t6%v!t6H:!#7$'!t0%wO2S1x!t0<fO1!t,&y!t,B6O1S1zO1S1{O2S1|!sy<q!sy+}!u$HE!t{,~O2S20!t$<g!t$'21!t$<WO2S22!si<b!si+3!vmK2!#8%,24O1S25O1S2!yU&S27O2S28!t@<:Q1aO1!tE+9!yDJ!t8%:O1S2;!t8'<O2S2=!t8<2Q1KO1S2>!t;+?!t;D2>!t''@O2S2A!t'<L!s{+B!s{?cO1S2CO2S2D!sq;2;!sq+E!sq?rO1S2FO2S2G!v{>2:!v{-H!sv?6O1S2IO2S2J!ti<6!sq+K!sq'!sn4VO1S2LO2S2M!tf?5!tf-N!ss%!#6C&!s$1!t|0i!sy08Q!#3d7t!sK3!~y7x!sK3!~?7|!sK3!}i6!}G28Q!}47!}%28Q!|n7!|428Q!{t7!{G28Q!{+7!zg28Q!zT7!zA28Q!z-7!ys28Q!y[7!yH28Q!y54!xz28Q!xbAO2f6!sb&;!xc39!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc6<!xc3:!xc3<!xc3:Q!~GK=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=6=!x=3;!x=3=!x=3;!x=@!wI0!}w1<!}w6!x`4<!x`G<!x`G<!x`G<!x`G<!x`G<!x`G<!x`G<!x`G<!x`G<!x`G<!x`D<!#7\D0!sb&?!x>3=!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>6@!x>3>!x>3@!x>3>!}xJA!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn6A!wn3?!wn3A!wn3?!wn>!wG0!#6f0@!#6f5A!}N3@!}N6!x^4@!x^G@!x^G@!x^G@!x^G@!x^G@!x^G@!x^G@!x^G@!x^G@!x^D@!#6fLC!wq3A!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq6D!wq3B!wq3D!wq3B!}QHE!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG6E!wG3C!wG3E!wG3C!wG<!wE0!#5p0D!#5p5E!#5p2D!#5p5E!|}3D!|}6!x\4D!x\GD!x\GD!x\GD!x\GD!x\GD!x\GD!x\GD!x\GD!x\DD!#5pLG!wL3E!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL6H!wL3F!wL3H!wL3F!}&FI!vx3G!vx6I!vx3G!vx6I!vx3G!vx6I!vx3G!vx6I!vx3G!vx6I!vx3G!vx6I!vx3G!vx6I!vx3G!vx3I!vx3G!vx:!s{/!#4z1H!#4z5I!#4z2H!#4z5I!#4z2H!#4z5I!|T3H!|T6!xZ4H!xZGH!xZGH!xZGH!xZGH!xZGH!xZGH!xZGH!xZDH!#4zLK!w#3I!w#6L!w#3J!w#6L!w#3J!w#6L!w#3J!w#6L!w#3J!w#6L!w#3J!w#6L!w#3J!w#6L!w#3J!w#3L!w#3J!|[DM!vQ3K!vQ6M!vQ3K!vQ6M!vQ3K!vQ6M!vQ3K!vQ6M!vQ3K!vQ6M!vQ3K!vQ6M!vQ3K!vQ3M!vQ3K!vQ8!sy/!#4+1L!#4+5M!#4+2L!#4+5M!#4+2L!#4+5M!#4+2L!#4+5M!|'3L!|'6!xX4L!xXGL!xXGL!xXGL!xXGL!xXGL!xXGL!xXDL!#4+LO!vZ3M!vZ6P!vZ3N!vZ6P!vZ3N!vZ6P!vZ3N!vZ6P!vZ3N!vZ6P!vZ3N!vZ6P!vZ3N!vZ3P!vZ3N!|4BQ!v&3O!v&6Q!v&3O!v&6Q!v&3O!v&6Q!v&3O!v&6Q!v&3O!v&6Q!v&3O!v&3Q!v&3O!v&6!sw/!#361P!#365Q!#362P!#365Q!#362P!#365Q!#362P!#365Q!#362P!#365Q!{Z3P!{Z6!xV4P!xVGP!xVGP!xVGP!xVGP!xVGP!xVDP!#36LS!v53Q!v56T!v53R!v56T!v53R!v56T!v53R!v56T!v53R!v56T!v53R!v53T!v53R!{e@U!u[3S!u[6U!u[3S!u[6U!u[3S!u[6U!u[3S!u[6U!u[3S!u[3U!u[3S!u[4!su/!~@2T!~@6U!~@3T!~@6U!~@3T!~@6U!~@3T!~@6U!~@3T!~@6U!~@3T!~@6U!{13T!{16!xT4T!xTGT!xTGT!xTGT!xTGT!xTDT!~@MW!uh3U!uh6X!uh3V!uh6X!uh3V!uh6X!uh3V!uh6X!uh3V!uh3X!uh3V!{>>Y!u43W!u46Y!u43W!u46Y!u43W!u46Y!u43W!u43Y!u43W!u42!ss/!}J2X!}J6Y!}J3X!}J6Y!}J3X!}J6Y!}J3X!}J6Y!}J3X!}J6Y!}J3X!}J6Y!}J3X!}J6Y!z`3X!z`6!xR4X!xRGX!xRGX!xRGX!xRDX!}JM[!uC3Y!uC6\!uC3Z!uC6\!uC3Z!uC6\!uC3Z!uC3\!uC3Z!zo<]!te3[!te6]!te3[!te6]!te3[!te3]!te3[!te0!sq/!|T2\!|T6]!|T3\!|T6]!|T3\!|T6]!|T3\!|T6]!|T3\!|T6]!|T3\!|T6]!|T3\!|T6]!|T3\!|T6]!z73\!z76!xP4\!xPG\!xPG\!xPD\!|TM_!tv3]!tv6`!tv3^!tv6`!tv3^!tv3`!tv3^!zH:a!t>3_!t>6a!t>3_!t>3a!t>3_!t>-!so/!{^2`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!{^3`!{^6a!yf3`!yf6!xN4`!xNG`!xND`!{^Mc!tQ3a!tQ6d!tQ3b!tQ3d!tQ3b!yy8e!so3c!so3e!so3c!so+!sm/!zh2d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!zh3d!zh6e!y=3d!y=6!xL4d!xLDd!zhMg!t+3e!t+3h!t+3f!t++g00Y@S2O!sP+!yW2g!yW&S2P!uH/h!yZ3g!yZ&S2QO5S2R!sQ0x!sQ3!y`$S2SO5S2T!sQ0|!sQ3!yf$S2UO5S2V!sQ/!yl2g!yl&S2WO5S2X!sQ02!sQ3!yr$S2YO5S2Z!sQ08!sQ3!yx$S2[O5S2\!sQ0=!sQ3!y~$S2]O5S2^!sQ0A!sQ3!z+$S2_O5S2`!sQ0D!sQ3!z2$S2aO5S2b!sQ0G!sQ3!z8$S2cO5S2d!sQ0J!sQ3!y8$S2eO5S2f!y>;g!y>&S2gO5S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2!#4C'2Pg00Y[Q1CQ1FO2S2sQ1MQ1IQ1CO2S2t!$sI$!sB$!s?'GO2!$}m%2u!s/'v!sN'!s\$wg00ZCS2xg00Z_!t&%f1O3pB0000i202HapB0120S2yQ2wQ2x!sf'!t'+pB1!sF$zp,3HMB!vV$!$t|%[Cg00\UQ1`g00]h!$wz-;!$u6$!$zM+O1S2{O2S2|Q1MQ2{!$kS&2!s%7zO1!s$42S2}O2S2~Q1@Q2|Q2}!tV$eQ1i!~M$!s9$f6g00_MS30g00_gg00`!vc+O2Q2teO1S31Q2u!$ve$`nS32g00aNS3!$sN$b:S34Q!s3'ZQ1Zf1O2S35g00c8S36Q1Z!sB$cVS37g00d:S38!s;'deS39g00eDS3:Q3:g00edS3;g00fDS3<!tD%fo!s-%gRQ1ZQ13O2S3=g00h5S3>!s9$dO2O3S3?g00hXS3@g00i?S3AQ1ZQ3?Q!sL&h!sL%BO4g00ibS3CO7g00jBQ!t`&Q3;O2S3Dg00jdf0f2Q!v7$kVS3Eg00l6S3FO2g00lVQ!s8$m0f0f2O2Q3FO3dg00m\!t8$If1O3O4S3Gi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!y|$4!sr$AQ1`f0!uZ$S3HQ1JQ3H!uB$S3I!z3$124f0!%+#$1i257__arith!sw$5i266__sat3!s6$6i272H0!t,$7i281H!s1$8f1f0O2n20010!s#$12!s/&i291a!sb$9i2:!sr%2!s6$:!sx%!tp%!${\%?O2S3J!yz$eQ2sQ2vQ2yQ!{s+!zL3J!~+$uO2!%-6%!zV'Q!z2'Q32!ys$Q!y{&Q35Q!yj&Q37!w~,9Q!yV$Q3;Q!yL$Q!xj&B!xj'uO2S3KO3Q3@Q3=O4Q3CO7Q3DQ3G!wa%!wU%!wL%!wD1JQ3I!sg$f0!w64!w'%!v#%!vs%!vnC!vi%!v_4!v$%YQ1kO1S3L!v0+ef]O6Q2OQ2RQ2r!#BM'2Q!v|FeQ1t!vrp?!v\$!|d2s!|d%M!vrO!{-,sO2S3N!vv|3J!uz$!zJJt!zJ~Q3MQ!z?]N!z?~!z?+tQ!z70Y!z7&TQ2q!#I9'2S!z7Ix!z7~!z7&w!z7%O!z7YwO2S3P!z7~!uz$!z7Jx!z7~Q3O!z7^P!z7~!z7+x!z71U!z7&VQ2p!#O}'2U!z7I|!z7~!z7&{!z7%Q!z7Y{O2S3R!z7~!uz$!z7J|!z7~Q3Q!z7^R!z7~!z7+|!z71Q!z7&XQ2o!#Vi'2W!z7H20!z7~!z7&~!z7%S!z7Y~O2S3T!z7~!uz$!z7I20!z7~Q3S!z7^T!z7~!z7'20!z71M!z7&ZQ2n!#]U'2Y!z7I2!z7~!z7&W!z7%U!z7YWO2S3V!z7~!uz$!z7J2!z7~Q3U!z7^V!z7~!z7+2!z71I!z7&\Q2m!#dA'2[!z7I8!z7~!z7%27!z7%W!z7X27O2S3X!z7~!uz$!z7J8!z7~Q3W!z7^X!z7~!z7+8!z71E!z7&^Q2l!#k,'2]!z7I=!z7~!z7&<!z7%Y!z7Y<O2S3Z!z7~!uz$!z7J=!z7~Q3Y!z7^Z!z7~!z7+=!z71A!z7&`Q2k!#qq'2_!z7IA!z7~!z7&@!z7%[!z7Y@O2S3\!z7~!uz$!z7JA!z7~Q3[!z7^\!z7~!z7+A!z71=!z7&bQ2j!#x]'2a!z7ID!z7~!z7&C!z7%]!z7YCO2S3^!z7~!uz$!z7JD!z7~Q3]!z7^^!z7~!z7+D!z719!z7&dQ2i!$#I'2c!z7IG!z7~!z7&F!z7%_!z7YFO2S3`!z7~!uz$!z7JG!z7~Q3_!z7^`!z7~!z7+G!z715!z7&fQ2h!$-5'!viHeQ2J!z7~!z7&I!z7%a!z7YIO2S3b!z7~!uz$!z7JJ!z7~Q3a!z7^b!z7~!z7+J!z711O6!$4s'2g!z-IM!z-~!z-&L!z-%c!z-YLO2S3d!z-~!uz$!z-JM!z-~Q3c!z-^d!z-~!z-+M!z-10O6O4!s$9i2;3C!t9&;i2<3C!tL&<!tF'11!t=$1!tF/0128i2=3C25!s3$=!sSE>3C24!s3$>!sSE?3C!vY&?!sSE@3C22!s3$@!sSEA3C2!$-<$A!sSEB3C2!s3%B!sSEC3C19!s3$C!sSED3C18!s3$D!sSEE2C!t#%E!sREF2C!s~%F!sREG2C!v%%G!sR=!&+r'8f7O3ei2H2_!$0b$Hi2I3Hsp!s3$I!zd+!sh%!zd38i2J2HT!sR$Ji2K2HF!s2$Ki2L5regs!tc%Li2M2m!tc%Mi2N2m!s>%No").
Qed.

Lemma FRMS_keep : forall b M X regs0, FRMS b regs0 -> DI b M X -> FRMS M regs0.
Proof.
  intros b M X regs0 HF HDI.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold DeflStored6p_A.FRMS in *.
  destruct HF as (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27).
  repeat split;
    (eapply (DeflKit6p.top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DSTORED_FR6p; lia | cbn; lia]).
Qed.

Lemma FRMS_st16 : forall M regs0 v, FRMS M regs0 -> FRMS (wbytes M (zw (SP + 16)) (Z_to_le_bytes 8 v)) regs0.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStored6p_B ()) [] "#'TQp%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1pB1000g002]Q!t4$3IS1;!t'$!s{&<O1S1=Q19O2g00JKS1>g003nS1?p,2spf2f1O3g006Pp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,5flushp,2ra!sa$g007dS1@g009@p,2HHO<g00:YS1AQ1Ag00;4S1BQ1@!sU$O2Q1B!s_';PS1Cg00;mS1D!t~/EQ1DQ1;!s%1!sB&FO1S1G!s2%HO1S1IO2S1JO2S1KO2S1LQ!tG$Q1Bg00<KS1Mp,1S!tF$g00<iS1Np,1SQ!t@&!s%+;!s+1;Q!vT%OO1S1PO1!s$42Q1JO2O2Q!u^'=FS1QQ1Mg00=bS1Rp,1p!sN%BQ1NQ!s7'g00>kS1SQ1Eg00?HS1T!vy$O1O2S1U!s~2!sc$Mg00@cS1V!sy3!s7&Q!s]=AjS1W!s]3!s7&Q!tS'C1!tP+!sn;DOS1X!sn3X!sn+g00E]!sk&!vx$4!ss?G=S1Y!ss3!s7&!w^4F!w6%S1Z!s,%[!s|;HDS1\!zi$!s}/!s8'Q1Ng00IKS1]g00IkS1^Q!{l$Jig00LES1_!u{'1O2!wm$M^Q!s;1!tG0!tD&O<S1`!tD-Q!tD$!s8'g00PB!t6%QU!st:!s$1S1a!t/&LQ1aQ!}W&g00n;S1bf5g00o>!uC%U:S1c!sE$!vS42!z|&dO1S1e!vW%f!s,%gO2S1h!sX$6O1S1iO2S1jO1S1kg010CS1lg00UWS1mQ!s%7g00V6!{t3S1nf3O2O3f4O3f0!u3'Ag00RoS1og00T2S1pf8!v=$h!u#1!|}%4O1S1qO1S1r!s},sO2S1tQ1ng00VUS1uQ18g00W?S1vf7g00XAS1wQ1=!sx$3!w8$XdS1xO3S1y!vq$5!vl$oQ!tL;2Q!tD%z!t@%{!s,%|O2S1}Q1nQ!tB$Q1vf7Q!t8,5O1S1~Q!t6$20!t6H;!#7Z%!uQ&21O2S22!t0<qO1!t,&3!t,B7O1S24O1S25O2S26!sy<z!sy+7!u$HG!ty'8O1S29O2S2:!t'<r!t'+;!t'<[O2S2<!si<e!si+=!vpK2!#8i,2>O1S2?O1S2@!u0'AO2S2B!t@<;Q1dO1!tE+C!yGJ!t8%DO1S2E!t8'FO2S2G!t8<2Q1OO1S2H!t;+I!t;D2H!t''JO2S2K!t'<P!s{+L!s{?fO1S2MO2S2N!sq;2E!sq+O!sq?{O1S2PO2S2Q!v{>2D!v{-R!sv?!{&$SO2S2T!ti<@!sq+U!sq'!sn4ZO1S2VO2S2W!tf??!tf-X!ss%!#7#&!s$1!t|+Q1bf9Q1kQ1lQ1nf7O2O3S2YQ1t!t608Q!#3|3Q2YQ!#3P18Q!#3:3Q2YQ!~l28Q!~Y4!sL$6!sL37!sL7:!sL3;!sL7<!sL3=!sL7B!sL3C!sL7G!sL3I!sL7K!sL3L!sL7N!sL3O!sL7Q!sL3R!sL7T!sL3!yU0!sI$W!sI3!y'@O2f!z:':!xo39!xo5f;!xn3:!xn5f;!xm3:!xm5f;!xl3:!xl5f;!xk3:!xk5f;!xj3:!xj5f;!xi3:!xi5f;!xh3:!xh5f;!xg3:!xg5f;!xf3:!xf5f;!xe3:!xe5f;!xd3:!xd2f;!xc3:Q!~hJf<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=6<!x=3;!x=3<!x=3;!x=@!t%+Q1bf=!#7}+;!#7}$Z!~43<!#7}6Z!xv3<!#7}6Z!xw3<!#7}6Z!xx3<!#7}6Z!xy3<!#7}6Z!xz3<!#7}6Z!x{3<!#7}6Z!x|3<!#7}6Z!x}3<!#7}6Z!x~3<!#7}6Z!y#3<!#7}6Z!y$3<!#7}3Z!y%3<!#7}D0!ye&>!xI3=!~A6?!xH3>!~A6?!xG3>!~A6?!xF3>!~A6?!xE3>!~A6?!xD3>!~A6?!xC3>!~A6?!xB3>!~A6?!xA3>!~A6?!x@3>!~A6?!x?3>!~A3?!x>3>!~AIf@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn6@!wn3?!wn3@!wn3?!wn>!t#+Q1bfA!#7/+?!#7/$[!#7/2@!#7/6[!}d3@!#7/6[!xu3@!#7/6[!xv3@!#7/6[!xw3@!#7/6[!xx3@!#7/6[!xy3@!#7/6[!xz3@!#7/6[!x{3@!#7/6[!x|3@!#7/6[!x}3@!#7/6[!x~3@!#7/3[!y#3@!#7/LB!w{3A!}r6C!wz3B!}r6C!wy3B!}r6C!wx3B!}r6C!ww3B!}r6C!wv3B!}r6C!wu3B!}r6C!wt3B!}r6C!ws3B!}r6C!wr3B!}r3C!wq3B!}rGfD!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG6D!wG3C!wG3D!wG3C!wG<!s}+Q1bfE!#69+C!#69$\!#692D!#696\!#692D!#696\!}<3D!#696\!xt3D!#696\!xu3D!#696\!xv3D!#696\!xw3D!#696\!xx3D!#696\!xy3D!#696\!xz3D!#696\!x{3D!#696\!x|3D!#693\!x}3D!#69LF!wU3E!}K6G!wT3F!}K6G!wS3F!}K6G!wR3F!}K6G!wQ3F!}K6G!wP3F!}K6G!wO3F!}K6G!wN3F!}K6G!wM3F!}K3G!wL3F!}KEfH!vx3G!vx6H!vx3G!vx6H!vx3G!vx6H!vx3G!vx6H!vx3G!vx6H!vx3G!vx6H!vx3G!vx6H!vx3G!vx3H!vx3G!vx:!s{+Q1bfI!#5C+G!#5C$]!#5C2H!#5C6]!#5C2H!#5C6]!#5C2H!#5C6]!|l3H!#5C6]!xs3H!#5C6]!xt3H!#5C6]!xu3H!#5C6]!xv3H!#5C6]!xw3H!#5C6]!xx3H!#5C6]!xy3H!#5C6]!xz3H!#5C3]!x{3H!#5CLJ!w/3I!||6K!w-3J!||6K!w,3J!||6K!w+3J!||6K!w'3J!||6K!w&3J!||6K!w%3J!||6K!w$3J!||3K!w#3J!||CfL!vQ3K!vQ6L!vQ3K!vQ6L!vQ3K!vQ6L!vQ3K!vQ6L!vQ3K!vQ6L!vQ3K!vQ6L!vQ3K!vQ3L!vQ3K!vQ8!{O,1bfM!#4M+K!#4M$^!#4M2L!#4M6^!#4M2L!#4M6^!#4M2L!#4M6^!#4M2L!#4M6^!|D3L!#4M6^!xr3L!#4M6^!xs3L!#4M6^!xt3L!#4M6^!xu3L!#4M6^!xv3L!#4M6^!xw3L!#4M6^!xx3L!#4M3^!xy3L!#4MLN!va3M!|U6O!v`3N!|U6O!v_3N!|U6O!v^3N!|U6O!v]3N!|U6O!v\3N!|U6O!v[3N!|U3O!vZ3N!|UAfP!v&3O!v&6P!v&3O!v&6P!v&3O!v&6P!v&3O!v&6P!v&3O!v&6P!v&3O!v&3P!v&3O!v&6!zY,1bfQ!#3W+O!#3W$_!#3W2P!#3W6_!#3W2P!#3W6_!#3W2P!#3W6_!#3W2P!#3W6_!#3W2P!#3W6_!{t3P!#3W6_!xq3P!#3W6_!xr3P!#3W6_!xs3P!#3W6_!xt3P!#3W6_!xu3P!#3W6_!xv3P!#3W3_!xw3P!#3WLR!v;3Q!|-6S!v:3R!|-6S!v93R!|-6S!v83R!|-6S!v73R!|-6S!v63R!|-3S!v53R!|-?fT!u[3S!u[6T!u[3S!u[6T!u[3S!u[6T!u[3S!u[6T!u[3S!u[3T!u[3S!u[4!yc,1bfU!~a,S!~a%`!~a3T!~a7`!~a3T!~a7`!~a3T!~a7`!~a3T!~a7`!~a3T!~a7`!~a3T!~a7`!{L3T!~a7`!xp3T!~a7`!xq3T!~a7`!xr3T!~a7`!xs3T!~a7`!xt3T!~a4`!xu3T!~aMV!um3U!{_6W!ul3V!{_6W!uk3V!{_6W!uj3V!{_6W!ui3V!{_3W!uh3V!{_=fX!u43W!u46X!u43W!u46X!u43W!u46X!u43W!u43X!u43W!u42!xm,1bfY!}k,W!}k%a!}k3X!}k7a!}k3X!}k7a!}k3X!}k7a!}k3X!}k7a!}k3X!}k7a!}k3X!}k7a!}k3X!}k7a!z|3X!}k7a!xo3X!}k7a!xp3X!}k7a!xq3X!}k7a!xr3X!}k4a!xs3X!}kM!$/P3Y!{86!#wF3Z!{86!#wE3Z!{86!#wD3Z!{83!#wC3Z!{8;f!#ir3[!te6!#iq3[!te6!#ip3[!te3!#io3[!te0!ww,1bf]!|u,[!|u%b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!|u3\!|u7b!zT3\!|u7b!xn3\!|u7b!xo3\!|u7b!xp3\!|u4b!xq3\!|uM!#Uq3]!zi6!#I?3^!zi6!#I>3^!zi3!#I=3^!zi9f!#>t3_!t>6!#>s3_!t>3!#>r3_!t>-!|#0a!|#,_!|#%c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!|#3`!|#7c!z+3`!|#7c!xm3`!|#7c!xn3`!|#4c!xo3`!|#M!}T4a!zB6!tR4b!zB3!tQ4b!zB7fd!so3c!so3d!so3c!so+!{10e!{1,c!{1%d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!{13d!{17d!y\3d!{17!xl4d!{14!xm4d!{1Mf!t,3e!ys3g!t+3f!t++g00Y@S2e!yx,h!yx,fO2S2fO3S2g!y{3g!y{&S2h!ub0g!y~3g!y~&S2iO5S2j!sR0!z+2g!z+&S2kO5S2l!sR16!sR3!z2$S2mO5S2n!sR1:!sR3!z8$S2oO5S2p!sR1<!sR3!z>$S2qO5S2r!sR1B!sR3!zD$S2sO5S2t!sR1G!sR3!zJ$S2uO5S2v!sR1K!sR3!zP$S2wO5S2x!sR1N!sR3!zV$S2yO5S2z!sR1Q!sR3!z\$S2{O5S2|!sR1T!sR3!y[$S2}O5S2~!sO-W!sO3!yb$S30O5S31O2S3!s5$3O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2g011@S3<Q1pfh!z%&2hQ1jQ2ff]g00Y[S3=Q1EQ1IO2S3>Q1QQ1MQ1EO2S3?!$y;$!sB$!s?'JO2!%'U$S3@!s/'!$yc%!s\&Bg00ZCS3Cg00Z_S3D!t,%f1O3pB0000i202HapB0120S3EQ3BQ3C!si'!t-+pB1!sF$Fp,3HMB!vq$!$zq%[Cg00\UQ1cg00]h!$}m-<!${'$!%$@+O1S3GO2S3HQ1QQ3G!$pd&2!s%624O1!s$42S3!v9$JQ1AQ3HQ3I!ty'tO2S3Kf0!s<%f6g00_MS3Lg00_gg00`M!v3'O2Q3?eS3MO1S3NQ3@p-0!$|c$`nS3Og00aNS3PO1g00b:S3QQ!s3'ZQ1>f!tS$Rg00c8S3SQ1>O1g012OS3Tg00d:S3U!s;&0deS3Vg00eDS3WQ3Wg00edS3Xg0133S3YQ!sQ&Q3VQ!sG$Q3Xg00cVS3Z!sB:fDS3[!t|%h5S3\Q1>!$r`%28O1O1S3]O2g00hXS3^g00gR!sH$!zd$_O4g00ibS3`O7g013W!t37f3O6S3aO7S3bg014;S3cQ3WO1Q!tc9Q!t^$Q!tY&MO2S3dQ!tJ$i?S3e!tz%fo!sJ$_!sM'gO2O3S3f!s6's!s6%gO4Q3`O7O8g00jB!t=,XO2S3hg00jdf0f2Q!xF$kVS3ig00l6S3j!ul$lVQ!s8$m0f0f!xW$jO3dg00m!tl&f1O3O4S3ki214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!|6$4i254__p!s4%5!yU%!{y&3]f0O2!y;%l!zZ'NQ1cf1!ul$S3m!ud$S3n!|j04!s+$5f0Q1K!%5{$jO3S3oi267__arith!tX$6i276__sat2!s6$7i282H0!tX$8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:1a!sb$:i2;!sr%1!s6$;!sx%Q3KeQ3>Q3AQ3EQ3FQ!#4B$2SO2S3pQ!#47'2S!#47+C!sH,q!#4B+r!s/'s!#3]%!#4,$2S!#4,+!#4#&t!#4#/!sk,!#4#&u!#4#%!~X3NQ1tQ1~O2S3v!s]$!~`'Q3NQ3rf9Q!~F%w!~F+Q3O!~/$Q!~7&Q3RQ!}~&Q3T!{H9!}`8Q3a!{yB_!{n$14]S3x!|2-EO2S3yQ11Q1HO!zO$!{[%7S3zQ!|{Ie!s+$g!sx'!uv${O3S3|Q3^Q!t<&yQ18O3S3}!|d+Q3hQ3k!{Z%!{N%!{E%!{=%!{52f1Q1Bf0!%3>%S3~!w7&3n!t?$!wk3!{$-BQ3]!%<n%!{2%mO3S40!{#'<!z3%4!s6$<!z3%!{#%!zz81!zz,!zu%!zk/i2=!st%3!s6$=!sz%!y1-]Q1nO1S41O2S4!u'%!{D0!yn:MQ1jO2S43!yf0!yY^b!xHJd!x/$!xN%!#5u'iO2O3S44!x7W!#45-3m!sr$S45!x%7Q3o!wi%!wYD0!wY?Q43eS46g015@S47g015^S48Q1nQ48!w`'jQ1]f0O!w\$9!w\$i2>1n!t<$>!#4+0pQ3sQ3tQ!~b?j!{j%4:!~b6Q!~[b!}JP44Q!}?$4;!x6$!}1X!|x+45!|x?Q!|`'!{Z%!w{D!|V@!s+$!|L2jQ!|D%<!|D&1^Q1:Q2fO2S4=g016=!#MU&4>O6S4?Q47Q!xW'g017NS4@Q1BQ42!|\&A!s4$9Q1tO2O2!x[5!xO6!sh%3v!sh$!se$:!se&!}P1!xKAg017hS4B!x-9!xE@|Q3^Q!}1+!sSA!xd&!#@U'7!xdA!sY$@!w5'NQ1cf0!#>d$4C!#>d$4D!xp%1NQ4C!}r&EO!%EE&4E!{]&FQ4D!vp%1124f0!#6{$1!y5-!y/\Q4@Q!w~&<!w?&eQ4=Q4>O6O=Q2eQ2jQ3;Q!#LE'}Q1nQ2i!#LE%Y!#6jH}O2S4G!#6j~!#6jK|!#6j$H!#6jf|O2S4I!#6j~4Ge!#6+T}!yM&J!#6+~!#6+GH!#6+%K!#6+fI!#6+~!#6+C}!#6+%L!#6+%46Q!#5h0!~I&4L!#5c%M!#5c&}!#5cQ4J!#5c/}!#5cRQ!#5^V!wi%!#5^O!|R,!#5^Q4C!|I&N!x@%!#5I&4FQ4N!#5>~M!#5>&}!#5>6lQ3:!#5>'!#`c$2k!#5>%U!#5>G22O2S4O!#5>~!#5>J21!#5>$P!#5>e2!{_$Q!#5>~4O!#5>T22!#5>%R!#5>~!#5>GP!#5>%S!#5>fQ!#5>~!#5>B22!#5>%T!#5>BT!#5>%U!#5>%22!#5>RR!#5>-22!#5>~!#5>+S!#5>TP!#5>\!|I%V!#5>4V!#5>~!wY%<!vr&!#5>2nQ39!#5>+6Q1nQ2m!#5>%Q!#5>H6O2S4W!#5>~!#5>K5!#5>$X!#5>f5O2S4Y!#5>~4W!#5>U6!#5>%Z!#5>~!#5>GX!#5>%[!#5>fY!#5>~!#5>C6!#5>%\!#5>B\!#5>%]!#5>&6!#5>RZ!#5>/6!#5>~!#5>+[!#5>TX!#5>]!|I$^!#5>4^!#5>~]!#5>&6!#5>6pQ38!#5>+:Q1nQ2o!#5>%M!#5>H:O2S4_!#5>~!#5>K9!#5>$`!#5>f9O2S4a!#5>~4_!#5>U:!#5>%b!#5>~!#5>G`!#5>%c!#5>fa!#5>~!#5>C:!#5>%d!#5>Bd!#5>%e!#5>&:!#5>Rb!#5>/:!#5>~!#5>+c!#5>T`!#5>]!|I$f!#5>4f!#5>~e!#5>&:!#5>6rQ37!#5>+<Q1nQ2q!#5>%I!#5>H<O2S4g!#`-~!#`-K!$Ns$4h!#`-f[O2S4i!#5>~4g!#5>U<!#5>%j!#5>~!#5>Gh!#5>%k!#5>fi!#5>~!#5>C<!#5>%l!#5>Bl!#5>%m!#5>&<!#5>Rj!#5>/<!#5>~!#5>+k!#5>Th!#`-]!|I$n!#5>4n!#5>~m!#5>&<!#5>6tQ36!#5>+BQ1nQ2s!#5>%E!#5>HBO2S4o!#CV~!#CVKA!#5>$p!#CVfAO2S4q!#5>~4o!#5>UB!#5>%r!#5>~!#5>Gp!#5>%s!#5>fq!#5>~!#5>CB!#5>%t!#5>Bt!#5>%u!#5>&B!#5>Rr!#5>/B!#5>~!#5>+s!#5>Tp!#CV]!|I$v!#5>4v!#5>~u!#5>&B!#5>6vQ35!#5>+GQ1nQ2u!#5>%A!#5>HGO2S4w!#5>~!#5>KF!#5>$x!#5>fFO2S4y!#5>~4w!#5>UG!#5>%z!#5>~!#5>Gx!#5>%{!#5>fy!#5>~!#5>CG!#5>%|!#5>B|!#5>%}!#5>&G!#5>Rz!#5>/G!#5>~!#5>+{!#5>Tx!#5>]!|I$~!#5>4~!#5>~}!#5>&G!#5>6xQ34!#5>+KQ1nQ2w!#5>%=!#5>HKO2S50!#5>~!#5>KJO2O3S51!#5>fJO2S52!#5>~50!#5>UK!#5>$53!#5>~!#5>F51!#5>$54!#5>e52!#5>~!#5>CK!#5>$55!#5>A55!#5>$56!#5>&K!#5>Q53!#5>/K!#5>~!#5>'!wi%!#5>O!|R,!#5>U!|I$7!#5>357!#5>}!wY&<!vr&!#5>2zQ33!#5>+NQ1nQ2y!#5>%9!#5>HNO2S58!#5>~!#5>KM!#5>$9!#5>fMO2S5:!#5>~58!#5>U!$9M$S5;!#5>~!#5>G9!#5>%<!#5>f:!#5>~!#5>CN!#5>%=!#5>B=!#5>%>!#5>&N!#5>R;!#5>/N!#5>~!#5>+<!#5>T9!#5>]!|I$?!#5>4?!#5>~>!#5>&N!#5>6|Q32!#5>+QQ1nQ2{!#5>%5!#5>HQO2S5@!#5>~!#5>KP!#5>$A!#5>fPO2S5B!#5>~5@!#5>U!$>g$S5C!#5>~!#5>GA!#5>%D!#5>fB!#5>~!#5>CQ!#5>%E!#5>BE!#5>%F!#5>&Q!#5>RC!#5>/Q!#5>~!#5>+D!#5>TA!#5>]!|I$G!#5>4G!#5>~F!#5>&Q!#5>6~Q31!#5>+TQ1nQ2}!#5>%1!#5>HTO2S5H!#5>~!#5>K!%a7$5I!#5>fSO2S5J!#5>~5H!#5>UT!#5>%K!#5>~!#5>GI!#5>%L!#5>fJ!#5>~!#5>CT!#5>%M!#5>B!$v%%5N!#5>&T!#5>RK!#5>/T!#5>~!#5>+L!#5>TI!#5>]!|I$O!#5>4O!#5>~N!#5>&T!#5>2!#55'WQ1nQ30!#55%0!#55HWO2S5P!#55~!#55KV!#55$Q!#55fVO2S5R!#55~5P!#55UW!#55%S!#55~!#55GQ!#55%T!#55fR!#55~!#55CW!#55%U!#55BU!#55%V!#55&W!#55RS!#55/W!#55~!#55+T!#55TQ!#55]!|I$W!#554W!#55~V!#55&W!#551O4!s$9i2?3C!tC&?i2@3C26!s3$@!tJ'11!tJ50129i2A3C25!s3$A!sSEB3C!{^&B!sSEC3C!vy&C!sSED3C2!z<%D!sSEE3C2!%?L$E!sSEF3C2!s3%F!sSEG3C19!s3$G!sSEH3C1!xR%H!sSEI2C!t#%I!sREJ2C!s~%J!sREK2C!v%%K!sR=!'F?&Q1bf8!%U8+6O2O3f7O3ei2L2_!%AY$Li2M3Hsp!s3$M!zz+!sz%!#8T29i2N2HF!sR$Ni2O1v!s1$Oi2P5regs!tt%Pi2Q1M!s1$Qo").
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
    - eapply agree_out_weaken; [exact HAG|]. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GDo, ZRFo, DSTORED_FRAME6p, DSTORED_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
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
            /\ FRMS b regs /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_B.FXG.Walk.FRM (if negb (last =? 0) then 0 else 1) b /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflStored6p_B.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ K34 regs R).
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
          unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GDo, ZRFo, DSTORED_FRAME6p, DSTORED_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia.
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
