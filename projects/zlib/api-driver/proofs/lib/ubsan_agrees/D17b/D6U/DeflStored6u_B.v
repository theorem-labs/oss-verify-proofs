(*         (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the whole function:
   prologue -> the copy loop (DeflStored6u_3.loop_run) -> deflate_stored_used (_5) -> the two early returns (_4.e10) or
   the mid part (_A) and the fin (_9) -> epilogue, against the model's deflate_stored, and the lz contract
   [deflate_stored_run6u_ok] at frame DSTORED_FRAME6u under [stored_safe6u] (the model facts the walk needs, stated on
   the loop's end state and the states after it). Kit from DeflStored6u_1 (                  ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2 RefFlushPend1 AdlerModel ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u DeflStored6u_1 DeflStoredCall6u ReadBuf6u FlushPend6u DeflStored6u_3 DeflStored6u_4 DeflStored6u_5 DeflStored6u_8 DeflStored6u_9 DeflStored6u_A.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflStored6u_B () := KReplay.lz_vm "##W2I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uJG1C!u$V4D17b3D6U>DeflStored6u_84FRMS!swn34TOPC!sw`9DeflKit6u2DI!tin1?DSTORED_FRAME6u!t&o<!t&,!t#b!uu,<region_facts!{/25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3pow!};>Z!|n?1Z01!t#=add!t`>tC9!v;U2E18DSLayout8p_window!tP=mulC!~4s9ds_w_size!u7c6p_prev!smfhead!u_t<ds_hash!ubh=p_pending_buf!tzt>ds_lit_buf!w`jstrm!sm[Z!sm'zp_out!z^<6of_natC!#:9;lengthI!}6?0!vjt:cs_out_rev!t&t7ds!vx%!zktcs_avail!w7$!w~b5zp_in!trg6ZIface7arr_len!umt8cs_inp!ui\6MemRel4cell!#:K_6Segs6u8s6u_segs!#7:<subK!{W;3nat!#9f-!sE71C!#E'?;bv_unsignedC8!w5VPropExec4getrK!#F?C1K!#<~64True!sB:3and!#CBa!#>Y+8top_keep!w7<>pow_pos_nonnegI!t}=!#>~<:pow!sf&!{|n6wrap32!sxg:!{{&Blk3MIN!|vtCds!#:^-_size!xK82eq01!#K2;:comparison!w4>7!sL%e!{n<4list01I4!sg&9micromega:ZM!s1';!s|%!ut$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203!spE3K!v<A1!v{<8B!um&C!yl@CZ!sT$Checker_sou!wX?bool!#U9-!sF81I!|W;0!tZA=!tZ0C!zb<4find".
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

Local Abbreviation A0 := (cs_avail_in (ds_strm ds)).
Local Abbreviation NF := (Z.to_nat (cs_avail_out (ds_strm ds) + 1)).
Local Abbreviation pro_blk := (DeflStored6u_8.pro_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation epi_blk := (DeflStored6u_8.epi_blk ROM mem S p zp ds flush ra sp HH HMB).
Local Abbreviation FRMS := (DeflStored6u_8.FRMS flush sp).
Local Abbreviation loop_run := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.DeflStored6u_3.loop_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS ADLER).
Local Abbreviation SR := (DeflStored6u_3.SR mem S p zp ds sp).
Local Abbreviation TOPC := (DeflStored6u_3.TOPC sp).
Local Abbreviation lpre := (DeflStored6u_3.lpre ds flush).
Local Abbreviation used_run := (DeflStored6u_5.used_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY).
Local Abbreviation UPRE := (DeflStored6u_5.UPRE ds).
Local Abbreviation e10_blk := (DeflStored6u_4.e10_blk ROM mem S p zp ds flush ra sp HH HMB).

(* DeflStored6u_4.biu_blk (zlib 1.4: +0x748 -> +0x750, bi_used := 8 when last) over this file's names *)
Lemma biuB : forall regs m1 m X,
  DI m1 m X -> HREGS regs ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_stored + 0x748)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom)
    /\ DI m1 M X /\ HREGS R
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof.
  first [ exact (DeflStored6u_4.biu_blk ROM mem S p zp ds flush ra sp HH HMB)
        | exact (DeflStored6u_4.biu_blk ROM mem S p zp ds flush ra sp HH) ].
Qed.
Local Abbreviation mid_run := (DeflStored6u_A.mid_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY ADLER).
Local Abbreviation MPRE := (DeflStored6u_A.MPRE ds).
Local Abbreviation MIDS := DeflStored6u_A.MIDS.
Local Abbreviation fin_run := (DeflStored6u_9.fin_run ROM mem S p zp ds flush ra sp HH HMB MEMCPY TFBITS).
Local Abbreviation FIN2 := (DeflStored6u_9.FIN2 flush).
Local Abbreviation FCOND := (DeflStored6u_9.FCOND flush).
Local Abbreviation FTSB := (DeflStored6u_9.FTSB flush).
Local Abbreviation FLEN := DeflStored6u_9.FLEN.
Local Abbreviation e9_st := DeflStored6u_4.e9_st.
Local Abbreviation e3_st := DeflStored6u_4.e3_st.
Local Abbreviation K34 := DeflStoredCall6u.K34.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

(* ------------------------------------------------------------------ *)
(* the output only grows after the loop                                *)
(* ------------------------------------------------------------------ *)

Lemma uslide_strm : forall X, ds_strm (DeflStored6u_5.USLIDE X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6u_5.USLIDE. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma used_strm : forall X u, ds_strm (deflate_stored_used X u) = ds_strm X.
Proof.
  intros X u. rewrite DeflStored6u_5.dsu_split. unfold DeflStored6u_5.DSU, DeflStored6u_4.e9_st, DeflStored6u_5.SBS.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [reflexivity | exact (uslide_strm X)].
Qed.

Lemma e9_strm : forall X, ds_strm (e9_st X) = ds_strm X.
Proof. intros X. unfold DeflStored6u_4.e9_st. destruct (_ <? _); reflexivity. Qed.

Lemma e3_strm : forall X, ds_strm (e3_st X) = ds_strm X.
Proof.
  intros X. unfold DeflStored6u_4.e3_st. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma e3_wrap : forall X, ds_wrap (e3_st X) = ds_wrap X.
Proof.
  intros X. unfold DeflStored6u_4.e3_st. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma mrd_out : forall Z0 h, 0 <= ds_wrap Z0 <= 2 -> cs_out_rev (ds_strm (DeflStored6u_A.MRD Z0 h)) = cs_out_rev (ds_strm Z0).
Proof.
  intros Z0 h Hw. unfold DeflStored6u_A.MRD. destruct (negb (h =? 0)); [| reflexivity].
  rewrite (ReadBuf6u.read_buf_win_eq Z0 (ds_strstart Z0) h Hw).
  destruct (ReadBuf6u.rb_n Z0 h =? 0); cbv beta iota zeta; [reflexivity|].
  cbn [ds_strm set_insert set_strstart set_strm set_window]. exact (proj2 (proj2 (DeflStored6u_3.rbx_cs_out _ _ _))).
Qed.

Lemma mids_out : forall X, 0 <= ds_wrap X <= 2 -> cs_out_rev (ds_strm (MIDS X)) = cs_out_rev (ds_strm X).
Proof.
  intros X Hw. unfold DeflStored6u_A.MIDS. destruct (DeflStored6u_A.MSC X).
  - rewrite DeflStored6u_A.slide_split. cbv beta iota.
    rewrite mrd_out by (rewrite e3_wrap; exact Hw). rewrite e3_strm. reflexivity.
  - cbv beta iota. apply mrd_out. exact Hw.
Qed.

Lemma emit_len' : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_mono' : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_len', E; lia.
Qed.

Lemma fin2_out : forall Y, (length (cs_out_rev (ds_strm Y)) <= length (cs_out_rev (ds_strm (fst (FIN2 Y)))))%nat.
Proof.
  intros Y. unfold DeflStored6u_9.FIN2. destruct (DeflStored6u_9.FCOND flush Y); cbn [fst]; [| lia].
  unfold DeflStored6u_9.FBLK.
  pose proof (fp_out_mono' (set_block_start (FTSB Y) (ds_block_start (FTSB Y) + FLEN Y))) as F.
  cbn [ds_strm set_block_start] in F. unfold DeflStored6u_9.FTSB in F. rewrite DeflStoredCall6u.tsbg_strm in F. exact F.
Qed.

(* ------------------------------------------------------------------ *)
(* the frame, the base memory, the registers at the end                *)
(* ------------------------------------------------------------------ *)

Lemma FRMS_keep : forall m0 m1 m X regs0, FRMS m0 regs0 -> TOPC m0 m1 -> DI m1 m X -> FRMS m regs0.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflStored6u_B ()) [] "#&bap%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1!t7$;Q!s%$g002]g004>Q!tB$4jS1<!t9$!t1&=O1S1>Q1:O2g005OS1?p,5flushp,2spf4f0O4g006`!s6%5f4O3g0081p,3ROMp,3memp,1Sp,1pp,2zpp,2ds!sT$g009;S1@g00:WS1Af5f4f3O<g00<0!sfC!tT+ra!ss$Q1@Q1Ap,2HH!sh$=DS1BQ1Bg00=_S1CQ1@!sN$O2Q1C!tM'>;g00>XS1D!ul/EQ1DQ1<!s%1!sB&F!vg%O1S1GO2S1HO2O2S1IQ!t;$Q1Cg00?6S1Jp,1S!t:$g00?TS1Kp,1SQ!t7&!s%+<!s+1<Q!w9%LO1S1M!t9'!s$-2Q!t@%Q!uR'@1S1NQ1Jg00@MS1Op,1p!sN%CQ1KQ!s7'g00AVS1PQ1Eg00B3S1Q!vf$O1O2S1R!s~2!sc$Jg00CNS!w@%!sy/!s7&Q!s]=DUS1T!s]3!s7&Q!tS'E\!tP+!sn;G:S1U!sn3U!sn+g00HH!sk&!vx$4!ss?IhS1V!ss3!s7&!w^4!xU&S1W!s,%X!s|;JoS1Y!zV$!s}/!s8'Q1Kg00L6S1Zg00LVg00M6S1[g00MTg00O0S1!u}+1O2!wo$PIQ!s;1!tI0!tF&QgS1]!tF-N!tF$!s8'g00RmQ!t6$T@!st:!s$1S1^!t/&IQ1^Q!~F37f5O4f0!sD'Bg00UZS1_g00V]S1`f<!ua%WjS1!}F'XO2S1b!vy1!{P+!|]&cO1S1dO1S1e!w8'fO2S1gg00XGS1hQ!s%7g00Xf!|&3S1ig00YES1jQ19g00YoS1kf8g00[1S1lQ1>!tZ$3!v=$[TS1mO3S1n!uv$5!uq$_Q!u@&Q!u-32Q!ty%oO1S1pO1S1q!tB%rO2S1sQ1iQ!tE$Q1kf8Q!t;,5O1S1tQ!t9%u!t9H!~Z$v!uJ'wO2S1x!t-<<!{[$S1yO1!t3&z!uFK=O1S1{O1S1|O1S1}!t>%~O2S20!t><2Q1yO1S21!t>'22!t>D2!wg'23O2S24!uC?yO!t$,5!t$?8O1S26O2S27!sv<|!sq+8!sq?WO1S29O2S2:!ti?{!ti-;!sv?qO1S2<O2S2=!sv<v!sq+>!sq?}O1S2?O2S2@!sq<M!sq+A!sq?7O1S2BO2S2C!sq<pO1S2D!st&E!st;2DO2S2F!vJ?o!vJ-G!td?6O1S2HO2S2I!sv<e!sq+J!sq<tO2S2K!ta?d!ta-L!sn'!sk'bQ1i!#5G&O5!#5j&!s$3!tF,;Q1g!t;09Q!#3O4;Q!~w29Q!~a5;Q!~<29Q!}y5;Q!}I29Q!}-5;Q!|i29Q!|Q5;Q!|>29Q!|'5;Q!{p29Q!{X5;Q!{E29Q!{25;Q!zw29Q!zd5;Q!zQ29Q!z;5;Q!z029Q!yp5;Q!y]29Q!yJ5;Q!y?29Q!y#2;!y#KO2f7!sZ&>!y$3:!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$6?!y$3;!y$3?!y$3S2M!xq'!s$3!s~,@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]6@!x]3<!x]3@!~_I!yX/!~\2=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!~\G=!x},!~D=O2f0!sg&B!xF3>!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!xF6C!xF3?!~E3C!#7|4N!xN,!s$/!s|,D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x66D!x63@!x63D!#7UF!y//!#7S1A!#7S5C!~33A!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!~3GA!#7S,!}s:O!#7S-F!wy3B!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!wy6G!wy3C!}v3G!#7-4O!x'/!s$'!sz,H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg6H!wg3D!wg3H!#6_D!x^/!#6]1E!#6]5G!#6]2E!#6]5G!}b3E!}bGE!}bGE!}bGE!}bGE!}bGE!}bGE!}bGE!}bGE!}bGE!}bGE!#6],!}J8!s$%!#6]'J!wT3F!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!wT6K!wT3G!}O3K!#684P!w`1O!}R0L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@6L!w@3H!w@3L!#5iB!x5/!#5g1I!#5g5K!#5g2I!#5g5K!#5g2I!#5g5K!}93I!}9GI!}9GI!}9GI!}9GI!}9GI!}9GI!}9GI!}9GI!}9GI!#5g,!|y6!s$'!#5g'N!w/3J!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!w/6O!w/3K!}$3O!#5B4Q!w=3!sv,P!vq3L!vq6P!vq3L!vq6P!vq3L!vq6P!vq3L!vq6P!vq3L!vq6P!vq3L!vq6P!vq3L!vq6P!vq3L!vq3P!#4s@!wd/!#4q1M!#4q5O!#4q2M!#4q5O!#4q2M!#4q5O!#4q2M!#4q5O!|h3M!|hGM!|hGM!|hGM!|hGM!|hGM!|hGM!|hGM!|hGM!#4q,!|P4!s$,!#4q'R!vb3N!vb6S!vb3O!vb6S!vb3O!vb6S!vb3O!vb6S!vb3O!vb6S!vb3O!vb6S!vb3O!vb6S!vb3O!|Y3S!#4L4R!vn1!st,T!vJ3P!vJ6T!vJ3P!vJ6T!vJ3P!vJ6T!vJ3P!vJ6T!vJ3P!vJ6T!vJ3P!vJ6T!vJ3P!vJ3T!#3}>!w;/!#3{1Q!#3{5S!#3{2Q!#3{5S!#3{2Q!#3{5S!#3{2Q!#3{5S!#3{2Q!#3{5S!|?3Q!|?GQ!|?GQ!|?GQ!|?GQ!|?GQ!|?GQ!|?GQ!#3{,!|#2!s$/!#3{'V!v=3R!v=6W!v=3S!v=6W!v=3S!v=6W!v=3S!v=6W!v=3S!v=6W!v=3S!v=6W!v=3S!|23W!#3V4S!vG/!sr,X!u{3T!u{6X!u{3T!u{6X!u{3T!u{6X!u{3T!u{6X!u{3T!u{6X!u{3T!u{3X!#3/<!vj/!#3,1U!#3,5W!#3,2U!#3,5W!#3,2U!#3,5W!#3,2U!#3,5W!#3,2U!#3,5W!#3,2U!#3,5W!{n3U!{nGU!{nGU!{nGU!{nGU!{nGU!{nGU!#3,,!{V0!s$1!#3,'Z!up3V!up6[!up3W!up6[!up3W!up6[!up3W!up6[!up3W!up6[!up3W!{c3[!~`5T!ux,!sp,\!uT3X!uT6\!uT3X!uT6\!uT3X!uT6\!uT3X!uT6\!uT3X!uT3\!~9;!vA/!~72Y!~76[!~73Y!~76[!~73Y!~76[!~73Y!~76[!~73Y!~76[!~73Y!~76[!~73Y!~76[!{E3Y!{EGY!{EGY!{EGY!{EGY!{EGY!~7-!{,-!s$3!~7+^!uK3Z!uK6_!uK3[!uK6_!uK3[!uK6_!uK3[!uK6_!uK3[!{<3_!}j5U!uQ'!sn,`!u,3\!u,6`!u,3\!u,6`!u,3\!u,6`!u,3\!u,3`!}C9!up/!}A2]!}A6_!}A3]!}A6_!}A3]!}A6_!}A3]!}A6_!}A3]!}A6_!}A3]!}A6_!}A3]!}A6_!}A3]!}A6_!zt3]!ztG]!ztG]!ztG]!ztG]!}A-!z\+!s$5!}A+b!t~3^!t~6c!t~3_!t~6c!t~3_!t~6c!t~3_!zm3c!|t5V!u&%!sl,d!t^3`!t^6d!t^3`!t^6d!t^3`!t^3d!|M7!uG/!|K2a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!|K3a!|K6c!zK3a!zKGa!zKGa!zKGa!|K-!z3&!s$7!|K+f!tY3b!tY6g!tY3c!tY6g!tY3c!zF3g!{~5WO!zI0h!t73d!t76h!t73d!t73h!{W5!tv/!{U2e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!{U3e!{U6g!yz3e!yzGe!yzGe!{U-!yb$!s$9!{U+j!t43f!t46k!t43g!yw3k!{05X!yz/l!sh3h!sh3l!sh3!tM/!z_2i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!z_3i!z_6k!yQ3i!yQGi!z_-X!s/$!s$8!z_+n!sg3j!yP3o!yP3g00\0S2Y!sh+!yU2l!yU&S2Z!ty/n!yX3l!yX&S2[O5S2\!sQ0x!sQ3!y^$S2]O5S2^!sQ/!yd2l!yd&S2_O5S2`!sQ04!sQ3!yj$S2aO5S2b!sQ07!sQ3!yp$S2cO5S2d!sQ0:!sQ3!yv$S2eO5S2f!sQ0=!sQ3!y|$S2gO5S2h!sQ0@!sQ3!z&$S2iO5S2j!sQ0C!sQ3!z0$S2kO5S2l!sQ0F!sQ3!z6$S2mO5S2n!sQ0I!sQ3!z<$S2oO5S2p!sQ0K!sQ3!yY$S2qO5S2r!xD,!#4s2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2g00\KS3!%4E^fofnfm!z|&2Zfifj!s3+g00][Q1EQ1GO2S31Q1NQ1JQ1EO2S3!%,m$J!sB$!s?'HO2!%7s%33!s/'4!sN'!s\$5g00^CS36g00^_!t&%f1O3pB0000i202HapB0120S37Q35Q36!sf'!t'+pB1!sF$8p,3HM!%/_/_Cg00`UQ1ag00ah!%1=-=!%-Q$!%3h+O1S39O2S3:Q1NQ39!$wz&2!s%:8!%+H0!s$&2S3;O2S3<Q1BQ3:Q3;!t[$bQ1gO2f0!s9%f6g00cMS3=g00cgg00dM!v2'O2Q32eO1S3>Q33!%0,$dnS3?g00eNS3@O1g00f:S3AQ!s3'ZQ1[f!tJ$Bg00g8S3CQ1[!sB$gVS3Dg00h:S3E!s;'heS3Fg00iDS3GQ3Gg00idS3Hg00jDS3I!tD%jo!s-%kRQ1[Q13O2S3Jg00l5S3K!s9$XO2O3S3Lg00lXS3Mg00m?S3NQ1[Q3LQ!sL&f!sL%OO4g00mbS3PO7g00nBQ!t`&Q3HO2S3Qg00ndf0f2Q!v7$oVS3Rg0106S3SO2g010VQ!s8$10f0f!vH$SO3dg011\!t8$Jf1O3O4S3Ti214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!z%$4!sr$CQ1af0!%3#$3UQ1KQ3U!uB$S3V!z8$124f0!%=D$1i257__arith!sw$5i266__sat3!s6$6i272H0!t,$7i281H!s1$8f1f0O2n20010!s#$12!s/&i291a!sb$9i2:!sr%2!s6$:!sx%!tp%!}u&AO2S3W!yz$eS3XQ31Q34Q37Q!{{+!zO3!$>n$tO2!%?V%!zY'Q!z5'Q3?!yv$Q!y~&Q3BQ!ym&Q3D!x%,FQ!yY$Q3HQ!yO$Q!xm&O!xm'tO2S3YO3Q3MQ3JO4Q3PO7Q3QQ3T!wd%!wX%!wO%!wG1KQ3V!sg$f0!w94!w-%!v&%!vv%!vqC!vl%!vb4!v$%ZQ1iO1S3Z!v0+eS3[faO6Q3XQ3[OFQ2YQ2\Q2~Q!#6_gsQ1iQ2[!#6_$!s3&!w~FbQ1s!wtpL!w^$!}i2r!}i%\!wtO!|3,rO2S3]!wx|3W!uz$eS3^!{OIs!{O~Q3\Q!{D]]!{D~!{D+sQ!{<1_f]O6Q3^Q3_!{<&^Q2}!{<ix!{/$]!{<%!s3&!{<Ix!{<~!{<&w!{<%`!{<YwO2S3a!{<~!uz$eS3b!{<Ix!{<~Q3`!{<^a!{<~!{<+x!{<2cfYO6Q3bQ3c!{<&`Q2|!{<h!#Mc$2_!{<$!s3'!{<H20!{<~!{<&~!{<%d!{<Y~O2S3e!{<~!uz$eS3f!{<H20!{<~Q3d!{<^e!{<~!{<'20!{<2gfUO6Q3fQ3g!{<&bQ2{!{<i4!{/$a!{<%!s3&!{<I4!{<~!{<%23!{<%h!{<X23O2S3i!{<~!uz$eS3j!{<I4!{<~Q3h!{<^i!{<~!{<+4!{<2kfQO6Q3jQ3k!{<&dQ2z!{<i7!{/$c!{<%!s3&!{<I7!{<~!{<&6!{<%l!{<Y6O2S3m!{<~!uz$eS3n!{<I7!{<~Q3l!{<^m!{<~!{<+7!{<2ofMO6Q3nQ3o!{<&fQ2y!{<i:!{/$e!{<%!s3&!{<I:!{<~!{<&9!{<%p!{<Y9O2S3q!{<~!uz$eS3r!{<I:!{<~Q3p!{<^q!{<~!{<+:!{<2sfIO6Q3rQ3s!{<&hQ2x!{<i=!{/$g!{<%!s3&!{<I=!{<~!{<&<!{<%t!{<Y<O2S3u!{<~!uz$eS3v!{<I=!{<~Q3t!{<^u!{<~!{<+=!{<2wfEO6Q3vQ3w!{<&jQ2w!{<i@!{/$i!{<%!s3&!{<I@!{<~!{<&?!{<%x!{<Y?O2S3y!{<~!uz$eS3z!{<I@!{<~Q3x!{<^y!{<~!{<+@!{<2{fAO6Q3zQ3{!{<&lQ2v!{<iC!{/$k!{<%!s3&!{<IC!{<~!{<&B!{<%|!{<YBO2S3}!{<~!uz$eS3~!{<IC!{<~Q3|!{<^}!{<~!{<+C!{<140f=O6Q3~Q40!{<&nQ2u!{<iF!{/$m!{<%!s3&!{<IF!{<~!{<&D!{<$41!{<YDO2S42!{<~!uz$eS43!{<IF!{<~Q41!{<]42!{<~!{<+F!{<24f9O6Q43Q44!{<&pQ2t!{<iI!{/$o!{<%!s3&!{<II!{<~!{<&H!{<%5!{<YHO2S46!{<~!uz$eS47!{<II!{<~Q45!{<^6!{<~!{<+I!{<28f5O6Q47Q48!{<&rQ2s!{<iK!{/$q!{<%!s3&!{<IK!{<~3YO3S49!{4X1tO2S4:!{4~!ur$eS4;!{4IK!{4~Q49!{4^:!{4~!{4+K!{42<f1O6Q4;Q4<OF!$%Wh!$C3-!$%\$!s8/!{5H1b!{5vL!{#R3U!zt~!uY$eS4=!v-E2K!zlt49!zaU4:!zY~!&>=$!zY1>f0O6Q4=Q4>OFO4!s$;i2;2C!$>v$;i2<3C!tR&<!tR'1!tR%1!tR/0128i2=3C!u,&=!sS+1!sS;>3C25!s3$>!sSE?3C24!s3$?!sSE@3C!w2&@!sSEA3C22!s3$A!sSEB3C2!$C8$B!sSEC3C2!s3%C!sSED3C19!s3$D!sSEE3C18!s3$E!sSEF2C!t#%F!sREG2C!s~%G!sREH2C!v%%H!sR=!&S63:f8O4ei2I2_!$Ef$Ii2J3Hsp!s3$J!{M+!sp%!{M38i2K3HDI!sS$Ki2L2HT!s2$Li2M2HF!s2$Mi2N5regs!tx%Ni2O1X!s1$Oi2P1m!s1$Pi2Q2m!u6%Qi2R2m!sT%Ro").
Qed.

Lemma DI_fin_st : forall m1 m X olen,
  DI m1 m X -> agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds olen) mem m1 -> olen <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
  ZR6u m S p zp X /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X olen (HB & HR & HS3) Hag1 Hol1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6u.GDo, ZRFo, DSTORED_FRAME6u, DSTORED_FR6u, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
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
     /\ (DeflStored6u_4.e10_ret flush XU lst = false ->
          MPRE XU
          /\ 0 <= ds_bi_valid YF <= 64 /\ 14 <= ds_pending_buf_size YF < 2 ^ 31
          /\ 0 <= ds_block_start YF <= ds_strstart YF /\ ds_strstart YF <= 2 * ws
          /\ 0 <= cs_avail_in (ds_strm YF) < 2 ^ 32
          /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window YF) j < 256)
          /\ (FCOND YF = true -> BINV PBL YF /\ ds_pending (FTSB YF) <= PBL
                                /\ FlushPend6u.fp_pre ds (set_block_start (FTSB YF) (ds_block_start (FTSB YF) + FLEN YF)))).

Theorem deflate_stored_run : forall regs,
  SPRE -> getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_stored) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_stored ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_stored ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_stored ds flush))))))) mem m'
    /\ rod6u m'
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
    rewrite (DeflStored6u_A.mid_split flush), (DeflStored6u_A.mid2_fin flush), (DeflStored6u_9.fin_split flush). kref. }
  destruct (deflate_stored_loop NF ds flush MINB) as [XL last] eqn:EL. cbn [fst snd] in HS.
  rewrite (EM XL last eq_refl). clear EM.
  destruct HS as (HU & Hss & Hai & Hbs & Hmid).
  pose proof (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH) as HWF0. pose proof (DeflSlow6_1_free.wf_wsz _ HWF0) as Wws.
  (* prologue, loop, used *)
  destruct (pro_blk regs P10 P11 P2 P1 Hpbs HA0) as (R0 & M0 & Hms0 & HDI0 & HFRM & HRG0 & Hfr0 & Hag0).
  assert (HSR0 : SR M0 M0 ds).
  { split; [| intros a w v _ _ Hc; exact Hc].
    eapply agree_out_weaken; [exact Hag0|]. unfold ZRFo, DSTORED_FRAME6u. cbn [in_franges]. intros x Hx.
    pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6u in Hsp. lia. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.DeflStored6u_B.FXG.Walk.loop_run M0 NF R0 M0 M0 ds HDI0 HSR0 HRG0 Hlp) as (R1 & m1 & M1 & (Hms1 & HDI1 & HSR1 & HRG1 & B19 & B10) & K1).
  rewrite EL in HDI1, HSR1, B19. cbn [fst snd] in HDI1, HSR1, B19.
  destruct (used_run R1 m1 M1 XL HDI1 HRG1 B10 HU) as (R2 & M2 & (Hms2 & HDI2 & HRG2 & C11 & C19) & K2).
  set (XU := deflate_stored_used XL A0) in *.
  assert (P19 : getr R2 19 = zw (if negb (last =? 0) then 0 else 1)) by (rewrite C19, B19; destruct (last =? 0); reflexivity).
  (* zlib 1.4: flush is read back from its spill at 0(sp) *)
  assert (CSP2 : cell s6u_segs M2 SP 8 flush).
  { pose proof (FRMS_keep M0 m1 M2 _ regs HFRM (proj2 HSR1) HDI2) as HF2.
    destruct HF2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0). exact C0. }
  destruct (e10_blk R2 m1 M2 XU (negb (last =? 0)) HDI2 HRG2 P19 C11 CSP2 Hss Hai Hbs) as (R3 & Hms3 & HRG3 & D11 & D10 & Hfr3).
  unfold DeflStored6u_4.e10_pc in Hms3.
  assert (Hout0 : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm XU))))
    by (unfold XU; rewrite used_strm; lia).
  (* the epilogue, from +0x750 *)
  assert (FIN : forall R M X (code : Z),
            DI m1 M X -> K34 regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_stored) : word) mem s6u_rom)
                   (mkst R ((waddr! (AddrU.f_deflate_stored + 0x750)) : word) M s6u_rom) ->
            Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm X))) ->
            exists R' m',
              msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_stored) : word) mem s6u_rom) (mkst R' ra m' s6u_rom)
              /\ ZR6u m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DSTORED_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6u m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms Hol.
    destruct (epi_blk R regs m1 M X HDI (FRMS_keep M0 m1 M X regs HFRM (proj2 HSR1) HDI) P1 A2)
      as (R9 & Hms9 & B2 & B10' & Hrest & Hfr9).
    destruct (DI_fin_st m1 M X _ HDI (proj1 HSR1) Hol) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10'; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_fin7 R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  assert (K3 : K34 regs R3) by k34_chain.
  revert Hms3 D10. destruct (DeflStored6u_4.e10_ret flush XU (negb (last =? 0))) eqn:Hret; intros Hms3 D10.
  - (* the early returns: finish_done (last <> 0) or block_done *)
    pose proof HRG3 as (_ & A2 & _).
    unfold DeflStored6u_4.e10_ret in Hret.
    revert Hms3 D10. destruct (negb (last =? 0)) eqn:Hl; cbn [orb] in Hret; intros Hms3 D10.
    + (* zlib 1.4: finish_done goes through +0x748 (bi_used := 8) *)
      destruct (biuB R3 m1 M2 XU HDI2 HRG3) as (R3' & M3 & Hms3' & HDI3 & HRG3' & Hfr3').
      assert (A2' : getr R3' 2 = zw SP) by (rewrite (Hfr3' 2%bv eq_refl); exact A2).
      assert (A10' : getr R3' 10 = zw 3) by (rewrite (Hfr3' 10%bv eq_refl); exact (D10 eq_refl)).
      assert (K3' : K34 regs R3') by k34_chain.
      destruct (FIN R3' M3 XU 3 HDI3 K3' A10' A2' ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
                                                             eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3 | exact Hms3']) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
    + rewrite Hret.
      destruct (FIN R3 M2 XU 1 HDI2 K3 (D10 eq_refl) A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|];
                                                             eapply msteps_trans; [exact Hms2 | exact Hms3]) Hout0)
        as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
      exists R', m'. cbn [fst snd bs_code]. repeat (split; [assumption|]). assumption.
  - (* the mid part and the fin *)
    destruct (Hmid ltac:(first [exact Hret | reflexivity])) as (HMP & Hbv & Hpbs' & Hbs' & Hss' & Hai' & Hwb & Hblk).
    unfold DeflStored6u_4.e10_ret in Hret. apply Bool.orb_false_elim in Hret. destruct Hret as [Hl Hc].
    rewrite Hl, Hc. rewrite Hl in Hms3.
    destruct (mid_run R3 m1 M2 XU HDI2 HRG3 D11 HMP) as (R4 & M4 & (Hms4 & HDI4 & HRG4 & E10) & K4).
    assert (CSP : cell s6u_segs M4 SP 8 flush).
    { pose proof (FRMS_keep M0 m1 M4 _ regs HFRM (proj2 HSR1) HDI4) as HF4.
      destruct HF4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C0). exact C0. }
    destruct (fin_run R4 m1 M4 _ HDI4 HRG4 ltac:(rewrite DeflStored6u_5.e9_ss; exact E10) Hbv Hpbs' Hbs' Hss' Hai' Hwb CSP Hblk)
      as (R5 & M5 & (Hms5 & HDI5 & F10 & F2) & K5).
    assert (K5' : K34 regs R5) by k34_chain.
    assert (Hout : Z.of_nat (length (cs_out_rev (ds_strm XL))) <= Z.of_nat (length (cs_out_rev (ds_strm (fst (FIN2 (e9_st (MIDS XU)))))))).
    { pose proof (fin2_out (e9_st (MIDS XU))) as F. rewrite e9_strm, mids_out in F.
      - assert (EX : ds_strm XU = ds_strm XL) by (unfold XU; apply used_strm). rewrite EX in F. lia.
      - destruct HMP as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Hw & _)). exact Hw. }
    destruct (FIN R5 M5 _ _ HDI5 K5' F10 F2
                ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
                      eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]) Hout)
      as (R' & m' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
    exists R', m'. repeat (split; [assumption|]). assumption.
Qed.

End Walk.

(* ------------------------------------------------------------------ *)
(* The lz contract                                                     *)
(* ------------------------------------------------------------------ *)

Definition stored_safe6u (ds : deflate_state) (flush : Z) : Prop :=
  0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769 /\ SPRE ds flush.

Definition deflate_stored_run6u (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6u ROM AddrU.f_deflate_stored DSTORED_FRAME6u deflate_stored SAFE.

Theorem deflate_stored_run6u_ok :
  forall (ROM : (word -> option byte) -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_run6u ROM -> rom_local6u ROM ->
    deflate_stored_run6u ROM (fun ds flush => DWF ds /\ stored_safe6u ds flush).
Proof.
  intros ROM MEMCPY TFBITS ADLER HRL.
  unfold deflate_stored_run6u, lz_contract6u.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF [HMB HSAFE]] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DSTORED_FR6u <= DSTORED_FRAME6u) by (unfold DSTORED_FRAME6u, DSTORED_FR6u; lia).
  destruct (deflate_stored_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              HMB MEMCPY TFBITS ADLER regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. replace (zw AddrU.f_deflate_stored) with ((waddr! AddrU.f_deflate_stored) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
