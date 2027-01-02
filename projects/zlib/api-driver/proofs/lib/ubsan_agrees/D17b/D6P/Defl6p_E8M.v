(*         (Part D, the plain twins, E8a / E8b-P,           ): deflate() for every flush 0..5 on the dsl PLAIN image
   (D6P),          's P composition Defl6p_5g (pdisp1, 0a0234c3; every level / strategy under the interim premise P15)
   over        's model D6U/Defl6h_M, as D6U/Defl6u_E8M over Defl6u_5: the block_done branch by flush (PARTIAL
   _tr_align, SYNC the stored marker without CLEAR_HASH, BLOCK nothing, FULL as before), calls without input, and the
   RANK test, both when it lets the call go on and its Z_BUF_ERROR return (blocks:        's D6P/Defl6p_E8). Proves
   deflate_run6p_okh and deflate_run6p_okhm. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1 RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TrStored6p Memset6_runp Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_2p Defl6_3p Defl6_4p Defl6_5p Defl6_5bp Defl6_6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import Defl6g_M Defl6h_M.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Defl6p_calls TrAlign6p Defl6w_1p Defl6w_2p Defl6w_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Defl6p_E8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Defl6w_4p Defl6w_5p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6p_E8M () := KReplay.lz_vm "#$clC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C9!t/U3D6U8Defl6h_M7dsafe6h!soag_M:strat_safe!tcd3G4hC!vYV4D17b3D6P9DeflKit6p2DI!spe6Apip8DEFL_K6p!svj9!sv$FR6p!y^25Logic2eq!xMcg_M3X4g!ze<4bool00C!zcf>Ref!zf&Hdr5;blocks_condK!tMA1!vm`!u_%_1p5HREGSC<!sr^:!sr$p_E8M3FXG4Walk4KEEPC8!v?VPropExec4getrK!#3SC!#4h=1Z!#4a-!y9-4True01C!t'@4BvWf!y^W2E1:SymEx2Expr2zw!skZ7RomRead9rom_clearC!uC78eq_ind_r!x2t5REACH!s}t3BLK!}p83and!#7@e6dliveh!vK83notI!yG?!~3h!#9p/:ds_pending!zi@1!uoZS!t<$6_M_free7fp_pre6C56Stdlib6ZArith6BinInt1Z3mul!uZt>ds_lit_bufsize!u@h2X1!u;<2le!u:t<cs_avail_out!t+t7ds_strm!v9j2!v9>t!xj=pow!uPt9!uP$atus!t%t;!wY+in!vWiG3!xHxwrap!#?Yc7hdr_stg!y9j3!t_d4X4hg!#@st4<gzip_s3_spec!ttgzg!~luds_lookahead!t+t8ds_leve!#70t;!#3n$ategy!~f=op!zme3X5g!#Nef9!u5&Lz!#F{$!#N`hg_M3BSgK!to}2!x&g9SendModel4BINV!syg5T!s<$tr_align!sym?tr_stored_!u~$K!#TtB2!#CQc4X6dh!slgf!sle3G7h!#CG?!#6od3X7g!}k=ad!#47ucs_adler!v=d7trl!#:\]!w--X8h!#?0wtotal_i!{xh6ZIface7arr_len!w^xinp!#E_X!#N<'!#>P$p_calls;call!#8j$p!#M275proj1!{'eG!#Y03!#Z7&x00I!#UiU6CatSim6msteps!#NaX!v2$2DP5DPImg5psegs!#WE`mks!wda6Segs6p7s6p_romC!#6M:3fs!#KVg7!yw&Arun_compress_func!y{eBlkApi6p7bs_code!uC=snd!yyW2E19!#YK$Tac6reg!~#Z!u,:LZ_CLOB!#_YA2!#XZs8KEEP_via!#]>72eq01!tBt=!#RD'_b!{%b!#a|%5p6bst_st!#d`<prod00K!sFA!#UG<3eqb!#<Me6!#JGt>set_last_flush!#9Sm4Z_OK!#<=c:live_tail!#G3~!#h[g5p7bst_blk!#:>76!#co$!#9R7!#fP$0!sB85False00!s{89!sC$_ind!{onpc!ssg1p4FR64!w|~4!#70Y8DSLayout6p_strm!~5=list!#kK3!sF3!#d$b5_free!#41%!yQ<sym!#3e;8eqb_spec!#4o;7reflect00!sk<6eqb_eq!#7Vs9reach_x30C!#As\<!#As$_trans!#6e<sub!#:$9x!#px-!s@-3an!#7_>7eqb_n!v4~ec!#FK<!#Q7d;dstat_liveh!#FS8or!#mJu!#Zd%star!#hYt9ds_gz!#]nw9ds_w_bit!#g2t:cs_next_in!}8?_d!}{46Specif7sum!#}N\!zJ+9!zJ+7bd1_blk!sukcall_ta!~CW5Hoare;ret_ok_even!#4w;3nat!#_CX2E16MemRel4cell!wL=of_na!#E/`9TrAlign6p7TA_CLOB!w+j8bd1b!w|$!#9j`!#k+$5bd_!#Gih4p8!xn$fp!#VKg!#>/+=flush!#yx&!tyi7FP!wZo7bd5!wY[2E17BitsLib2BR!t_e!$4j$Fd!spkRZ!#6cxind!#wru7ds_prev!t#x!#9h}siz!#~Ouds_hash!t+\!{Q2_5bp4bd_a!srj!#37$tsb!sv`:TrStored6p7SB!~5kw_3p6bd_bgp!w^t8set!ycl!#fG-set!#M#e!th[!v`69!xP$ms!vci!ua&8arr_fill!ts`8Callee6p;memset_clob!{?j>tsb0!#|l,!#^?s!t%+_sh2!~8nc!~8kbd_reset!|Jysli!vsu8bd_st_eq!xsp!#6~+!#ED:>pow_pos_nonne!#v=<:pow!sJ&I4!sJ&9micromega:ZM!s1';!s_%!u0$!$Py=!#Wa$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#^v4!u@-uni!t\?4kind01!t|F7!sJF4K!uHL!tA77EnvRing5PExpr02!stD3Op2!spG1K!v>A!uvG5!t\I3!wp<8B!sq&C!za@CZ!sT$Checker_sound!sXA=!sX0C!zU<4f!#d8b!#IM/2!#R~m8bd2b!svj_5bp5bd_d0!ssj7x34!tjs1!vWj5bd_e8!#gm}3!#=8t!#`k$trailerK!#__:2".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
(*         (E14b P side,           ): wrap 2 (gzhead == NULL), over Defl6h_M's dliveh / dsafe6h, as D6U/Defl6u_E8M.
   deflate()'s entry at status 57 is Defl6w_4p.pro_a57p; reach_dispatch's status-57 case is Defl6w_4p's gzip header
   (crc32(0, NULL, 0) walked through, ten put_byte, flush_pending, then the early return or the block test);
   reach_trailer's wrap-2 trailer is Defl6w_5p.t1_blk2p / t2_blk2p around flush_pending, and wrap 2 / -2 without a
   trailer is Defl6w_5p.t1_blknp. *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* dsafe6h with the old last_flush in the RANK test's range and the RANK test's error return excluded (D6U's
   Defl6u_E8M.dsafe6uh, under a P name) *)
Definition dsafe6ph (CSAFE : deflate_state -> Z -> Prop) (ds : deflate_state) (f : Z) : Prop :=
  dsafe6h CSAFE ds f /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30 /\ rank_err ds f = false.
(* the same without the RANK test's exclusion; its Z_BUF_ERROR return then needs the message pointer (deflate_run6pm) *)
Definition dsafe6phm (CSAFE : deflate_state -> Z -> Prop) (ds : deflate_state) (f : Z) : Prop :=
  dsafe6h CSAFE ds f /\ - 2 ^ 30 <= ds_last_flush ds < 2 ^ 30.
End FXG.
Global Strategy expand [dsafe6ph dsafe6phm].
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
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* zlib 1.4 (                  ): plain deflate saves only ra, s0 .. s6 (frame 64, deflateResetKeep+0x18 ..; 1.3.1 saved s0 .. s8 in
   80 bytes), so s7 / s8 join the registers it never writes *)
Definition KEEP (regs0 R : bvmap 5 word) : Prop :=
  getr R 3 = getr regs0 3 /\ getr R 4 = getr regs0 4 /\ getr R 23 = getr regs0 23 /\ getr R 24 = getr regs0 24
  /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27.

Lemma KEEP_via : forall regs0 R R' L,
  KEEP regs0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [3; 4; 23; 24; 25; 26; 27]%bv = true -> KEEP regs0 R'.
Proof using .
  intros regs0 R R' L (A3 & A4 & A23 & A24 & A25 & A26 & A27) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl. destruct Hl as (X3 & X4g & X23 & X24 & X25 & X26 & X27 & _).
  unfold KEEP. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

(* [comment removed for export] *)
Definition REACH (regs0 R : bvmap 5 word) (pc : word) (M M0 : word -> option byte) (e : deflate_state * Z) : Prop :=
  exists R' M', msteps DPImg.psegs (mkst R pc M s6p_rom) (mkst R' ((waddr! (AddrP.f_deflate + 0xda4)) : word) M' s6p_rom)
    /\ DI M0 M' (fst e) /\ KEEP regs0 R' /\ getr R' 12 = zw (snd e) /\ getr R' 2 = zw SP.

Lemma reach_x30 : forall regs0 R M0 M X,
  DI M0 M X -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0xd98)) : word) M M0 (set_last_flush X (-1), Z_OK).
Proof using HF.
  intros regs0 R M0 M X HDI HRG HK.
  destruct (x30_blk _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG) as (R' & M' & Hms & HDI' & A2 & A12 & Hfr).
  exists R', M'. split; [exact Hms|]. split; [exact HDI'|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_xec : forall regs0 R M0 M X,
  DI M0 M X -> getr R 2 = zw SP -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0xe54)) : word) M M0 (X, Z_OK).
Proof using HF.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (xec_blk _ _ _ _ _ _ _ _ _ HF R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Lemma reach_xe8 : forall regs0 R M0 M X,
  DI M0 M X -> getr R 2 = zw SP -> KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0xf50)) : word) M M0 (X, Z_STREAM_END).
Proof using HF.
  intros regs0 R M0 M X HDI P2 HK.
  destruct (xe8_blk _ _ _ _ _ _ _ _ _ HF R M P2) as (R' & Hms & A2 & A12 & Hfr).
  exists R', M. split; [exact Hms|]. split; [exact HDI|]. split; [keep_via HK Hfr|]. split; [exact A12 | exact A2].
Qed.

Local Ltac reach_step Hms :=
  lazymatch goal with H : REACH _ _ _ _ _ _ |- REACH _ _ _ _ _ _ =>
    let R' := fresh "R" in let M' := fresh "M" in let Hms' := fresh "Hms" in
    destruct H as (R' & M' & Hms' & HD' & HK' & A12' & A2');
    exists R', M'; split; [eapply msteps_trans; [exact Hms | exact Hms'] | split; [exact HD' | split; [exact HK' | split; [exact A12' | exact A2']]]]
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* Closed equations for the P copies and the P kit's pc selectors, used by rewrite (see           's notes). *)
Lemma t2_st_pe : Defl6_6p.t2_st = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S.Defl6_6_free.t2_st. Proof using . reflexivity. Qed.
Lemma trl_st_pe : Defl6_6p.trl_st = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S.Defl6_6_free.trl_st. Proof using . reflexivity. Qed.
Lemma pend_pc_eq : forall X a b, pend_pc X a b = (if ds_pending X =? 0 then b else a). Proof using . reflexivity. Qed.
Lemma fpa_pc_eq : forall X a b, fpa_pc X a b = (if DeflM.fp_len X =? 0 then a else b). Proof using . reflexivity. Qed.
Lemma avail_pc_eq : forall X a b, avail_pc X a b = (if cs_avail_out (ds_strm X) =? 0 then a else b). Proof using . reflexivity. Qed.

Lemma reach_trailer : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G7h ds flush ->
  DI M0 M X -> X = X7g ds flush -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xe4c)) : word) M M0 (live_tailg flush X).
Proof using HF MEMCPY TFBITS.
  intros regs0 R M0 M X HS HG7 HDI EX HRG HK P10 P11. subst X.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (Htl HG7) as (Hw7 & Hp7 & Hp74 & Ha7 & Htr). clear Htl.
  pose proof Hlive as (Hf & _). set (X := X7g ds flush) in *.
  assert (EX8 : X8h ds flush = flush_pending (trl_stg X)) by reflexivity.
  destruct (Z.eq_dec (ds_wrap X) 2) as [W2|W2]; [destruct (Z.eq_dec flush 4) as [Ef|Ef]|].
  { (* E14: wrap 2 at FINISH: the gzip trailer (crc32, total_in), flush_pending, wrap := -2 *)
    destruct (Htr Ef ltac:(lia)) as (Hfp & Hw8 & Hp8 & Hti & H2). destruct (H2 W2) as (Hp78 & Hti64).
    assert (ET : trl_stg X = tb_post X) by (unfold trl_stg; rewrite W2; reflexivity).
    rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
    destruct (Defl6w_5p.t1_blk2p _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 Ef W2 Ha7 ltac:(lia) Hp7 Hp78)
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R1 M0 M1 (tb_post X) ((waddr! (AddrP.f_deflate + 0xfcc)) : word) HDI1 HRG1 A10 A1
                ltac:(apply ret_ok_even; reflexivity) Hfp) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B1 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    destruct (Defl6w_5p.t2_blk2p _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (flush_pending (tb_post X)) HDI2 HRG2 ltac:(rewrite Hw8; exact W2) Hp8)
      as (R3 & M3 & Hms3 & HDI3 & C2 & C12 & Hfr3).
    unfold live_tailg. rewrite (proj2 (Z.eqb_eq _ _) Ef). cbn [negb].
    replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbv beta iota zeta. rewrite ET.
    exists R3, M3. split.
    { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    rewrite t2_st_pe in HDI3.
    split; [exact HDI3|]. split; [keep_via HK2 Hfr3|]. split; [| exact C2].
    rewrite C12. cbn [snd]. unfold Z_STREAM_END, Z_OK. reflexivity. }
  { (* E14: wrap 2 below FINISH: no trailer, +0xeb4 *)
    destruct (Defl6w_5p.t1_blknp _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 (or_introl W2) ltac:(intros E; exfalso; exact (Ef E)))
      as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold Defl6_6p.t1_pc in Hms1.
    replace (flush =? 4) with false in Hms1 |- * by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1 |- *.
    pose proof (reach_xec regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  destruct (Z.eq_dec (ds_wrap X) (-2)) as [Wm2|Wm2].
  { (* E14: wrap -2 (the gzip trailer written): +0xfb0 at FINISH, else +0xeb4 *)
    destruct (Defl6w_5p.t1_blknp _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 (or_intror Wm2) ltac:(intros _; exact Wm2))
      as (R1 & Hms1 & HRG1 & A10 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
    unfold live_tailg. unfold Defl6_6p.t1_pc in Hms1.
    destruct (Z.eqb_spec flush 4) as [Ef|Ef]; cbn [negb] in Hms1 |- *.
    - replace (ds_wrap X <=? 0) with true in Hms1 |- * by (symmetry; apply Z.leb_le; lia).
      pose proof (reach_xe8 regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    - pose proof (reach_xec regs0 R1 M0 M X HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1. }
  (* wraps -1 .. 1: D6S's trailer (E16 / E9d) *)
  assert (Hw7' : -1 <= ds_wrap X <= 1) by lia.
  assert (ET : trl_stg X = OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S.Defl6_6_free.trl_st X)
    by (unfold trl_stg; rewrite (proj2 (Z.eqb_neq _ _) W2); reflexivity).
  destruct (t1_blkw _ _ _ _ _ _ _ _ _ HF R M0 M X HDI HRG P10 P11 Hw7' Hp7 Hp74 Ha7) as (R1 & M1 & Hms1 & HDI1 & HRG1 & A10 & A1 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  unfold live_tailg. rewrite ET. unfold t1_pc, t1_st in Hms1, HDI1.
  destruct (Z.eqb_spec flush 4) as [Ef|Ef].
  - replace (flush =? 4) with true in Hms1, HDI1 by (symmetry; apply Z.eqb_eq; exact Ef). cbn [negb] in Hms1, HDI1 |- *.
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw].
    + replace (ds_wrap X <=? 0) with true in Hms1, HDI1 by (symmetry; apply Z.leb_le; exact Hw). cbn [negb] in Hms1, HDI1.
      pose proof (reach_xe8 regs0 R1 M0 M1 X HDI1 (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + replace (ds_wrap X <=? 0) with false in Hms1, HDI1 by (symmetry; apply Z.leb_gt; exact Hw). cbn [negb] in Hms1, HDI1.
      destruct (Htr Ef Hw) as (Hfp & Hw8 & Hp8 & Hti & _). rewrite EX8, ET in Hw8, Hp8. rewrite ET in Hfp.
      destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R1 M0 M1 (trl_st X) ((waddr! (AddrP.f_deflate + 0xfcc)) : word) HDI1 HRG1 A10 (A1 Ef Hw)
                  ltac:(apply ret_ok_even; reflexivity) Hfp) as (R2 & M2 & Hms2 & HDI2 & HRG2 & B1 & Hfr2).
      assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6_6p.t2_blk _ _ _ _ _ _ _ _ _ HF R2 M0 M2 (flush_pending (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6S.Defl6_6_free.trl_st X)) HDI2 HRG2
                  ltac:(rewrite Hw8; lia) Hp8) as (R3 & M3 & Hms3 & HDI3 & C2 & C12 & Hfr3).
      exists R3, M3. split.
      { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
      rewrite t2_st_pe in HDI3. rewrite ?trl_st_pe in HDI3.
      split; [exact HDI3|]. split; [keep_via HK2 Hfr3|]. split; [| exact C2].
      rewrite C12. cbn [snd]. unfold Z_STREAM_END, Z_OK. reflexivity.
  - replace (flush =? 4) with false in Hms1, HDI1 by (symmetry; apply Z.eqb_neq; exact Ef). cbn [negb] in Hms1, HDI1 |- *.
    pose proof (reach_xec regs0 R1 M0 M1 X HDI1 (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition BLK : deflate_state * Z :=
  match BSg ds flush with
  | finish_done => live_tailg flush (X6g ds flush)
  | block_done => (if cs_avail_out (ds_strm (X6fh ds flush)) =? 0 then set_last_flush (X6fh ds flush) (-1) else X6fh ds flush, Z_OK)
  | _ => (if cs_avail_out (ds_strm (X6g ds flush)) =? 0 then set_last_flush (X6g ds flush) (-1) else X6g ds flush, Z_OK)
  end.

Lemma avail_out_bst : forall X bs, cs_avail_out (ds_strm (bst_st X bs)) = cs_avail_out (ds_strm X).
Proof using . intros X bs. unfold bst_st. destruct bs; try reflexivity; destruct X; reflexivity. Qed.

(* [comment removed for export] *)
Lemma clear_hash_eq : forall X hs0, ds_hash_size X = hs0 ->
  clear_hash X = set_slid (set_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0)) (arr_fill (ds_head (set_head X (arr_set (ds_head X) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0.
Proof using . intros X hs0 <-. unfold clear_hash, NIL. destruct X; reflexivity. Qed.

(* zlib 1.4 (                  ): the model's clear_hash ends with slid := 0 (as D6U/Defl6u_E8M) *)
Lemma bd_st_eq : forall X hs0, ds_hash_size (tr_stored_block X None 0 0) = hs0 ->
  bd_st X = Defl6_5bp.bd_reset (set_slid (set_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))
                                (arr_fill (ds_head (set_head (tr_stored_block X None 0 0) (arr_set (ds_head (tr_stored_block X None 0 0)) (hs0 - 1) 0))) 0 (hs0 - 1) 0)) 0).
Proof using . intros X hs0 E. unfold bd_st, Defl6_5bp.bd_reset. rewrite <- (clear_hash_eq _ _ E). reflexivity. Qed.

Lemma lookahead_sh2 : forall X a b, ds_lookahead (set_head (set_head X a) b) = ds_lookahead X.
Proof using . intros X a b. destruct X; reflexivity. Qed.

Lemma reach_call : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush -> blocks_cond (X4g ds flush) flush = true ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xcd4)) : word) M M0 BLK.
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  ltac2:(KReplay.run1z (kr_t_Defl6p_E8M ()) [] "#4>Wp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1=Q1<g003LQ!ss&!sU$O1pB1000S1>Q1>g003nS1?g005Og006XS1@p,3STSp,3FASp,3SLSp,3HUSp,3RLSO5p,2dsp,5flushO3S1Ag007d!s=12S1Bg008iS1Cp,3ROMp,3memp,1Sp,1pp,2zp!sY&2spg00:3S1Dg00;CS1Ef4f3f2O<g00<TS1FQ1?f3g00<n!t54GO3Q1Fg00>3S1Hg00>SQ1G!sH/Ig00@2S1JO3S1Kg00@RS1L!tX,!sP%!tV$f8O5S1Mg00A^S1Nf:f9O2Q1F!vj%C4S1Of:g00D6S1PQ!wt$DYS1QQ11Q!x/%RO1S1Sg00E7S1Tg00ESS1UQ15Q1SO2dO3S1VO2g00F6S1W!tu+1O3g00G;f:Q1Q!xg7!s%/:!x8%!s$3!s`11!s+'1!s2'2!sD4!s/%!yj&XO1S1Y!t%9!s$+3g00HDS1ZQ1?Q1G!s+$!xOGQ1DQ1Ef<f;f0!xE$HbS1[f?f>Q1PQ1;!ul7!tr/!s221!u//\O1S1]O1S1^O1S1_!ty%S1`!u65S1aQ1TO3S1bf<f=g00J9S1cO6i203HDIpB1120i211XpB0121!uTP!x+$GO<f9Q!{{$KNS1dg00Ki!zt4eQ!s@$M1S1f!z}%MJS1gg00MhS1h!sV$O1g00ODS1iO3O1!sW%ObS1jg00PoS1kg00QLS1l!sT&!vb$!~x$mO2S1ng00Rl!tH2O2Q1d!sq%T4S1oQ1ig00TPS1pg00UnS1qg00WG!u#4rO1S1sO1S1t!z}$XOS1uQ1tg00XkS1v!x/'!wZ&w!s6$!wV$xO2S1y!tI,Q!tD'YHS1zQ!t$%{O2Q1uQ1{Q!sQ-FQ1g!s9$z!uX&!~I$Q!vE$ZcS1|Q1!um$|Q1q!sH'1S1}O3O2!s$%!#5C&~!ul+\@!uQ320!t8'z!vg/!z?+4O1S2!{f+S22Q!wy$!tU%]HS23!s]+iO3S2!sV$5!u_'wQ1n!uE&jQ!wZ$^ag00_j!tU46O1!vA1Q1hg00a2!sP47O1S28!vP%28Q1vQ!w6&1!w9%29O1S2:O2S2;!vk%!uV&Q27!uT&!~p/\!vU$2<!|1&2=!v^'!v\%!s+/Q!vK:1Q!se&3S2>!u7'QQ2!sv$?!uy4b8Q!ue;cX!ue4@O1S2A!ue&AQ!uJ4@O1Q!u'9O2S2BQ1d!u,$!t5+|Q1qQ1G!uc%C!s~&C!z7&!yH&2D!s]2g00d^S2E!s_$S2F!s]&F!s]2G!t<4z!sX&H!sX&H!sX2I!t75f<S2J!s]&KO2Q1oQ2K!w}'!xk$LO1S2M!sm/N!sm5gVS2O!sm&P!sm&PQ1m!s]/QQ!|w,!{e9!#6{&2!#6K23S2R!sa'!vq$!xA$!{l%!t,'S!xO+g00i3Q1yO1Q23!sQ$S2T!v1&T!v1&S2U!t],2TQ!|h+O3S2V!sA$BQ1K!s/$!#@5A!#>A-7S2WQ!z#0pQ1qg00iPS2!z,5YO1S2ZO1S2[!tn&[!tn+\!#7R$jUS2]g00l1!sd4^g00m6S2_O3S2`!tE'!#37%!sO'!vB$O1S2a!sA6mO3S2bO1S2cO2S2d!v1+!sI,Q!#6f$3S2!#9>%nRQ1nQ2YO2S2f!u\$hg00oeS2gQ!uG%hO1!}=$S2iO2S2j!wh'k!tn&2eO1S2l!t^6Q!#5Y%!tf$nO1S2o!z&$!t6+118S2pQ2Yg012RS2qQ1g!xv$Q1iO4S2r!tI+sO2S2t!}X/S2u!tO$!~w%134!vo4vO2S2w!x-714:!sT4x!~4%y!x$&y!x$+z!uM6!#?%'2{O3S2|!t0,2E!vU&}!so&}!so+~!u/&30O2S31O2S32O2S33O2S34O2S35!sH'6O2S37O2S38!uj039!w|$15!#:&2!|<-16ES3:!#<A,3;Q23g016c!uk33<O1S3=!~@%3=Q1wO!#<0&!#6V%Q!sI%>!s<'g017hS3?Q3>!~n$!#7G+!#3D'18ES3@Q1q!sb&AO1S3B!v+%3B!#9j,9O1S3CO2S3D!tE$2bQ1uQ1iQ!t`%!xJ,9_!sq$O!#=r,!uG$:h!uG4EO1Q3=O3!xd1hQ3EO1S3!#6z%3F!#8Y'!u+,;mQ!ty%GO!#8q&!v0%!sr%oQ!uk&QQ18O1S3H!us+uQ3G!uM-:O1S3IO2S3J!#6-+O2!#9Z6!s:/S3K!tZ+=JQ1gg01>]!#@--!y\$3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XQ1[f@f?Q1bf=f>Q1cO6f:Q1eQ3X!u\$~Q3WQ1[fDfCQ1bfAfB!sJ%0!sA'dQ2BQ3VQ1[fHfGQ1bfEfF!sJ'!sA&dQ2DQ3UQ1[fLfKQ1bfIfJ!sJ+!sA%dQ2GQ3TQ1[fPfOQ1bfMfN!sJ+!sA%dQ2IQ3SQ1[fTfSQ1bfQfR!sJ+!sA%dQ2NQ3RQ1[fXfWQ1bfUfV!sJ+!sA%dQ2QQ3QQ1[f\f[Q1bfYfZ!sJ+!sA%dQ2SQ3PQ1[f`f_Q1bf]f^!sJ+!sA%dQ2UQ3OQ1[fdfcQ1bfafb!sJ+!sA%dQ2VQ3NQ1[fhfgQ1bfeff!sJ+!sA%dQ39Q3MQ1[flfkQ1bfifj!sJ'!sA&dQ3KQ3LQ1[fpfoQ1bfmfn!sJ+KQ3Lf5fmfjO2Q38!tE$WQ37Q1[fuftQ1bfrfs!tE+!sA%dQ2\Q36Q1[fyfxQ1bfvfw!sJ+\Q36g01@7p,2fx!#L$B!}#%p,2rap,2spp,2HF!#<F@f{fzfyQ1Gp,3ASTp,3AFA!s2$Lp,3AHUp,3ARLfnfrfpfRg01AMS3YQ20Q22Q25!~W'8!#>e,!s+%Q3Yg01A!~k3Q2>!sZ'A!sZ-fvO3O3S3ZO1fNQ!s,$5foOPg01BmS3[Q!#XQ$3[Q1>!s%$dg01CGS3\g01DKS3]g01ESS3^!vH$f}!#Q=&aQ1TQ1U!s2%O2dO3Q1<eS3_f{g01FUS3`O5Q!s]'1!#Qt9!#Qe-`O1S3a!#As11S3b!t8,3b!t8-cf0Q3`O5!#4a%!#Q6M|f0g01GaS3dQ1?Q2]g01H>!#X\03eO3S3fO<Q!#7+%<Q1O!u>&5Q2?!tc'5Q2?!#WV$3gO2S3hQ1Wg01I\S3ig01JnS3j!t3%Q3eO!#:A%k!u&&!#YS91O5S3lQ16Q15O1S3m!tO$Hg01KKS3n!u4$LSS3oO2g01MeS3pO3S3q!tv,3f1O2S3rQ1Op+01@!s5%s!y+'i221rpB112!#7;%O2i232m'pB0123O2i241R!s3$4O2Q!y=7Q3\Q3]!xO+~Q1bf|Q!xc8!x0$O3S3t!wx&S3u!w{U}f0Q!wVAO3S3vO2S3wQ3kO3S3x!tv$lQ3mQ!v;+!v2+A!v2%y!|l-!v,-!v#'!uz%Q1[f~f}Q1bf{f|!#8s'!v/>!t0$Q1bf~!v2&!uhU!x#%!uk,!uEAC!uE%z!uEA!u#ABQ1b!tD$!x612Q!x$+!u;XA!x$72Q!wr%{Q!{tC2O5S3|!ul01Of4!uf%}!uu&D!s5%~!uu?Q1[!vH$!ua0!wo&!x@&!v69D!sS&B!v614!v6bC!v674!v6%40!v6D4O5S41!v636!v#$42!v6&F!s5%3!v69!ud8E!ud&C!ud15Q3tf1!ud]Df1!ud55!ud&4!udD5O5S45!ud37!uU%6!ud&G!s5%7!ud7!xl&G!v4$!uY&D!uf&!#?O%!v$3G!sM&E!v$17Q3tf3!v$]Gf4!v$58!v$&8!v$,M!ud3:!uU%9!ud&J!s5%:!ud9!teTHf5!te59!te&;!wgD9O5S4<!u%3;!tr%=!u%&Kf1O2!t~5!wb&K!uL$!w;&Hp+01I!}P+!uBQJf7!uB5<!uB&>!uBD<O5S4?!uB3>!uB%@!uB&N!s5%A!uE7!tD-=!tD&B!tDD=O5S4C!tD3?!t5%D!tD&O!s5%E!tD3!va&!th%!va&Lp+01M!va+!sx+!t`$!t]D@O!|}4B!tK%F!tZ&R!s5%G!tZ5!s|=A!s|5!#:Y$4H!s|&S!s5%I!s|1!uV&S!tF$!uV&Pp+01Q!uV+!t@:CO5S4J!tC3!#5o%K!tC&V!s5%L!tC1g01NES4M!sH$p+01UfEQ3op!{0$0g01O_S4NQ1HQ1JO2S4OO7Q1N!sv%EO2!#E0$P9Q2Yf0O2i252bspB0125Q2]!tZ$g!#ZC'QXS4P!sP&O1O1Q2[!t[$!sS$^Q2]Q4NQ2]f0!#T_$2]Q2^f0O3S4Q!sC$Q!#a'+!#`U$2\!sN%f3Q2_O3Q!#Yf&O!#TG1!sL&2!sL1!vH,M!yE%1WQ3if3!#cY$!wT&_p+01^!wT&\p+01]!uj%ReQ1?Q1gO2f4g01SES4R!s8%!vK$?g01SeS4S!ut+TB!#X'24TO1O1S4UQ1iO2g01UGS4VQ4TQ3:!#[2$2S4WQ4Tn010!s#$2!$#&$1VgS4XO4S4YQ!tD1Q4SQ2y!sv$S4ZQ4VQ2x!st/[Q2x!st1Q!so%\Q4Yg01X7!tn'Q4TO2S4]i261xn011260004!s`%00O6i273B1!y]%7i283Hbd!s3$8i294Hblk!s4$9i2:3EBS!s3$:f1!xH+g01YCS4^O3!xE;Q4^!wx$S4_!w{+S4`!xL44`!x9,L!#4:%a!x<%Q4^!x=%g01Z_S4b!#Rl\f!|2$\fIQ2YQ4^fAf9f0Q4_g01[mS4c!u#']Q2]p-0!|K$\IS4dg01\eS4eQ!s%$i2;1b!vn$;!vn/i2<1e!|G$<Q1TQ2_f0O6Q4eg01]BQ4ef0O2S4fi2=2H0pB212=i2>1H!sY$>Q1fQ4_O1efROE!#L;FOQ3cfK!#Kq$4g!#L>+g01]aS4h!uZ%O2S4i!#L@&4j!#>IPg01^nS4k!|O$f0Q!~Y$!s{&l!#If%l!#9>%!vY$g01`9S4mO3S4n!#9W/2Q1V!}V$!|K+!#xN&!sE&3g!sE$g01aUp,1p!|f%oO3O2S4p!y=&!#Ps&Q!#Pn%b\S4qQ3mQ3gQ!s/%1V!s/'PQ15Q1QQ1YO1S4r!#Ri+4r!#Ri$4s!sQ41Q1X!tG%t!sV-t!sV&ug01c<S4vQ3mO1S4wO3!s$%S4xO2Q3p!uH+3rQ1OfQ!#7U$yO3S4z!#7X-S4{!#F[&i2?1M!xp$?!#O-&!#R&HPQ3tfL!xF&|Q!xISQ!xD%_f0Q!x91!w~5!v<%S!#Qr$4}O2S4~!x793{Q4oO3S50O2S5!$3c&52!w~1!w<&3v!s/&4}!wN0!wq$O3S53!s=1t!s=&4Q!w?-55!w?&S56!wB0!#>4$5!#H31S58O!#N+-?!#SB,p+01`!v2$!#8y%]!#9-$4YO6S59!#SQAfRQ3tfN!wV%5:!wV[a!wV4!v\%!uT2T!uT%;!uT3<!uT3!u#>SQ3tfO!u#&=!#SN,!#36'!u8Xb!u8/|!yh63Q4}!~h>3!#=_$!~X&5>!~X,!uz,}Q1OfU!uz%?!uz3@!uz1!xH&dp+01c!xH&a!tw$!xH&A!#SY8fUQ3tfQ!v>&B!#SV,!v>ad!v>-41!v>65!v>$S5C!vA2S5D!sK&44!|u&EO2S5F!v@642Q1OfW!v@%!#Fx1S5HO!#S`:fVQ3tfR!uk&I!#S],4i!#S]X!uk%ef1!uk,5!uk66!y'A6!y'1J!ui76Q1OfX!ui%K!ui3LO!#O%-hp+01g!x{&ep+01f!x{&M!#Sh2fXQ3tfT!v0&N!#Se,4i!#SeX!v0%hf4!v0+1M!v069!xu&O!xu4P!uh';!xu&QO2S5R!v279Q1Of[!v2%S!v23TO!#T3T!u3%if5!x=,<!u36:!x=A:!x=1U!u17=Q1Of\!u1%V!u13W!x;-lp+01k!x;&ip+01j!x;&X!#TAN!uP%kf7!uP,?!uP6=!w]&Y!w]4Z!u0'B!w]&[O2S5\!uR7@Q1Of_!uR%]!uR3^!w['4C!tN6>!vxA>!vx1_!tL7DQ1Of`!tL%`!tL3a!vv'20p+01o!vv&mp+01n!vv&b!#Q~=?O5S5c!u/6A!vW&d!u2<A!#In$5e!v^&fO2S5g!u87FQ1Ofc!u8%h!u83i!v\&!tM1B!vVAB!vV1j!tD7HQ1Ofd!tD%k!tD3l!vT&4p+023!vT%21p+022!vT&mf0!tc3D!v2&n!tf<D!tf1o!tf7KQ1Ofg!tf%p!tf3qQ4Mp+027fffEQ55fPf0Q4OO7S5r!#U\$27fEO2S5sQ1Z!#Lo+1F!#R_$c\S5t!#UG%S5uQ4lO3pB012;Q4NQ1?Q4lO2Q2^fMO!t_%?Q4T!sL$S5veQ5vQ!$J<$4l!$J<O!}D$28fDf0O<i2@1d!tC$@S5wf;Q4Tf0O6!stS7fCQ4TO<S5x!ua4gQ2[!#U=$Q5u!#P}$!u\%S5yg01dhS5z!#XV'Q!v0$Q4^!#XR'fR!#Q\$4Q2^fO!v$&!sz$4UO3S5{eQ5{Q4c!t7'g!yD&<p+02;!yD&9p+02:!#Ud4f0Q1iO2Q!#VF5Q4XO4O6i2A1z!t~$Ag01eD!t2$!#W6$efS5|!uY-iO3S5}Q4S!sJ'S5~O2Q5~Q1HQ5|Q5}!#;F1nQ3tfj!#;F$60!s=+M!tm$<!#{z5!$N[03aO1S61O1S62O1S63!#{{,64!#II$65!$O]B!sz/!$O8&66!s,%7O!#|y068!s|&9!vJ1fI!#=D'!wB$@p+02?!wB&=p+02>!wB2f!w:AB4Hms!#^;$Bf1!vX,!vD065!tF,5z!w'$~Q1J!t2$g!~k'HQ4Sf1!|q$6:Q1J!~`&gf2f1O3S6;!~U&!s;%1f0O3S6<!sa,2!~[$6=!sa$!sR%S6>Q6;!sI,3f2O2S6?!sI-g01fIS6@!tH%f0n20!u_'1!u`$000i2C1m!yp$Ci2D1n!s1$DS6A!u7&6>!uv$C!s+$DS6Bf0!yo%f2O3S6CpB212>O4!tW&1JQ5~O3g01fip+02AfO!wL$fKQ4Tf7f?f9O8!wf&AfO!y,&!y>$!$&;%64!$&;'fK!x0%!w{+4W!#^H$6DO6g01hDS6E!#p;02A!x^&?!{7&F!wq+qQ3tfm!s=&G!#Sm,65!#Sm&6Hfif2O6!xV'FQ6HO3!#T[FSQ65!#N&%!s:+!$,D<62!{71I!{7&J!#Zf&6KO!#r1U2Cf0Q!$+{$1gQ6DO3S6L!#EX%Np+02E!y]%M!#:B/1Q53O2S6NQ1WQ!$+T$!sd&O1S6O!#:K-!$$v&1w!u#&P!#Zq&iLS6Q!t\%3IO2S6RO1S6SO3S6TO2S6U!#Ea$i2E2M!$'e$EO2i2F2R!s4%F!y&&D!u=$!x2&Ap+02BQ6DO6f1!wFAUQ65!#O2%Q!v[ZEf0Q!vM1!#wn$6VQ!u5'!u/'!tW>VQ65!#Mv%!s:+2Q!xH-W!tkXF!tk4H!~N%X!x:02!x:&YQ!x#12Q!wq$!wW%Z!#SF/E!w@&H!uh$!w@&!tB%!w@%!#SC8XQ65!#ML%!s:+4!u^/[!u^XH!u^4Jf4O2S6\!u^04!u^&]!u^24!u^/^!#Rd<YQ65fU!u415Q6J!#Ra%S6_!u4XIf1!u42Kf5O2S6`!u405!u4&a!u425!u4/b!#R/-2L!ss$!wd&I!v6$!wd'!uP1[Q65fW!uP17Q6J!#R%%S6c!uPXLf4!uP2Nf8O2S6d!uP08!uP&e!uP28!uP/f!#QMU!tT%Mf5!tT2Of9O2S6g!tT09!tT&h!tT29!tT/i!v|-P!sq$!v|&M!uT$!{b+!tpQOf7!tp2Rf<O2S6j!tp0<!tp&k!tp2<!tp/l!vD+!so$Sf=O2S6m!so0=!so&n!so2=!so/o!u_+T!so$!u_&Q!tm$!u_+!t3$Uf?O2S6p!t30@!t3&q!t32@!t3/rO!$#W0A!s[&s!s[2A!s[/t!tf&Xp+02W!tf&Up+02V!tf+!s_'C!sw&u!sw2D!sw/vg01iiS6w!#=HBp+02\!t?&Z!#9-+S6x!zVV[!#4d3]!#91$y!#913!#;4$fEQ6w!th>[!th&Y!}k&z!~&+F!#6b-{O3S6|!u#VZ!u#4\fFO2S6}!x20F!w9&~!w92F!w9-70!#9E0fAg01jCS71!uM5Z!uM&X!u6%72!uM+EQ6JfA!s=&3O3S74!uMVYfA!uM$S75!uP,[fEO2S76!uP0E!uP%77!uP$S78!sA/!uS-9O2S7:O2S7;O2Q!#ED$!u,-iQ65fe!yU%73fHf=O6Q71Q75Q7;f9!s1$6Q7:f5!s1$8Q79f1f0O4!s$,i2G3A2!#A<$Gi2H4A1!s4&H!#I-$!#I+'1012!#I5%!sF$>i2I3HK!sS%I!sS+1!sS;J3HD!sS%J!sSEK3Hm!$+S$K!sS'1!sS<L2M1!s2$L!t#7!$#|$!sR'M2R!s2%M!sR=i2N6Hms123pB212N!#K'$!s+'012Bi2O2H!#Rp$Of0O1Q1fQ5}O1!#N`79!#N`53p!#N`26:!#x/%fQ6;O1S7<!#NS&fQ6<O1!sM'=!sM$!#NC%7=Q7!#Nf&6?!s@-g01j^S7>!#N:@P1y!u:$P!s+$6S7!#QR$gQ7=pB1!s>$1!s>$@Q!#N%33p!#N%&k?S7Ap!#N+4Q3Y!{=,O!#I2-!#{?%1w!#{?$7B!{W+C!|50!s['2M!$P7,M!s[$!#]K%!t/6!#L]$RO1O1S7D!s_,7D!s_'!#^K0O2S7Eg01lZS7F!sv53H!si,3H!si/1S!#_2$dQ7CQ7EO2f?O3O3!#Pq88!#Pq,8!$T-+7G!#Pt4T!#Pt$7HO6!~Q&6FQ!#PA09!#PA&7I!#PA27I!#PAK9!#PA&!#OVf7HO3S7J!#7{$!#OJ-!#O@17HO3O1S7KO3Q6TO2S7L!#:A6!#NO=7H!#NOG9!#NOe!uF+VQ!tu3!#NC@9!#NC&!#N/]!tK+!#M{,6YQ!vX%!#M\L!vM$!#M\;9!#M\&!#MH]!tw+!#M<,6]!tw&!#Lu@9!#Lu&!#La]!tM+!#LU,6a!tM&!#L6D!v>&!#L639!#L6&!#Kz]!ti+!#Kn,6e!ti&!#KO`!t%+!#KC,6h!t%&!#J|B!y&'!#J|T!tE+!#Jp,6k!tE&!#JQ'!#JE-6n!sD&!#I~@!ta&!#Ir-6q!s`&!#IS/6s!s<&!#I4>!uW'!sX%u!sX&vQ!#Hh7!#HC[!v'+yQ!#4t8!#H71!#GS[!t7+!#GG,6~!uL%!#G$4Q71Q!#F?[7JO<S7MQ1dQ!#F3-77!t<$S7NQ!#El$OO2S7P!#El99!#El7MQ7P!#El+O!#El%N!#El5!u@$G!s+$!#E]C!s+$!#EVC!s+$J!sLH!#EHC!s+$!#EBC!s+$!#E<=!#E2:!s+$Of0O1n10212;12201021112<1112DfCO1!sX$;!s+$2Q4Uf0O6S7Q!sn%i2Q4HDI!#F<$!s:+R3HK!s9%Ri2S4Hfr!#t1$Si2T3Bf!#uW$T!#H<DU4HRG!sa%U!vnHQ!sLHB!tHEV2M!tF%V!#I^DW2R!sR%W!wHB<!sL$7!s+$8!s+$9!s+$:Q2`!$JT;2_!$ON0S7RO!$JQ27!%3v$<Q!$JG'2!#sa$3f1!$Q<$Q2_O2O1Q35!t'$dQ3!$=~?\O6f0Q!%0q$2aQ2c!sV,!$947\O6!tY%f0!sV-dQ2kQ3!$Q2&!$3p7!t7&!sM%dQ2uQ3!$/3?!sV&!sM%dQ2wQ31!#7B%!$'k7!sV&!sM%dQ2zQ30!sV&!$$m7!sV&zQ3!su$eQ1eQ1!%'2+!#IC'2Q1o!s3'Q2mO2O2S7S!$w4$m5!%Bw,1!se'u!%1W'!sA+S7!%87%7TQ!%D74Q1!%0r%1}!sD-2RQ2b!#Nm&!s5$1!$W<$}!$y;,!sm&22!t_%nBS7UQ2!#Me$g!%94+!%6-+!tH&!%'f%n\S7V!tt'!to%!s5'!tX&!z>'Q!%@c%!s~3w!#ME%gg0209!s=+iO3!s`'!ub22J!t>-o!s5,Q!%=c$!sR1O!sR1!s5'!%=X%!sR,2Mg021TS7W!sW0!s5+!uv$]!%-8$!s\,3;!%<N,!t0%!uO/!wl4h!vH0!s5+!%H~2g022o!xl/!v,$!sn,3@!y11X!w@&XQ!%3F$!s$;S7Y!{7&9p+028!{7&6p+027!{7'7SQ7Yg024KS7Z!zv+!xm'2g024kS7[Q2eQ2lO2Q!s1'!#ODEp!$#a-!#<x$!#=4&!#xe7!$%6&67O1S7\!#xm/7]!#vl$7^!#a/&7!#HzX>f0Q2x!#@W$3l!#^]%@f1!vS'i2X2M!#7%$XO2i2Y2R!s4%YO2f0Q2efEf0O1Q2jQ1dQ2fQ2i!v%J!$tV%2!$w9%!u6ZA!u67C!u6,!u0'!u&'S7`f0!tv%g025K!t]%!t@B!$:J'!$[^/s!u<$foQ2Yfgf_fVf5OC!us,!#Mp3tQ3cfp!xg10!#~N;!%Mv/!%Yz-1Q2L!xt'!%,&3!y7,!%,2,7!%,2,7!tQ'!w4&!$=$90O5S7!#q~00Q3gO2S7e!#Y^,S7f!sJ2!#[6+3O1!#\D,!|O'dO3S7!sn$h!{Z:!u\$6!uF4i!uF-i!uF-jO3!$V$77gQ4xO3!$U@&7k!tt,!$/`$7lQ1Ofvf!$qm7!yQ+!$YO/!xA4uQ3tfq!}7&m!xD47!%+M%7n!sK&!#]0%!vw4vO2S7o!vw0p!vwBO3S7qO2S7r!t;'i!s<&sO3S7t!v39qQ55O3S7u!v6+v!#Jj&!v,$w!v,5S7w!v01!~>J!#X@'!~>`F!~>7H!~>=!$Yh$!wo4wQ3tfs!}237n!s:&!w^/!w@%!v_%!v<2y!yC=!tA5xQ3tft!y2&x!#89,7n!s=&!tD%!$d;'1<Q3w!xr0y!xr01Q!x_%zQ7s!{[%!tm+!$[#$z!tm;!wxJ!#Yz'!wx`J!wx7L!wx@!vW1zQ3tfv!wr13Q7n!s:&!tc%!$XT$!ut%40!vT0{!vT04!vT&|!vT5!$X?$}!~l%}!vW8!$Vy'!sX&4!t80~!t805!t8%80!t866Q1Of~!t8$81!t85!wgJ!#[w'!wg`N!wg7P!|aA!#8u97O5S8!#[M,48!v>/83!v>08!v>&4!v>6!%+#&!$|u$85!vA6!t3,;!t30!#wk09!t3&7!t36=Q!%8S4!w@J!#^V'!w@`R!w@7T!w@A!uO';!#8t$8!w$19!us0<!us&:!us6@Q!%5A4!sc0=!sc&;!sc6DQ!%3@2!vVJ!#a8'!vV`V!vV7X!vVI?!uM&<!uM6FQ!%3%2!$RW%Yp+01IfAQ7ufr!$RZ%!tE&YfAO2g026Z!#Di\p,6TALIGNfBp!#dZ%1FQ2YQ7jf}g027iS8=Q7sQ4NQ1g!$N0$8>O2fGfFf6f2OG!wEFfDQ7cp+01H!#6I01Q7jf!%=2\2Zf0Q2h!wS%1gg028oS8?!s1%9NS8@Q3]p+01Kf2f1f0O5Q1oQ6Rf3O2S8A!%Y7$f4g02:QS8Bf3O1O2!t1$O2S8CQ!sf$f6f5f4f3O5!wc+000S8D!s/%i2Z1v!ww$Zi2[1w!s1$[i2\1a!s1$\!#A30g02;1S8E!#A&&8!#yH&3rQ4K!#8F6!y_$3!#D16!w5=EQ7n!yM$!w54s!#Nb&8G!w8X[!w80Q!w3$Q!w-+L!w-+!v='!v8%!v3%!v-,!ul/1Of!$E_$8H!uuE!~IJ]!~I&[!~I`\!~I7^!#O6=8If!$vcAG!w_&!%%,$Q!wKZ]!wK@N!wKYI!wK%JO3S8K!wN=!uS>H!uS&L!z412!z4,!udX^!ud@O!udT}Q1Of!%Bt$8L!z1=!z%Ja!z%&_!z%``!z%7b!z%?M!#}I9J!wK&N!wK14!wKb`!wK@Q!wKS!#Fm$L!wK%N!#Fm:!uP1K!uP&!$W,15Q7s!%L`]2af1!uP>R!uP,AQ!#8a'7!#8a8O!urI6Q1OfM!ur%P!#HO[e!z7&c!z7`d!z77f!z7?Q!#M;3M!w_&Q!w_17Q7s!%N?]2df4!w_>U!w_8:!w_9R!w_I9Q1OfP!w_%S!#Im9!u:Qef5!u:>V!u:8;!u:9T!u:I=Q4y!#JwYi!yh&g!yh`h!yh7j!yh?U!$,@Tgf7!vv>Y!vv8>!vv9V!vvI@Q!%3t2!y#&!tL4Z!tL8?!tL9W!tLIDQ!%2F2!xBJm!xB&k!xB`l!xB7n!xB?Xf0!v96\!v98A!v99Y!v9IFQ!%/T2!#MO%ofWfAQ8EfE!#ML0ofA!#P}1X!$Bi-O3S8ZO!$B`2!sR-!$MU'!sj82M!sj&[!$Dp3!sI'7D!sI&\O!$DZ4O2Q4JfP!s\,ZQ!t]?[!t]:[Q!tO6[Q!tA;!sa/\!sy:\!sy7\!sy9!#ZD;GO5S8]!#Rs-^!t=:_!t=7_!t=;!s_-`!s_7`!s_7!tt<KO5S8^!tt/b!s{7c!s{9Z!sE&d!x$$S8_!s6$!tp&f0!x9;O!$TG,8!$e$0O!tL7O!tL7S8aO2S8b!}L+;S8c!ta/6PO2S8d!ta/Q1Ofe!y|3S8e!u&/!we$8bO2S8f!t$'!u`0[O2S8g!s}&!sb-!t'%!uP-h!s}/!uH$!u%%i!u%,!t#0\O2S8j!t#0!sj-!u2&!v<1!w&&!v4/k!#4W,;Q7!$RL$<Q8_!wT88d!t{&!#j-,8g!%1M$8m!s7'j!t44nO2S8oO2!$9{$8lQ8o!$9{$8mQ8nf1!$9{&Q1OfN!uQ&pf=Q8\Q!%]7$3pO2S8qO2S8rO6!sM&!vy$sf=Q8[Q!sB%t!sB'!x<%uf=Q6P!sB&v!s^+!z;$wf=Q8Z!sB&xO6!{Z<NO5S8yei2]3Q2!$5=$]i2^2Q!$4]$^!$5='!$U>+1!$6=0_2Q!w#%_!$5i1!sR6`2Q!#}R$`!sR=!ty<BO5S8zg02<@!#;/$!#^7VfCf?f0O>!#<7+!#]L6jf!%ve10!#xy>!%'t129O!#{Z:8{!#y:+8{!#y:+8|!t?&S8}!zP%!#wH-7!%8i%8!#l\,!#z['7]!#z5,]!sy,90O3S91Q!#z8:!%V>'wO3S92!#zF+9!#3s&7l!#]29S94!|b&!#z:@EQ7s!$d,%!vg4!v$$O3S95!$dO&96!up6o!up%97!s:-rQ7^O3S98!uR9q!%So,!uR$9O3S9:!uU+;!uU,!#\j8S9<!uU'!#BMH34!#BM$32!#BM^33!#BM535!#BM:S9=O2S9>!#ye9GQ7sf!%xt10Q95!s:&S9?!w4/!v~%!vp%!v?0JO3S9@!vB7!#B+%!#[R3sfD!tD11Q95!s:&S9B!tD%!#yh1!xR%!$`3,7z!xR&D!t`03rQ!#ZZ8S9E!wqJ!$62%36!wq`7!wq79!#G@=9F!#SF3JQ7sfF!vJ13Q95!s:&S9!#a\%!#y^1!vJ%H!vJ-|!vJ&I!vJ042Q!#Ve6O2S9JQ!#yK'5E!so,80!so&K!so1!#9O$f1O2S9!wD6S9M!wBJ<!wB&:!wB`;!wB7=!wB?Nf0Q!#xr1!vd%O!us-4!us&P!us19!#S_5O2S9Q!v\$Q!sg-7!sg&R!sg1=Q!%_t2O2S9S!vQJ@!vQ&>!vQ`?!vQ7A!vQ?T!#G+'8!vK'U!ub-:!ub&V!ub1@!#Qf3O2S9W!s_-;!s_&X!s_1DQ1Of!%x5$9Y!sh1S9Z!vJJ!&2$%3B!vJ`C!vJ7!%8q$9[!vM;\!vM,<!uX&]!uX1FQ1OfY!sm%^!uX3_!#Qr$3FfXfAQ9:fF!#Qr/3FfAO2S9`Q1ZQ1g!$6A+g!t+$?Q2gQ!&Zb%f0O2S9aO1S9bQ!%Gp-!$:\&Q!s>12mO2Q9a!s90{O2g02=PS9cQ9aO1Q2pQ9aQ!&Wy29d!%DO0!s4?S9eO3i2a!#Bq%B012a!%M_%!%xK'!uL+!ty+!uM,!s;,S9fO1!s[5!u>%f!s?6{O2Q9cQ!s]$2pQ9f!u?3!u<MO2!#E'&fx!%O]'2hQ2vO3S9geQ9gQ4c!s;&!&rsPp+03GfWf0O!$V7$@fNQ2v!%OUP!sl%FfVQ2vO<g02>[S9h!#GQ\p,6MEMCPYp,6TFBITSfD!tv&Q2vQ90f0f<f8f4Q8=Q7^Q8>O2S9ip+01HOH!}kFfFQ8|fY!#>m30!#zL&9jO3S9k!}|P4kp+03If0g02?jQ2vO1S9!%w\2!#PP$1Q7gO2S9mQ!#GS$nQ!#}K2AFS9o!#Dh'p!sa&!#v8$H!~'%qO3S9r!~-%i2b2r'!~4$b!#8u$s!#36'!%u>QGQ95fZ!#4x+S9t!u}VJf0Q!us1!#B0%pQ!#x</!t|&u!t|5!#6zIL!#6z%J!x#&v!#6}ZK!#6}6Mf!$AdA!vf=IQ95f\!vf/w!vfVL!vf=!y%/K!y%%xO3S9y!v}5z!v}/!u&>JQ95f]!{}12Q!$S/+9{O3S9|!u>VM!u>/|!{s02!$3l$9}!#:^%~!uV1}Q8NO3S:0!uM4:1!uM,!yDJP!yD&N!#=@_O!yA7Q!yAA!w46LQ95f_!w414!w4-:2O3S:3!w4VO!w4-!#I<$!#Hr%!vt'42Q9LO3S:4!vt55O!#{U7MQ95f`!t|15Q7^!%Hr&:6O3S:7!t|VPf1!t|,5!t|$K!t|16Q1Of!&@2$:8O3S:9!u,5:!#s~J3T!xs&R!xs`S!xs7Uf!$HzLOQ95fb!vo17Q7^!%J9&:;O3S:<!voVSf4!vo+!%uB$!#J{%!vo+9Q57O3S:=!vf5!&ne&!tAQTf5!x2,!s+$!#KU%!tA+=Q1Of!&Bd$:?O3S:@!tJ5A!x0JX!x0&V!x0`W!x07Y!}}A!v4QVf7!v4,?!v4$V!v41@Q9YO3S:B!v'5!%t<$!s+$!#K|%!s\+DQ5GO3S:D!s\1S:!#W3J!%H9%3!#=~$S:F!vb[[!vb7!%H<$:G!ve<!%t_$!#8P'@!#8P$:H!#8P$:!#4Z1FQ1OfZ!sz%JO3S:!#?#1S:L!su0A!su&M!su&N!su1HQ5SO3S:!$/d-bS:P!vYJ`!vY&^!z:`_!vV7af!$HeGC!uV$!uS&Q!uS1KQ1Of^!vJ%RO3S:S!u\1TQ!%NJG3!$vz%3a!u\`b!u\7d!u\;S:U!%NGA3b!te&!#9~1F!#;|-V!tyXa!ty-!#lv:FO5S:W!u=&cfF!u=1!%,~$!u%4!$<_%3!#>#$S:X!u++EQ7^!#hR&:Y!u+X`fA!u+$S:Z!u/?EO5S:[!u/&bfEO2S:\O2S:]!%-n'!tf,p+02RQ3tp+02!&;f%:^Q:Yp!%]|$!sT%^!sT-1!$;0%!sT+_!sT%1G!sT'_!uj+tQ7s!$jd%S:`Q:Yfl!sK'`!sK+]Q95!sK+aQ:YfYf=O6!s$%Q71Q:ZQ:]!#uK$:[Q:\f5!#Wn%bf]fEQ9ofK!#Wn%!%O?-c4Hfr!#rd$ci2d3F1!%N=$d!#rq&1!%O?;e4HRG!sa%e!#sG1!sT6f4HDI!sT%f!sTEg4Hms!sT%g!tX+!%,0>X!sz7!%0x3Y!sL?212<i2h4HDI4!s4$hi2i3EXd!s3$ii2j3HK5!s3$ji2k4Hfr5!s|$ki2l2D!%Pl$l!t|Ci2m3D1!s3%m!v#En4HRG!t5%n!sTEo4Hms!sT%o!tWEp2R!sR%p!v5Eq4HRG!v5%qi2r3HK!s3%ri2s4Hfr!%74$si2t4Hcl!s4%t!#zM1!x$9h!uMEu4Hms!sz%u!uMEv2M!sR%v!y&Ci2w2R!sR%w!uyC!%5k$!sR$Si2x2C!x^%x!t^Ey3C!x^&y!uaC!s+$!%6/HB!{}H!%5/Ci2z6Hroom!xx%zi2{4HBI!s4%{!x/?212\i2|2F!v#%|!$}M$lQ!%$u,2m!%$`%nQ2o!s1-Q!${{$ng02BT!#60$!#8/A!#~|8qp+02@fmQ2Yfef]fTf0!${x?rQ3cfn!#;m00Q8|!s:&!#w&-!#}t$!#}H$!$x:'!$ql$tf1!$x1]sQ3tfo!tR395!s:&!tR/!#xV-!$s@1u!tRC!#C?H2!&t0%2C!#@a^2D!#@a52!&fu$:b!#CB8S:c!#{r1!${6/95!${$5!v-+!$y8+!v~5vQ3tfr!v~11Q95!s:&!sv%!#[|%!#Jf$DQ!$uQ4x!v~;!vvJI!vv&G!vv`H!vv7J!#G7<S:d!#SX'!$xq,3Q95!$xq/!#XM%HQ!#XS'!$tr1{!uu<!#zJ1!#W;$!$tF1|!sd9!vYJM!vY&K!vY`L!vY7N!#Jj?!#z3$!#y}$!#Ur$!$sV-!'1I+!uH-!#yl'!#U/$!$ry/!$O$ZQ!uv&O!uv`P!uv7R!uv@!#yJ$!#T;$!$rF-!''q4Q!#T,'!$r1-!$vp$!#wC$:e!sZ1!urJU!ur&S!ur`T!ur7V!urA]!uD1!&vv&H!{15!$K`%Wp+01G!$r1$p!$Kc0W!$Kc$ZQ1gQ2m!#xg+9aQ9!v6$!#vo62m!#vj82mO2S:!#ve/2m!#<H$:f!s:1!#v[%:!#v[%:!#v[\1!#v[,F!#v[+Y!#v[$:geQ:!#v['Y!#v[T!$tP%!#v^,|!#v^X!wL%EQ2vO<Q!#v\u!$vI'!#v_/9ifX!#vQLp!$v1+9!&d~W2Z!#i0&!#to`p!$sS+!|gT!tW%[!tW+!#tJ6!$pHDI!tT&K!tT`]!tT+!#qyNp!$o;+9{!tFX^!tF'!#pr/!$l3;L!tC&!#pe%:2!tCX`!tC+!#nA=p!$jp+:6!t5Xa!#n,&::O2Q!$gF5O!t5&!$gF%:;!t5Xd!#kK&!#jpX2e!#jp&:AQ!$bQP!sf%g!#hJ&!#go':EQ8X!#eT$!#d`$:NQ!#c}K1!#:M%o!#:M^30!#aG62!#:M?:QQ!#c<'9=!#aWB!%Xy%3!#tC&hQ!#aFY2!tx&S:i!vI$!#a,&4!#a,I2!tW&!#bt&jQ!#`qY1!#`q'k!tW$!#`U&3!#`U$lO2S:m!#`U+j!tS-1c!#`U$1!#bZ&n!#`#%[!sT'n!{[+]!{[&!#z-%!#_Z+Q71Q:kQ:m!#_V+l!#_V'3!#_V<!v<$c!s+$!#_GC!s+$e!#UbGf!sLH!#_/~!#_/5}4HDI2!s4$}!#_$$!#Y9-!s+$x!t`H!#Y+~!#Y+[~2F!#Xr$~!#XF$o!#XF/{!#X;%|Q1fQ2|O1S:!#XN&|Q:oQ:cf0Q2|fGf6f3O2Q2tQ!%WT%s!#GPIH!#4%%F!#GP_G!#GP6I!#4%?!ts$fCf5O1Q2~fn!tASIfvQ2Y!tA$g02CcS:pQ3]!%\X6!'wS-1!%Vr0YO1S:q!$Z'/:r!$Z>3:s!%]W811Q:rO1S:t!sW3u!tV9!sO5vg02De!uc=O6S:w!v01Q1nfwQ2YO;!uq%EoS:x!vYPJfwg02G9!'r#$:yg02HT!s3&zg02ImS:{!s6&|Q2ZO?!y%$!%cJ%KFS:}!sD$Q:}!t,$O1O3S:~!sK/LaS;0!si%;1Q;0!sN,;!+$-'l!sk%!+0s'O3S;3O2S;4O2S;5!#RGK!'Fz%2L!{%`M!{%7O!#Xr=;6f0Q!z3%:sQ:uQ:vQ!wr7y!wr'Q!wmRMfzQ:yQ:zQ!wL'!v3$!soUNf{!so4!vzJ!'HF%2P!vz`Q!vz7S!vz?7f0!u\SPf}!u\51dQ:~Q;!#cMJV!ue&T!ue`U!ue7W!ue?8f0!tv&1dQ;2Q;!%9$?72!th[Y!th7[!th?9f0!t_%g02N?!vG%!t@B!#Rw8!'QS%2Z!#Q~$!%KQ$@fwfnfG!#k3>p+01MQ3cp!%EY4!%h3:2!#8?32Q!%gy=;:!$jJ+;:!$jJ+;;!tB,!w4%!%_/%!%gB3VO2S;<Q1WQ1i!#4v$=!sI24sO2S;>!sI/?!sI3uO2!sF/@!sF2!&EO+;A!sA,!%h=8!%k0066O1S;B!uo5C!uo-C!uo-DO3S;E!#nq2!'W$4!s$1!yK$!#ns?!#Q}%tp+01J!x:9!wS$O3S;F!sK,!wC0!%gf24}O2S;G!vX/H!sI253O2S;I!sI/J!sI34!wC1K!sF2!$zR+;!$4~,!%hr'!vh$O3S;MO3S;N!#pw4p+01P!#j':!va3!#4[I!&'9%2]!#4[_^!~q7`!#CA?!xH:P!xH&!%I%10Q!x:%L!x::!wu%!wX%!w>%!w%%!ve5!'\e4!s$1!td8Q!td&M!td11!td&M!td-!#r+$!%hl3!yx%O!y5/P!sI,!&JP$!s?'Q!sb2!yn3RQ1dQ6T!sL,7zQ!yK%S!#sD2!'^M2!ub2!y:I!$8y%2!$8y_2!$8y62d!y:@!wN4S!wN&!%H@13!wN&O!wN-!#s]$!%if3!wN%T!vm/!$hL,6]!s?/V!sb2!wN3W!wN$^!wN-|!wN&!#nM12Q4L!wN@!#tw'!%jT-5C!t;/Y!tt-a!s?/Z!tt05!tt4[!tt$b!sL,80!tt&\!#v,4p+01W!#3i@!yKJ!&6a%2e!yK`f!yK7h!#v8E!%j}3!xg%!xN0!x$-6e!s?/_!sb2!vq3`!vq$!#=X,84!vq&a!#wP2!vq%!$FZ$;b!vt>1dQ!%kt-5!#31/!$Gt,6h!s?/!%{s09!tx4e!tx$i!tx-7!tx&f!#xr2!tx%[!xk?!xiJ!&;t%2i!xi`j!xi7l!xiA!%l`2!xc%g!v0/!%7P,6k!s?/i!sb2!vi3j!vi$!%6~-:!vi&k!#zC2!vi%!$Hs$;l!vl<!x[,Y!t7/!&PX0!s?-!'Fv2!tp3o!tp$o!tp-;!tp&p!#{e8_!x[=!xYJ!&@w%2m!xY`n!#hC60!#>}@!u}'?!xS&q!v$/r!va-!s?0s!va0@!va4t!va$!se-:H!va&u!#}&8b!va>!tR,s!t2/v!tR0A!tR4w!tR$t!tR-M!tR&x!tR1!'uP&c!tR;!x3?:h!wt+!#j_$!w?+4!w?F6u!u$/!#@{0D!uH4z!uH$!un1D!$Tr$;{!uR&|!uR1!'v_&f!uR<!ss/E!tA4}Q1dQ7!~n1E!tA&~!tA%<0!tA08!vm'g!tA9!{xI37!#mm%5!{x_36!{x78!{xIG!v'3<1!u}0H!#KO,<!vf1H!v@%<3!v@&4!v@1L!v@&j!v@:!sq/I!t4/5!sA2!t4%6!t4&7!t409x!t4&k!t47!wLJ!'I8%39!wL`:!wL7<!wLIK!uv/8!uv0L!uv&9!uv&:!uv1!w+'n!uv8!so/M!so&!#85%<<!so0:8!so&o!so5!veJ!&Gx%3=!ve`!&G,63@!veIO!$^I$!uV%=!uV057!uV%22!uV6!#uT$Ap+021fQQ7u!#@k$!%-z/AfQO2g02OKS<>!uj%!#]+W!$0}+3TSBfR!uU$!x0$Q2YQ;Dp+01fQ8=Q;M!%$X$<?fifhfFfBf>f:f6f2OL!wXFfTQ;;p+020!#Q=3D!$^[&<@!wiR!$i>$Bf0Q2r!wi%!%^d323!%^d&S<A!%p_A1!%$r-P[S<BO!%$r%<C!w~&3rQ!%6H3<D!xy-!&#BQU!#Od$21!v44M!v4+E!v4XC!v4@4!%sjI!uo/!'li3<F!uo7!}UJ!$L_%3!$L__3!$L_63F!}UA!wV?W!wV&!$u<$Q!wBZE!wB@6!wBV!%:{3<G!wB1!uJ>X!uJ&4!yz12!yz/H!u^XF!u^@7!u^T}Q:J!u^3I!u^/!yrJ!$O[%3!$O[_3!$O[63J!yrA!wE6Z!wE&6!wE14!wE/J!wEXH!wE@9!wES42Q!'p&3<KO!#AU'!uM1[!uM&7!uM15Q;M!%&S&<L!uMXIf1!uM>:!uM,O!uMI6Q1Of!$xD$<M!uV3NO!#BwL!$Ro%3!+5=%<O!yp[!$Rr63!%Oq$<P!ys<!wF1]!wF&9!wF17Q;M!%'&&<Q!wFXLf4!wF>=!wF,R!wFI9Q!'rw3<R!yk'!tjRMf5!tj>>!tj,T!tjI=Q1Ofa!w@%!'zq2<T!y0L!$V%%3!$V%_3!$V%63!$V%@!v]ROf7!v]>A!v],V!v]I@Q!'tj3<U!xG&!t,4B!t,,W!t,IDQ1Ofe!wd%!#4H3W!wbJ!$Wq%3!$Wq_3!$Wq63!$Wq@!ux5D!ux,Y!uxIFQ1Ofh!ux%X!ux3Y!#JH%WfgfAQ<B!%}213W!%}23h!%{E?h!%y39h!%v/6hQ!%|`=!+Gf,j!tA@k!tA:k!tA7k!%|`Gl!sy:l!sy7l!%{I9!%|D0n!sy:o!sy7o!%|DEp!s_,S<Z!s>0!%y|5<[Q!%|-0r!tF7s!sb9\!%xN+t!%tt$<]Q!%zd-t!%uN$<^!s6$!ts-u!%zd3<_Q!%zO6t!%vT$<`!sh&<!#nB0u!#VL-aQ!%z:8t!%wg$<b!sj0<a!t`3!un+!%y{:<]!z&8<^!tO&!#nM,<`!wH&!s7+b!v]4eO2S<f!%y{&<cQ<ffX!s1$dQ<!$J3$!%y{$8pQ8rO6Q8sQ8tO6Q8uQ8vO6Q8wQ8xO6Q8y!+NL$]!s+$!%xOC!s+$!%xIC!s+$!%xC=S<gQ8zQ2rQ1?g02Qk!#5l$!#V$V!%WK$Xf@f0f8f1p+01FOB!#RBFFQ;Df!+lv1!'~#7!&u2-!&u;12Q!$E<0!$1A3<h!$1A+<h!$1A+<i!&H7]3Zf0g02S9S<jf2g02TSS<kQ1gQ:{f2O1Q6Q!$By+!%_3,<lQ1iO4O2!#8~+!yy'!+{3%2UfS<mp!+Ph&<n!#3`11!+QW&!#d6%!sC24sO2S<o!sF$kQ1wQ<lO2O1S<p!sQ4!$5L+<q!t13!'SI,!&y1$S<!+QP,<!+QP%<s!tX%3?p,1S!wy4!$IF0!'T9$!s$4!tk$t!tk/9m!%~:9!t#'!$6n5<u!xS-u!xS-v!&x:=!+T@9!+Sv'<s!+O%,!%}F'Q!%\k&!#<[$O!s$4!}1$!$f{S;M!%xx&<w!{s4!{&$O3S<x!#P#'y!zuX[f0Q<jf3Q!zk+3O1Q!zT?wQ<nO3S<zQ1dQ!$1T1<pO3S<{Q!$1/1!yY-<!+S'%<|O2Q<tO3S<!'F9,7z!uV'u!sM&~O3S=0Q!&#NC!+T?0!+T1'<|!wx0S=1!#`6&=2Q!&X}6!w~=!#DrI!&]Y%3!&]Y_3!&]Y63^!#]C\IQ;Mf!&|4%!y@Z]!y@%5!y@,5!y@;!y2/!x|/!xY%!x=%=2Q!%`0/!wF>!uN>JQ;M!%}E&=3!s=+2Q!|#+!ubX^!ub%6!ub,6!ub6!%`M,3{Q!#7?04~!#7866YQ!#6v&6!$4?02Q!{x+!s>,9}Q<~!#4^$=2Q!%a0/!vM<!ze?:X!zN[!&]~63b!#]wSLQ;Mf!&mb14!wrb`!wr%8!wr,8!wr5!&'I1!wr'!$:s1!wb+^!wb04!wb77|!wb04!wbA!v%5MQ;Mf!$M{15Q<x!&^Q]3af1Q<jf9!v%,9!v%6!'#r0!v%+!$<$0!v%+b!v%05!v%780!v%09!v%?!#6DI!&^c%3!&^c_3!&^c63f!zt@!wk1OQ;M!+ni%!s:+7Q<x!&^]]3df4Q<jf<!wk,<!wk51!'jF,48!wk,!$<z0!wk+!$S+08!wk84!wk0=!wk@!uLUef5Q<jf=!uL,=!z96!#PD,4;!uL,!$=N0!uL+!$9a09!uL87!uL0@!uL=!z7J!&_2%3!&_2_3!&_263j!#`,h!t0%gf7Q<jf?!w6,?!w66!$XF,4>!w6,!$=s0!w6+!%}20<!w68:!w60B!w6>!%f3'!tN&B!tN,!$=Q0!tN+o!tN0=!tN8;!tN0D!tN;!x\J!&_L%3!&_L_3!&_L63n!x\@!%fw33vO2S=4Q!#OE3@!+[F&!#?34q!vY,r!sZ2!vY6:H!vY0!#Fz;!sX,5e!t]25d!tV8s!tV,t!tV0A!tV8M!tV0O!tV9!x/I4!%'T%3!%'T_4!%'T642!$10HC!x%&5!vJ3n!#TA9DQ53O2!vQ,!$>-2!vQ6;{!vQ0S!vQ:!sn/E!yM<77!tJ+!$>73<|O2S=6!tM3~!tM/!s:%8HQ!+g$2!x%R5!x%%43!x%`4!x%76!x%IG!vB<1OfH!wm1!$>@3!wm6<3!vF6LQ1Ofbf1O2S=7!vO:!t$/I!tF2!$>R2!tF76!tF59xQ!+h02!wdP9!wd&!#}J$S=8!wg[8!wg&S=9!wj0:!wjIK!v,1!s>+L!#k-9L!v?89!v?6!w_$f!w_%!,Hs<!s~'M!t>:M!t>8;!t>5:8Q!+i[2!wUN=!wU&;!|;`<!|;7>!wO@!&iG1P!ue7!s>$7qO2!ul557Q1Of!$G/FQ!t$:Q!t$::?Q1Of!$F{]4!+_9%4?!vr`@!vr7B!{CIS!uj:T!uj:9YQ1Of!$FoDU!wT;GQ1Of!$Ff[4!$<7%4!$<7_4!$<764F!vPIW!x|;JQ1Ofr!uP64Mp+04GfqfYQ=1f_!#{>/4GfYO2g02Vm!u[%!u>B!$FW=SETfZ!u@%VQ<jf^!#Hh+^!#Hh-fN!$FO%2!,@|H\Q<ifX!#Q901Q<v!#Y%]4Hf0Q<jQ<jf`!tt,`!tt/S=;g02X>S=<!sE%Q=;!%VR$!sI%5!#Q_'!$$H/f[!$$E'7U!'H5%3Q8Bf2O1O2Q!#o,'!,}z$?!s7+!#nY%!%4&+2O2f3O2O2S==!'q%$f!td$>!s{&5Q8Bf4!sp$3JO2S=?!tO&7!'I,$!'#z0!s+%S=!#P,-!$Ha@YRS=A!#gQ'B!y|&3rQ:R!#8y6!zi$!$H^Q]Q<x!&MQ4<~!#l?&=C!xJXI!xJ+a!xJ,a!xJ1DQ!xE,D!xEG!'+-+!vbA!vH/!#DM8!vH1!#3~I!'aK%4!'aK_4!'aK64!'aK@!x/@_Q<xf!#lU%!wsZK!ws+c!ws,c!ws1E!ws-E!wsG^!wsV<S!ws?!u{>`Q<x!&N\&!s:'2!{+,!v4XL!v4+d!v4,d!v41F!v4-F!v4G_!v4T}Q!#I#8!v4%!zyJ!'d]%4!'d]_4!'d]64!'d]A!ws6bQ<xf^!ws14!wsbN!ws+f!ws,f!ws1G!ws-G!wsGa!wsS42!$>]3!v8%!u{5cQ<x!&P<25Q<~!#k?]4Of1!u{&g!u{,g!u{1H!u{-H!u{Gb!u{,=Q=>Q!#;&'8!#;&<!vKI6Q!$@r2O!#G]L!'hU%4!'hU_4!'hU64!'hU@!x51eQ<xfa!x517Q<~!#ka]4Rf4!x5&j!x5,j!x51I!x5-I!x5Ge!x5;;!x5c9Q!$C/2!{X'!unRSf5!un&k!un,k!un1J!un-J!unGf!un;<!unc=Q1Ofi!#O`]!'m$%4!'m$_4!'m$64!'m$A!t0QUf7!w^&m!w^,m!w^1K!w^-K!w^Gi!w^;?!w^c@Q1Ofl!#QT;!tU1j!tU;@!tUcDQ1Ofm!#RC[!+tR%4Y!y3`Z!y37\!y3A!v?1l!v?;B!v?cFQ1Ofp!#S2;]fofAQ=A!$OJ14]!$OJ3p!$N/?p!#^q0<ZQ<[O2!$Nt3r!sk@s!#_^9s!$Hn,<\!#5N&<cQ<f!$Mh1v!sh:w!$LH6w!$MhEx!s_7x!'J17!$Mb0z!s_7{!'Jj@|!$M_$=L!$M_/|!$M_$=M!s6$!tj-}!$M_3=N!$M_7|!$M_$=O!sh&=N!sn2!$M_+=P!$M_9|!$M_$=Q!sj0=P!t`3!$M_C=L!xm8=M!tO&R!s:-O!$M_$=S!s7'Q!$M_2=TO2S=U!$M_&=RQ=Uf\!s1$SQ=T!$M_~!$M_fQ8z!#8C%u!#8C+u!#8C0V!#8C,V!#8C1Q1?!&3N&EQ2rO1S=WQ!+x_%oQ1if0O2Q1uf0!-eX'012AS=X!s\'}Q=Xp+02FQ=Wg02ZdQ2YO1O6Q2E!tg%Q2r!th+!t0$!ti'S=YO2S=Z!tl-Z!tl0S=!z3$\O1g02\:Q2rQ=YQ=[O3O6!to+Q2Ef0!+Mx&!s2%!ty&g02]Y!#7O$!#`7VfEp+04_fAf1f9f2!{/,s!#e^$1!+{8$<f0Q<tO!,Rf%fOQ=6f4Q<|!'Ni&nQ<|Q=A!#7p%6!&J^0!#S0<GQ<v!'Bn21Q8|!#N;X4kp+04af0g02^eS=]g02`5S=^f3Q1iO2O1!#9r+!|J'3h!#4&%dQ!'%`$93!$FB;!us$!$K:QHQ<~!'D&7!#]h&_!u[Xbf0Q=]Q=^f4!uQ,9E!tt5!#=wId!#=w%b!#=w_c!#=w6e!#\<\JQ<~!'D;&!vGZd!vG+6!xr6!&L$-!'Gv/NO3S=`!xuA!u/>KQ<~fG!xd12!xd,!u@Xe!u@+7!u@1|Q1dQ50!u@$~!u@1}!'Fl9!u=,!y6Jh!y6&f!y6`g!y67i!#ZQSMQ<~!$Cm24!v|bg!v|+9!v|0!&OI4!'Jj-:8O3S=a!w#9!u/5NQ<~f!%g_15Q95!,vL]4hf1!u/&:!u/1!&Pl3!'L&-8SO3S=b!u/7!y$Jl!y$&j!y$`k!y$7m!#XAMPQ<~f!%f017Q95!,w5]4kf4!vq&=!vq0!'$}%!&R7,!'M$-:?O3S=c!vq8!tRUlf5!tR&>!xE1!s+$!&S3-!'Mk/;O3S=d!tR5!xCI50!xC&n!xC`o!xC651!#U[h!v<%nf7!v<&@!v<1!$B{0!#=p'!'NP4GO3S=e!vG6!$BA'5[Q!&TM'!'NR-5KO3S=f!sa3!w$J!'^S%5!'^S_5!'^S655!w$@!$AT-=4!v9+:!#5&1F!'$O$=g!uV41dQ5f!sY$N!sY1HQ5VO3S=h!sY1!v/J!'\i%5!'\i_5!'\i659!$%vE=5!v%+!s7%;{Q7^!$&$$!uY,KQ5]O3S=i!uY2!s\,~!s\58HQ5`O3S=j!#VO/!v5I!'[\%5!'[\_5!'[\65=!v5F1OfG!'+8+!uM1LQ5hO3S=k!#Xv45>fbfIQ9:!,yP'!tB&>fIO!#J{$HQ3pQ1H!ss$?!}{&P!}{&S=l!&Z$$f0Q2h!&Z3'!#L%&!&Zb$=mQ2Y!sB6{O2S=nQ9c!&6u$=oQ2r!'Sv1=p!'R#?!,zj&!tu6!tf-YQ!sm3!s_21J!s_8!t_6!s_+5z!sS$o!v-%Q=\!v/&g02aOQ2Y!$u=-ZQ1gQ;!'X6'gf0!&9V-!sw$Ap+02UQ;0Q2r!sk$bi!#Qf%O3O4Q=nQ!,Gc%HQ=nQ1JO3S=qQ2|!x?%Q2|Q=q!s2&6@!w$0p+02kO4O6Q=m!sk-m!$+C%rQ2!-#|&2oQ=!$qz%Q7>!x10p+02n!sk$!x--!$we+=s!t$-s!t$&tQ2l!t$'lQ=t!t$5!sg+p+031!t,$!yz/O!vq&!&_a$=ueQ=u!&_a%=!-#uU5?fH!&_^,?!&_^S!sl%>fG!&_[wL!tq&!&_X3p+03@!&_[HNQ8|!#F+&!&_XX5A!'P04!#Sk$!'P0,!+>\1b!#4J/!#StQOQ95f!&^T_5B!'R3<!-N6/!tv:!#8,I!'el%5!'el_5!'el65E!#Sv\QQ95fM!v]`D!'UjE:?!x`A!tp>RQ95!-M/%!&b]Y5E!'UD3!'U+4!+@,1!tp2!xRJ!&Pi%5!&Pi_5!&Pi65I!#S:STQ95f!&FD%!&dqX!tX$!'JO'!'Tg:Y!vW9!t_5UQ9!,|t'!&eCX5H!'TJE!%^41!t_&!x0J!'`N%5J!x0`!'`K65M!#RBMWQ95f!%F~%!&gWX5K!'S|E!%Z[1b!x$,!t;RL!'SvE5!#8D5!w\J!'^f%5!'^f_5!'^f65Q!#Q[m5N!'SgE!$Fy1bO!#Q9/!'Sa5]!sV3!vSJ!'\F%5!'\F_5!'\F65U!#Q-E!'S=4!$>F1b!un%!'Rn5!$_X0b!ufJ!'Y|%5!'Y|_5!'Y|65!'Y|@!'RS4!$^H1b!'RDH5!$&R%5!$&R_5!$&R65!$&R;!&ohA5!,w;%5!$SB%!&oeX5!&T4-!&ob&5[!&obH5Y!tQ&!,`~$S=v!&obY5X!&ob&=wQ!&ob,5ZfEO2S=xO2S=yO!&ob&=v!tS-4J!&CS$4!%5<&z!&ob$4B!sT'z!sT-2k!%`z$!sT+{!'Qg%g!sT'{!sT/EQ;Mp+02!'T'%=|!sT&=!sT'|!sT-1mQ<!s-$!&:O$S=}!&q<%e!sT'}!#9='~Q<~fz!sN&~Q:Yfv!sK'~!sK+eQ95!$>A&:Yf]!'R:+!&qf&=wQ=y!&qf'=x!&qf&5Zfe!&qf~!&qf~!&qfm304HDI7pB213!s:%ii313HK!s9%1i324Hfr7pB0132i332E1!s2$3!tuCi343E!'L0$34!upCi354HRG!t5%5!vFG30!szE64Hms!sz%6!t}E72M!sR%7!vzCi382R!sR%8!w$E94Hlkc!vm$9i3:2X!s2%:i3;4HRG6!s4$;i3<3HK!s3%<i3=4Hfr6!t1$=i3>4Hcl!s4%>!zOCi3?4HDI!sT%?!umE@4Hms!sT%@!sTEA2M!sR%A!vCEB3R6p!sS$B!vDC!s+$j!s_$k!s+$!'X_D3C3D18!t,$C!sSED2D2!sR$D!yMEE3D1!sS%E!sSEF3D1!{x%F!zuG!'Z[D!s+$!'ZSD3G4HD!'Sw$3G!szH!'ZyD3H2M!sx%H!xLC!s+$!'[GD3I3X5'!{;$I!s9$q!s+$r!se$!-0S$!'[5i!s+$!'[,C!s+$v!uSH!'ZyO!s+$!'ZsD3J2C!yp%!-3nD3K3C13!sS$K!sSEL3C!zr&L!sSEM3C!zr&M!vuH!'&i~!'&iZ3N3_H!uh%Ni3O4Eh!'cH$3O!yfCi3P3_H!uv%P!sSEQ3_H!s3$3Q!sSER2_H!sR$R!u]?2!sR$S4Hlk5!|&$!yV%!-7[$!'^|D3T2F!y/%Tf0O1Q:og02d?S>0Q1wQ2:!$;}$1iQ1wO2S>1!$<B&!s?,2;O!/>`1o!sV,2Q4dg02dgS>3!sw%f!#kp$000i3U2Ha!tJ$UQ!sP$!t''!sx/!sC$!t[$3CO2Q!tP+3C!tP+3D!tP2!ss%!t@%3C!t@,!t:6!sb0!t:,1x!t:/!s4$!u}&y!t:>1x!t:@!sb0!uN-I!uN0I!uN,J!uN?I!uNAJ!t:21gQ4vg02eKS>4O1g02f7Q!s0'WQ!&MV$g02g5Q1g!s<$gSS>5g02h7S>6!s;'hbS>7g02iAS>8Q>8g02iaS>9g02jAS>:Q!sQ&Q>7Q!sG$Q!sB%eS>;!sB:kIS><!'+j$l4Q1gQ13O2S>=g02lWS>>g02m>S>?Q1gQ2{O2O4g02maS>@O7O6Q2qQ>8O1Q>5!t-7Q!ta9Q!t\9Q!tW$Q>=Q>>Q!t@&mO2S>AO4Q!t>~!t>-!#r&'!t@Kg02nA!tBV!t<%iO2S>Bg02neS>CQ>=!tE&!u#ECQ!v4,7!v4~!v4%m!v/M!t;_B!t36!trLw!tr,8!s$,g02oL!si,9!|t$onf0f2Q4O!#x;$g030`f0f2O2Q1JO3dg031L!wg%f1O3O4i3V4__ffpB213Vi3W8__varmap!s8$Wi3X5__wit!s5$Xi3Y4__x!#:7$YQ!#{w,2{O3Q4!$1u%!s<&1Q2m!s<52!zJ+!sA/!$O]&3O2Q1of3!,z_%!sZ&4Q1!sp65Q1i!s<56Q1w!#[e,!s+A13Yf0!#xS&f9f<f?fCfXfYO7i3Z7__arith!us$Zi3[7__sat12!s7$[i3\!s7&3!s7$\i3]!s7&4!s7$]i3^!s7&!#<3$^i3_!s7&!#M]$_i3`!s7&!#R+$`i3a!s7&8!s7$ai3b!s7&9!s7$b!u^%!#}<+wO3fHf7f4!'BM1:df!'@c%g031!%{0^zp!'@m'fnfff]!,q6A{Q3cfw!#XA$!s:'0Q;;!s:&!#\K$!'-y-!'-\$!'-?$!',}$!',h$!'+a4!,at8!s$,pB!'tVC|Q3tfx!tl4F!s:&!tl0!'#6Q!,bP6!tl5Q;6f!+ot8~Q3t!#\?%!ti1z!tid!/sk:!s$'Q!#b|51@Q3tf{!t^11Q;F!s:&!t^%3!'$s,!%ot$!'$C$!'$%-!'#s4!,bX6!t\-;7f!&~15BQ3tf}!t^13Q;F!s:&!t^%!&~'-!%iq$!&}S$!&}9-!&}'4!'lF2!v<5!&}'-!%gn$!&|]$!&|C-!&|54!/o]:!u\%8!&zB1!%d%$!&yj$!&yP-!&yB:I!$j>4!u,3!&y?$!%b\$!&xq$!&xW-!&xI4!/l:8!t}%9!&vV'!%_D$!&u~$!&ud-!&uV:M!tw?!s_$m!s+$n!s+$!&tk,!&t]4!/id6O!#uCK2!/aa%2!+Yc,Q!#ibS!,WK$!#lt12_!#o-?!&t7$!&s|$!&sb-!&sT:Q!vQ=!s]$v!s+$!&s#,!&rq4!'4N8!vGJ!+At%2`!vG`a!vG7c!vGA!#3Q$!&s/,!&ro:U!vA;!s[$!&rU,!&r=4!'0S6!v7Jf!v7&d!v7`e!v77g!v7@!&qr$!%ZC$!&qE:Y!v19Q!%Y\'!&pp4!',a4!v#Jj!v#&h!v#`i!v#7k!v#A8!u@$!&p:9]!uy7!sW$!&oz3!'&o2!uoJn!uo&l!uo`m!uo7o!uoA!&o\81a!ui5!&L:%0p+01`!&o\'J!&L@00fQO2Q!&oWr2o!wM$!&oW+UQ<?fWfV!&oL[!'hw&!&o8Y1f!&`g=1!%9y+!&`g=!&nSe1!#6H%!&i{Y2!u;@c!u;H!&mw8!,6\&!u8=!&l5%1b!u8`4!u8@e!u8H!&kmS1!&&<%!&kYY5!u&@f!u&H!&k909Ff!&iO?1!'@t%!&i;Y7!u#@h!u#H!&hsB1!$n4%!&h_Y8!&h_>1!%7a+!&h_=!&h6%9Nf!&fF91!#:3%!&f2Y;!&f2>1!%4d+!&f2=!&ej[<!&ej>1m!tJ,!&ej<<TO2Q!,54$!tJQ>!&cW?0!tJ,!&cW<!&c7<1!se,!&c7<<WQ!,3n$!se'<A!&`l>!&`C'F!&`C39`Q<gQ8zg033:!#;$\!,Ma$frO!$K,,!|#4DQ;D!,Mc&8}O3Q!,JZK;M!,JZ&96O3Q!,HcS!%[}%3!$v}$S>D!#?uY3!%\$63!%\$C!ta+<wQ9?O3Q!,GX:;M!%&T&9BO3Q!,FHK!%VZ%3!%VZ_3!%VZ63!%VZ@!tX%=3Q9GO3Q!,D|'!,D5K!%PQ%3!%PQ_3!%PQ63!%PQ@82Q!,C>'!,B`K!%JL%3!%JL_3!%JL63!%JL@9UQ!,Aq$9XQ!,A:K!$Bi%3!/;i%>E!u#[!$Bl63!%F@@9]Q!,@X']!,@X9]!+Fg,1wQ!+Fg+d!+Fg=!0h\%!,>S4wO2S>FO!,>N-w!+Fg$>F!s:1!+Fg%!sS$2pQ>F!+Fgfp+01I!+Fj+r!$f/$>GeQ>G!+Fj&r!$f/T3^!,>Ga!sl%]!,>G%!+Fdv3^!,>B3!,>7$_!$f/:!,=\W`!+FEV!,;oWa!+E~?!t6%:U!$bv6!,9FWc!+EgE!,8/Wd!+EH7!#3BH!'b'%3!'b'_3!'b'63!'b'@!t^%!,6aWf!+Fk4!,5SWg!+FL/!vNI!'_h%3!'_h_3!'_h63!'_h@!,4<Wj!+Go`3k!+Go,!v>I!']M%3!']M_3!']M64!']MA!uPQm!+IY6!uYH4!+GN%41!uY_42!uY7!'[g@!+KCV4!'Y+%4!'Y+_4!'Y+64!'Y+@!+KC-!tsC:!ts&8!ts`9!ts7;!ts;!$\;7=8!$[|'!&?c$!$[G&4:!$[GH4!%2O%4!%2O$S>H!$[GY47!$[G&>IQ!$[G,49fEO2S>JO2S>K!$[G'>H!tS-2i!,,Z%!#7|$S>L!$ZC%a!sT'L!sT-1!'Ac&!sT'M!$ZC%W!sT'M!#L$'tQ;M!,,5&>N!,,Z->NQ!,,F7>IQ>K!$Z-'>J!$Z-&49!+Ln~!+Ln~!+Lnn!s+$h!s+$!+Lf$!$RrO!s+$!$Poi!s+$o!t@Hp!uLH!$O`~!$O`~!$O`gp!$OZGp!$OSGp!$OLGp!$OE~!$OE~B!/;?'!$L~Kc2F!$9+$cp!$M+'i3d1s!s[$13d!/@20!sQ$!/?:$~f0O1!sLD|!sLC!#<jH2=Q3_p+02!&NA%!%3lS!#up$!&NA62!&NA=!tkJ>!#w]%<!#<b^2=!tk7?!tk;!/47%>!v;%!tN%;!tS%!/47%!u+C!,ur%2!,ur$S>!'RDZ2!,uu62!,uu5!t]66F!%1ST!tC%!&O`/|!tC&Bf2!tC1!vD&Bp!01;-!us%!vD'!v;9!/]3'!xA%!%/oS!ts%B!ts-41!ts&Df4!ts'!tI8!%8@%2!%8@%!%/YS!tI%Cf1!tI,5!tI&Ef5!tG'!v6$Fp!,3X-!tK%!v6&!te4!0~V%2!#eC%!%,uS!te%Ff4!te+1M!te&Hf8!v-,!swRGf5!u^,<!sw&If9!u\-Jp!,2>-!t?$!xl+!t;QIf7!t;,?!t;&Lf<!u2'4C!s:&Mf=!tM+!s7%!tM&K!sX$!tM'5c!sV&Pf@O2Q7Z!0q9&Q7[Q1!/Cp$!s7$3S>PQ1fQ>PO1S>Q!sG%>PQ>Q!t3&Sp!+W&-p+02Q!t3'>P!/n_%4ZQ1JQ6AQ!0;v$y!$N+%S>RpB!0;v24ZO3Q4c!%Kl,!t5$Vp!,+b-p+02T!0@L20Q!0s2:O6!}K$;S>Sg034J!yq%!wFB!%t:<2SfAQ2xf9f5f1!'Ex-!|c3fFQ90!'Eo%S>T!s=+!-?;9!0D[/>U!'?p+>U!'?p+>V!sw&!{l%!,?i-!$/i$;<!%|H2>WQ1!$Jk'AQ!0hk7!'@L7wO3S>X!'@B-!t1%7lQ9q!$3V2S>YO!#5[0!#s/@GQ7^!'@9&>Z!v:4!uv$O3S>[!sK&!uf/!->U-;G!uf4\!u`$!$Iz$L!uf9!'>:7!uf$]O3O3S>^!ui&S>_Q!-;O2S>`!ua3!ze&Wp!+]9-!zr%!/q@+[!/q@$>aO!$L^:IQ7^!'<_%S>b!v3->[!s=&!u}5!ue5>_!wo-x!wo5c!u4,!tQ5JQ7^!';b&>d!s=+1Q>[!s=&!tQ%3!%tM,!wP&!0`J3>e!tc$QQ!$Lf$!ti%!%tc2S>f!t\,!vd$!s'$!0&<'p+02YQ!vS&!tz1LQ7^!'8g%S>!0xb+3Q>[!s=&!tz%!%p1-!tz&T!tz4!$I7$V!tz$^!tz'!%pG1S>i!vX/!%o$-5D!sf$Z!sf$b!sf'!%n~1S>j!u`0_p!$HO-p+02]!u`'!,?J-!u&&]!u&4k!tB$_!tB$f!tB'!%lO1S>l!u$,!%k]$5!$QL$!y[$6i!s^'!%k[1S>m!tx-cp!$G$-p+02a!tx'!-8p-;g!tr4!$L0$i!t:$l!t:'!%iN1S>o!tp+!$PR$!s\$6o!sV'!%iC1S>p!th+gp!$EY-p+02e!th'!tb&q!tb4q!t2$s!t2$r!t2'!%gw1S>!/m>%!$Jw$6t!sN'!%gl1S>s!tX&kp!$D2-p+02i!tX'!$I9$6v!sj'!%e}1S>tQ!$Hj$!sF&!%eg/S>u!t0&op!$BK-p+02m!ub11OfG!&7k,>!t?+!%d9/S>w!#x>%2fbfIQ>^fQ!#Z`%S>x!#>Y$32fIO2S>yg035W!#;y]Jp+031f_Q2xfWfBf6!'ZsHLQ>V!&OP2!'Q~&6I!0%5,I!#;c'!%|L]33f0Q4[!#B@$!'Wn-!'XR%!&~h$!#9A092O!1%<29!+W09pB!%[pTMQ>[!,{#&!0#ZS!uK%4!uK-!$\f%Q!u;39!#;/'z!u>,:8!u>G!zS%35p!-Ri-!vk$!zS+!uW?OQ>[fd!uW`6!uW:>z!%^I0!u74!te>PQ>[!/sv&!0&MS!te%7!te/!'Np,6Y!yc1!w9,}!-JL5!u$/!w1&9p!-R%-!t9$!w1+!uA6RQ>[f!'?z%!0&oS!uA%9!uA/!$_s$V!u1042!%}j$>{!u47!tb5SQ>[f!$?r%!0'+S!tb%:f1!tb,!$bE$Z!tb16Q5?O3S>|!tb5!vh&=p!-QO-p+03;!#?J8UQ>[!0g7%!0'AT!t~%=f4!t~,!$cE$_!t~19!%}J$>}!t~7!t>T>f5!t>,!$bp$d!t>1=!+7V3!v9-Ap!-Q7-p+03?!y{+!tWQ@f7!tW,!$d=$i!tW1@!+203!uj'!$ct%n!sV1DQ!+002!u,+Ep!-Or-p+03C!#;b3?!&O|0;s!t+1F!++w3!#>@'!sN0H!&pH3!tR&Ip+03!%e+%3Fp+03G!#>@,!sj0K!&i13!#vg><O!09-Y3Lf!0;\,>aO3S>~!#;,%!+p23!0;\'>aO3O1S?0!0;\%!#49,!0Nt@9vQ6!#_>W3Kf0Q!th'!#?g$MfF!{e&!tq%~Q!t^$!0,w8!tM%>DQ73!tMXJfA!tM$S?1!tP,LfEO2S?!tS-77!tS$S?3!0-6$?4O2S?5!#wj+D!#3?'|Q7^!$vA%S?6Q73ft!sK&?6!sK+cQ>[!$vz&73f_!,Dc+?1Q?5!#vs$?2Q?4!#C7%LfcfEQ99fI!$<O&71Q!t\$f1f5!#v~+O4i3e5Hfr!%NM%ei3f3H!%>n%!,|ED3g2!%<X%g!sREh5HDI!t6&!,wJD3i5Hms!sU&i!#n:Bi3j3M!sS&j!#riBi3k3R!sS&k!#nnBi3l3HK!%#&$li3m4Hfr9!sa$mi3n2G!uu%!%HdEo3G!vv&o!sSEp3G!%Bf%p!sSEq3G!uD&q!sSEr4HRG!u7%r!sTEs4Hms!sT%s!wJEt2R!sR%t!vtC!#Ko%Up+02!%fP%2Rp+02SQ>aO6eQ4Zf0O6!#a/$!t,$!0Qh$>Q!#ac+3pQ7?Q7@Q!#aW33p!#aW-3pQ>Sg036f!#Ke]!#``2Of1!%'R7!#`ND11Q!/{21?7!#Kn+?7!#`S+?8!#`S;>!-dd,!,3T$2yO1S?9O3Q!#_HI!#_45!tW$O3S?:!#_4;>!0GT,;IQ?9O3S?;Q!#^%X2x!#^%$?<!#^%3!#]m/?:!#]mA?;Q!#]E8!#]1/?:!#]1;>!/,r,6N!uM$Q!#\_G!u1&!t<&!#\K-?:!#\K;>!'^b-]!t<&!#[yA!sT&a!sT&!#[gD!th&!#[g-!#[O$!sp&e!sp&!#[=9!sL&h!sL&!#['B!t<&!#['$>!+u|,6k!sh&!#ZY1!sD&n!sD&!#ZG@!t+&>!#Sx,6q!s`&!0H52!s<%!#Yc>!z,'!sX%u!sX&!#YQ&!#Y<?!tW'vQ>wQ>xQ>yg0383!#3_]Jf_f2f:fhf}OA!#j#=KQ?8!-U020Q7G!s:&!#F$%!#k~2>X!#kZ3!&XW6!#3,=!t:'LQ?:!#Y_20Q69!s:&!tN&!#jf2>]!#V6&?=!tQ,!#XN6!#3<-!#V&7!#3'5!tV'NQ?:fc!tj6c!tj4!tU/!/NM:!#V~2?:!#V~&!#3R+69!s:&!t'%!#i,$?=!#VN3!#T@=!#3A/!t$'QQ?:ff!t<13Q69!s:&!t<&^!t<&!#ST2!sC$b!sC'|!#KA5!#R/6!{v01Of7!#Lm,!sq&!#Q$/!#E:%@fWf9Q>]f=!$Zc0@f9O2Q7Ap+03Af!t2$?fmQ2xfef2f0!0bF&3Af:Q7Gfm!sG$!tS$!#Fw%!un&!sJ$!tx&!13`%?>!v3+rQ7^!-5}%S??!s=+;Q69!s=+@fj!#Gr&!sH,YQ?:!-6r&?@fUf7O6!0bi'?>Q?@O!0biG>Q69!-2r%!#N3Z!0bi/?<O3S?A!#LI$9[!#5&,!#N30?<!#N3$B!0bi&?CO!|P,!0bi13D!t6$!vd&!wY$B!x^%!0biA@Q69!0+~&!uTZEf0Q!uF'!y0%Gf1O2Q!t~3!tT>AQ69!-3/%!0brY3F!tT4Hf2!#9%/YQ!vj%!0b{73H!u/$!v_&!sx%!|?+!u$6CQ69!0'b&!0b{X3H!u$4Jf4!u$0]!u$&!0c+=DQ69!%J&&!0c+X3If1!tV2Kf5!tV0a!tV&!&5x'!vP$Lp!$pm-!u6$!#5B8FQ69fy!tr&!0c5W3Lf4!tr2Nf8!tr0e!tr&!0c>[3Mf5!t22O!2ta$!#A[-B!0cG13Pp!$q;-!th$!yN+!tNQOf7!tN2Rf<!tN0k!tN&!1-{03Sf=!sM0n!sM&!0cY'3Tp!$q#-!t%$!ts+!si$Uf?!si0q!si&!#BS3B!0cb,3Xp!$p$-p+03V!#BS4B!0cb=!y>%:F!#4%Z[!|Q-:GQ!#5x8!#]07>E!#]0ZZ!}m4\!#]04B!#]0A!#;A,!#K/%3!1'~%?!#]J[YfA!tg$S?E!tj,!1'g$?F!tm,77!tm$S?G!#]J%HO2S?I!#]J'?!#]J+TQ69p!-3L+!0d]-?EQ?I!#\~%FQ?H!/Q`$!sz$f1!0d]~!0d]~!0d]\i3u7Hms1_10pB213u!#WP$i3v4HK!s:&vpB013ep!#_,Gp!#^MGp!#]qG!#]j$!sR$mp!#]\Gp!#]UGp!#]NGp!#]GGp!#]?Gp!#]7Gp!#]1b?<!#]1<!$Ok>i3w3HK!&,h$w!sY$e!{WHf!sLCi3x5Hms!&-k%!$Vj+!s{?!$\~ci3y3PRE!uQ$y!tG$Ri3z3Hf!ya%z!ws?!{c%{2H!%zD${i3|4Hao!&2W$|!ueE}4Hfp!sT%}!y'Ci3~4Htsb!sT$~!y3Ci403HtapB014!&8OD413Hf4!sS$1i423Hf!s@$42!u9C!v;B\!sL$!0lF6!28++39@S?JO!28+<?J!28+$?K!0lY+?L!#9g$1!t8$1000Q?L!#8H%!0lY'?JO1!%m7$!27uj?J!27u%?KQ!27p$?J!27p,!27`$Q4dQ4e!27a4!up$!27\0Q4f!vF$=!vl%Q1fQ?K!27EE!271-Q!27+$?JO2S?!,-:'?N!#<KQ4kp!27#/!sv%O!#>?$3!';`&!uh%4mO3S?PQ!261'!23q+!u?$!$1jI4|Q!tuZ_f0Q!tj1?PQ!22j'?QQ!219;!20r<5:!t\[a!t\5QQ!205G!2/y/!x'+!tSXb!tS/|!v1'!2/@&!2-o3!2-P3!2-</!tYad!tY-!#gN$?PQ!2,Y'!2,06!2+t/?M!2+tb!tK+5!tK'!2+;&!2'j'!2'K,!2'7/?M!2'7b!tK'!&_u$?PQ!2&T'!2&'a!uL+<!t#'!2%J&!2$y%!2$ZZ!t#+?!t#'!2#w&!2#N2?PQ!1~m'5aO2Q5b!&[Q'?PQ!1|w'!1|N&?PQ!1{m'5lQ5mf0!s:$!&yC&5qQ5rQ!1yL'!#6K$1FQ1?Q5uQ?O!%;&%!1y=&?O!1y=5?OO3S?ReQ?RQ1Z!sM%Q!1xP-!1wp'?JQ5yQ!1wJ4?J!1wJ-?J!1wJ-!1w<%!1'\&!s+$!s2/!$p'-T!#C8F!1'6~!1'64!s+$V!#AYG!1'&\!#=b&!#8f%S!2Nf<m!#=`%T!#=`,UO!#=`3U!#=`24m!#=`r4m!#=`&T!#=`%4m!#=`5eQ4d!#=`[T!#=`X4mO2S?V!#=`'W!#=`a!sv%X!#=`44m!wx&Y!#=`fW!#=`\!tj0?Y!#=`,ZQ!2GsV]!#pi&!#=|8W!#=|\!tx1Z!#=|VV!#=|cX!#=|/Y!#=|=!vB%!13_7]!#fr3!#>@0V!#>@cX!#>@/Y!#>@NV!#>@cX!#>@/Y!#>@5!v:%!16:7]!#f\,!#>\0V!#>\cX!#>\/Y!#>\lX!#>\/Y!#>\3!uf%!18J7]!#fFP!#>x,X!#>x/Y!#>x=Y!#>x1!#W=$!19Q7!t]%!#?<%Y!#?<5Y!#?</!sp%!19k7!sp%?Y!#?X;!#8C$!#?X+X!#?X2X!#?X6XO3S?[eQ?[!#?X&X!#?X1f4!1>\%4mO2O!,oS2!2>d?H!2<|-!s_0I!s_AI!s_,!v2&!28H7]!#{d0K!s{>4a!st&!'@N34T!$sF+TQ1G!'@N9!2=T%TO2!s^,4TO3eQ1Ip+026!vu/3<O3S?\eQ?\g03:\p+02@fNp+02>fJQ4T!xH$Q71Q1BQ7!$dm'HQ1I!$+B$2aO2S?]!s?$KQ?SO2S?^!'?=$:g03<;Q?]Q?^!sh$KQ?Sp+027fUO4O3O4f6f0f>f8f1f2O=!v_&@fNQ?8fJ!tR$!vY$!$F0&O!~t+pQ3tf!%}Y%!s:'OQ?:!2de&?_fhfG!#}%'>OQ?_!#}%HRQ?:!'5'&!1^>YB!#}%-4]O3S?`!#4/%!vw$Df1!y{/!#}214]!#}2$a!#}2'!/34-!1`u2Cp!17L-p+02A!z+%!#}2ATQ?:!'41&!u]ZDf0Q!uO':bQ!tu3!tK>UQ?:!1bB'!1`uXE!tK-!vt%G!#}%4a!#}%;!%$r$!%'6'!sx$!#=56!u$'WQ?:!'2T&!1`~YG!u$4I!#}%4a!#}%AXQ?:!1bV'!%3QXHf1!tV2J!#}%4a!#}%3!%&u$!3%T%!1d]$I!#=K0!tr'ZQ?:f!'+Y%!1a8YKf4!tr2M!#}%4a!#}%_2Lf5!t22N!#}%4a!#}%12Op!-`s-!th$!#=aS!tN%Nf7!tN2Q!#}%4a!#}%42R!#}%4a!#}%/!%-h8]!#}%+2T!#}%4a!#}%7a!#}%,!$Gn8]!#}%1a!#}%C6z!#3xZZ!|Q4\!$2+$!#5x7!#}2772!#}2Y2Y!tK4[!#}24a!#}2K2!'0J%2!'0J%?c!#}2Y2XfA!tg$S?d!tj,!'0G$?!$Jq,77!tm$S?f!#}2%gO2S?h!#}2+c!}x+h!$?U,!#}//dQ?h!#}/%eQ?g!#}/%f!1bf~!1bf~!1bfmi432E7pB214!#Bf$!#u+$M!ur?!#qb$!#]r~!#]r~!#]r|!#[B%10401!s$%f0f[fMf9O!/YV$:!s+$;i442A6!w:$!#W@&Wp+01!#4Q%1Tp+01UQ1cO6ei453HK2!sS$5i464Hfr!}V$46i474HR!$_'$47!ww2!+548!sLI!#yT2!0V+4484Hms!tH%8!wA2!sT692M!sR%9!t$7!$b=/4:2R!sR%:!sR?!wM+8i4;4Hao5!sZ$;!u0E<3HSF!sS$<!sS?212\i4=3Hil!sS$=i4>3Ht!s3%!'2L2!ve99!v7E?4Hw3'!sz$?!u1E@3Hw!}[$4@!sSEA4Hai!sT%A!sTEB4Hsg!#}j$B!sTEC4Hlv!sT%C!sTED4Hst!sT%D!sTEE4Hlk!sT%E!sTEF4Hai!sT%F!sTEG2Hh!sR$G!waEH3Hf!zG%H!sSEI5Hlive!sU$I!tV=i4J3HS!yt$4J!sb$0f9f5f6O7i4K3H!29_$4Ki4L3P!$i:$4Li4M2HK!s2$Mi4N3HRG!s3$Ni4O3Hbc!s3$Oi4P2EX!s2$!27B$0i4Q3HG!v:%Qi4R2HS!s2$!#7O$!/`v$?i4S2M!tD%!#7a$4i4T5regs!s;%To").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition AFTER4 : deflate_state * Z :=
  if blocks_cond (X4g ds flush) flush then BLK
  else if flush =? 0 then (X4g ds flush, Z_OK) else live_tailg flush (X4g ds flush).

Lemma reach_bc64 : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush -> cs_avail_in (ds_strm (X4g ds flush)) = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xccc)) : word) M M0 AFTER4.
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R M0 M X HS HG4 HDI EX Hai0 HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  pose proof Hlive as (Hf & _).
  destruct (bc64_blk _ _ _ _ _ _ _ _ _ HF R M0 M (X4g ds flush) HDI HRG P10 P11 (Hlk4 (proj1 (proj1 HG4))) (Hst4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  unfold AFTER4. rewrite (blocks_cond_eq flush (X4g ds flush)), Hai0. cbn [Z.eqb negb orb].
  unfold bc64_pc in Hms1.
  destruct (bc64_cond flush (X4g ds flush)) eqn:Ebc.
  - pose proof (reach_call regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl ltac:(rewrite blocks_cond_eq, Hai0; exact Ebc) HRG1 HK1 A11 HR0).
    reach_step Hms1.
  - destruct (Z.eqb_spec flush 0) as [Ef|Ef].
    + pose proof (reach_xec regs0 R1 M0 M (X4g ds flush) HDI (proj1 (proj2 HRG1)) HK1). reach_step Hms1.
    + assert (E7 : X4g ds flush = X7g ds flush) by (unfold X7g; rewrite blocks_cond_eq, Hai0, Ebc; cbn [Z.eqb negb orb]; reflexivity).
      assert (Hbcf : blocks_cond (X4g ds flush) flush = false) by (rewrite blocks_cond_eq, Hai0, Ebc; reflexivity).
      pose proof (reach_trailer regs0 R1 M0 M (X4g ds flush) HS0 (conj HG4 (or_introl (conj Hbcf Ef))) HDI E7 HRG1 HK1 A10 A11). reach_step Hms1.
Qed.

Lemma reach_bt : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G4h ds flush ->
  DI M0 M X -> X = X4g ds flush ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 10 = zw strm -> getr R 11 = zw flush -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0xcc4)) : word) M M0 AFTER4.
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R M0 M X HS HG4 HDI EX HRG HK P10 P11 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (bc_blk _ _ _ _ _ _ _ _ _ HF R M0 M (X4g ds flush) HDI HRG P10 (Hai4 (proj1 (proj1 HG4)))) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P11 in A11.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm (X4g ds flush))) 0) as [Hz|Hz].
  - pose proof (reach_bc64 regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hz HRG1 HK1 A10 A11 HR0). reach_step Hms1.
  - assert (Hbc : blocks_cond (X4g ds flush) flush = true) by (rewrite blocks_cond_eq; rewrite (proj2 (Z.eqb_neq _ _) Hz); reflexivity).
    unfold AFTER4. rewrite Hbc.
    pose proof (reach_call regs0 R1 M0 M (X4g ds flush) HS0 HG4 HDI eq_refl Hbc HRG1 HK1 A11 HR0). reach_step Hms1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition AFTER3 : deflate_state * Z :=
  if (ds_status ds =? 42) && negb (ds_wrap ds =? 0) && negb (ds_pending (X4hg ds flush) =? 0) then (set_last_flush (X4hg ds flush) (-1), Z_OK)
  else if (ds_status ds =? 57) && negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK)
  else AFTER4.

(* E14: status 57, in pieces (as D6U/Defl6u_E8M: one lemma composing all of it took the kernel more than a minute at
   Qed): [d57p_front] +0x1b0 -> +0x344 -> crc32(0, NULL, 0) walked through -> the ten gzip header bytes -> flush_pending's
   entry; [d57p_b1] flush_pending, back at +0x6dc, to pend3p_pc; [d57p_b2] the early return (+0xdf8) or the block test
   (+0xd24); [d57p_after] AFTER3 at status 57; [reach_d57p] all of it. *)
Lemma d57p_front : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M (X3 ds flush) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) ->
  exists R6 M6,
    msteps DPImg.psegs (mkst R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M s6p_rom) (mkst R6 ((waddr! AddrP.f_flush_pending) : word) M6 s6p_rom)
    /\ DI M0 M6 (gzip_s3_spec (X3 ds flush)) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R6 /\ getr R6 10 = zw strm
    /\ getr R6 1 = ((waddr! (AddrP.f_deflate + 0x6cc)) : word) /\ KEEP regs0 R6.
Proof using HF.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  rewrite E57 in P13.
  destruct (proj2 H42 E57) as (Hw2 & Hgz).
  (* finding 4: pending may be nonzero on entry; past the entry flush X3 keeps these fields and has none *)
  pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & K3lv & K3sg & K3gz & _ & _).
  assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (Defl6w_4p.d57p_blk _ _ _ _ _ _ _ _ _ HF R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A13 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
  destruct (Defl6w_4p.gz_hdr_blkp _ _ _ _ _ _ _ _ _ HF R1 M0 M (X3 ds flush) HDI HRG1 A13
              ltac:(rewrite K3gz; exact Hgz) ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3sg; exact Hsg)
              ltac:(rewrite P3; lia) ltac:(rewrite P3; lia))
    as (R6 & M6 & Hms2 & HDI6 & HRG6 & E10 & E1 & Hfr6).
  assert (HK6 : KEEP regs0 R6) by keep_via HK1 Hfr6.
  exists R6, M6. split; [exact (msteps_trans _ _ _ _ Hms1 Hms2)|].
  split; [exact HDI6|]. split; [exact HRG6|]. split; [exact E10|]. split; [exact E1 | exact HK6].
Qed.

Lemma d57p_b1 : forall regs0 R6 M0 M6,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M6 (gzip_s3_spec (X3 ds flush)) -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R6 -> getr R6 10 = zw strm ->
  getr R6 1 = ((waddr! (AddrP.f_deflate + 0x6cc)) : word) -> KEEP regs0 R6 ->
  exists R8 M7,
    msteps DPImg.psegs (mkst R6 ((waddr! AddrP.f_flush_pending) : word) M6 s6p_rom) (mkst R8 (Defl6w_4p.pend3p_pc (X4zg ds flush)) M7 s6p_rom)
    /\ DI M0 M7 (X4zg ds flush) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R8 /\ KEEP regs0 R8
    /\ (ds_pending (X4zg ds flush) = 0 -> getr R8 10 = zw strm /\ getr R8 11 = zw flush).
Proof using HF MEMCPY TFBITS.
  intros regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct (proj2 Hh HG3 E57) as (Hpbl & Hfp & Hp4 & Hs4).
  destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R6 M0 M6 (gzip_s3_spec (X3 ds flush)) ((waddr! (AddrP.f_deflate + 0x6cc)) : word)
              HDI6 HRG6 E10 E1 ltac:(apply ret_ok_even; reflexivity) Hfp) as (R7 & M7 & Hms7 & HDI7 & HRG7 & F1 & Hfr7).
  assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
  change (flush_pending (gzip_s3_spec (X3 ds flush))) with (X4zg ds flush) in HDI7.
  destruct (Defl6w_4p.fpret3p_blk _ _ _ _ _ _ _ _ _ HF R7 M0 M7 (X4zg ds flush) HDI7 HRG7 Hp4 Hs4) as (R8 & Hms8 & HRG8 & G1011 & Hfr8).
  assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
  exists R8, M7. split; [exact (msteps_trans _ _ _ _ Hms7 Hms8)|]. split; [exact HDI7|]. split; [exact HRG8|].
  split; [exact HK8 | exact G1011].
Qed.

Lemma d57p_b2 : forall regs0 R8 M0 M7,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M7 (X4zg ds flush) -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R8 -> KEEP regs0 R8 ->
  (ds_pending (X4zg ds flush) = 0 -> getr R8 10 = zw strm /\ getr R8 11 = zw flush) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R8 (Defl6w_4p.pend3p_pc (X4zg ds flush)) M7 M0
    (if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4).
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R8 M0 M7 HS0 HG3 E57 HDI7 HRG8 HK8 G1011 HR0.
  unfold Defl6w_4p.pend3p_pc.
  destruct (Z.eqb_spec (ds_pending (X4zg ds flush)) 0) as [Hq|Hq]; cbn [negb].
  - assert (E4 : X4zg ds flush = X4g ds flush)
      by (unfold X4g; rewrite E57, (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E; rewrite E57 in E; discriminate E] | intros _; exact Hq]).
    destruct (G1011 Hq) as (D10 & D11).
    exact (reach_bt regs0 R8 M0 M7 (X4zg ds flush) HS0 HG4 HDI7 E4 HRG8 HK8 D10 D11 HR0).
  - exact (reach_x30 regs0 R8 M0 M7 (X4zg ds flush) HDI7 HRG8 HK8).
Qed.

Lemma d57p_after : ds_status ds = 57 ->
  AFTER3 = if negb (ds_pending (X4zg ds flush) =? 0) then (set_last_flush (X4zg ds flush) (-1), Z_OK) else AFTER4.
Proof using .
  intros E57. unfold AFTER3. rewrite E57.
  rewrite (proj2 (Z.eqb_neq 57 42) ltac:(lia)), Z.eqb_refl, !Bool.andb_false_l, Bool.andb_true_l. cbv iota. reflexivity.
Qed.

Lemma reach_d57p : forall regs0 R M0 M,
  dsafe6h SSAFE ds flush -> G3 ds flush -> ds_status ds = 57 ->
  DI M0 M (X3 ds flush) ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) ->
  rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 AFTER3.
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R M0 M HS HG3 E57 HDI HRG HK P13 HR0.
  rewrite (d57p_after E57).
  destruct (d57p_front regs0 R M0 M HS HG3 E57 HDI HRG HK P13) as (R6 & M6 & Hms6 & HDI6 & HRG6 & E10 & E1 & HK6).
  destruct (d57p_b1 regs0 R6 M0 M6 HS HG3 E57 HDI6 HRG6 E10 E1 HK6) as (R8 & M7 & Hms8 & HDI7 & HRG8 & HK8 & G1011).
  pose proof (d57p_b2 regs0 R8 M0 M7 HS HG3 E57 HDI7 HRG8 HK8 G1011 HR0) as H.
  pose proof (msteps_trans _ _ _ _ Hms6 Hms8) as Hms. reach_step Hms.
Qed.

Lemma reach_dispatch : forall regs0 R M0 M X,
  dsafe6h SSAFE ds flush -> G3 ds flush ->
  DI M0 M X -> X = X3 ds flush ->
  OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  (ds_status ds = 42 -> getr R 12 = zw 0) -> rom_clear M0 AddrP.img_lo AddrP.a___init_ssp_1 ->
  REACH regs0 R ((waddr! (AddrP.f_deflate + 0x1a0)) : word) M M0 AFTER3.
Proof using AFA AHU ARL ASL AST HF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R M0 M X HS HG3 HDI EX HRG HK P13 P10 P11 P12 HR0. subst X.
  pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  destruct Hlive as (Hf & Hstat & Hao & Hai & Haif & H666 & H42 & Hlv & Hsg & Hwb & Hwrap & Hpd & Hni & Had).
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  destruct Hstat as [Hstat|E57]; [| exact (reach_d57p regs0 R M0 M HS0 HG3 E57 HDI HRG HK P13 HR0)].
  unfold AFTER3.
  destruct Hstat as [E42|[E113|E666]]; rewrite E42 || rewrite E113 || rewrite E666; rewrite ?E42, ?E113, ?E666 in P13; cbn [Z.eqb Pos.eqb andb].
  - (* [comment removed for export] *)
    destruct (proj1 H42 E42) as (Hw1 & Hssr).
    destruct (Z.eq_dec (ds_wrap ds) 0) as [Hw0|Hw0].
    { rewrite Hw0. cbn [Z.eqb negb andb].
      destruct (w0_blkp _ _ _ _ _ _ _ _ _ HF R M0 M (X3 ds flush) HDI HRG P13 ltac:(rewrite Hw3'; exact Hw0))
        as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfr1).
      assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1.
      assert (A10 : getr R1 10 = zw strm) by (rewrite Hfr1 by reflexivity; exact P10).
      assert (A11 : getr R1 11 = zw flush) by (rewrite Hfr1 by reflexivity; exact P11).
      assert (E4 : set_status (X3 ds flush) 113 = X4g ds flush) by (unfold X4g; rewrite E42, Hw0; cbn [Z.eqb Pos.eqb]; reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ Hc; exfalso; exact (Hc Hw0)] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bt regs0 R1 M0 M1 (set_status (X3 ds flush) 113) HS0 HG4 HDI1 E4 HRG1 HK1 A10 A11 HR0). reach_step Hms1. }
    assert (Hw1' : ds_wrap ds = 1) by lia.
    rewrite Hw1'. cbn [Z.eqb negb andb].
    (* finding 4: pending may be nonzero on entry; past the entry flush X3 keeps these fields and has none *)
    pose proof (X3_keeps ds flush) as (_ & _ & K3ss & K3wb & K3lv & K3sg & _ & K3ad & _).
    assert (P3 : ds_pending (X3 ds flush) = 0) by exact (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))).
    destruct (proj1 Hh HG3 E42 ltac:(rewrite Hw1'; discriminate)) as (Hpbl & Hfp & Hp4 & Hs4).
    destruct (d42_blk _ _ _ _ _ _ _ _ _ HF R M0 M (X3 ds flush) HDI HRG P13 ltac:(rewrite Hw3', Hw1'; discriminate) Hw3)
      as (R1 & Hms1 & HRG1 & A10 & A12 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10. rewrite (P12 E42) in A12.
    destruct (hdr_blk_wg _ _ _ _ _ _ _ _ _ HF R1 M0 M (X3 ds flush) HDI HRG1 A10 A12
                P3 ltac:(rewrite K3wb; exact Hwb) ltac:(rewrite K3sg; exact Hsg)
                ltac:(rewrite K3lv; exact Hlv) ltac:(rewrite K3ss; exact Hssr)
                ltac:(pose proof (pending_le_tfb_p (hdr_stg (X3 ds flush))); destruct Hfp as (_ & Hfp1 & _); lia)
                ltac:(rewrite K3ad; exact Had))
      as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & B1 & B18 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by keep_via HK1 Hfr2.
    destruct (call_fpn _ _ _ _ _ _ _ _ _ HF MEMCPY TFBITS R2 M0 M2 (hdr_stg (X3 ds flush)) ((waddr! (AddrP.f_deflate + 0x320)) : word) HDI2 HRG2 B10 B1
                ltac:(apply ret_ok_even; reflexivity) Hfp) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C1 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    change (flush_pending (hdr_stg (X3 ds flush))) with (X4hg ds flush) in HDI3.
    destruct (hdr2_blk _ _ _ _ _ _ _ _ _ HF R3 M0 M3 (X4hg ds flush) HDI3 HRG3 Hp4 Hs4) as (R4 & Hms4 & HRG4 & D10 & Hfr4).
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    rewrite pend_pc_eq in Hms4.
    pose proof (msteps_trans _ _ _ _ Hms1 (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 Hms4))) as Hms14.
    destruct (Z.eqb_spec (ds_pending (X4hg ds flush)) 0) as [Hq|Hq]; cbn [negb].
    + destruct (D10 Hq) as (D10' & D11').
      assert (E4 : X4hg ds flush = X4g ds flush) by (unfold X4g; rewrite E42, Hw1'; cbn [Z.eqb Pos.eqb]; reflexivity).
      assert (HG4 : G4h ds flush)
        by (split; [split; [exact HG3 | intros _ _; exact Hq] | intros E; rewrite E42 in E; discriminate E]).
      pose proof (reach_bt regs0 R4 M0 M3 (X4hg ds flush) HS0 HG4 HDI3 E4 HRG4 HK4 D10' D11' HR0). reach_step Hms14.
    + pose proof (reach_x30 regs0 R4 M0 M3 (X4hg ds flush) HDI3 HRG4 HK4). reach_step Hms14.
  - (* [comment removed for export] *)
    destruct (d113_blk _ _ _ _ _ _ _ _ _ HF R M HRG P13) as (R1 & Hms1 & HRG1 & A10 & A11 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P10 in A10. rewrite P11 in A11.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E113; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E _; rewrite E113 in E; discriminate E] | intros E; rewrite E113 in E; discriminate E]).
    pose proof (reach_bt regs0 R1 M0 M (X3 ds flush) HS0 HG4 HDI E4 HRG1 HK1 A10 A11 HR0). reach_step Hms1.
  - (* [comment removed for export] *)
    destruct (d666_blk _ _ _ _ _ _ _ _ _ HF R M0 M (X3 ds flush) HDI HRG P13 P10 (Hai3 E666)) as (R1 & Hms1 & HRG1 & A10 & A11 & A12 & Hfr1).
    assert (HK1 : KEEP regs0 R1) by keep_via HK Hfr1. rewrite P11 in A11.
    assert (E4 : X3 ds flush = X4g ds flush) by (unfold X4g; rewrite E666; cbn [Z.eqb Pos.eqb]; reflexivity).
    assert (HG4 : G4h ds flush)
      by (split; [split; [exact HG3 | intros E _; rewrite E666 in E; discriminate E] | intros E; rewrite E666 in E; discriminate E]).
    pose proof (reach_bc64 regs0 R1 M0 M (X3 ds flush) HS0 HG4 HDI E4 ltac:(rewrite <- E4; exact (Hai3 E666)) HRG1 HK1 A10 A11 HR0). reach_step Hms1.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition FRONT : deflate_state * Z :=
  if negb (ds_pending ds =? 0) && (cs_avail_out (ds_strm (X2 ds flush)) =? 0) then (set_last_flush (X2 ds flush) (-1), Z_OK)
  else if rank_err ds flush then err_return (X1 ds flush) Z_BUF_ERROR
  else AFTER3.

Lemma live_core_front : live_coreh ds flush = FRONT.
Proof using . reflexivity. Qed.

Lemma fp_tail_avail : forall s len, cs_avail_out (ds_strm (DeflM.fp_tail s len)) = cs_avail_out (ds_strm s) - len.
Proof using . intros s len. unfold DeflM.fp_tail. destruct (_ =? 0); destruct s; destruct ds_strm; reflexivity. Qed.

Lemma reach_front : forall regs0 R M1,
  dsafe6phm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error) ->
  DI M1 M1 ds -> rom_clear M1 AddrP.img_lo AddrP.a___init_ssp_1 ->
  getr R 8 = zw S -> getr R 2 = zw SP -> getr R 10 = zw strm -> getr R 11 = zw flush -> getr R 13 = zw (ds_status ds) ->
  KEEP regs0 R -> REACH regs0 R ((waddr! (AddrP.f_deflate + 0x70)) : word) M1 M1 FRONT.
Proof using AFA AHU ARL ASL AST HWF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs0 R M1 [HS Hlf] HMSG' HDI HR1 P8 P2 P10 P11 P13 HK. pose proof HS as HS0.
  destruct HS as (Hlive & Hf2 & Hh & Hai4 & Hlk4 & Hst4 & Hlv4 & Hsg4 & Hai3 & Hw3 & Hw3' & Hblk & Htl & Hil).
  clear Hh Hai4 Hlk4 Hst4 Hlv4 Hsg4 Hai3 Hw3 Hw3' Hblk Htl.
  pose proof Hlive as (Hf & Hstat & Hao & Hai & Hf666 & H666 & H42 & _ & _ & _ & _ & Hpd & Hni & _). clear Hlive.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31) by (destruct Hstat as [[E|[E|E]]|E]; rewrite E; lia).
  (* the entry checks for any flush 0..5 (Defl6p_E8.prob_blkh): a5 = the old last_flush *)
  destruct (Defl6p_E8.prob_blkh _ _ _ _ _ _ _ _ _ HF R M1 M1 ds HDI P8 P2 P10 P11 P13 Hf
              ltac:(intros En4 E666; exact (En4 (Hf666 E666))) Hst31 Hai Hao ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros UZ; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [UI|UI]; [exact UI | exfalso; exact (UZ UI)]) ltac:(lia))
    as (R2 & M2 & Hms2 & HDI2 & HRG2 & A12 & A13 & A10 & A11 & A14 & A15 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by keep_via HK Hfr2.
  change (set_last_flush ds flush) with (X1 ds flush) in HDI2.
  pose proof (X1_keeps ds flush) as (K1s & K1w & K1p & K1ss & K1wb & K1lv & K1sg & K1st).
  destruct (Z.eqb_spec (ds_pending ds) 0) as [Hq0|Hq0].
  - (* nothing pending: the RANK test (+0x1a8 -> +0x4c4) when there is no input *)
    rewrite Hq0 in A12. rewrite <- K1st in A14, Hai.
    destruct (rank_err ds flush) eqn:Hrk.
    { (* the RANK test's Z_BUF_ERROR return, straight to the epilogue *)
      pose proof Hrk as Hrk0.
      unfold rank_err in Hrk. rewrite (proj2 (Z.eqb_eq _ _) Hq0) in Hrk. cbn [andb] in Hrk.
      apply andb_prop in Hrk as [Hrk Hf4b]. apply andb_prop in Hrk as [Ha0b Hrkb].
      apply Z.eqb_eq in Ha0b. apply Z.leb_le in Hrkb. apply negb_true_iff in Hf4b. apply Z.eqb_neq in Hf4b.
      assert (HR2 : rom_clear M2 AddrP.img_lo AddrP.a___init_ssp_1)
        by (apply (Defl6_1p.img_DI _ _ _ _ _ _ _ _ _ HF M1 M2 (X1 ds flush) _ _ HDI2 HR1); lia).
      rewrite K1st, Ha0b in A14.
      destruct (Defl6p_E8.rerr_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) (ds_last_flush ds) HDI2 HRG2 A12 A14 A15 A11 A10
                  Hf4b Hlf Hrkb HR2 (HMSG' eq_refl))
        as (R3 & M3 & Hms3 & HDI3 & HRG3 & B12 & B2 & Hfr3).
      assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
      replace FRONT with (err_return (X1 ds flush) Z_BUF_ERROR)
        by (unfold FRONT; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk0; cbn [negb andb]; reflexivity).
      exists R3, M3. split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      unfold err_return. cbn [fst snd].
      split; [exact HDI3|]. split; [exact HK3|]. split; [exact B12 | exact B2]. }
    assert (HRK : cs_avail_in (ds_strm (X1 ds flush)) = 0 -> flush <> 4 -> RANK (ds_last_flush ds) < RANK flush).
    { intros Ha0 Hf4. rewrite K1st in Ha0. unfold rank_err in Hrk.
      rewrite (proj2 (Z.eqb_eq _ _) Hq0), (proj2 (Z.eqb_eq _ _) Ha0), (proj2 (Z.eqb_neq _ _) Hf4) in Hrk.
      cbn [andb negb] in Hrk. rewrite andb_true_r in Hrk. apply Z.leb_gt in Hrk. exact Hrk. }
    destruct (Defl6p_E8.pend0h_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) (ds_last_flush ds) HDI2 HRG2 A12 A11 A14 A15 Hai Hlf HRK)
      as (R3 & Hms3 & HRG3 & B12 & B11 & B10 & B13 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3. rewrite A10 in B10. rewrite A13 in B13.
    assert (EX3 : X1 ds flush = X3 ds flush) by (unfold X3; rewrite (proj2 (Z.eqb_eq _ _) Hq0); reflexivity).
    assert (HG3 : G3 ds flush) by (intros P; exfalso; exact (P Hq0)).
    pose proof (reach_dispatch regs0 R3 M1 M2 (X1 ds flush) HS0 HG3 HDI2 EX3 HRG3 HK3 B13 B10 B11 (fun _ => B12) HR1) as H.
    replace FRONT with AFTER3 by (unfold FRONT; rewrite (proj2 (Z.eqb_eq _ _) Hq0), Hrk; cbn [negb andb]; reflexivity).
    pose proof (msteps_trans _ _ _ _ Hms2 Hms3) as Hms. reach_step Hms.
  - (* [comment removed for export] *)
    destruct (Hf2 Hq0) as ((HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav1 & Htot1) & Hav2 & Hst2 & Est2 & Eai2).
    rewrite <- K1p in A12.
    destruct (pendnz_blk _ _ _ _ _ _ _ _ _ HF R2 M1 M2 (X1 ds flush) HDI2 HRG2 A12 ltac:(lia)) as (R3 & Hms3 & HRG3 & B10 & B1 & Hfr3).
    assert (HK3 : KEEP regs0 R3) by keep_via HK2 Hfr3.
    destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R3 M1 M2 (X1 ds flush) ((waddr! (AddrP.f_deflate + 0xf0)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) B10 B1) as (R4 & M4 & Hms4 & HDI4 & Hfr4 & Hag4).
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R4) by hregs_via HRG3 Hfr4.
    assert (HK4 : KEEP regs0 R4) by keep_via HK3 Hfr4.
    unfold X2 in Hav2, Hst2, Est2, Eai2. rewrite DeflM.flush_pending_eq in Hav2, Hst2, Est2, Eai2. cbv zeta in Hav2, Hst2, Est2, Eai2.
    set (X1' := tr_flush_bits (X1 ds flush)) in *.
    destruct (fpc_blk_a2 _ _ _ _ _ _ _ _ _ HF R4 M1 M4 X1' HDI4 HRG4 ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & C10 & C11z & Cnz & C12z & Hfr5).
    assert (HK5 : KEEP regs0 R5) by keep_via HK4 Hfr5.
    rewrite fpa_pc_eq in Hms5.
    pose proof (DeflSlow6_6p.fp_len_eq X1' ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    destruct (Z.eq_dec (DeflM.fp_len X1') 0) as [Efl|Efl].
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_eq _ _) Efl) in C10, Hav2, Hst2, Est2, Eai2, Hms5. cbv beta iota in C10, Hav2, Hst2, Est2, Eai2, Hms5.
      destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R5 M1 M4 X1' HDI4 HRG5 (C11z Efl) C10 ltac:(lia) ltac:(lia)) as (R6p & Hms6 & HRG6 & D10 & Dnz & Hfr6).
      assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
      rewrite avail_pc_eq in Hms6.
      pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5 Hms6)))) as Hms.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm X1')) 0) as [Hz|Hnz].
      * pose proof (reach_x30 regs0 R6p M1 M4 X1' HDI4 HRG6 HK6) as H.
        replace FRONT with (set_last_flush X1' (-1), Z_OK)
          by (unfold FRONT, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
        reach_step Hms.
      * destruct (Dnz Hnz) as (D13 & D11). rewrite Est2 in D13.
        assert (EX3 : X1' = X3 ds flush)
          by (unfold X3, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); cbv beta iota; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; reflexivity).
        assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
        (* finding 4: a2 = the pending count, 0 since the flush copied nothing and left room *)
        pose proof (reach_dispatch regs0 R6p M1 M4 X1' HS0 HG3 HDI4 EX3 HRG6 HK6 D13 D10 D11
                      ltac:(intros _; rewrite (Hfr6 12%bv eq_refl), (C12z Efl); f_equal;
                            pose proof (DeflSlow6_6p.fp_len_eq X1' ltac:(lia) ltac:(lia)) as (Efl0 & _ & _); revert Efl0;
                            destruct (Z.ltb_spec (cs_avail_out (ds_strm X1')) (ds_pending X1')); cbv beta iota; lia) HR1) as H.
        replace FRONT with AFTER3
          by (unfold FRONT, X2, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_eq _ _) Efl); cbv beta iota; rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
        reach_step Hms.
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.eqb_neq _ _) Efl) in C10, Hav2, Hst2, Est2, Eai2, Hms5. cbv beta iota in C10, Hav2, Hst2, Est2, Eai2, Hms5.
      destruct (Cnz Efl) as (C11 & C12 & C18 & C1).
      remember (Z.to_nat (DeflM.fp_len X1')) as n eqn:En. assert (EL : DeflM.fp_len X1' = Z.of_nat n) by lia.
      rewrite EL in C12, C18, Hav2, Hst2, Est2, Eai2, Hfl1, Hfl2. clear En.
      destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R5 M1 M4 X1' n ((waddr! (AddrP.f_deflate + 0x11c)) : word) HDI4 ltac:(apply ret_ok_even; reflexivity)
                  ltac:(lia) ltac:(lia) ltac:(lia) C1 C10 C11 C12) as (R6p & Hms6 & E10 & Hfr6).
      set (M5 := wbytes M4 _ _) in Hms6.
      assert (HDI5 : DI M5 M5 X1').
      { subst M5. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH M1 M4 X1' _ HDI4). rewrite fbytes_length. lia. }
      assert (HRG6 : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.HREGS R6p) by hregs_via HRG5 Hfr6.
      assert (HK6 : KEEP regs0 R6p) by keep_via HK5 Hfr6.
      destruct (fpd_blk_a2 _ _ _ _ _ _ _ _ _ HF R6p M5 M5 X1' (Z.of_nat n) HDI5 HRG6
                  ltac:(rewrite (Hfr6 18%bv eq_refl); exact C18)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R7 & Hms7 & HRG7 & F11 & F10 & F12 & Hfr7).
      assert (HK7 : KEEP regs0 R7) by keep_via HK6 Hfr7.
      assert (HDI7 : DI M1 (Defl6_2p.fp_tower S p zp M5 X1' (Z.of_nat n)) (DeflM.fp_tail X1' (Z.of_nat n))).
      { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH M1 M4 X1' n (cs_total_out (ds_strm X1') + Z.of_nat n) HDI4
                      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
        cbv zeta in HD6. subst M5. unfold Defl6_2p.fp_tower. cbv zeta. exact HD6. }
      set (X2' := DeflM.fp_tail X1' (Z.of_nat n)) in *.
      assert (F11' : getr R7 11 = zw (cs_avail_out (ds_strm X2'))) by (rewrite F11; subst X2'; rewrite fp_tail_avail; reflexivity).
      destruct (fpe_blk _ _ _ _ _ _ _ _ _ HF R7 M1 _ X2' HDI7 HRG7 F11' F10 Hav2 Hst2) as (R8 & Hms8 & HRG8 & G10 & Gnz & Hfr8).
      assert (HK8 : KEEP regs0 R8) by keep_via HK7 Hfr8.
      rewrite avail_pc_eq in Hms8.
      pose proof (msteps_trans _ _ _ _ Hms2 (msteps_trans _ _ _ _ Hms3 (msteps_trans _ _ _ _ Hms4 (msteps_trans _ _ _ _ Hms5
                   (msteps_trans _ _ _ _ Hms6 (msteps_trans _ _ _ _ Hms7 Hms8)))))) as Hms.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm X2')) 0) as [Hz|Hnz].
      * pose proof (reach_x30 regs0 R8 M1 _ X2' HDI7 HRG8 HK8) as H.
        replace FRONT with (set_last_flush X2' (-1), Z_OK)
          by (unfold FRONT, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; fold X2';
              rewrite (proj2 (Z.eqb_eq _ _) Hz); cbn [negb andb]; reflexivity).
        reach_step Hms.
      * destruct (Gnz Hnz) as (D13 & D11). rewrite Est2 in D13.
        assert (EX3 : X2' = X3 ds flush)
          by (unfold X3, X2; rewrite (proj2 (Z.eqb_neq _ _) Hq0); cbv beta iota; rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; reflexivity).
        assert (HG3 : G3 ds flush) by (intros _; rewrite <- EX3; exact Hnz).
        (* finding 4: a2 = pending - len, 0 since the flush left room *)
        pose proof (reach_dispatch regs0 R8 M1 _ X2' HS0 HG3 HDI7 EX3 HRG8 HK8 D13 G10 D11
                      ltac:(intros _; rewrite (Hfr8 12%bv eq_refl), F12; f_equal;
                            pose proof (DeflSlow6_6p.fp_len_eq X1' ltac:(lia) ltac:(lia)) as (Efl0 & _ & _); rewrite EL in Efl0;
                            revert Efl0; subst X2'; rewrite fp_tail_avail in Hnz;
                            destruct (Z.ltb_spec (cs_avail_out (ds_strm X1')) (ds_pending X1')); cbv beta iota; lia) HR1) as H.
        replace FRONT with AFTER3
          by (unfold FRONT, X2, rank_err; rewrite (proj2 (Z.eqb_neq _ _) Hq0); rewrite DeflM.flush_pending_eq; cbv zeta; fold X1';
              rewrite (proj2 (Z.eqb_neq _ _) Efl); cbv beta iota; rewrite EL; fold X2';
              rewrite (proj2 (Z.eqb_neq _ _) Hnz); cbn [negb andb]; reflexivity).
        reach_step Hms.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma DI_fin : forall m1 m X, DI m1 m X -> agree_out [(sp - 64, 64)] mem m1 ->
  ZR6p m S p zp X /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6p m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof using .
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DEFL_K6p. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6p.GDo, ZRFo, DEFL_K6p, DEFL_FR6p, ds6p_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6p, ds6p_windowA, ds6p_prevA, ds6p_headA, ds6p_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq' : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof using . intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq' r k z H eq_refl); clear H end.

Lemma reg_frame_fin : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22]%bv = false -> getr R4 r = getr R3 r) ->
  KEEP regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof using .
  intros R4 R3 regs H2 Hrest Hfr (K3 & K4 & K23 & K24 & K25 & K26 & K27) r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  destruct (bv_eqb r 10) eqn:E10.
  { exfalso. assert (Er : r = 10%bv) by (apply bv_eq; unfold bv_eqb in E10; apply Z.eqb_eq in E10; exact E10). subst r. discriminate Hr. }
  assert (E3 : reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2, E10. apply Bool.orb_false_elim in E1 as [E1a E1b]. rewrite E1a. cbn [orb]. exact E1b. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  destruct (bv_eqb r 23) eqn:E23.
  { assert (Er : r = 23%bv) by (apply bv_eq; unfold bv_eqb in E23; apply Z.eqb_eq in E23; exact E23). subst r. exact K23. }
  destruct (bv_eqb r 24) eqn:E24.
  { assert (Er : r = 24%bv) by (apply bv_eq; unfold bv_eqb in E24; apply Z.eqb_eq in E24; exact E24). subst r. exact K24. }
  destruct (bv_eqb r 25) eqn:E25.
  { assert (Er : r = 25%bv) by (apply bv_eq; unfold bv_eqb in E25; apply Z.eqb_eq in E25; exact E25). subst r. exact K25. }
  destruct (bv_eqb r 26) eqn:E26.
  { assert (Er : r = 26%bv) by (apply bv_eq; unfold bv_eqb in E26; apply Z.eqb_eq in E26; exact E26). subst r. exact K26. }
  destruct (bv_eqb r 27) eqn:E27.
  { assert (Er : r = 27%bv) by (apply bv_eq; unfold bv_eqb in E27; apply Z.eqb_eq in E27; exact E27). subst r. exact K27. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem deflate_run : forall regs,
  dsafe6phm SSAFE ds flush -> (rank_err ds flush = true -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error) ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_core ds flush))
    /\ getr R 10 = zw (snd (deflate_core ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
    /\ rod6p m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core ds flush))
    /\ getr R 1 = ra.
Proof using AFA AHU ARL ASL AST HWF MEMCPY MEMSET TALIGN TFBITS TSB.
  intros regs HSU HMSG' P10 P11 P2 P1. pose proof HSU as [HS Hlf].
  rewrite (core_liveh SSAFE ds flush HS), live_core_front.
  pose proof HS as (Hlive & _). pose proof Hlive as (_ & Hstat & _).
  assert (PRO : exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Defl6p_E8M.FXG.Walk.FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M).
  { destruct Hstat as [Hst|E57];
      [exact (pro_a _ _ _ _ _ _ _ _ _ HF regs Hst P10 P11 P2 P1) | exact (Defl6w_4p.pro_a57p _ _ _ _ _ _ _ _ _ HF regs E57 P10 P11 P2 P1)]. }
  destruct PRO as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold KEEP; repeat split; apply Hfr1; reflexivity).
  destruct (reach_front regs R1 M1 HSU HMSG' HDI1 HR1 A8 A2 A10 A11 A13 HK1) as (R' & M' & Hms & HDI' & HK' & B12 & B2).
  revert HDI' B12. generalize FRONT. intros [X code] HDI' B12. cbn [fst snd] in HDI', B12 |- *.
  destruct (epi_blk _ _ _ _ _ _ _ _ _ HF R' regs M1 M' X HDI' (FRM_keep _ _ _ _ _ _ _ _ _ HF M1 M' X regs HDI' HFRM) P1 B2)
    as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
  destruct (DI_fin M1 M' X HDI' Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
  exists R9, M'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms | exact Hms9]|].
  split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
  split; [apply (reg_frame_fin R9 R' regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK']|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
  split; [exact Hk | rewrite Hrest by reflexivity; exact P1].
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* deflate() at every level / strategy and every flush 0..5 on the plain image: one lz contract per block function
   (lz_arm6p), dispatched the way run_compress_func and the binary do; strat_safe asks each block function's SAFE of
   the state it starts from; dsafe6ph excludes the RANK test's Z_BUF_ERROR return. *)
Theorem deflate_run6p_okh :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6p -> tr_flush_bits_run6p ->
    lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS ->
    lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS ->
    lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS ->
    lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS ->
    lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS ->
    rom_local6p ROM -> memset_run6p -> tr_stored_block_run6p -> tr_align_run6p ->
    deflate_run6p ROM (fun ds f => DWF ds /\ dsafe6ph (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6p.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
  destruct (deflate_run ROM mem S p zp ds flush ra sp
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs
              (conj (proj1 HSAFE) (proj1 (proj2 HSAFE)))
              ltac:(intros E; rewrite (proj2 (proj2 HSAFE)) in E; discriminate E) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6P_DEFLATE. replace (zw AddrP.f_deflate) with ((waddr! AddrP.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

(* deflate_run6p with one more premise on the stream's message pointers: index MSG_ERR(Z_BUF_ERROR) = 7 is
   z_errmsg[7] ("buffer error"), the pointer deflate's ERR_RETURN(strm, Z_BUF_ERROR) stores (D6U's deflate_run6um) *)
Definition deflate_run6pm (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
    ZRH6p DEFL_K6p mem S sp p zp ds -> rom_clear mem AddrP.img_lo AddrP.a___init_ssp_1 -> DPTRS S p zp ->
    0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6p mem S p zp ds -> ROM mem -> SAFE ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPImg.psegs (mkst regs (zw A6P_DEFLATE) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ ZR6p m' S p zp (fst (deflate_core ds flush))
      /\ getr R 10 = zw (snd (deflate_core ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core ds flush))))))) mem m'
      /\ rod6p m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core ds flush))
      /\ getr R 1 = ra.

(* the whole of E8a / E8b on the plain image: every flush 0..5, with or without input, including the RANK test's
   Z_BUF_ERROR return *)
Theorem deflate_run6p_okhm :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6p -> tr_flush_bits_run6p ->
    lz_arm6p ROM AddrP.f_deflate_stored deflate_stored STS ->
    lz_arm6p ROM AddrP.f_deflate_fast deflate_fast FAS ->
    lz_arm6p ROM AddrP.f_deflate_slow deflate_slow SLS ->
    lz_arm6p ROM AddrP.f_deflate_huff deflate_huff HUS ->
    lz_arm6p ROM AddrP.f_deflate_rle deflate_rle RLS ->
    rom_local6p ROM -> memset_run6p -> tr_stored_block_run6p -> tr_align_run6p ->
    deflate_run6pm ROM (fun ds f => DWF ds /\ dsafe6phm (strat_safe STS FAS SLS HUS RLS) ds f).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold deflate_run6pm.
  intros mem S p zp ds flush ra sp regs HL HROMC HP HI HMSG Hret HZR HROM [HWF HSAFE] P10 P11 P2 P1.
  assert (Hfl : 0 <= flush <= 5) by (destruct HSAFE as [((Hf & _) & _) _]; lia).
  assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
  destruct (deflate_run ROM mem S p zp ds flush ra sp
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL MEMSET TSB TALIGN regs HSAFE (fun _ => HMSG) P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6P_DEFLATE. replace (zw AddrP.f_deflate) with ((waddr! AddrP.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.
End FXG.
