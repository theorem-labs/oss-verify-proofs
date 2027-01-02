                                                  
(* [comment removed for export] *)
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
  FillWin6uA DeflBlkApi6u DeflKit6u FlushPend6u DeflSlow6u_8 DeflSlow6u_9 Defl6uApi Defl6u_1 Defl6u_2 Defl6u_3.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6u_4b () := KReplay.lz_vm "#$lBC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6U9DeflKit6u2DI!suj6uApi8DEFL_K6u!s{o9!s{$FR6uC8!s|Z5Hoare6ret_okC!wlk9SendModel4BINVC56Stdlib6ZArith6BinInt1Z3mulC!y1x>ds_lit_bufsize!|`>Z02!tn<2le!tmy:ds_pending!t/l5Trees?tr_stored_blockK!}RC2I!v:?0!vX@1!~X25Logic2eq00!zP\8PropExec4getrK!#4+C1K!tR74True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2zw!{M=sub!vH83and00!tP_7BitsLib2BR!#3`d6Segs6u8s6u_segs!#6NoFd!supRZ!}Py9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_siz!#6ry<ds_hash!t1$!#4g9x00I!#4gZ6CatSim6msteps!#5Xgmkst!~5l7s6u_rom!#C4;3nat!#4<`6MemRel4cell!#5d<add!sC<6of_nat!tr<4bool!tsa9!#7[$Tac6reg_in!w$e7TrApi6u9SB_CLOB6uK!u7A2!#8Bf6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#E,lTreeM!s0$tree_len!t{i9dsl_pendA!{df9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#F@&_bufC!#@m7no!uzg5cell!xWi8p!#=s%K!#5[?2!sEA1!{8l6ZIface7arr_len!s~xge!#3%h6p!#@G$!srjhea!{=aZ!#4i&z!#4iq6p!#@t$!tkg9zsl_inpu!#=^e<DeflBlkApi6u:zsl_outA!#VQkKit6u6RZmisc!syo3CST!usr5rod!unq3GDo!}4s3arr!#FIx8cs!yk&!#U4;length!tMy:cs_out_!#L5{<cs_avai!{H$!xUo<region_facts!#Ex<po!#T{<2lt!~xh6zp!#CDc!sr'5zp!#FFg!vG,5BRH_!#7F_!#E|&3BRH!#N+8or!#K4g;sub_frange!#8N\3D6S@DeflSlow6_1_free6wf_lb!#XUo8apart_ijC4!yv&9micromega;ZifyClasses;rew_iff!|r$!v\2Peano2lt!siB5mkre!#NE34Znat5Nat2Z6inj_ltK!#`R:1!sb>9is_nonneg!|7<>pow_po!sN'I!#`5<0!sj<:pow!sf9!#5A+:comparison!sp>7!sL%e!#NW<list01I!vs5:ZM!v~,!s|$!xs$!#o^=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#U-A1!sxA=!sx0C!xo<4fin!#6{_:FillWinMem5apar!#>g,5Lists7ListDef3nth!xk=pro!#hn^!#6S'!#C>%_free:zr_!#<t$sK!tGA!#lH83an!sA5!}132!}1@2!|kF8!sJF5!zgI3!{YE2!sIE!slF7!ul@!sgF5!ukF6!sJF3!#8;75False!#>2g:in!#>1'<!#=4g6u_4b3FXG4Walk4Ftsb!vNE4!#sf@;bv_unsigne!#oce:Trees!#Oc$call_frame!s~e!#cC&:SB_FRAME6u!#Zl79!x,$_i!#5[=!#yJ&1!xQf<disj!xS+!u\l9tsb_src6u!trf@!#EQ,_here!#6%_3DS68ds6!#`2`!#FH14_free7BR_self!#JAoUBT_d!w`mCA6U_TR_STORED_BLOCK!$$&=N00!}4A5bv_eq!{188eq_ind_r!w+uback!w+pin_Fd!#Hr9x!|x^3D6S=Defl6_5b!#=0$tsb0_siz!#M^r8ds!s}&!u=77f_equal!wp<tran!sa96eq_sym!$8lx5cstrm!$8dp8RZ!sC%!s{o6in_GDoK!#EQ?!#L$/2!#@GC5Psatz!#>'7!sO82!tLN1!s{K5!sOK7!{ln9!{l%!#g#^!s{;!#ii_!s{;!#kZ_!s{5;!s{$!$/$%!#;hd>cell!s<%!#`Z_!#d=@set!$-up!#f@%8arr_fill!}ee8Callee6u;memset_clob!#3ao!#xx$_i!#g:;3fst!#O2p3ZRF!t==snd!~tN3!~KK4!#Hf=3Pol!$L'>1Z!t6F3Op201!$G9a;!$G9$_even!$Nz@3Sem7reg!#wOb7MemFill6fill!#~q`!sq'5ms_bb!spg<sam!~`$side!sw_!#X$,F!sz/!#3j~!$J/&!$$~-!u9^!#y_'A!$0C,!sE%!~oe<!#B['u_8B!$0O$!v:,6u!#TlE7!#8Fe?cell!tG-!syg!ss+!#D@%!sye@!sy,weaken!#E<;in!$9j<3ltb!#W+w>!vc$2_!~/%0!#=|m@!#:w&_head_eq!#<$r<!$-P%!#<+$!|;_!#u:&Az!|;4!s}g8z!$5'&!$?9;to_na!#3]y9!#|9$!$+Ng!#[g$Rod6uAtrees_rod_clear!$%cf!$&`/;got6u!t'%!wN`!u&'E!u$2!xQ&!v3o3R!#]p95proj1!#Bkn;got!sD%!tA?2!tAprom!tA+!#F,l8IMG6U_LO!szuHI!#RdoGD_img!syo5in_GD!#@<iAcell_!#@A-".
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
Definition dfC4b : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrU.f_deflate + 0x84)); (addr! (AddrU.f_deflate + 0x110)); (addr! (AddrU.f_deflate + 0x14c)); (addr! (AddrU.f_deflate + 0x150)); (addr! (AddrU.f_deflate + 0x174)); (addr! (AddrU.f_deflate + 0x204)); (addr! (AddrU.f_deflate + 0x23c)); (addr! (AddrU.f_deflate + 0x250)); (addr! (AddrU.f_deflate + 0x260));
       (addr! (AddrU.f_deflate + 0xe2c)); (addr! (AddrU.f_deflate + 0xe3c)); (addr! (AddrU.f_deflate + 0xe44)); (addr! (AddrU.f_deflate + 0xec8)); (addr! (AddrU.f_deflate + 0xf1c)); (addr! (AddrU.f_deflate + 0xf20)); (addr! (AddrU.f_deflate + 0xf28)); (addr! (AddrU.f_deflate + 0xfec)); (addr! (AddrU.f_deflate + 0xff4)); (addr! (AddrU.f_deflate + 0x11c8)); (addr! (AddrU.f_deflate + 0x11e0)); (addr! (AddrU.f_deflate + 0x11ec)); (addr! (AddrU.f_deflate + 0x11f4));
       AddrU.f_flush_pending; AddrU.f_putShortMSB; AddrU.f_adler32; AddrU.f_deflate_slow; (addr! (AddrU.f_deflate + 0x1224)); AddrU.f__tr_stored_block; AddrU.f_memset] [].
Local Ltac run4b pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs dfC4b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bd_a : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 3 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xec8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xf64)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf3. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf3 in P18.
  run4b [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 3); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition Ftsb : franges := [(S, ds6_SIZE); (PB, PBL); (SP - 48, 48)].

Lemma call_tsb : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X None 0 0) <= PBL ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw 0 ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DI m1 m' (tr_stored_block X None 0 0)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_4b ()) [] "#3`Op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003n!sW%5TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef3f2f1O<g009Nf1O1g00:Tg00;lS1Fg00<IS1G!sf$!sB$=nS1HQ!u@%IO2S1Jf3O2g00>LS1Kg00>hg00@IS1Lf4g00AhS1Mg00BJS1N!sh$BhS1OQ1OO4O1Q1J!sc$CFS1P!u?%C`S1Qf8g00DgS1RQ15Q1H!vc$!w0$SO1S1Tg00EJS1Ug00EfS1V!sL$TO2dO!t[%FIS1Wp,1SO1O3Q!t%$Q1Qf9Q!sw,1!sw&XO1S1YQ1UQ!sm&Y!sm&Q1WQ1O!sg1:Q!t`02!sm$!xK&ZO1S1[O1S1\!st-\!st>;!t]1!sg$]O1S1^!sg-^!sg><!t]1!tW&_!sd-_!sd,g00GSS1`!xu$!sY$!z9$aO2S1b!s~1=!s~-3O1!sv-!s7%!s{&f9O3f9Q!z6HQ1DQ1Ef=f<f;!z+$H0S1cg00HKS1dg00IRS1e!vw-!v}+!|\5!s;+!vK$fO1!s$,S1gO1S1h!s:/O1S1i!t$71Q!sO5j!tQ:1Q1g!sR1O1S1kg00Jd!ui=O6S1l!v61Q1Jf=f<O;Q!uu$L3S1m!v^M>f=g00MBS1nf<!|]$NbS1o!s2&P@S1p!s2&Q^S1qf<O1O?Q1c!xJ$Ng00S<S1rf<O1Q1r!~4&O3!sG/T\S1s!sG%s!sG-PQ1NQ1G!s?%!~n'O3O2O2!}$$V?S1tQ1>!s%$tQ1B!s%$cg00VYS1uQ1eg00WbS1vp,2fxfB!yy$<!w44!w=5!s;/!~\$wO1S1x!wS3!w]/yQ1UO3S1zf@g00XiS1{O5Q!tI'1f>f0Q1{O5!up&!z~NAf0Q1Lf?Q1MQ1NO1Q!#4y&<!sp$Ng00Z:S1|!s1&YS1}Q1efCf2f1f0O5Q1KQ1bf3O2S1~Q1Kg00[aS20f4g00\>S21f!|n$!tB$O2S22Q!sh%6f5f4f3O5!#8N$!#8T%23!s/%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S24Q1Pg00\^S25g00]>f0g00^K!x4$__O3S26!~h,3f1O2S27Q1QfDf1O2O!t@+31r!t&$!xr&i242m'pB0124O2i251R!s3$5O2f0Q1dQ1eQ1iQ1jQ1kQ!{{7?f>!{{$Q!{vOAf@Q1nf?O1Q1o!s,%p!s,%qf?!{b0Q1r!s?%!{]6Q1s!sB%!{X7?!{X7!tvSBfAQ1nf@!tv%!s,$p!s,%qf@!tv4@!tv>@!tv;@!tv5Q!}I7Q!}D$!{t+FQ1zfDQ!|02B!|0\E!|0%C!|0;Q!|'$!{<&G!{~+!{0'!{'%!z~%!zy&24Q!zQ+!zH%H!zH/!zC/!z='!z8/!wlNDfCQ1nfB!wl%!s,$p!s,%qfB!wl4C!wl>C!wl;C!wl7!s{-D!s{>D!s{;D!s{3!xgGJQ1zfH!xg3F!xg\I!xg%G!xgHK!xgYL!xgO!vq'F!vq>G!vq;G!vq5!s]-H!s];H!s]1!wNGNQ1zfL!wN3J!wN\M!wN%K!wNHO!wNYP!wNUsfJ!vS;K!vS1g00`?S28!#9$CMfLf=!uM$g00aJS29!sY/fM!sR'fLO8!sK%b[S2:Q1e!sB%fLO4!s>%ckS2;fLO1!s5%eHS2<!sM'p!sM,fWS2=!tY+fM!wc$g00gdS2>!sz%g00hnS2?O3S2@Q1cQ2>fMg00j<S2Ap,1pO1Q1JO3S2B!#L^$kOS2C!v&$A!s}&0O1!x&$@O1S2DO3O1S2EQ!sK'fOf1O1Q!s?'F!#<}&61x!wO$6!wO%!s$'!tQ$!v61N!v6+M!v6$Q!v1%!s=$fM!ub$Q2;fM!v+$Q!v#%N!sV&!sC%!uz-N!z_%2>!sf%Q2?!s7,Q!uh0!yT$!u>-P!u>-!y_-!u60!|NGSQ1zfQ!|N3O!|N\R!|N%P!|NHT!|NYU!|NN!x+2P!x++O!x+/Q!x+$P!x++P!x+/Q!sV$P!x+5Q!ws+Q!x++S2G!s:'!x/1S2H!x23S!zJ0I!x5=!tu'R!tu$Q!tu+Q!tu/R!tu$Q!tu5R!tu+R!y{3R!y{AT!y{D!yyGWQ1zfU!yy3S!yy\V!yy%T!yyHX!yyYY!yyO!wb$T!wb$S!wb+T!wb/U!wb$T!wb5U!wQ+U!yY-J!s:'!yY3K!wh3W!yY0L!wk;!t`$U!t`/V!t`$U!t`5V!t`+V!yD3V!yDAX!yDB!yBG[Q1zfY!yB3W!yB\Z!yB%X!yBH\!yBY]!yBO;fW!wM/Y!wM$X!wM5Y!w<+Y!wM3Y!y+3M!wP3[!y+0N!wS9!tQ'Z!tQ$Y!tQ5Z!t@+Z!tQ3Z!xxA\!xx@!xvG_Q1zf]!xv3[!xv\^!xv%\!xvH`!xvYa!xvO!wA$\!wA$[!wA5]!w0+]!wA3]!wAA_!wAB!t61^!s}+^!t63^!t6A`!t6>!xOGcQ1zfa!xO3_!xO\b!xO%`!xOHd!xOYe!xOO!w+-`!vs+a!w+3a!w+Ac!w+@!sh$b!sy3b!syAd!sy<!w}GgQ1zfe!w}3c!w}\f!w}%d!w}Hh!w}Yi!w}O>fd!vo3e!voAg!vo>!sf$f!sfAh!sf:!wUGkQ1zfi!wU3g!wU\j!wU%h!wUHl!wUYm!wUQh!v\Ak!v\:fV!#]ROkfjQ1nfiO1Q1o!s,%p!s,%qfi!#]R%g00khS2OQ1efkg00m1S2P!ti'!#r9$g00n?S2Qg00n^S2R!s8$o=S2S!vU$nfjO1O2g010US2T!s:/O7!yD$!t''11mS2U!t''_Q2Q!s%$RO1O1S2VQ!sw&o!sc%Q!sr&o!sr939S2W!sr-!se+p!se1p!se-g014ES2X!sj'5VS2Y!sj%!v`&1SQ1q!sX$6!sV%6bS2Z!sV$!sH$!sD'!#UT$181S2[!sA23!sA%9KS2\!wrMlfk!sg'<g01:^S2]!sK$!vk&!u~&!uF&!sQ'5O!#G6'!#5AHpQ1zfn!|j3l!|j\o!|j%m!|jHq!|jYr!|jO!y6$mQ!{&3!z#'!y;'nfl!y;/!s5&!yz/nQ!zi0!z\-m!z\1m!s`6!zW:!s`0p!s`0X!s`&!zM7m!zM&Q!zH%n!z,+m!zH&Q2[!s<2!#85$!z>Nofn!sb'<Q!z9-m!z9%!s,$!u$$!sL'!z92!us'o!vU<n!vU1n!vU3o!vU<!s`0p!s`0X!s`&!vU7n!vU1o!v?+n!vU-!s<1!vUTpfo!sb'!vU0n!vU%!s,$!u$$!sL'5!}fQtQ1zfr!}f3p!}f\s!}f%q!}fHu!}fYv!}fTq!yK<p!yK1p!yK3r!yK<q!yK1q!yK3r!yK9q!yK1r!y5+q!yK-!s<1!yKTsfr!sb'!yK0q!yK%!s,$!u$$!sL'5!|x7s!uq<r!uq1r!uq3s!uq9r!uq1s!u[+r!uq-!s<1!uqTtfs!sb'!uq0r!uq%!s,$!u$$!sL'5!|<OxQ1zfv!|<3t!|<\w!|<%u!|<Hy!|<Yz!|<Tu!xg<t!xg1t!xg3v!xg9u!xg1v!xQ+u!xg-!s<1!xgTwfv!sb'!xg0u!xg%!s,$p!s,%!sL%5!{X0!u5$w!u59v!u51w!tw+v!u5-!s<1!u5Txfw!sb'!u50v!u5%!s,$p!s,%!sL%5!ztM|Q1zfz!zt3x!zt\{!zt%y!ztH}!ztY~!ztO!x'$y!x'9x!x'1z!wm+y!x'-!s<1!x'T{fz!sb'!x'0y!x'%!s,$p!s,%!sL%5!z8-!te${!tO+z!te-!s<1!teT|f{!sb'!te0z!te%!s,$p!s,%!sL%5!yhJp+01AQ1zf~!yk3|!yk[p+01@!yn%}!ynGp+01B!yqXp+01C!ytO!wg$}!wQ+|!wg-~!s<+}!wgV!uj%~!se'!wj0}!wj%!s,$p!s,%!sL%5!yO+[!sf$!tP+~!tPZA!sm$!sh'!tS0~!tS%!s,$p!s,%!sL%5!y=LEQ1z!w8$!y@2!tH$!yC_D!yC$!xu$!yFKF!yF\G!yFO!w^$B!w^'!u_$!waZD!vX&!sk$B!wd2!s:&Q1o!s0+p!s0+!sX+5!yC&!tGQ!tL%!sm&C!tG6C!tG+C!tG+C!tG+CO1O5!y7JI!y7&G!y76E!y7_H!y7+F!y7KJ!y7\K!y7O!wRQG!u9&!vx$E!wR$1cg01;nS2^!sG$O1Q1c!sz&!s6+Q2=g01=CS2_!t1@!t#&FO1O8!vU$!si%!zm%>!w`&!$T/&DO2S2`Q1DO!#b12!x9$!#pT@!yX1G!yX+G!yX+G!yX+G!yXNM!yX&K!yX6I!yX_L!yX+J!yXKN!yX\O!yXK!sH%f0Q!xl%I!xl2J!xl'Q!xgII!xg'K!sd%!xg-JQ!xZ=L!#v0B!t`,K!t`RJ!t`'!wA$K!t`/K!t`>M!#rT>!z:1K!z:+K!z:+K!z:+K!z:NQ!z:&O!z:6M!z:_P!z:+N!z:KR!z:\S!z:S!xK,M!xKRM!xK'O!uR$!xK/N!xK>P!#wyB!tNKN!tN'P!tS$!tN/O!tN>Q!#t]<!yq1O!yq+O!yq+O!yq+O!yqNU!yq&S!yq6Q!yq_T!yq+R!yqKV!yq\W!#5,T!x9KP!x9'R!v1$!x9/R!x9>T!#ypA!w:%!sf=U!#yp:!xw1S!xw+S!xw+S!xw+S!xwNY!xw&W!xw6U!xw_X!xw+V!xwKZ!xw\[!xwU!wQ$U!wQ>X!wQIV!wQ+V!wQ+V!wQ+VO1O5f0!sZ2W!sZ+W!sZ+W!sZ+W!x,%!$Sd&!#rR&!tb$O1O2Q1FQ1_!$Tp,2S2a!wj&!sX/o!sX-!$UD6!#__&!sM-s!sM2g01>SS2bg01?gS2c!tp&XO!v9$!s5$!sW&1S2d!t'00Q21g01AFS2eQ1Ng01AfS2f!sh/O2O1S2gg01CGS2h!sA/S2iO2!sk%Q!sf$Q!sa%!t<'O2S2jO1S2kQ!s_%!tU,lO2S2m!tZ&KQ1OQ!sr$1KQ2kQ2g!y-%O!#]vJp+01^!|2&\!|26Z!|2_]!|2+[!|2K_!|2\`!#JdM!z85Z!#es$!y~<[!y~I[!y~9Q2bQ!yt+[!yt%!ye5!xx0!sO'!y[%nQ!yV+!s<$S2oO2Q!xu2o!xu,n!xu1!uH7\!uHI\!uHF\!uHK\!uH,p!uH,!s<$S2q!uH5q!uH,p!{=Tb!{=&`!{=6^!{=_a!{=+_!{=Kc!{=\d!{=[!xS$^!xSI_!xSF_!xSK_!xS,r!xS,!s<$S2s!xS5s!xS,r!zs>!tw$`!twF`!twK`!tw,t!tw,!s<$S2u!tw5u!tw,t!zJRf!zJ&d!zJ6b!zJ_e!zJ+c!zJKg!zJ\h!zJ[!x&$b!x&Fc!x&Kc!x&,v!x&,!s<$S2w!x&5w!x&,v!yy2!tN/d!tNKd!tN,x!tN,!s<$S2y!tN5y!tN,x!yPPj!yP&h!yP6f!yP_i!yP+g!yPKk!yP\l!yPQ!wY/f!wYKg!wY,z!wY,!s<$S2{!wY5{!wY,z!#3z3!t/7h!t/,|!t/,!s<$S2}!t/5}!t/,|!x`Nn!x`&l!x`6j!x`_m!x`+k!x`Ko!x`[20!#32T!w:7j!w:'!w7,!s9&!w43!sE'k!sE&!w@&!sx4!sF&!s&$2!sf6l!sfBl!sf,!x?I22!x?%20!x?6n!x?^21!x?+o!x?J23!x?\4!x?O!vq1n!vqBo!vq,g01Dj!u{C5flushp,2ra!v0/,2HH!un&!xD%D!sD$!tG$!s0$g01FCS2~Q1_!%Az&!s%/!%AE$30O1S31!s2%2O1S33O2S34O2S35O2S36!t0-Op,1SO2S37!uS$0p,1S!%>O<!s+%XO1S38O1S39!un$!s$-S3:O2S3;Q34O2O2S3!uD&g01F`S3=!vt$!$F{%!vn&0!$G4+2aO2S3>!sc+?!tw/!$<s'!s^,U!s^0@!s^+A!s^1W!s^3!$4N'!#TV$!#=g'2S3BO2S3C!sp+D!sp1A!sp3!$S,,2S3E!s^+F!s^1Y!s^3!s7&!w03!x%%GO1S3H!vo'IO2S3J!t$+K!t$/g01G<S3L!yr$!t--!s8+Q2mO2S3M!se+N!sb/HHS3O!sb,3=!sb$!s8'!#A2%2dO2S3PO2S3Q!sm+RO2S3!yN$TO2S3UO2S3VO2S3WO2S3XO2S3Y!#4K$36Q3Y!#3nI7!#3n%5!#3n423!#3n^6!#3n&24!#3nJ8!#3n[9!#3nM!v<&cQ3<Q3X!vEJ;!vE&9!vE67!vE_:!vE+8!vEK<!vE\=!vEO!v<%cQ3?Q3W!vEJ?!vE&=!vE6;!vE_>!vE+<!vEK@!vE\A!vEO!v<%cQ3AQ3V!vEJC!vE&A!vE6?!vE_B!vE+@!vEKD!vE\E!vEO!v<%cQ3DQ3U!vEJG!vE&E!vE6C!vE_F!vE+D!vEKH!vE\I!vEO!v<%cQ3FQ3T!vEJK!vE&I!vE6G!vE_J!vE+H!vEKL!vE\M!vEO!v<%cQ3KQ3S!vEJO!vE&M!vE6K!vE_N!vE+L!vEKP!vE\Q!vEO!v<%cQ3NQ3R!vEJS!vE&Q!vE6O!vE_R!vE+P!vEKT!vE\!%;BN!v<$g01IS!#Jb_g01JeS3ZQ1l!sb'Q1J!$EP$1cQ!#Id/2?O2S3[!#Cb'\!~R&1cg01KmS3]Q1KQ3[!#F}13E!#JY&^O2S3_!sV%LGS3`Q1l!#Ji-xO1S3aO2S3b!s6$8O1S3c!w~%!sS4!#K>11Q12Q!#K-&S3dO1S3e!#K4+fO2S3gQ1_!st@1Q!sZ/hO2S3iQ1IO3!sW'!$uD-!wa%S3jO2S3kO2S3l!zlJX!zl&V!zl6T!zl_W!zl+U!zlKY!zl\Z!zlO\Q3l!yE&3k!vEJ\!vE&Z!vE6X!vE_[!vE+Y!vEK]!vE\^!#8qQk!vE$_Q3j!vEJ`!vE&^!vE6\!vE__!vE+]!vEKa!vE\b!vEO_Q3jg01MV!u,&3HWF!#]y+!%qQ&!%S>'2Q3=!s5,Q!#Xe+9O1S3mO2S3nO2S3oO2g01NkS3p!#6S]Q2R!$wM&g01P@S3qg01PkS3r!sA-!tc&O!%s?+S3sg01QCS3t!vu&3rQ21Q3=g01QhS3uQ2R!#T>$RJS3v!w?$OO2S3w!$xe'!ur'!sD&!t%,xO<g01RdS3y!#]&12!#tt%S3zO1S3{!#W1&1Q3z!s>%|Q3yQ2jO1S3}!sD'kO2S3~g01SIS40Q1_Q33O2S41!uL'_O2S42!sU&33!ue+3!x9$1000S4!x\&S44!sN&!s\%5g01T1S46g01TMS47!t,%f1O3pB0000i272Ha!y#$7S48Q45Q46!t9'!t-+!y[$7S49Q!to&mO2S4:Q!td,m!td,n!td,;!s/'<!t#&!tO&m!tO,!tI'=!tI1n!tI3>f1Q3vg01U1g01UW!uZ'O2Q42eS4?O1S4@Q4;f4Q!s3%AQ43g01V8S4Bg01VXS4C!y^$WDS4DQ!s3'dS4E!}G$g01XBS4F!s3+`S4Gg01YDS4H!s;'YoS4Ig01ZNS4JQ4Jg01ZnS4Kg01[NS4L!$1L$\9S4M!yk+4!s9$\S4OQ!s<&!yc+4PO4g01]CS4QO7g01]cQ!t;&Q4KO2S4Rg01^Ef0f2Q3vQ25g01_7S4SO2Q1P!s6&Wf0f!v#$SO3dg01`C!tJ%f1O3O4S4Ti284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q3sf0i2;7__arith!s<$;i2<7__sat17!s7$<i2=!s7&5!s7$=i2>!s7&4!s7$>!s='?!s=&6!s7$?!se'@5cstr0!s5$@i2A4cstr!s4$AO4Q3q!}l$!%'+&Q!s%7VO1S4UO1S4!s0$WO1S4XO1S4YO1S4ZO1S4[!zX&!#4y&!#fA$7O1S4\O1S4]O2S4^Q!#303Q3u!~j5xQ4[Q4]!~s&!sb%_O<Q3{Q3|Q3}Q3~Q41Q44Q48Q49Q4:Q4<Q4=Q4>Q!z\$Q!zU$Q4B!z>$Q!zF&Q!zA&Q!z<&Q4G!xu,IQ!z$$Q4KQ!yv$Q4PQ!ya+!tQ%`O4Q4QO7Q4RQ4T!xT%!xH%!x?&4^f!w,%;!wB%!w_%!wk/!w`/!wW%!wO'O@g01`bS4ag01aoS4bg01bKS4!#:T$NO2S4dQ2Rg01bkQ1D!#82$2sp!#870O6S4eg01dDS4f!s`%!#;I&S4gO4S4hQ4bQ4d!w<+4eQ!s?%iO2Q!#9>c4W!yh'RQ4W!#9&/4O1S4jO2S4k!xv:RQ1OQ3wQ4WQ4j!xl'!sX$lO<Q!#8W4!$+T%S4mO1S4n!#8W+4m!s>%o!yC~!yC1N!yC-!u$$p!yCDk!yC]!w&&4WQ4[O2S4qQ3=Q4j!zf&r!v}9!vt%4l!|k&4_O<S4sQ4nQ!vF~!vF3p!vF$!|XEr!v;US4t!v>'O@Q4aQ!{Q+4W!{L,u!{Le!|G'W!#6;1!{V+!#4v%!xw%v!#5KL!wg&!{R8a!{R'wO1S4x!{R-w!s>%y!#5o~!#5o5!{GEv!{Ga4qQ4rQ4sQ4xQ4yQ!xL4iQ4uO2g01ddS4zQ!#w7$!#tN$!#U/%;!#U/-3^O2S4{!#SS$g01e?S4|!y4$!#5~%p,1SQ3:O4Q!s>1!#SK/!sC41`Q1b!#T@,[O1S4}O1O1S4~O2S50Q4~O4!w9$dO1S51O3S52O3S53O3S54Q3bQ3cO3S55!#U?%54Q!#UP%S56!s:-!#U0$S57!s7&!%__058O2S59O2S5:O2S5;O2S5<O2!yb6b!yb&5=O1S5>!yb,5=!s>%?!ybN1N!ye3g01e_S5@Q1Nf!su$AQ!#Cv+f=S5B!yt7g01faS5C!z89!#6{@g01gES5Dg01glS5E!w_$3O2S5F!zd&S5G!sk@g01hOS5HQ1NQ5F!#7p%3!vg$!w:$JQ!t+$i2S5K!tB$!#E9$_O2S5LQ10Q32O!xH$M!t?&O7S5NQ1MQ4JO1Q5NO8!|7;i2B4__x1pB012B!s}$!#zg%f0O2S5O!#]h$f0!t^&P!#]f%!sM,!w'$Q!sM&1!sM&R!sM&!#IW,Bf0p,1SfcO2!}OYQ4zQ3FQ5<Q5>Q!y<S!y?8iUS5S!w;$!yE$2O2S5Tf!#4@'O4S5U!#4E'!yO9Q!yJ:!x`BQ!x['g01j3S5V!s4$!yQ%!&Gg%2S5W!xX'IO2S5XO3S5YO3S5ZQ5DQ!x[0[!x[,[!x[=!xS%i2C4__x!#Uy$!#Je$!xd$!xZ-1Ff1!tD$O2S5\!xa-!xW-1Ff2!sJ+]!x^6!s+$Cf0!#VJ-!#3;%fSO3!xs]4{Q5;!xsH!uR&!xj4Q!xe&Tf1!xj&!}f$^O4S5_!x`Bg01jVS5`!#31T!}~$Q5W!#:Z'!y7FWQ!y201!y2+aQ5XO3O3!sy$F!xy-b!xy,b!xyC!xq%i2D4__x3!s4$D!vS,!#:g$5Pf!#hi%5]f0!xw$!s?&Rf2!$/A&f2Q1Ff3!zh&cO2S5!$Po$!y$6!s+$D!y-8p,1Sf7O4!y2-!#PX'E!#Po%!u=%Ei2F!s7&!uH%F!y<355Q5:Q!#5#'3bf0O2Q3=f0Q20!#;>%!$B|$!#:B4!$HT%S5eO1S5f!#:B,e!s>%g!#4+Lp-0!zC;!#3cZ!#3`G!#9=&aO2O3S5h!z:OWQ4O!so'h!so'!xD$iO3!z&+!z#,`!u4mF!tvUJ!t`+g01k:S5j!sZ7f4O6S5kO7S5l!{~KG4__p!#;b$G!x6,!yg%!#;[$aO2S5m!|0$3=f1Q20Q5m!yq-]!sT%f1!|:$3=f2Q5RO2O2!#3x$n!|,:Gf0!sb+!#64+:!si%:Q3E!#6u$o!sK,50!sE,20Q!#D$$2S5pO2O2g01k^S5qO2S5rO2f:!|w$9O4S5s!|z-!#7-Mg01l;S5tQ54!#>@$uei2H2Hx!vK$H!s+$6Q55e!}A$6Q59!}A-g!}A1g!#`t%O2Q5fQ!|j~!|jtf!|j%v!|j[vQ5L!|_8!z`J!zX?fO2S5w!zX1w!w0-!z9<Q!y&[Q5ue!xm16!xm%7Q58!xm-i!xm1i!#?+%!xm~!xmzh!xm%x!xm[x!#=Z$!xmxhO2S5y!xm1y!w0-!xm~!xm+7e!td-!#4s&!xj+!#4s$!xbV!ug-!#C`;!s+%^!#IC-f3Q5TO4!y/xa!xq0S5z!xtNa!#Ci07O2S5{!#Cd%!#C^,|!#<]C!#;=85O6S5}!s[<|!s^;6O6S5~O7O7!zKND!zQ%i2I4__p!#K%$I!wy3!#;X&0O2S60!x{%5]O2O2S61Q3]f4!#;~+2f1O2S6!{'&5d!sL%3f5O!#E2=!{/%!s+$If0Q5r!ss%p,1S!#<2,;!sr%4!#Kf6:f9O6!{mk8eO4!s$,Q3Zg01mIS65p!$2b-S66eQ66Q4z!|@&4~Q1b!#H/$1b!#NB,!#Yv$!#=w$3S6!%`8$>p+02d!s<,8Q!#\x-50!sn'p,1S!un%9!sE'E!sE-!#]J,O2S6:O2S6;O2S6!#Zj8!$jL%S6=O1S6!#Zj,6!#Zj$6!#Zj`Q!#Z[+!}do!#wH+!$5+1!$Y-/S6@O2S6A!#Mw/!#F;GM!#7x5!tu\4~O2S6B!#[H$ncS6CQ!#9z-1aO2S6DO3S6E!trH6E!tr2!~<C!}h+Q6@f!y?%f0!#[L04~Q1`f1!t[&F!yc%6F!#[J92spfh!#[K^67Q6<!te,50!#9J+!#Fm$!zh6e!zh'GO1S6H!zh-G!s>%I!#9yR!#?c=!#9s$Af2!#Vf+2!#\C,6J!#9|x!y1%!y7&!#9C$4O2Q6DO3Q6BO3S6K!#@8Y6K!sg$!#:++6L!#:+Ck!s@<!#:';6LQ!#9h%!#9jNG!#9\$i2J4__p!#Wl$J!wj3!yA%1`Q6F!|a&M!#E\/6M!s=&N!yW%]f3!#:$0Q1`Q1`f2!{K&O!sU&P!#B@/6P!s=&QO2O2!#:C$!#:E;!#:?%!s+$Jf0Q5qQ5oQ64!|0%!#9xn67e!|F$8Q6;Q1=!|F+g01oFS6RQ1<!#<{$S!uB$Q6S!|W&p+01Af1Q6HQ!|/O!{~;U!{\~E!{I&T!{I[T!{I3U!#7d_!#7N'6AO3S6V!#DO06W!thNV!sj$!#7WK!|%%S6X!{a31`f0!z}$!zc&Y!zz1Y!s=&Z!#>:$[!s_+f1Q!#;R$\f!s@$]!#Wn$20Q6\!s@&^!{N9S6_f0Q!yw%:!'#3%f9!#fzZ!$?|%!{<+8!{<%9Q6:Q6>Q6!#g4H!zTV!#fjVH!xs-W!xs&`!s-$!#?7NJQ5DQ6`!#?75!#hN[!#8t/WQ!#>z$a!{c/!{?Ba!#hA1!zNI!wD&!#EJ$6^!#?0%Q5PQ6\O!#g{-Q6P!#?#%O!#gh:!#?+%!#IF%!yd/!yL/E!s+$!#g>0!y=M!y@7_!y@~!y@%a!y@&b!y@TZ!xJ$b!y@jZ!y@4a!y@&c!y@Nc!y@X!s+$!#nE320!#<m$!#3v$d!s-$!y[+\Q6d!y[/]!#5E%3!#=D%e!#51%f!yp&e!#nZB!$0F%!#P#49!#n[6!z,;!#OY&g0200Q65p+02!&Rr%!$%t+Q1bg021HO7S6geQ6g!%Rl&!$;B&3O1g022]Q1tQ!#7x+PQ1?!w?%!$P;%g023<Q1Nf0O2!$Q7%!sk'!$}c,!sD,5OQ!#[v,1OO2!%K?-2f!#G=$h!#I[$2O!$Q%%g!&Fc<6h!&FW'!sg+!&2f$!u%%!#UA&!#y4$O!#AR$!#9[&O!sb0hO1f1O3S6i!#?w%!'A,-;!#N`%!x/+i2K1j!x$$K!su-!%$],!u]&!u1,!uM$34O2g023^S6jQ65!sD0!$Rl%!s$,i2L3off!zZ$L!$Ru$wO1O2i2M3Hnz!s>$Mg024n!xV&ep,1p!#TC$!$T|07S6keQ6kp,3TSB!sT&f!s'%!#Uf+!si%!yF$+02hQ1b!sm1Q1Op,6MEMCPYf2g026Bp,1Sg027VS6lQ53!$`L71Q3d!#RA-mO2S6nQ1I!#CiV!#T\=!#3d@!#S,$H!s2&!#R#$6mO2O3S6o!#3a'!#QKCK!yc%0!sb$S6p!x~$!$,?'O1!}_-!#GdN!#[o$Q6nO2e!v5~!v55!#8W$oQ5X!#8I%J!v&NQ20Q6pQ1IO2Q5P!v%l!s}$n!s}%!yg&6lO2O2eO7Q3`Q65!sE&3!zl$bg028`Q1!'/W/Q65!$@;0!{F&f!{K+VO=p+02ap+02`!w:T!$>OB!$7=XQ5DQ4N!#I#'q!sVHP!#<n+!$?@:!#4P'1OO2S6r!s4'!$UG&O2!$?`Z!vW=0!$_i&:O1S6sO2!$Z5+!s4$!%7h%~Q1_!s7$S6tO2S6u!$Z:%6v!s/%!$Z@/6s!$Z@2!$Z=/6t!$Z=0!x+96vf7!$Z&$6w!x9^!wdF4OQ!$;C$!$;8$1:O1!#q1-!wt>6rQ6u!w\2F!wbL!#>U5f1f0g02:6!$sR_p+02_p+02^p+02]p+02\p+02[p+02ZOP!$iFIjQ1Wg02;HS6xO1!#9c%!$iP3!%O81!'Ls0!#:a$h!~<-!$iA'!%O%4;!$h_8!%NG9!yo$!$h],!uKJkQ1WQ!uF'i!uF6g!uFEi!uF7h!uFKm!uFG!uDJl!$n1%j!u?6h!$n1^k!uN+iQ!$n1Im!$n1[n!$n1M!v0Cm!xN/k!v56i!xNEk!xN7j!xNKo!xNA!u5An!u5/!%SU12!tU$!u5El!u57k!u5B1Qf4!$<|$Qp+030!u;?!z[I30!z[&n!wL6l!z[_o!uL+!&lV3S6y!z^:31!z^[3!#y`%z!zaK!v,<!xI,!v224!v26!xI7n!xI16y!x456!x4$!t{7!td81!td/o!td1!tA$mf1!tdCo!td/1!wa&n!z/E7!z/-3!z/7!z#J4!z#%32!z#530!z#^33!z#'31!z#5{!z#;5!z#\!x&$S6|!z#K!v#33!x;-31!v+17!|H%3!x;B32!x;/4Q6{!w~5:!yy%!tu4!sz<3!sz/5!vq&2!y7E;!y7-7!y75!y5J8!y5&6!y564!y5_7!y5+5!#;kI39!y2\!w;$S6}!y2K!wN7!$,,-f7!u2&4!wNE>!x_%!tJ2g02<fS6~Q16!'U#$6f1O1!un$PQ16f2O1!ub$!'XU&6Rf3f2O2!s/%!x<$S70!sx%!sI,2!t:%Rf2!#]#&!ss$3O1!sA$!tP&S71Q7!s\%6f4O1!t$$!sB&g02=!%Jv&3f0n20010!s#$12!s-%0i2N2b!vM%Ni2O2b!$HX$Oi2P1n!s1$PQ!uO47!wf%N!s+$O!s+$Pf0Q1<Q1zQ1WQ1yO1S72!%'z&yO2!uL+!sK%!uN$Q1<Q72O2O3dO4i2Q1HpB212Q!w4'!sR%y!'z/&<!so$dO3Q72O3g02=hS73Q1=Q72!sV$!{T3;f0!z#$!{S1?!zn%;!{S&i2R1b!u^$Rf6Q1zf0O6!sq5:!|G&8!sr1>!|[$f:!sr&g02>F!z'0!#U-;39f;!sw&L!s-&!#6T174p+02if3Q1NQ!$Iz$0O2S75!#|\'p,!&EV$!#tL$!$6i%76!sS$!'r%$77Q5tQ1lf2!{p%!s\+!$M>'!s\'8g02?\S79!~I=f3!$+a43<!$+a%7:O1!#b3&1Q7:O!tf$!$?VW!$+X>!$?A\!$>lRI!#{,-7;Q!$'P[7;Q5}!$'4XS7<!$&~2!$=a'RO!$&a,!s@$!#zD'f2!$gG$7=O2O2f!$aj9!s+$!$&=%S7>!$Rj/!#i~&<!y=%<Q3>!y=%?!sK-U!sK4@!sK%@!sK-W!sK4C!sK%A!$T%5!sK,!$T%$7B!sK-Y!sK4J!sK%C!sH&!%fw'f<O2S7D!sL&MO!#hr/!sS&!&Z7&6@O2S7E!sY%F!sY$!s?$!vR$,1Sf<f9O5!#W{,!#\YN!u3,`f3O2S7GQ3=f3!t/+!~$1!%9G$f3!}J+H!wX6!sK,!wX&I!wX6!sK,!wX&J!wX6!sK,!wX&K!wX6!sK,!wX&L!wX6!sK,!wX&M!wX4!ut$N!sL&!wX2O2O2eO8!{Y$Hf0O1!#4o%!sq$OQ3]Q7L!s9$!$Zm$7P!#5&%4!#5&+!u#,4!tZ%4!u#+QQ!#5&?5!#5&5>!#5&&R!#5&/R!#5&V!s%/!}|'!$Mf@!#`\%f!s<+^f3!$:v,7S!$M{$!$N@-T!sH/!s2/O!$NGxE!tv$\O2S7!$2hZ7T!$NO0SO2!$NL37U!#6tC!$N1<~!$O$Q7O6S7V!s[R8O6S7W!s[R9O6S7X!#8};U!s^;:O6S7Y!$=P%!$=VRD!#9N-!s+$Ji2S4__p4!s4$Si2T4__p5!s4$Ti2U4__p6!s4$US7Z!{4?!$P^+f5Q3]f6Q3]f7Q3]f8Q3]Q63f9!~J/!#:%9!$P_/!s+$J!s+$S!s+$T!s+$US7[!#:G/!#41&>!~U%>!#41'\!#413>O2S7]!sL&!#41%!#5j2!sm,!#5j%^!#6Y2!sH,!#6Y%_!#7H2!sH,!#7H%`!#82,!sC,!#82%a!se&7E!to%b!sE$!#8p+!$&<5>f9O:!#:0e5O2S7cQ3=f5!#:095!t|%5!t|+d!#:05!sK,!uf&e!#:05!sK,!vU&f!#:05!sK,!wD&g!#:05!sK,!#8/%h!x}6!sK,!x}&i!x}4!ut$j!sL&!#:0G2f4O2S7k!t>,50!t8,!$CR$S7l!sR$!t-&m!#:I%6!#:I,50f6!s[%6!s[+n!#:C@7!#:C5@!#:C&o!#:C/o!#:CSQ1!$=HY6!#7ED!#t79!$BvH!$5%+Q5k!#GeQ!uM+6[!wu&!$B/%f!#y3$3!#G8<!#3f,!{k$@!ws%@!{k+p!{k6!sK,!{k&q!{k6!sK,!{k&r!{k6!sK,!{k&s!{k6!sK,!{k&t!{k6!sK,!{k&u!{k4@O2S7v!sL&!{k4f@!$Dz&4!#3ue7O2S7wQ3=f7!#3u97!u#%7!w0+x!w06!sK,!w0&y!w06!sK,!w0&z!w06!sK,!w0&{!w06!sK,!w0&|!w06!sK,!w0&}!w04!ut$~!sL&!#3uG1f6O2S8!$Qi$tQ1lf8O2f0n!#Z`&!$#6$Qf0O1n21!s<'2110!#['%!sF/01!sF11!sFL!s+$6!}M$tQ65f0O2S81!t`&1!|U06eO!&94$!+I5D;Q74O;Q2=!#_u%9f;O!#de8!sd7<!#Y'%9!#`>6!sy':f<O!#dFJ!&/U%3!&/U53!&/U^3!&/U'3!&/UJ3!&/U[3!&/UN!w+F>!u0&;!w+?=f?O3Q!+<m1!sA%>!ss/@!ss&=!#]~382f8!v&%!+4j1@!sf+82!+4k-!s>$Q82!'>J%;Q82O!+$1,@!sY'!'zD&!t\&f@!x0%2>!sh&!'pA,@!%GP0!vt$!&p<+3?!}K$!&p<$!'l9+B!''O?!s$'!uO6A!v7,!v2$>!v253!ug/!sV$Q83!ug,3!ug/!u0$!sE,!ug'?fA!uV+A!ug3A!ugA@!ug8C!ugF!}#JD!}#&B!}#6@!}#_C!}#+A!vt5!}&<E!}&\F!}&N!xu2C!xu2!&884!xr-D!xr%4!xr,4!xr/D!xr%4!xr2BfD!xa+D!xr3D!xrAC!xr8F!xrH!u+'E!tB$!uU%!'D[3S85!uD,5!uD/E!uD%5!uD2CfE!u3+E!uD3E!uDAD!uD8G!uDD!{6JH!{6&F!{66D!{6_G!{6+E!v^56!{6;I!{6\J!{6O!xR$G!xR-!&<t4!xO+6!xO/H!xO%6!xO2FfH!x>+H!xO3H!xOAG!xO8J!xOF!tn$!u6%!'F-3S87!u-/I!u-%7!u-2GfI!tu+I!u-3I!u-AH!u-8K!u-B!zUJL!zU&J!zU6H!zU_K!zU+I!vQ58!zU;M!zU\N!zUO!x<'!&@{4!x9-L!x9%8!x92JfL!x$+L!x93L!x9AK!x98N!x9D!ta'M!#8[,J!|X:!tv'K!+VN%Q!+V6%B!t[3L!t[0F!tH5!yYJP!yY&N!yY6L!yY_O!yY+M!#GAJQ!yV\R!yVO!wS$O!wS-L!wSBNfP!y:+P!yK3P!yKAO!yK8R!'I[B!tK,O!+TF'!+T8$H!t03P!t00!+S}3!xvJT!xv&R!xv6P!xv_S!xv+Q!xvKU!xv\V!xvO!w$'QfS!x<+T!xM3T!xMAS!xM8V!'G{B!+Rp$K!st3T!st0!+R]1!x7J!&BH%3!&BH53!&BH^3!&BH'3!&BHJ3!&BH[3!&BHN2>fW!w}3X!w}AW!w}8Z!'F?@M!sl3X!sl0!+QN/!wsJ!&Cv%3!&Cv53!&Cv^3!&Cv'3!&CvJ3!&Cv[3^!wsQ[!wbA[!wb8^!wb:g02@nS89!w4G_!w4&]!w46[!w4_^!w4+!+T@3S8:!w7;`!w7\!+TIIfaQ89!v->!'Cb%3!'Cb1b!zP$!v-_!'Cb'3!'Cb3S8;!v-;!'Ce'S8<!v1K1Qfdf!$Fy+!'Cn5S8=!v:/f]Q4z!v%5]!v%&[!v%1ap+03Y!+ZX%!v%X\f]!v%&Z!}?K^!y-+1~Q!,1j'c!,1j6!vBKc!vB-_!yS9fRQ1=!$?/$Q!%9z$!#l&,!%3E%1O2S8!#{&$Q8!#{'&!$1E$Q!s>$!}~/^f2!}h+f0!sr42O2S8?!sr&?!sr&!$ZV$3f0!wu&!$2N,Q!sS%!#l02!st&3O2S8!#ox$Q8!#pF&!#w}$Q!s>$!th/`f4!th4!sw34O2S8A!sw&A!sw&p+02hf5!tm62Q!sS%!tm'5!%6p&5O2S8B!sn&B!%GB&5tQ51Q!s>$!tg/bf6!tg5!sq+6O2S8C!sq&C!%>\+2>!#y87!&'j&8DO!#y8,8D!#y8PQ6XQ!%97,@!%97k!vY+1Q!uK$5q!v%0df8!v%-!#o|H1!sF2!#o|B1!#o|C!{w$65!{w%!tm/]!#:,9S8EeQ8EQ4z!#62T^Q!#5r38<!~b0d!~bOS8FQ8=O2!tZ$!#l}D!tL$!,;yR!u/'1nQ8;O1Q1o!s-&p!s-&q!s-$!,5B0!sA&!,0S8!sC&s!sC-!s@%G!s@&!,<'2fOg02AHp+03[O1Q1PQ4cQ4dQ1NO2S8Gg02B^S8H!sd%8!sN'O3g02D5S8I!sR%Q4dQ!&GO&Q1Nf0f1i2V1pn200112V!$Rq0W1t!y8$W!&7l,rQ8:O1S8J!u;$:O1O4S8K!sG/p+03\!uS%!s0%O4S8LQ8IQ8GQ4d!s+$c!t]+f0f1!tL7!tG%S8MQ4f!sS&8K!v=$!tB$!s<-LQ1G!t8+f0O6O!#8`$NQ8J!t],O3Q!u{=0!tP=!uq0!#;$$!&^r3S8NO1S8O!v1$!s1$PO4S8Q!sb,!sB$!sb$!v,%Rg02DRS8S!v/$Q!v]3]!v]+!sV&TQ8R!v`-!v3/Q!v3$N!v32T!v3&!sf$f1O6Q!t:&!sp%!ss$!v$$!|e%S8U!sD$Uf0!tG&^O1O1i2X1!%46$X!tq6O3S8V!uZ/O3S8WQ8SQ8UQ8V!s%$W!t7&8U!t7'X!sD$Xf0!so&!t7$!t22O2S8YQ8YQ3vQ8XQ8YO2O6!sp+Q8Y!vF-8Og02E0!w+'!s>'f0O4O6!x{$!ua'Q8W!vt,!s0-!$Z=%!w6+2!s^%!y],P!sC-3!wM&1N!{/0!y]G!z;&!yf4^!yf5Z!to$Q8Z!+8:$G!s0$S8[!xR/!wW2^!uJ+^!s[&!s2+f2!uB,[!s?-3Q4z!#5]RafbQ1n!u0&!'[B3S8\O1S8]Q1oQ!s1%^Q1p!s1&_Q1q!s1&`!#6%2!s<$a!#6+<!sF$b!#6/9!sC$c!#622Q73Q2b!%=|$3_O1!s3$!ucQb!+p2$o!ue&!+tU3S8d!#8T%dO1S8e!uW$!s1$fO?!xg$!tT+o!tT`!u<&`O1f0Q8eQ!t-5p!t-j!tx&!t8&!t5/g02ELS8g!#BV%_O1Q8g!t:j!u6&!tD$O?i2Y1c!tF$Yg02F!'G2^p+03a!t%$f!xy/!wU,!vW,!uM,!#^n$LfRQ1NQ!$bH$76Q!$a|$!'yQG3bO1O8!$bM%78g02H?S8h!s`GcO1!$b@7!%oe&8iO!#Fe-iO1S8j!#FhO7<Q!$]~&!$]_$!$]@$!$\y$!$\Z$!$\;$!$\&&!'D<0!'L$23!'Os,!s$1!sj$!$\;$Q1bO!$\9l!$\/%!+8e+EO2S8k!tB$3]Q!$[x$!$[Y$!$[:$!$Zs$!$ZT$!$Z5$!$Y|&!uR08j!u93O2O2eO:!#IA,!$Z%'!$Yw$!x}Id!x}$!$ZH$7QQ!xxIeO1!$Z67!%mu&8l!xx0lO1S8m!xxQZQ!$PW&!$P8$!$P#&!x`Bn!x`3Q7^Q7_Q7`Q!$O0$!$N~%!xd&!$N|x!$Nr%Q!xf-d!s+$e!s+$f!s+$g!s+$h!s+$i!s\$!$LZ%!xf1m!xfFk!sk$lQ!$L<$!xfIf!xf$!$Le$7n!xfJgO1!#RG7!'`j%S8nO1S8o!xi-!s7$pO2S8q!$Lb~!$Lb~!$Lb/!%yU'!$LboQ6FO!$LcG!$LI$!$L&$!$Kc$!$KD$!$J}$!$J^$!$JM&!|8A40!#5r:!$Jul!$Jk%!{n/x!s+$y!s+$z!s+${!s+$|!s+$}!s\$!$HS%!{n1pO!{nD!$HX'!{hIh!{h$!$I%~!$I%E!$Hw$!u#Ia!u#$!$IH2f4!&j&i2V!&y?2V!#^$$!&x_'_O2S8r!&j&K2VQ1_!#L1&!sb$s!&j563!'+:&8tO1S8u!#3D,t!s>%v!%Rdm!%M7@PQ4OQ5L!%VoAQ8r!&rVc2V!&rV$8w!w%$_!&rV$8x!v|:!vi$8s!&rV-8yQ8uQ!v;~!v;25L!&rVH8x!&rVU8z!v>'!&m0+!&{%$V!&rV'8{O!&rVcV!&rQ,V!&rL+_!&rG$8|!wEC!&r==3!&zi&8}O1S8~!{--}!s>$90!wq~!wq7!&r=C8|!&r=i8~Q90!&r=,S91!x6%8{Q!&wUfR!#4L,R!#4G$42!'#hA!w{'!wr8!&w1&92O1S93!wr,92!s>%4!#3z~!#3z/N!#3zH42!wra8wQ8xQ8yQ93Q94Q!}#4hQ!|n$1!&K0'!%p9,Q!&K0$>O2O2Q5uQ3]Q78Q7OQ5qf0Q7HQ8oQ!#CgB!$tB2!s%/4|Q4Cg02IRS95g02J>S96Q1Ng02JgS97!x%$QQ4[!wb%8Q!sD$Q!s?%4YO2S99!s4'VO2S9:O3S9;O3g02KPS9<O2S9=!t5%Q95!se'!sn+9!sw1XO2S9>Q!tF+!'A1$S9?O3O3O3Q!sv%@!sv'@!t#4!sm%ZO2S9A!t2:WO2S9B!s:':!sC02!u:$C!s:'?g02L<!v,%L!&Or$IO2!sR'RO2S9DO3S9EO3S9FO3S9G!tw%!ty+H!tp4!te5!tZ:4UO2S9IQ!t+%JO3O3S9K!t&-L!t&'!s/>!v72[O2S9M!tY-:!sv-N!s[4IQ9G!sE+O!uAF>!uJ4IQ9F!u1%P!v70Q!st'!tD+O!xD4@!sJ4N!sJ=O!sJ=!sA5=!tC==!t^F=!s/FO!sAO!u{5N!sAO!s/G!t$P!yqG!{A+!u{8!#7?$!xa%S9R!{}'!s$~!s$:S9S!%2j7!s+0@Q1Nf4O2S9Tf7!%2p,9U!&G&+!sJ$6O2S9V!sJ1WO4S9X!&ZH/7!t3<5O2S9Y!sg1Z!sV+!%4O&7!sT&7O2S9[O4S9\!s|-!sL-^O4S9]O4O4S9^!%4?|19O2S9_Q5D!&wo+3!&K?$9`!%4OG9`!%4O+9_Q5IO3S9a!%4?+9!&xE,!u4t1!-Ny$2S9cQ5DQ!u%Wc!%6R&LQ5{O3S9dO3S9e!u7-f!u7D!&6[b!uC$3!u>$g!&6f$9h!s-&i!uN$c!uNIe!sS$h!u2-j!u2w!t6%!wI&wO2S9k!tnH!w8&kQ5YO3S9l!uQ0O7S9m!t|xa!vaU_!tc-n!tc~!vVI!vH&!tc/o!tcxi!tcU!z'/p!tc~_!tcIa!tc4q!#4,v4P!%CI/S9rQ7X!&@i,7YO8!s$%S9s!s1,t!%?cNi2Z4__x!%?Q$Zi2[4__x!%?Q$[i2\4__x!%?Q$\i2]4__x7!s4$]!#dH%B!&iW7!s%/cQ1Kf3!#;@$uQ3=f6Q20f3Q3:!#aA$!sH&5!#:K$v!#ay&f5!+:f$f!#aj'S9wQ3!&AB,4!%P0$9x!&AB$6O!'0Z&6!s`&!#}H$9x!sc%y!sc+f7!sG&4O2O2f8!s_+8Q5cO2S9zf7!sZ%{!sZ/3:!sS%S9|!sV+!sn%5!sn$!sZ&}!sZ,8!%UC$9~f:O2S:0!s=&:Q1Ff5!'2J$:1O2S:!s~$O2S:3!uX08!uX%:!u`&:5f;!tz+;Q1Ff6!sk&6O2S:7Q:!'v%$:8!sl09!sd&!s-':f:!sl+:!tp$Q:9!s_%!$9z$!'iK'!ud$:<f?O2f!-c6&:=!$;G7!s+8S:>!#j49!%E$$Z!s+$[!s+$\!s+$]!#jR$!s+$IS:?!&[]$3of!'J++!#R>'!#W2$2sp!$'h+!#rt+f7f:f<f=f>f|f}f~p+01@OB!#T6$i2^!'5R$2!&\P$^i2_!s7&!'`F$_i2`!s7&!|M%`i2a!s7&!|X%a!#TV-i2b3Hi!%ei$b!$G]+f3O2S:!#{O$QQ7k!#S{%h!#W|5i!#W|%:AO1S:B!#W|+:A!s>%C!#TRC!}59!#Gx%!#N2-;!#M[&:D!sE&!s/+!sN,M!#NQ3I!s/'?Q9DO3S:EO3S:FO!#NR':G!slFBQ!#T;0:H!tIICO3S:I!s^-J!u2'!s/=!sy6!#Q%'CQ!u6%!#Ro,:L!v,3!tkH!#Qa'C!v6&M!uV0N!sr3!t56D!wm7!s/%9Q!ul0!#N%&!s/,L!t-4N!u4I!#Ti,:P!st4!v}F!t@,!xg'!sn,!s/>!sS5!t:GL!t$F!v25!vM5!w:4!wU>!sS?!u&G!s\+G!sw7!#R@-!s$~!s$BS:Q!#R='!#Ohx9k!#MJS9l!#B8+:R!#B8B!#MPD!#KfD!#J2D!#HoD!#GTD!#F9D!#Dv,7X!#CV%:S!#Ca&!%\CSZ!#CN$!#CF$!#C>/!#C5@5f6O2S:T!#C5'5Q1Ff0!#?T%UO2S:V!#B;$wQ9yQ9{Q9}Q:3Q:8Q:;f?!#>`L!#>]XS:Wf0Q5qf=!#>TT<f>f?f@!#>P%p+01AO!#=]$!#ke$^!#>?$!#>4$!#>%4!#=z12f5O2S:XQ3]Q7n!$$W$!$\+,!%KE+!%VM%:Y!#>;5!+d$%S:ZO1S:[!#>;,Z!s>%\!#kga!#jX?:Q9?O3S:]O3S:^!#8a'_!sa@>O!#93+`!#5'&!s/+_!s/3!#f,+O!sJ4`!sA3!sS+!t$6!s/s!t^,!u34!sA>!u35!ur?!#?l7!v_/a!sY'a!t7=a!td4!sA>a!sAO!xN8P!tm-b!sb<!tIZ_!sAE!uT5!sJ0!#<&@S:c!sA;!s$sS:d!#<,~1!'-S09g!&nC$:e!&~'$:f!#bmY:f!sg&g!#<W,h!#9q'!#V@P!#9`AB!#UxGQ6P!%eR+!'+m$Q!#PLbi!#PL'?!#8vT>f@fAfBp!,g3&!s0$Cp+01D!#PU&!#8~U!%]#$5qQ5q!$9s8S:j!$9v~Q2CQ5uO1S:k!'/I1jQ54!+nq/3eQ!&m-1!s;$i2c3A0!'9t$ci2d3A2!$MO$di2e3A1!s@%e!'}=jU!'}=2U!$:91H!+s%,:lO2S:m!'}JLUQ:l!$:F%!sb%nO<!$6Z~!$6Z4!+3o-!tQ%!&loBQ:m!+,RdU!#}b$:pQ3=Q:l!$9z$:q!+,R9!vE$:n!$9z-:r!vF~!vF6:o!$9zH:q!$9zU:s!v>'!$9z14U!$9z':t!$4{c4U!$9z+!s2$!{1%:l!$9z$:u!wEC!$9z+!$6u$!wB~!wB6!$9KC:u!zW^!$9-&:t!$9-i!#3A+R!#3<+O!|s&v!+9{B!w:&O<!$64%!$8b~!$8b3!~bF!+0ma:pQ:qQ:r!uT&!{g4hQ!{V$!#=4'!%qu'!$8b+@O!$8by!$&O99X!&66'9Z!$%7-!$%f3!$$n+9\O4S:wf7Q!$$s%:x!#C&B!$#/~12Q4\!#O9$y!#C@ZyQ9dO3S:z!#C@,{!#uh|:y!tqH:z!#uh2:|!tcw!t6&!#y2N!u8+O7S:}!vHxa!vHU!#|T,:~!#HG+!#wl+;0!#HRrQ!#p]9U!#p]df!#p&$3!#p]$fi2g!s7&!#p]$gi2h!s7&!u>%hi2i!s7&!uI%i!#4Q-!#GZ,!#pL6:BQ!#ou[!#ct,!~iE!#bYD!}0E!{mE!zRE!y7-!#aBvQ!#_46U!#_4h!+X]$g!xc%!xXA!#_&2:YQ:[Q!#^:^!#TJ,!x[F!#R]+!}1w!#QB8U!#QBp!w4N!#Pt~QQ!#Pl9U!#Pl6!s;0i2j3A0!%@,$ji2k3A3!#Pl$ki2l3A1!s@%l!#Plj!$d#24!$d#2IO2S;1!#P_LVQ1I!$d#&!sb$2!#P_~!#P_<5X!#DpB;1!#PTd!$cP%;3!vR$I!#PT$;4!#L59!v:$;2!#PT-;5!$cP~!$cP5X!#PTH;4!#PTU;6!v>'!#PT2!$cP+;7!#PTd!$cP,4!$cP,I!#PT$;8!wEC!#PT~!#PT=!wB&!#PTC;8!#PTe;7!#PTj!$b\,!~|+O!~;&9!#PTB!w:&!#PT~!#PT<!~bF9!~ba;3Q;4Q;5!uT&!{g4hQ!{V$1!#PT'W!#PT3C!#PT~!#PT5!#PO%Uf7Q9WO4f1Q5T!#PO,:w!s1+!$Ru$^!'W$$S;:!#PG~!#PGC1!#PG&;;!#PGY;;!$PP,!s{%ZO2O3O3S;<!#KS+;=!#PZ|;;!u+H;<!#PZ2;>!tcw!t6&!#PZN!u8+O7S;?!#PZ|!vHQ!#PZ,;@!#PZ7A!#PZ~!#PZ-W!#FO3s!#PZRm!#P#$4!#3S$mi2n!s7&!#PZ$ni2o!s7&!u>%oi2p!s7&!uI%p!#4W-!#Fr-!#PZ|!~|E!#PZD!}0E!{mE!zRE!y7-!#PZ~!#PZ/!y'J!#PZBm!xn%!xc%!xXA!#PZ~!x[G!#PZ,A!#PZ~!#PZ-!w+J!#PZJ!w4N!#PZ~!#PZ;!,h{&3B!#PZ,!s;0i2q3A0!%:#$qi2r3A4!#PZ$ri2s3A!,/g%s!#PZjX!#PZ2X!#zH4ZO1S;BO2S;C!#PbLXQ;B!#Pb%!sb%D!#zC~!#zCB!tQ%E!#E1CC!#PmdX!#Pm%FQ3=Q;B!#Pm%G!#LN9!vE$;D!#Pm/H!vF~!vF6;E!#PmIG!#PmVI!v>'!#Pm2X!#Pm+J!#PmdW!{1,!s2$!{+%4j!xh&K!,,6B!wN&!#Pm~!#Pm6!,,3$!zWFK!#LbaFQ;GQ;H!uT&!w\4uQ!wKf2R!#3V,R!#3Q+O!wK&L!#Q/B!wK,!#Q/~!#Q/9!wKFL!wKj!#Q/%!wK3h!wK%1!#Q/'Y!#Q/3J!#Q/w!$@#%=!s/j!%%Y4@!sAF!%3]-K!$Bc$;M!s^4!%-Aj!s/~!s/O!%,?X!s/4!vG+!s/5!t$Q!u3I!%,p8S;N!s=7!s$u!#Xq=!s+&^f6!$&H+f6!#Xj&T!s=/O4!%,S/6!$&k7!sa+Yf6Q9V!s\$6!sJ5T!#Yf&O!#Yf~!#YfE1S!#Yf$P!#YfZP!+ht&IO2O3S;Q!#TT,R!#Y[}P!#V9HQ!#Y[3S!tcxl!tcUk!tc-T!#Y[}!tcP!#Y[-U!tcC!$`Yq!{FQ9rQ7W!$}|-X!#U>+!#[W&V!#QLe!$NYCc!+gg$!'5^'!'Q'$Q1cQ!$aP/3!+oz%S;W!$yn/3!$yf$;X!$}6'S;Y!$yn%6!s\$Q;X!s_%Z!${z+6Q5c!$|;$S;[Q!$|j'I!sh%O2S;\!sS/3:O2S;]f8O2S;^Q!$|f'!sV-_Q3]Q!$}J,:!~v$`!$}F%;a!u'07!u'&b!s-&cf9!${s'9Q:6O2Q;b!s_%!';x$KQ:5!sJ0!t`%e!$|{&;f!vO$<f>O2f@!$dHRS;g!$RbQ!+k},!#`l&!-<D&!#Vj&!#Va,!#`b@A!#Cj$i2t!#`/$5!#`Q$ti2u!s7&!z8%ui2v!s7&!zC%vi2w!s7%6!#DV$w!#D2-!#Vz-!#`bn!#=+$!$sy>!$t`'!$syXH!s/F!tL4!$_G+!%K[-DO!$_G&!sV'D!t4O!$t?X!$wW4!$uJF!sS5!v\P!$vUO!sA5P!s/a!v>P!yG5!sw/!$bS8S;h!s3/i!sF3!s$y!#cS+O!#i0e!sHE!#?BC!#>#D!#<d~!#<d77W!#;~2!#;ye!#;p=3!#;p+20f3Q:UO2S;jO2O2Q;WQ;ZQ;\Q;_Q;aQ;dQ;ff>!#8\R!#8SL!#l3'!#8JH!#l%6!#Tk$!#U7$!%f]$u!#8&$!#7w@!#l%q!}5&!$q#N!$r;5!sA>`!s/~!s/2!tC6!$ssr!$p=8!s/1!#Ro4!$sRj!s/,!$s:=bQ!$qU6S;k!s3/l!sH5!s$]!#6'N!#rX,!#H2~!#H2/Q6M!#3A+!+v?%!#C~c?!~ZK!#sW>A!~bY!#sW~!#sW;!ud'3I!#sW,!s;0i2x3A0!$#~$xi2y3A5!s3%yi2z3A!,|%%z!#sWjZ!#sW2Z!#sW03cO2S;!$nlMZQ3c!#sO%!sb%!$nl~!$nl=5i!#gFC!$naeZ!#sD%o!v0$c!#sD%p!#n}9!v:$;!$na/;q!$E3~!$E35i!#sDIp!#sDV!-';'!#sD2Z!#sD+s!#sDgZ!#sD,Z!#sD'!z0%t!#sDB!wN&!#sD~!#sD<!zWFt!#nwaoQ;pQ;q!#sD&!w\3uQ!wKf2R!#3C,R!#3>+O!wK&u!#sDB!wK,!$EM~!$EM:!wKEu!wKj!#sD%!wK3h!wK%!#<M'!-l%'!#sE,QO!&$`~!#o}~!#sHR!%=N:BQ!%}k$!%7N&;v!t#4!#si~!#si~!#si~CQ!vG+!s//!#rP~!#rP-S;w!#rSF7Q9VO4f7Q9U!#r<1!$LX5!#qu&!$Lh'Y!,Ae-!#r/&!$v8~!$v8C38O2S;!$v3Z;y!+-W&}!#r&$!$v;,;!$v;};!$rqH;!$v;3;!$v;w!#r&%!tcP!#r&-!$v;}!tcQ!#r&-!$v;7<0!%?g~!%?g7f2!%?f+!#p7$S<1Q1cQ!%nQ-f6O2S<!#p<$<3Q3]Q!#ox+f7O2S<4!#oz&<5!sE$!#oi'f8!#o8'<6!sA$!#oT'f9!sA,7!#\M'Q!%k0O<8!#P~Q]!#Q+7;Q3P!/%a-!#n0R!$EX-!#Ps%i2{!#ma%!+|t${i2|!s7&!%>j$|!#>`-!#Q=-!$OVq!#8:$!#mu~!#mu&N!s84!%cE=O!s/4!%fQE!#mW~!#mW~!#mW1!ui5!v+5!#m&6!#km~!#km8!%#Se!#:HD!#9,D!#7jD;!%#S~!%ao@!%}u&!#jR$S<9Q<3Q<5Q<6Q!#5-,!%aU~!%aU$!#j[&!#4yM!$WbB!#^o-{!#4d@!$Wbt!{]&!#jb~!#jb~!#jb~!#jbZ!%_{8!%^4,<:!td4!#k'<<:Q!#iu-!s$o!#40N!#ir+!#Av~!#Av9Q6M!%Z_,!#i{$!#?{i?!~$O!$^^J!~0N!#j,~!#j,:!ue,3P!#j-+!s<2i2}3A0!xL%}i2~3A!$1G%~i303A!-=A$30!#j/jY!#j/2YO!$^`230O1S<;O2S<<!#j7LYQ<;!#j7%!sb%=!$^`~!$^`B!tQ%>!#^DB<<!#jBdY!#jB$<?Q3=Q<;!#jB$<@!#e{9!vE$<=!#jB-<A!vF~!vF6<>!#jBH<@!#jBU<B!v>'!#jB2Y!#jB'<C!#jBgY!#jB,Y!#jB'!xh%D!#jBB!wN&!#jB~!#jB<!zWFD!zWa<?Q<@Q<A!uT&!w\4uQ!wKf2R!#3V,R!#3Q+O!wK&E!#jBB!wK,!#jB~!#jB9!wKFE!wKj!uT%!wK4h!wK%!#<l'!+KU+!#jB+M!#jBz1NQ!#cME9Yf8!#c?,8!s='V!s=/!%19$!#cM/!sO+[!+if0!sj-!sW9!s6'2!&]T%8O2!s\0!sV,9!$WM&<F!$WM~!$WMC2Q!040$S<G!#dIY<G!+zw&!sx%]O2!#eI&G!%2=%<H!#_U+<I!#d\|<G!u4H<H!#d\2<J!#d\|!tcQ!#d\,<K!#d\|!tcQ!#d\,<L!tcC!$W`~!$W`GY!,pI-!+oT8;O6!$Bx2S<M!#Kxfi314__x8pB0131!#L-K!#g%&4!&6n+20f4!&Va27f8!sE%8!$W;$20f!+zV$<N!sN%S<O!$VK/5!$VC$<P!$XP$!&V#-20f3!&V>$Q<P!sb%Q!sb&9z!$VN/20f4!&Ux%!&U;$<RQ3]Q!&Ud,<!sB-S!sk&;e!&TT&:2!+qZ$S<T!$WW&:!&U^&:7!&Ti&<U!u00:!u0&V!u0%!&V5-3:O2Q<V!s\%W!$X'%@O2fB!#ZvRS<X!#P-V31!#P47;!'@C-!#P132lQ2k!#i4BC!#=H,!$;/4{!#=<-!#P--!#hvq!#hyt!sn5!$VY=!#hya!$WR<!&QT8!&UW,<Y!sY'!#iB~!#iBU!tg,!#iBu!sA<!s/7!$Vk-!s$~!s$-!#Cm'!#AaD!#iyD!#?eD!#>JD!#=/D!#;l~!#;l7!&jf+!#k5p3!-iq4!#:X6!#z@&!&Mj%<OQ<QQ<RQ<SQ<TQ<UQ<W!$hHT!#7:X!#kA'!#71O!#kD6A!#72X!#kDt!#kG~!#kG~!#kG~!#kGeLQ!$U;y!#4VE!#jG,M!}btB!#EEJQ6f!#EF-Q6fQ4~!#EG%!#APo?!}ER!#ja>!#AYY!#ja~!#ja;!uk,m!#ja,!s<1i323A07pB2132i333A!$u;$33i343A!/SN$34f5OOQ8`g02MN!'Vx&6Q8_g02Nc!s7-^g02P8!s7-]g02QM!s7,7!-N[$r!s8&!x{'PQ1N!'~|$!wL%!'xy2dO!+0#:d!%OF-O3S<ZO2O2i351z!zU$5!tA's!tA6!tW&`O!+1J/S<[!tc0!tF-!t+%!t#1G!t#1!sc-!tC&`!u37f!/,V,!'zz$!s|&4z!tj0_O!+36;!sE+!t&,S<\!v:+!sE+!v</]O2p+03HQ4zQ<\Q<]p+03Dp+03CO4O4Q8cf0O6Q8b!+,6$af2O6O4i364Esz3!x{$6i374Esz2!s4$7i384Esz1!s4$8i393Esz!s3$9O4Q4zQ8FQ8=!ta$|Q!+7~,g02RdQ1e!'w@%b!+80&fT!#3$'f6!#`\+20f6Q21f5O!'eN%!#`g7!&aS4!2W|$2S<^O!'ph,<!0[G$!#;[$3yf;!sC-f;!sB$!$Lj\!#I^,!&aG+<!#8Q'!#J@3!sA+!sJ5!#|Q+!&ZT;!$G5H!$G#49Tf7Q9[!#ba/!#a^07Q9Y!sW$!#c4-!$G[:!sa4!$HN$!%:o'<`!#:5B!&p'W!'@b,3HO2S<a!#\IHaQ4OQ!'@O,!#[8Y!#ckFfO2S<bQ5DQ!tk+S<c!tnG!#ci%b!%=+,!+4:$3S<d!#^T,e!u4C!t:AdQ5DQ9!&]a&S<f!su`:e!ua$!-Op&S<g!su+!$Ex+!$&{~!$&{0<1Q<3Q1KQ<4!#]B$h!~G$`f4Q1a!%6#%<i!#[|&]f7!#[1'7Q1Ff4!/$A%!$E6&j!#[m/6!#[m%k!#]w/;`Q<k!sU%l!t#'c!sC'9~!%5W&<m!#A>%!'2L&7O2!%5<X!#A\P!#AV3<Q21fAO1fB!$,2?8f;!%579!s+$!#r%-!-9k%i3:5cstr!#8j$!'~Y$!#\-H!#7n4!0\S%S<n!#7n/n!#7n0=!#7n-=!#7nAQ!#7kG!'Xk4I!'0R1<o!#7K&o!#8Q5!$\]':]!sY-p!sY'p!sY?!s/&:Q!'/;/!sa3!tN0!#8sA!#7,yk!#55/!#6zGl!#6zK!#56D!#4aD!#44,!$C]+!$C[~!#4'$!$CI$hQ<iQ<jQ<lQ<m!%-uQ!$C@U>Q21fCO1!,4u,!~-9=!%-s?!~/6!}~A!#Vz5!}~5!0c+%S<q!}~0q!}~1?!}~/?!}~?!$$i-!#8V$!wT0!|k+:!%[P$!|/,S<r!#Aq=!#@W&3!s65^O4!,h63!sE-T!,h62!sj7!s63!-`9%!}RZ5}!}$G!&t[,!#@|Y<cQ5~!}fF!|z,7V!|xX!,ec/!xD61cf3Q!+1v$ZO!#tO+2f3!-{<$Q!-l,$3O2f8!|dL!-{V53=fBQ20fHQ21fG!#K@$Q!',p$BO2fBfH!|c$f:fAfDO9!|K-!$-oE!|W=!#V+~!#V+9f5Q21f4O1!#V$'!s80!$3&-3yf6!}U/6!~-%s!}XJ!x1&!}4@6J!$kH-!s20!$l:,!|<C!{z@!&~P%_!/,u$!-oO/!#J%u!/7,$!'X,+5k!t6/G!|1P!#9e-KQ6F!-nD$!#_8$@f!+:l%!we%f2!+4b,!{`7Gf0Q3!,iZ$f?f;p+01h!+HWR!{-1!yA7!y23!-[U$a!-[M-!s4$3!-[M,1aO2S<!-Zc'S<!-[S%!-[J/1a!-[J?<!-[JG<uQ6w!zZ0!z]8T!#S+17S!,yQ\!#PE@H!s+$FQ5WO3S<v!yP$c!z[a!#8pB!'jw$!/>86!#9O@!/V8$!-]n'<!,zB+!#8CV!#81/KQ20f0f1O2!/e}$cf4Q1Kf3!/=Q'KQ<N!xQ1!#8&=f0!|-%!{Q$!+r#%!#Le'f=p+01k!/4^/!-_HW!{q1f2O<i3;3Ha!#`j$;i3<3Ha1!s3$<i3=2Hc!s2$=!uv$!{$%!#je$2fUO4O4i3>3HFM!t%$>!#>a$i3?4HGR'!s_$?i3@3_H5!s3$@f1f0O2!#8J'1012!#8S%!sz$Qi3A3_H4!sS$A!sSEB3_H3!sS$B!sSEC3_H!u\%C!sSED3_H!u|%D!sSEE3_H!s3$3E!sSEF2_H!sR$F!sR'1!sR62!sR$G3Hag!sS$Gi3H3HB!u6%H!s`+0!s`82i3I3Hms!w[$I!ss'J3Hfr!sf$Ji3K3HB!wg%K!ss?0!+Eg%3I!uOC!s+$4!sL7126!sL15!sL=i3L1e!u,$Li3M4Hsrc!s4$Mi3N3Hcf!s3$Ni3O4HBRH!s4$Oi3P3A!0A3$3Pi3Q3A0!s3%Qi3R3A0!#U1$Ri3S4Wlb!v3%S!wH%i3T3BA!yX%T!x%EU3BA!wH%U!sSEV3BA!yX%V!sS?!wb%W3HIN!sS$Wi3X4HOUT!s4$X!sa+!wc:i3Y5Hstrm!sU$Y!teEZ3HPB!sS$Z!sSE[3HHD!sS$[!sSE\3HPV!sS$\!sSE]2HW!sR$]!sRE^2H!wv%^!sRE_3Hsp!sS$_!w<E`3Hol!sS$`i3a3Hao!s3$a!w;Eb4Eout!sT$b!sTEc3E!'fy$3c!u8Ed2Lh!sR$d!sREe2L!uc%e!sREf2Lw!sR$f!v7Eg2HC!sR$gi3h3HGR!s3$hi3i2MF!s2$i!t?Ej3HAG!sS$j!sSEk3HR!z$%k!sSEl3HR!tn%l!sSC!wcEm2Z!xe%m!sREn2Zi!sR$n!sREo2Zs!sR$o!sREp2C!xb%p!usEq2C!xb%q!sREr2C!xb%r!xbEs4HGR!s`$3si3t2MP!s2$t!t4Eu2M!}V%u!sREv4Hag!yY%v!sTEw5Hpend!sU$w!sUEx5Hlen!w<%x!sUEy3Ha!#;W$y!sSEz3Hs!#AA$z!sS'!#=N<{4Elb!tV%{i3|3Eh!s3%|!xyE}3Ew!sS%}!sSE~2H!}Q%~!sRD402HBpB0140!u6+!#>|8Qi412P1!sR$1i422P2!s2$2i433P13!s3$3i443P1!s@%4i453P1!sY%5i463P1!tF$46i475Hroom!s5$7i483HBI!s3$8i494Hret!s4$9i4:3HD!sA%:i4;3ra'!s3$;i4<1X!s1$<i4=1!sq%=i4>2m!tA%>i4?4reg!vV$4?o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma even_p65534 : forall a, a mod 2 = 0 -> (a + 65534) mod 2 = 0.
Proof. intros a Ha. rewrite Z.add_mod, Ha by lia. reflexivity. Qed.

Lemma bd_b : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> flush = 3 -> hs = 32768 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf64)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_memset) : word) M s6u_rom)
    /\ DI m1 M (set_head X (arr_set (ds_head X) (hs - 1) 0))
    /\ HREGS R /\ getr R 10 = zw HD /\ getr R 11 = zw 0 /\ getr R 12 = zw (2 * (hs - 1)) /\ getr R 2 = zw SP
    /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word)
    /\ getr R 19 = zw (S + 5932)   (* 1.4 (      ): s3 = &s->insert, used after the memset for insert and slid *)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hf3 Hhs. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_hash_size C132. rewrite Ehs, Hhs in C132. sc_cell Hsc ds6u_head C120.
  rewrite Hf3 in P18.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4%nat ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T.
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T. rewrite Hhs in MHm, HHD.
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD1. pose proof (even_p65534 HD (zrh_HD2 _ _ _ _ _ _ _ HL)) as UHD2.
  run4b [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, ELit 3)] 22%nat
    [false; false; false; false; false] [RVal (ELit 32768); RVal (EVar 36%nat)] [(36%nat, 2 ^ 63)] [HD].
  pose proof (DI_st_head _ _ _ _ _ _ _ _ _ _ _ HH m1 m X (HD + 65534) (hs - 1) 0 0 HDI ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HDI2.
  ex2. split; [exact Hms|]. split; [rewrite Hhs in HDI2 |- *; exact HDI2|]. split; [hregs_via HRG Hfr|].
  rewrite Hhs. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma cells2_filled0 : forall (m0 m' : word -> option byte) P n f k,
  cells s6u_segs m0 P 2 2 n f -> filled m' P (P + 2 * k) (ms_bb 0) -> same_outside m0 m' P (P + 2 * k) ->
  0 <= k <= n -> 0 <= P -> P + 2 * n <= 2 ^ 64 ->
  cells s6u_segs m' P 2 2 n (fun i => if i <? k then 0 else f i).
Proof.
  intros m0 m' P n f k Hc Hf Hs Hk Hp0 Hpn i Hi.
  destruct (Z.ltb_spec i k) as [Hik|Hik].
  - unfold cell. cbn [rdn Z_to_le_bytes].
    rewrite (Hf (zw (P + 2 * i))) by (rewrite u_zw_small by lia; lia).
    rewrite (Hf (bv_add (zw (P + 2 * i)) 1%bv)).
    2:{ unfold zw. rewrite Z2bv_add1. fold (zw (P + 2 * i + 1)). rewrite u_zw_small by lia. lia. }
    reflexivity.
  - apply (cell_same_outside s6u_segs m0 m' P (P + 2 * k)); [exact (Hc i Hi) | exact Hs | lia | lia | cbn; lia].
Qed.

Lemma call_ms : forall regs m1 m X,
  DI m1 m X -> hs = 32768 ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) -> getr regs 1 = ((waddr! (AddrU.f_deflate + 0xfbc)) : word) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memset) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xfbc)) : word) m' s6u_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0))
    /\ (forall a w v, cell s6u_segs m a w v -> (a + Z.of_nat w <= HD \/ HD + 2 * hs <= a) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6u_4b ()) [] "#/v2p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003ng005TS1Ap,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Bg0088S1Cf2f1f0O<g00CFS1Dg00BJS1Eg00T\S1F!s`$O1g00=nS1G!uJ7!s%+:O1!s$5S1HO3Q1D!uH%C`S1If5g00DgS1JQ15Q!s{&!v]$KO1S1Lg00EJS1Mg00EfS1N!sL$LO2dO3S1OO2g00FIS1Pg0139S1Qp,1p!t9%R!t9'Q1If6Q!t/,1!t/&SO1S1TQ1MQ!s}&T!s}$O2Q1Pg00BhS1UO1!sl/7Q!tu02!sr$!x5&VO1S1WO1S1X!sy-X!sy0;lS1Y!sd'!s^&Zg00GSS1[Q!w#+!sH$3O1O2S1\O2S1]!tU18!tU-3O1!t=-!s^'!tB&JQ1;Q!wo31!s%$2!s+-1!s24!tj&^O1S1_!x87!s$'S1`!tM';Q1`!tH$Q1<eS1aO3f5Q!zFHQ1BQ1Cf8f7f6!z<$H0S1bg00HKS1cg00IRS1d!u?7!z651!s/-!wY$eO1S1f!u&1gO1S1h!u@3i!vI:!sO4j!tY:1Q1g!sR1O1S1kg00Jd!uq=O6S1l!v>1Q1Yg00<IS1m!y%/7O1S1nO2S1of8f7O;Q!vD$L3S1p!w,M9f8g00MBS1qf7!~+$NbS1r!s2&P@S1s!s2&Q^S1tf7O1O?Q1b!z>$Eg00S<S1uf7O1Q1u!tm&O3!sG+Q1F!sB%F!sB-!s?%m!s?%!uJ'O3O2O2!}y$V?S1vQ1=!s%$vQ1@!s%$bg00VYS1wQ1dg00WbS1xp,2fxf=!{B:!xx8!x7+!}T$y!wh3!wt1zQ1MO3S1{f;g00XiS1|O5Q!tF'1!tF'`!sM&}f0Q1|O5S1~!uz&!{WN<f0g02T6S20f:g02UUS21!vH$sf:O1Q1UQ1\Q1UO5O2O<!t+$Eg00Z:S22!s1&YS23Q1df>!#7b%5g01KmS24g00>LS25g00[aS26f3g00\>S27f2O1O2Q!#6%'2Q25Q26!s7+Q1YQ1Z!x--2O2S28f!wt$S29Q25Q1Uf4O2S2:!sb%f5Q27f4O1O2g01FCS2;!si$GQ1:O1S2<O2S2=O2S2>Q!t~%7f6f5f4O5!#:^$!s+/S2!#:s%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2@Q1Dg00\^S2Ag00]>!vx$Vn!ys$__O3S2B!#6>+3f1O2S2CQ1If?!s2%DO3!tC'31r!t,$!z\&i242m'pB0124O2i251R!s3$5O2f0Q1cQ1dQ1iQ1jQ1kQ!~#5of:f9!}`$Q!}[O<f;Q1q!xt%r!s,%!y&&tf:!}G0Q1u!s?%!}B::!}B;:!}B7!tvS=f<Q1qf;!tv%!s,$s!s,%tf;!tv4;!tv>;!tv;;!tv5Q!#336Q1w!wR$!}a&AQ1{f?!}S$Q!}SW@f0Q20f>Q!}I+>!}I:Q!}D$!{?&B!}?'Q!{,'!{$%!z{%!zv&2@Q!zN+!zE%Cf1O2!zB'!z=/!z7'!z2/!wfN?f>Q1qf=!wf%!s,$s!s,%tf=!wf4>!wf>>!wf;>!wf7!s{-?!s{>?!s{;?!s{3!xaGEQ1{fC!xa]D!xa%B!xa,B!xaGF!xaYG!xaO!vk'A!vk>B!vk;B!vk5!s]-C!s];C!s]1!wHGIQ1{fG!wH]H!wH%F!wH,F!wHGJ!wHYK!wHUFfE!vM;F!vM1g00`?!#8kCHfGf=!uJ$g00aJS2E!sY/fH!sR'fGO8!sK%b[S2FQ1d!sB%fGO4!s>%ckS2GfGO1!s5%eHS2H!sM'p!sM,fWS2I!tY+fH!wj$g00gdS2J!sz%g00hnS2K!x,%2JfHg00j<S2L!#>_&oO3!#O%$kOS2M!uy$?!sw&0O1g00AhS2NQ1>O1S2OO3O1S2PQ!sP'fJf1O1Q!s?%!#<d&61x!wH$6!wH%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2GfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|AGNQ1{fL!|A]M!|A%K!|A,K!|AGO!|AYP!|AN!w~2K!w~+J!w~/L!w~$K!w~+K!w~/!wG$!sC+!w~-L!wm+L!w~3L!w~AN!w~H!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yjGRQ1{fP!yj]Q!yj%O!yj,O!yjGS!yjYT!yjO!w\$O!w\$N!w\+O!w\/P!w\$O!w\5P!wK+P!w\3P!w\AR!w\F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tW:S2Q!y6OVQ1{fT!y6]U!y6%S!y6,S!y6GW!y6YX!y6OGfR!wJ/T!wJ$S!wJ5T!w9+T!wJ3T!wJAV!x{B!tK,U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xjGZQ1{fX!xj]Y!xj%W!xj,W!xjG[!xjY\!xjO!w;$W!w;$V!w;5X!w&+X!w;3X!w;AZ!w;B!t61Y!s}+Y!t63Y!t6A[!t6>!xIG^Q1{f\!xI]]!xI%[!xI,[!xIG_!xIY`!xIO!v~-[!vm+\!v~3\!v~A^!v~@!sh$]!sy3]!syA_!sy<!wwGbQ1{f`!ww]a!ww%_!ww,_!wwGc!wwYd!wwOJf_!vi3`!viAb!vi>!sf$a!sfAc!sf:!wOGfQ1{fd!wO]e!wO%c!wO,c!wOGg!wOYh!wOQc!vVAf!vV:fV!#\XOffeQ1qfdO1Q1r!s,%s!s,%tfd!#\X%g00khS2RQ1dffg00m1S2S!ti'!#tj$g00n?S2Tg00n^S2U!s8$o=S2V!vw$qfe!#h4%0US2W!s:/O7!y>$!t''11mS2X!t''ZQ2T!s%$UO1O1S2YQ!sw&r!sc%Q!sr&r!sr6!#j8,ZQ!s`,s!s`1s!s`-g014ES2Z!tY'5VS2[!sj%!v[&1SQ1t!sX$6!sV%6bS2\!sV$!sH$!sD'!#Td$181S2]!sA23!sA%9KS2^!wmMgff!sg'<g01:^S2_!sK$!vf&!uy&!uF&!sQ'5O!#Fh'!#50HkQ1{fi!|_]j!|_%h!|_,h!|_Gl!|_Ym!|_O!y'$hQ!zw3!yt'!y5'qfg!y5/!s5&!yo/iQ!z^0!zQ-h!zQ1h!s`5!zQ;!s`0s!s`0Z!tB&!zG7h!zG&Q!zB%i!z#+h!zB&Q2]!s<2!#7|$!z8Njfi!sb'<Q!z3-!xG$!u[$!xU+!sL%!z32!us'j!vU<i!vU1i!vU3j!vU<!s`0s!s`0Z!tB&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}`QoQ1{fm!}`]n!}`%l!}`,l!}`Gp!}`Yq!}`Tl!yE<k!yE1k!yE3m!yE<l!yE1l!yE3m!yE9l!yE1m!y/+l!yE-!s<1!yETnfm!sb'!yE0!w[$r!s,%!wi&!sL%5!|r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|6OsQ1{fq!|6]r!|6%p!|6,p!|6Gt!|6Yu!|6Tp!xa<o!xa1o!xa3q!xa9p!xa1q!xK+p!xa-!s<1!xaTrfq!sb'!xa0!u<$r!s,%!w/&!sL%5!{R0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$s!s,%!sL%5!znMwQ1{fu!zn]v!zn%t!zn,t!znGx!znYy!znO!w}$t!w}9s!w}1u!wg+t!w}-!s<1!w}Tvfu!sb'!w}0!v?$r!s,%!vM&!sL%5!z2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$s!s,%!sL%5!ybK{Q1{fy!yb]z!yb%x!yb,x!ybG|!ybY}!ybO!wU$x!w?+w!wU-y!s<+x!wUWzfy!sb'!wU0!uq$r!s,%!v#&!sL%5!y:+]fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$s!s,%!sL%5!xwHp+01@Q1{f}!xz]~!xz%|!xz,|!xzFp+01A!x}Xp+01B!y$O]f|!wC+{!wCW~f}Q1tf|!wC3!u^$r!s,%!ul&!sL%5!xe&!t2M!wO$f~Q1tf}!t53}!t5%!s,$s!s,%!sL%5!xPJDQ1{!vT$!xS\p+01C!xV$!w~$!xY+!s4$!x\JE!x\\F!x\O!w:QB!uF%1t!wG$!w@$1bg01;nS2`!sG$O1Q1b!sz&!s6+Q2Ig01=CS2a!t1@!t#&AO1O8!vb$!si%!z@%J!wZ&[!sW'O2S2bQ!sF%!#`a/!x3$!#nr@!yF,!tt+r!s0+s!s0+t!s0&!yRLH!yR&F!yR`G!yR+E!yR0E!yRJI!yR\J!yRK!sH%f0Q!xf%D!xf2E!xf'Q!xaID!xa'F!sd%!xa-EQ!xT=G!#tHB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#pr>!z41F!z4+F!z4+F!z4+F!z4NL!z4&J!z4`K!z4+I!z40I!z4JM!z4\N!z4S!xE,H!xERH!xE'!x8$I!xE/I!xE>K!#v9B!tNKI!tN'K!tS$!tN/J!tN>L!#r{<!yk1J!yk+J!yk+J!yk+J!ykNP!yk&N!yk`O!yk+M!yk0M!ykJQ!yk\R!#4yT!x3KK!x3'!zA$L!x3/M!x3>O!#x0A!w4%!sf=P!#x0:!xq1N!xq+N!xq+N!xq+N!xqNT!xq&R!xq`S!xq+Q!xq0Q!xqJU!xq\V!xqU!wK$P!wK>S!wKIQ!wK+Q!wK+Q!wK+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!x#%!$Q0&!#pu&!tb$O1O2!$bV&!$R<'2S2c!ww&!sX/r!sX-!$Rh6!#^6&!sM-F!sM2g01>SS2dg01?gS2e!tp&SO!v9$!s5$!sW&1S2f!t'06Q27g01AFS2gQ1Eg01AfS2h!sh/O2O1S2ig01CGS2j!sA/S2kO2!sk%Q!sf$Q!sa%!t<'O2S2lO1S2mQ!s_%!tU,nO2S2o!}a&5Q1UQ!sr%5Q2mQ2i!y-%O!#\MJp+01Y!|+&W!|+`X!|++V!|+0V!|+JZ!|+\[!#JFM!z25U!#dD$!yx<V!yxIV!yx9Q2dQ!yn+V!yn%!y_5!xr0!sO'!yU%pQ!yP+!s<$S2qO2Q!xo2q!xo,p!xo1!uH7W!uHIW!uHFW!uHKW!uH,r!uH,!s<$S2s!uH5s!uH,r!{7T]!{7&[!{7`\!{7+Z!{70Z!{7J^!{7\_!{7[!xM$Y!xMIZ!xMFZ!xMKZ!xM,t!xM,!s<$S2u!xM5u!xM,t!zm>!tw$[!twF[!twK[!tw,v!tw,!s<$S2w!tw5w!tw,v!zDRa!zD&_!zD``!zD+^!zD0^!zDJb!zD\c!zD[!tn$]!w|F^!w|K^!w|,x!w|,!s<$S2y!w|5y!w|,x!ys2!tN/_!tNK_!tN,z!tN,!s<$S2{!tN5{!tN,z!yJPe!yJ&c!yJ`d!yJ+b!yJ0b!yJJf!yJ\g!yJQ!wS/a!wSKb!wS,|!wS,!s<$S2}!wS5}!wS,|!#3n3!t/7c!t/,~!t/,!s<$S30!t/4!s9%!t/%~!xZNi!xZ&g!xZ`h!xZ+f!xZ0f!xZJj!xZ\k!~~U!w47e!w4'!w1,!s9&!x73!sE'f!sE'!w:%!sx4!sF&!s&$2!sf6g!sfBg!sf,!x9Jm!x9&k!x9`l!x9+j!x90j!x9Jn!x9\o!#k0N!vk1i!vkBj!vk,g01Dj!v0C5flushp,2ra!v=/,2HH!un&!x>%B!sD$!tG$!sN%!%31+!%7K$!#7D$3!s'$2O2S3!uI$S34!sk-Up,1SO2S35!u6$6p,1S!%=&<!s+%SO1S36!uL$!s$0S37O2S38Q33O2S39O2S3:!t:%g01F`S3;!vW$!uh$O1O2S3<!tD%!$Dq+2cO2S3=!si&>O2S3?!t}/!$:a'O2S3@!sd'X!sd0A!sd&BO2S3C!sd0!%7Q+S3D!sd$!t|'EO2S3F!t91L!sS,G!t9'!$PN,2S3H!sd&IO2S3J!sd1[!sd,K!sd'!s:&!w$4^O1S3L!vg,MO2S3N!t'&OO2S3P!t'/g01G<S3Q!yM$!t1%R!t1&!s;+Q2!tp$S!sk&TO2S3U!sh/HHS3V!sh-WQ3;!sh$!s;'!#@\%2fO2S3XO2!sp&YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!#4%$34Q3a!#3LH22!#3L$20!#3L^21!#3L'o!#3L/o!#3LH23!#3LZ24!#3LM!v6&bQ3:Q3`!v?J6!v?&4!v?`5!v?'23!v?/23!v?J7!v?\8!v?O!v6%bQ3?Q3_!v?J:!v?&8!v?`9!v?+7!v?07!v?J;!v?\<!v?O!v6%bQ3CQ3^!v?J>!v?&<!v?`=!v?+;!v?0;!v?J?!v?\@!v?O!v6%bQ3FQ3]!v?JB!v?&@!v?`A!v?+?!v?0?!v?JC!v?\D!v?O!v6%bQ3JQ3\!v?JF!v?&D!v?`E!v?+C!v?0C!v?JG!v?\H!v?O!v6%bQ3PQ3[!v?JJ!v?&H!v?`I!v?+G!v?0G!v?JK!v?\L!v?O!v6%bQ3UQ3Z!v?JN!v?&L!v?`M!v?+K!v?0K!v?JO!v?\!%7aN!v6$g02XE!#In]!$ky&YO1S3bO1S3cg01P@S3dg01PkS3eQ3c!sL'!s%$3cO1S3fO1S3gO1S3hO1S3iO2S3jQ3;Q1nQ1GQ18O1S3kO2S3lg01QCS3m!vE&3eQ27Q3;g01QhS3nQ3cQ1ng01RJS3o!w4$nO2S3pQ3iQ3kQ!s:%!sr%qO<S3rg01RdS3s!#L~12!#Fe$2S3tO1!#GR&7Q3tO1O2Q3sQ2lO1S3u!sA'mO2S3vg01SIS3wQ1ZQ!#L;$x!u=$UQ1ZO2S3y!sU&32O2!s?&33O!#x\%S3z!s/'{!#J#&!s\$|g01T1S3}g01TMS3~!t,%f1O3pB0000i272Ha!x=$7S40Q3|Q3}!t9'!t-+!xq$7S41f1Q3og01U1g01UW!t7'O2Q3yeS42O1S43Q3zg01V8S44g01VXS45O1g01WDS46Q!s3'dS47Q1E!s3$XBS48!s3+`S49g01YDS4:!s;'YoS4;g01ZNS4<Q4<g01ZnS4=g01[NS4>!#wF$\9S4?!x%+4@g01\\S4AQ!s<%!x'$4BO4g01]CS4CO7g01]cQ!t6&Q4=O2S4Dg01^Ef0f2Q3oQ2Ag01_7S4EO2Q1D!s6&Wf0f2O2Q4EO!za$`C!tE$Uf1O3O4S4Fi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q3lf0i2;7__arith!s<$;i2<7__sat14!s7$<i2=!s7&3!s7$=!s='>5cstr0!s5$>S4Gi2?4cstr!s7$?O4O>Q2J!}Q%g02YZ!t|$Eg01aoS4Hg01bK!s9%O2S4IQ3cg02Z7Q1B!~#%2sp!~+1O6g01dDS4J!s]%!xx$UO4S4KO4S4LO3g02[I!sC&4LO3O3Q1<Q!#N]%!#Q\%g01oFS4MQ1;f0O2S4NO2S4OQ3;Q4NQ28O2O2S4Pfnf1!#4z%2S4QO2i2@2Hx!zt$@!s+$6Q1<Q4!$%4/2!$,Y1!sQ$1126p,6MEMSETp+02Op+02Q!$^N,UQ1]Q1aQ!~55N!~5&4RO1S4S!~8,4R!s>%TQ3uQ3vQ3xQ3{Q40Q41Q!{t$p-0!u|$4!{c$Q!{k,e_S4UQ1Ef!sf$VQ!{k,f=S4W!zV,;Q!{\$Q!{W$faS4X!sB7Q49!s=9>!tM$!|$%UO2S4Yg01gES4Zg01glS4[!sA$3O2S4\O4Q4CO7S4]g01k:S4^!s{7f3O6S4_O7Q2NQ4<O1Q4]O8Q4DQ4F!{Z%!{N%!{E%i2A4__x1!ws$Ai2B4__p!s4%BS4`!v?&!#Tj&!xV%af!#\c%!|d$2S4b!#4;,A!s+$BS4cf0Q3E!x/+fEO!|$%;!|$%!|4/!|'%!{x%Q4SQ!ww=!|%%e?S4dQ45g02[fg02JgS4e!y%$!vb$fg02IRS4gg02J>S4h!w'$fg02\RS4i!sj$2];!s-&\!%wM&4jQ!sl&YO2S4kO3!|:$KPS4lO2O2!y='O3!y?'Q!y0,Q!y'9!xgB\g02^:S4m!xr'HO2!xT+n!x/,!sk@YQ!yD$j3S4o!ye-ZO2S4pg01ncS4q!t=%!sB'!%z9'4rO3S4sO3S4t!tG&!yB=!y:%!sg$DQ1Ef0Q1HO3S4!#;w&!$2Z%[f!%{C-4v!#@,$!y7,f0!#tI+p+02RO2!y/`!#=1$2<O2S4wQ!#<~'2<!#<~'2=O2S4x!#<x%4y!s/'z!#<D%!#<l$2<!#<l+!#<f&{!#<f/2=!#<f2|Q43Q4yf4Q!#<Q$}!#3[+!#3^7iUS4~!sA$UQ1Ef2O2S50f1Q!#<`%O4S51!yiD!#3i9!~l94O6S52!yY@g01hOS53!y:'!y\%pQ!#4'%!&$u%2S54O3O3S55!z/%i2S56!sQ&10Q31O1O3S57!y^'7S58!{%I!tI6!zo$54Q4rO3O3O3Q4AQ!t<,;O3S59!zoJi2C4__x!#GA$C!#51$!wj,1bf!%v;%f0!{$%f!#nz$!#i&%5:!#b{$f!%vR'[f2!{F,O2S5;O2S5<!y43!#5_$C!#5e$f0Q3D!{],!#5l+HO!#?#$;i2D!#?#%6!s7$D!{t5i2E!sI&5!s7$E!sO-!#6<CwQ4zQ4{Q!zq'Q!zj$!za3!zG'!zB,!#:nVYQ4ZQ4Y!wf&!sSEAQ!x;,7!x;;!#9{'Q1UO2Q4xO2f!#B5$;!vO;!vD<!#@~$!#@^+!%|#-]O2S5=O2O2f2f1!#?U5P!#?U%5>!#Jd-5>!#Jd$!#:V;Q!~r8Q!~m%!~c%!~r$3O2S5?O4S5@!~h[!#9j@Q4ZQ54!#9]&5A!}RB4!wf$!}X:!#3%%1!#3%'B!}h&S5CO3!~h-D!~h,!u'9!tV[5BO3S5E!t;-!~nC!~f%i2F4__x3!s4$FS5F!wi,!z#$f0f!x>$;f1!~z%5;!#Sp$S5G!sH&1!#7f$HQ3;f2!#3%,!x1%I!#TG&!~p8FS5J!#;O-Q!#H:$7O!&'[+f6!~z'!{@:!{4&!#UK%!#H>&2Jp+02O!{803eg02^aQ1}!#S4%1UO2S5KO2p+02Hp+02Kp+0!sa%IO@!#YDISQ1PQ1zO1S5L!#H}%|O!&07/a!&0%%!$,/+<g02_lS5Mf1Q1OO2Q!&=:$b!#X>8U!#X>4Q1bg02`VS5Nf0!u\,5=g02aaS5OQ1U!#<8$P!sQ%bkS5Q!tm$!sV1O4!t9$!#K_,Rf0!#K_'!%H&+2!#Ku,S5R!tZ-!%ar,i2G4me!&,:%GO2i2H5regs!s7%H!$$\J2TQ!vi%!$RL2!v5$!vS%!&>5$L!&4'$5S!va&S5T!vd<V!vd8Q!v?$Q!v:%R!v:CS!v:/!u|;!ut'!uk%!uiJU!#_z%S!#_z_T!#_z'R!#_z/R!#_zIV!#_z[W!#_zM!v&CV!xm&!%fV1!xJ>X!xJET!xJCU!xJO!u7AW!u7&U!~i12Q!&;l'!{722Q!{%+!uZ31If4f1O2!u`&Y!u`EU!u`CV!u`M!z|J!$T/%2!$T/_2!$T/'2!$T//2!$T/I2!$T/[2[f1O2S5U!{#K!u|;!xe%W!xe14!xe<4!xe@6!xe$!tc3!x\3W!x\CX!x\G!uF8Z!uF&X!uF15Q1}f1!uF75!uF@7!{,-\!{,:Nf1!uD/Q!#:g'!ug,X!sI1!ug5Y!#:_73!$tO?!#:9K!$TH%2!$TH_2!$TH'2!$TH/2!$THI2!$TH[2_!{P%V!{PK!uv3\!y&&Z!y&17Q1}f3!y&78!y&@:!{J%V!xy84!xyC[!sI1!xy5\!xy86!xyD!u6-9!u6@;!{:-`!{:<5!u?C\!sI1!u?5]!u?87!$|cA!{8H!$U<%2!$U<_2!$U<'2!$U</2!$U<I2!$U<[2c!{8%W!{8K!xG';!xG@>!zW%W!x>88!x>C_!sI1!x>5`!x>8:!%%{B!ux1D!ux&d!z7<9!twC`!sI1!tw5a!tw8;!$|s?!z5H!$V#%2!$V#_2!$V#'2!$V#/2!$V#I2!$V#[2!$V#N!yr2A!#3;,f!x&<<!x&Cc!sI1!x&5d!x&8>!%%wA5Nf=!tICd!sI1!tI5e!tI8?!$|e=!yKH!$Vp%2!$Vp_2!$Vp'2!$Vp/2!$VpI2!$Vp[2!$VpN5Nf?!wNCgf@!wNAh!wN8B!%%5?!t%%hfA!t%Ai!t%8C!$}':!xOI!$W-%2!$W-_2!$W-'2!$W-/2!$W-I2!$W-[2!$W-N!w-%jfC!w-Al!w-8F!w-:g02<fS5XQ16!s^$1!#@{$!#@`%6f2O1!uQ$!&Nm&4Mf3!$+Y$M!&aD$O3S5Y!sx%!sI,2f1!sI%2f0O2!sc&6f3O1f!$0|%1000S5ZQ5Y!sB&4O1!t$$!sB&g02=D!vu&3f0n20010!s#$12!s-%0i2I2b!v?%Ii2J2b!#|p$Ji2K1n!s1$KQ!uO45Z!un$I!s+$J!s+$Kf0Q1;Q1{Q5L!#`x&zO2!uD+!sC%!uF$Q1;Q5LO2O3dO4i2L1HpB212L!xE&!&iY%z!&r7,z!&r7$5!$+q$=hS5[Q1<Q5L!sV$!{5230f!zD$n!#GS0KQ1}!&Ur%S5\O3i2M1b!uW$MfBQ1{f0O6!|%5o!|%&m!ss1JQ1}f!%E{$!ta$@nS5]!|yF3!$T[%3!$T[_3!$T['2!$T[/2!$T[I3!$T[[3!$T[IfKQ5]!u}>1!vu&o!vu1L!#Tc3!v6Q0!v6+n!v60n!v6J2!v6S1IfN!#?>+33!v<AfGg01ddS5^!zs6!v0&!zt&5\!#7&WofG!uw&m!uw0m!uwJ1!uw,9Q2:Q!&p?'N!&p?<!vGKM!vG-2!vG9f0g02d<!#8\$G!#<v/4dQ4IQ!$8i+!sA'1]O4Q44Q4IO1S5_O3S5`f3Q!#pZ&!sO+f0!#pa$0Q!#v`$!#v\5o!#v\&aO1S5b!#v_,a!s>%c!$73A1!#ve7!#vKD!#tQ+g01jVS5d!sM;!$&H95O6S5e!#t-J!s+$F!s+$!$#t-EQ5GQ2!#@v$!#s_3Q1[f3!$#b-!s$%f!~P$!x3+!#sm/!s+$Bf0g01k^S5f!#sx+f7!w],6O5!#spFg01l;S5gQ5`!#Q0$he!u7$!#t%%O7Q2IQ5`!yP&O3Q1<Q!sT$Q4NO2S5i!uP&!y$-!#uN%!st$j!$1#$5j!y4'5gQ5_Q!s>$!#>U,32f2!#>?'f0!sw92O2S5k!sw&k!sw&fTf3!z1532!z1'lO1S5m!z1-l!s>%n!#}m;5FQ!#wn79O!#wn\f0O1!uq'kO2Q5f!ut04f4!ut-n!#?2&!$3y$Lf0O1n21!s<'211000!s'$!sF%!wp%!w_$i!s}01!#B4;1NkS5o!$OjbUO1Q3cQ3dQ3e!s7-!$6b%!'43&nO2S5pQ!$O23Q3n!s[+!sS'!#@n%!{t'!$OM$Q3pO<Q5bQ!#3-<!$-rD!$%v?rQ4AQ4@!$-['!$-+95p!$,t/!xd=4!v2&!$Rd$3iO1S5qO2S5r!$RL,1!'1o$5sO1S5tO2S5u!vC9!u{'Q5qQ5t!vB&!sX%vO<S5w!v:~Q4@Q!$NQ'!tB%x!vEDu!vECS5y!vH'O@g01`bS5zQ4HQ4I!y%'g01bk!$LA>S5{Q4KO4!s]&3cQ!s7&S5|O2Q!{Da3cQ3f!x3,3f!{:&!x$%4O1S5}O2S5~!wxB3fQ5!$&~&!sX$60O<!#4]50!#4]%61O1S62!#4]+6!s>&3!xL~!xL'!tn$4!xLD~!{kSfQ5q!#7\%}!yZ%65!vV:!vM$60!{P&5vO<Q62Q!ut{6!$3F$!{7D65!uiKO@Q5zQ5|!zS'f!zS'!zPd2Y!#6i,Y!#6d+Z!#6_$66!#6_9YQ1Z!#6U&Z!#6P0!zE51!zE'7O1S68!zE-7!s>%9!zEzp!#7#H66!z:O5rQ5uQ5wQ68Q69Q!#3z-Q!#3u+Y!wi'Q!#3>fb!wl,!s2$!#;R+!'Gd'6:!wy&;!{k:bQ6:!wy&6:!#;K1mQ!#@H=!wJa?!t?+!wRI;!wRX!u8%!wR93b!wRo2U!|@-U!wR,U!wE&<!|@:UQ1UQ5K!|8A3!|8'=O1S6>!|8-=!s>%?!wlzY!wdJ<!|8Y>Q6?!|8;U!|8pcQ3g!#<P,g!#<P/VO1S6@O2S6A!#<PBgQ6@!|<'!sX$B!ww84!ww'CO1S6D!ww-C!s>%E!#<P~!#<P$!tn%F!x&DA!#<PRg!#<P'6@!#<P%G!vV:!vM$6B!#<P/DQ!ut{6F!#<PIG!#<PZg!#<Pk3cQ3h!zP-h!zP0^O1S6HO2S6I!zPChQ6H!zP'!sX$J!zP85!zP'KO1S6L!zP-K!s>%M!zP~!zP'!tn$N!weDI!zPSh!zP,H!zP&O!vV:!vM$6J!zP0LQ!ut{6N!zPJO!zP[h!zPpi!vp$jQ3lQ3r!y\66!y\'PO1S6Q!y\-P!s>%RQ4G!wd3i!wd+3k!wd&S!wd:!$|=$q!wd0QQ6R!zZzB!wdJS!wd[i!wd/^!#i~R9fQ!#g,$3!%<9/3!%<90S6TO2S6U!#g3:!%<?'S6V!#g62X!#g6TS6W!#g92W!#g9,!%<s5S6X!uu&!'WMDQQ6U!'WNS!vJ'1qQ6UO1Q1r!s-&s!s-&t!s-$O?S6Y!#wt&EQ1u!sD&!'L78!sC&!'H25!s@&!'P{0S6Z!$Wr$m!u]Fp+038!x8%!ub$!'@20!uE$!ug++038!'@8,!sC,!s?$!#d<$G!s3%!&1z$R!sL'!%N/,!&ms11o!&Z#$g02eZS6[!se&!&Z/&1!%ef,!sC-!&xF%!',~/!t7$!s<&J!tj+!&}F,!tX3!&y14!zb%!$>T@!s$%!yWGS!|@&9!|@09!#pG2;f0!w<6;!w</:!w<2<!w<';!w</;!w<2<!w<E!vr&;!w7?;!w7?<!v{/<!w76<!w7D>!w7J!uv-=!uv'<!uv/<!uv2=!uvL<!uv?<!uv?=!ub/=!uv6=!uvD?!uvF!z,GW!z,&=!z,0=!z,8!vg'?!vg'>!vg/?!vg2@!vgL?!vg??!vg?@!vS/@!vg6@!vgDB!vgH!u['@!u[2A!u[L@!u[?@!u[?A!uG/A!u[6A!u[DC!u[D!yBG[!yB&!&R$/3A!yB8!vL$B!vL2D!vLLC!vL?C!vL?D!v8/D!vL6D!vLDF!vLF!uL-E!uLLD!uL?D!uL?!&Ly-3E!uL6E!uLD!&M;@!xpI_!xp&!&QF/3E!xp8!v='G!v=LF!v=?G!v=?H!v%/H!v=6H!v=DJ!v=D!td7H!td?!&Ju-3I!td6I!tdD!'^]@!wyGc!wy&!&O3/3I!wy7!uU5J!uU?!&Fo-3L!uU6L!uUD!'\4@!tB6M!t-/M!tB6M!tBD!'[b>!voGg!vo&!&L7/3M!{j8!u31O!tw/P!u36P!u3D!'Y9>!sn,Q!t&6Q!t&D!&FQ:!v5Ik!v5&!&IS/3Q!v58!t_$S!ts6T!tsD!'V5<!sl,U!slD!'UV:!u_Go!u_&U!u_0U!u_=W!t]D!'Rx:Q5^!'f}2r!tY+!tT%X!tT0X!tT2S6\O8S6]!v:$F!&}W%1SQ6\O4S6^!s=$GQ6\O1S6_!s4$R!&~J%!#7YIXO1O2S6`O7S6aQ!#5y7X!#3J'S6b!~12frO3S6c!x%%!tj&2KO3S6d!s:'!v[1S6e!v^2ft!v[:S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2g02g!'sc05`p+03Y!w,-6\fMf!%Oz$bQ25p,1S!$<r+38!}/$5h!$7=4f2!sK%2!$68%S6m!$4A$f!s3$nQ5f!$6x3f3O2S6oQ3;f3!s]+p!#]]5]!#]]&qO1S6r!#]],q!s>%s!#\_4!$;i/1EQ4dQ45Q4gQ!%Hl%eQ1EQ3cO2S6t!s:0!xi&O2S6uQ4fO3S6vO3Q4lO2S6w!sn:bO2S6x!s:'k!s^&y!s^+!#^8'!%?A$!%71/!s+&!#^H$f4!s<05?f4!%C2,6{!s5/O4f!sj2!sp3UQ1Ef4O2S6|O4S6}!sd/!t8,!sV+50O4O4O4!%8Uw!%Cb&5s!v{%~Q4Z!s<'yO2S70!#`f'!sn?70!%7=+6~Q4tO3S71O!%8G'72!%8G+!u4t_O2S73Q4ZQ!t|V73!%\k&7O2S74O3S75!u/+!u+C!$E49!tLA5Q4ZQ6~!tyH!vq,!%<`'\O3O3S76!ug$3!ty6!$FV86O6S77O8O8!$FXNi2N4__x4!s4$N!$Ff5!#4B&f2f3!#3s$3Q26f!&[I'[f0!$=s+O2S78O2S79!#>j'5f2!{r$7:Q3;f4!sb%37!#B[%24Q!%Hc$3!s:$f4!&4U%6f4!%<S%!sz$;O2S7<!+?}$f7!#7#'!s+/!$Gw6N!s+$Bf0Q5f!$m],p,1S!$H/,5f8fbO!vF%;i2O!%HK$4!vQ%Oi2P!s7%5!#iT$P!#iB-i2Q3Hi!$[A$Q!$D?+!vH$5fQ5f!$D$8S7=!$\M,!$D'%!sI,Q2MQ5hO1S7>!$I//g023^S7?Q5`!u9$37O3eQ!s6,2KO3e!#7o5X!#7o%7@O1S7A!#7o+7@!s>%B!#mP<`Q!%[$$!#d|&1\O!%Z~GS7CQ7AQ!t%9!%Kk8!%`48!%YsF!#3a9_!}1G4\Q!~s%DQ4ZQ!%R5,!%R2H!s]&!%Q[J!|o1bf1!{T&0!{e$!%QC%!s:&1!#4a%E!%Q%8Bf0Q35!w]'_!w]0!%M;MS7FQ!&<G+2KO2S7G!t@$eO?Q5^Q6^Q6lg02hV!#@G0Q6\fI!#@C$!$Py$0O2S7H!#@351!#3>$1!#?T&7I!|5&!z;$JQ2M!sX&!&=t31Q!+T}+S7!tj$L!#A&+!sU-1!+Od0!+X7-SO1S7M!sl'!s$,S7NO2S7OO2O2O1f0Q6m!|J6\!|J'PO1S7!#wr,7!#wr$7!#vt6!#A8=6tQ!#@/'!sB4!#@Y,6u!#@B$l!%bo-!#@S3!%P^$!#?6/3!#?|/6|!#?c2!#@U+!#?X~11!#?X&7S!%Q?/!}IB!%Od,7SQ!%Pk/!#=Aw!}t$7S!#=AM7SQ5EO3Q4ZQ!%kq'!tk,g02j8!vjl!%Re+?!tI$KO2!tH%!vmV!sl,NO2!%SM-6!#>oP!#>g$Q!#>^43!~F,26f3!%SO'!#=z%7E!#=s/5IO2S7!+2m$!&Og&26f2!u[$!#?P1!u$$2O2Q5f!#>9L!%>s-!#>&+8p,1Sf5faO6!#6,,O!s+$!#=p/!#=i,6n!$Zz&!tt$7L!u?$3;f4Q!#3D+!$[#80!$[#B7CQ7FO:Q5^Q6_Q6kfE!s1$aQ6jg02j\S7UQ1d!#6w+!#S:?6`!#PR,!sP+!#PW+!&J</Y!sh+1oO2S7V!w&'hQ24Q6mQ!#PL&6pQ6rQ!#OSF!#5D'6z!s/'w!#4k-S7W!#NC?5!#NC25!#NC,7Xf2!#NCK5!#NC%5O2S7YO4S7Z!ss1[!t;26|!sF1\!s5/!#6%F!#Lox!#6;$!#LdVS!#Jo&r!s/'!#7>$VO2Q4@O3S7]O3!#6\~1EQ!#L1%!#6\Q7]!#5:$!#MW'!#LiD7O6S7^!#LiR!#4x$i2R4__x5!s4$R!#B~0!#5:0!#L0&!#LK/4!yz%_Q3;f!#K~,!|i'Yf2Q1n!#A+$`!#5f0<f5!#5f'5Q1Yf3!sP&f4!s+$8!#LUQR!#L[0!~H,!#5\'!+mw+!#Lj/aO9!#5bK!#L#A!#Kw1!#Kb$!tY,7VO3e!#J5<!$fthZQ4r!z0+!$9b92!+vO,!#Qr&!$cgC7a!v,%!wz$7!#]H'!%{L-7b!uUD!#Mg&!#qM+p!'7>$!tLA!tI&!#MiX1!$vg5!%yvZ!%y[A!%l%254!#3u%c!#@H%!#MwR!%ly2rQ7c!#G0$!#N5R!%xbBf!$o?$!#NE47`O2!%xECG!|n-!xH/O!$s\/!#NWMfA!#N>%bQ6if=!s1$cQ6hg02koS7d!#rT/Yfrf9g02mBS7eQ5`Q1l!s='ZQ1EQ!#NV$7IQ7JQ5gQ1lf2O2f0Q6mg02?\!#hW&!$>74f3Q7QQ7!$DJ;p-0!s%/!#6/+!}~4!#=C35?f3!#<b-f!&%W-!#L6+!#LF'!#dV$!#Kz}^O2S7g!#H-/S7h!#KxMg!%v698O2S7i!&$s'!{h5!%$S:e!s@;77!s@<^!#=B;!#<'88O6S7j!s[<!vm9!v5[7iO3S7k!uz/!te:9O6O7!s$+!%'2Si2S4__p!$}B$Si2T4__p!%xT$Ti2U4__p!#cz$Ui2V4__p!#>?$VS7l!{9<!#>0$!%/D-<!#=g%f4Q24f5Q24f6Q24f7!#XT'!%??%!#M,&2!#Lg%m!#=y$O!$1c'!#=w?B!s+$S!s+$T!s+$U!s+$VS7nf0!#Yh+!#Ii'9!tA%9Q3H!#?b$o!sK-[!sK4N!sK%p!sH&!&kh'f9O2S7q!sL&S!tz'S7r!sr'X!sr4A!sH%s!sH'S!sH4!#[K%t!sH%p,1S!sC-!&Da$7u!#\2&!'_$&!&rO49!#Zm/2!tz%v!sm$!sZ$!wa$!&0Y59f6!#A#/!#<[<!vQ,bf3O2S7wQ3;f3!t+,!sG'!u:$!#Qj'!u:'x!sg-!u|'!sK,!u|&y!sK-X!sK4!vk&z!sK&!#w\&!&H#%7{!xi6!sc,!xi&|!xi6!sK,!xi&}!xi4!ug$~!sL&!xi+!s$'S80O2eO8!#DI,!#S,$!#9S$4O2!#RqJ0!#Rq1O6O6Q5^Q6dQ6gQ!&K8&p,1SQ4N!u,$Q4NQ7GO2O2f_f1f7!}H%!%0e&!sl%Q6de!sl$eQ6f!sl+!#E`+!sq-!vF%!sq$3!sq9e!#~M%f_f1Q4Q!sE1!#P,$!s$,!wn$]!s+$^!s+$!$%%S!$%a$8!$9]78!$5A'6!'I},e!$,%FrQ6\O;ei2W3BG!#LW$Wi2X3BMP!s3$X!us%n2!#WM$010121!x-/i2Y3BMS!s3$Y!sSEZ4Bag!#74$Z!sTE[4Ble!#pW$[!sTE\5Bpend!s5$\!sUE]3Btl!s3$]!sSE^3Bar!s3$^!sSE_3Bsc!s3$_!sS'1!sS6212L!zM$YQ6ZQ5^!x~&Q!+E0Dp!$\x$O2S8!+E6+!s;-3!+:d-Q!+;F:!sW-4!+;L'!s;-5O7S86!so/!#PD+!so-6TO2S87!zh'TO2O7S8!$To$Z!tO&!+'o5!t7'6S89!sR$\!sR$!sI$!sE-4S8!&=T$]!sB53S8!$Zb$^!$]FT!sk+<S8<!'Wm0!$`s$!v$'Q6T!sT-5S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2Q!#`$-8!x9?82Q83f9!#?$'!#8\+!#`$/!se+!#V=+!xs/8!wp%C!~R'!#`77!#n~4<!#n~%8DO1S8EQ!#n~'8D!s>%F!#`fG1!#o/6!#nt'!#nk,S8G!$0{9fO2S8H!#oH,vO3S8I!#oKD!s+56|f6!#`p%6O2S8JO4f6!#JZ,6!sT07Y!sC3!#K:'8K!#b#-!#K0%2Q5?!#K0z!$0N/2Q!'T/$S8L!#^aG8LQ4AQ!$0E-8M!$0E}9O2S8NQ4ZQ!tnP!#Ik$8N!#T_,g!#bI~!#U|,8N!#qR'!$0MI!#c%$8N!tkL!stAgQ4mQ5E!tI'!sr'7j!#bz$!#b|T!s+$Ri2`4__x6!s4$`!s+$!#c&7!#c,$!#bj-7!#K%%S8O!#4'$f4!|A%PQ3;f6!#c72f3O2S8!+yV%Q!$0k'5Q5IO2f6!#Xb'6Q7;O2f5!t%%R!#@1$f5!$1%%4O2O3f:!#cF7!#LS<!#cL-`!#YN'!$1//!'<4,!#5p,AO1O!'X[,!#cd1?!$-3$;!#Ih,!#civ!#7d582O2!$0_87!#7;&SO1S8T!#7;,!s7$UO2S8VQ!#bN'7beS8WQ8TQ8V!#Y~=!||$!$/ck!#3#?!%3x$!#{E&Q!&gmK!{M-!$/'+!%7$$f0O!%kJ%b!$-i8>!#;~+v!#d\I!vP<!#d\B!#;5-8I!#:?1!$&b67fO4S8X!#e&Ze!#d2P!&_Z'4O2S8YO3S8Z!#e53S8[!#4{_54Q4mQ8Z!#4{2!#f+Q!&aD$!#f+/S8\!#5bU!#5H1bf3!#4;%0Q7;!#f3'S8]!#4<%2Q5IO!sJ'2Q8Q!#fC2!#49<!z-$<!#3Y,!#3u-!$i}$!zJ+yp+01[!$#5/!#fcMp+02?!#ff$86Q8B!#E+4!#IG084Q85!#Dz/X!#Dz6X!#4<,Z!#I|/!#Du%^!#Du?8EQ!#DFR!#C}4!#Cr-!#DX%ug02L<S8_!${\$Le!si$ZO2S8`Q4f!#dL%!#D?U!#gK+!#D:5!#Ck0!#Du3!#DG6!$#Q0!~4C!#Bd~11!,q{$2S8a!#BiZaQ!#eH0!#B^|a!#B^Ya!#B^iiQ4mQ5B!#B^r!s+$!#BV?!#B=$!#B4&7T!|i$!#AO+f4!#AGzX!#AG0r!#AGD>p+01X!#AG~Q5`!#41284!#AB$!#@R?!#~:apQ4ZQ4p!z6+!#~:=ZQ1Z!#~0D!v$%Q2!#~,$YO1!s\$!u;D!#}x&B!#7C+r!#@?~!#@?2!#6t18_!s+$`Q6uO3!#6d%!#@`:!#@PD!#?;hY!#?;P5!#>}1b!#>}c!#>d+f3O3S8cQ25Q7m!#>_O@!#>_4r!#>_,!xj'up+01W!#>_^;!#>_%8Q8AQ5[Q1!'w,/!#`R&d!s>$RQ1dfR!#`M1f0!#`A%!$kM-8O!$kM18eO7i2a1z!vN$aS8f!t;&!#pS+8fg02nVS8g!vc$!tA,p+039!tD;!t>+O2O7!t'%p+027!''f/1JO6!sr,8!#b_2!tR,!sz/!uq$O7!s7$bQ4a!#A8$!%>M+2O2!vO'A!#?Z$o2f1Q1\O2Q1U!sq0:O1f1O3!#ns'2000!yG$!%Bb$U!&xL/7;O2!uX$O!#y,$ag02oOp+03;fT!$Df5!t83O2Q1\f2fDf@!#P,5:!#P,&hO1S8i!#P,,h!s>%j!#4';!~f6i!s+$j!~],S8k!~^2S8l!#P@N!'38,!#PKYZQ4s!~++m!sVBsQ!$MB0!'3@F4!#y7'UQ4vO2S8nQ25Q4v!$JO$!~;/f!'3-03>O2S8o!}d-!#7U=iQ!wR>!#8W'!':<,q!#8WJ!t$;!$7Nt!'0L,8b!$5_X5!,}r&!|$'!'-aVt!$5?[1f0O>!#585!-%N0f1O3g0313!sD/\f1!x4B1EQ!|+[8m!ziJ8n!vL/Q!z<h!#>V=8k!#>@<!'+|\]!}}B\Q4A!#Hj+!#I`a!#?-$!#I`4!tka4!#3j,!#?GN!w3,!#9|+f!#Se$8c!#47'!$bW'!$nF$!#?M@!&33/!#>+-@O1O2f7f6p+01S!&77HO5O6i2b2Hi!t~$bi2c1!s1%c!#>p9!#>2-eO7ei2d2C!'QK$dQ8d!#=F&87g032OQ!#=#-!}%-S8p!$'S$89Q8@g033l!#X+1!#x|<p+02!#v40[!#X82!$-;$!#Wh^!$VO:!#Uu$}f4Q6{!$|b-!#a#&!$dB;!$?i-!#V5~!#V5C2Q1!%gY$8q!#V5Zq!${?&MO2S8rO3S8s!#VC~!#Uc&q!tyIsQ!$U;9!$zcT!s+$!$z[?1!$b1/1Q78O2S8tO!$Tw+3!$`d+!$z,$M!#pT23!#pC$4O2S8u!s:&4!sN$!$z7b!+&T+!$c845f8f<!$z<&!s+$!#UDv!tO'3M!$yI'!s;+g035CS8v!#UVE!#Ah&O!~L,f!#SA~!$x{~!$x{9!|W%wQ!$R&V!s]&!$x{eMO!$x{4M!#C@:Bf0Q3K!wY,i!$xzZ!t:%!yD,8v!tA&eO=Q5^Q8:Q8?Q5[Q2dQ2f!s+$!#:<%!+1%+!$5?7f0O2S8x!#D2$!s3%y!#Py%2Q8g!+Ds-!#v{$S8z!t,+!#Qr$!t0=8xQ!st,!+0C%fp+01F!#Qh0!sh=3X!#Et&fO2S8{O7!#lV/9!uW@3XQ8{f:!#4:'!sQ,!#lb/!sg-!#yy+3XO2S8|O!$2PN=!#Q4&}O!'K>,8}O1O2!#m&G!#<C9!$jR350!$jC-f5Q7X!$k_0!#lC%5!s647\!$jsH!#<P~7MO2S8~!#<KZ~!$j~,!sv$36O2S90!$js~!$js,8!%8lN8~Q90O!$js;!$jXZ!s+$!$jP?25f1!#<E+!#<]15!s>%!#<I%!$-B,4O2O2S91!#<l&!#<[+f5!#<Z'!$j<a3X!}#/!#<d8;!$j6~Q5`!tP-8|!$,?88!~&&92O1S93!~,,!s7%4O2S95!$,?/Q93Q95!#=8DY!#45,b!#=9I!t%<!$hK~!$hKX54O3S96!}g$!#=<58\!$gX]!'`v$0f!w_$7!#<u2!{/-!{,$8!#YFEW!zN0fe!#Y@[0O?i2e2Zi!s6$eQ8z!#;-&8:eQ5^Q8;Q8>!$$33!+Gy+!#<&3U!vo$HQ1Eg036!{S$g0371!z_/Q1UO!$_3$c!#OW-!$VJ+!#;-/Q!#;-59!~R$O!$$^g!z1&!$EZ7gO2!$F4+8IO3S99O!%6K8!$%5'6tQ!'rC$!$$e\8!$F'%8O2O4f8Q6|!s,$!sQ/8J!$$B-f8!#QK2!s|9!s6%!t&$7O2!%$B0!sF+5?!su1O!$%G~!$%GG!#R8$9:!#<kY9:!#<k21KO2S9;!#<k~!#<k,9:!#<kM9:!#4D&!tx%WO2S9<!s4'eO2S9=O3S9>!#=7<!#_GV!#kl%!t4%SO2S9?!u''!#`F_!uJ%;Q9?O3Q4mQ9>!s}4!$l>8:!%8w$!$'Mdi2f4__x!#IF$fi2g4__x!$bg$g!#7V3!s%5bQ25f5f7!#4A$7!$F]$!$GM&!sE&7f8!sE%8Q26f7Q98!#Ub27!#Ub$8!#8G'!sP$5f6O2S9@O2f7!#8c&1Uf5O!'&y&9@!sc$!~g$3f=!#@R7!#@^N!$,,$f!s+$g!#@p1Q!#@m32nQ!,,C'!$,=%1Q!+`]3!s>%O2O1S9A!#AI2p+01H!%$?$>!#:B,!#ASv!#8v68U!$,]%W!#W0JT!#9},b!$'L~!$'L%1!#9t099!$Dk@!#7~65Q5?O4f2Q7Z!#8J;5!#9:$5!$:EN!$wq:^!#B2J!~Z%=!#L_&LO2O3S9BO!%'_<!#4g[9<!#4\l54Q9<!#4\%!#n/3!$Ea$!#Lkuf5!#ZL'26!#b<$S9C!#ZU/1Uf3!~y,CQ9@!$F-$91!$-F6!#LPL3R!~I3@!~I:@!~I'!|4-ep!,Oo&K!#Lo/!$-sP1kO?Q8;!#EK$<Q8=Q5^Q2`fQO!,SC+!s3&!,EbK37O1O8S9D!#Yk$QO3S9!#7x$JfQ!,@U&S9FQ2QO2S9GO2S9HO2Q5^g038QS9IfQO1g03:0S9J!s2&;Kg03<f!#G4+g03>7Q9I!#F]%Q9J!s0&p+01dO3f9f8O7g03>R!s[0?j!s[C6O4Q5^!ur-9Hg03@!+MN%!ss,p,3HRLp+01`!#Gv$!%14-1bQ25g03A]S9K!#tA'g03C1S9L!#Gi$!%LU%!%1V%3D!+NX^f3g03EX!we@!'&M7;!#Qr&MO1S9N!#Qr,!s7$OO2S9P!#7g;7lQ7nf0Q7rQ7sQ7tQ!$~Q$!$}w%!$~V'2<!#=0$S9Q!$~&f!$}x%!%#]+!$k5%S9RQ!${8$9O>!#:x,!${:$!#L]$9K!#X9+!wO4!${RY8Q5^Q9EQ9GQ7dQ!{_&!y<'+01\Q!%7T$!s@%8fQ!yF55g!|kJ:O1O8!%7}-H?!s]G;O1f3Q9NQ!x;F24Q!%,`$!%,A$!%,0&!#O|/9A!#Oq&O2!xi,!xMf9R!tH$x!s+$y!s+$z!s+${!s+$|!s+$}!tf$!%%,%!tf1O!tf,!s$,eO:!x}4!w8L<!w8$!%%be9FQ2Q!%$t,b!%$n-26!#5q%!u#$f>f1p+01Z!%$y79F!%$y&!sM&Y!sM7!%$y'8<e!$<M%!$>I$!%$;'8C!,GT18^!&Tp7!$=C/!s='!#l[-!#V^$!,2P394!#:z+!/Ey$9SO!,+{2!s9%5Q2m!#V^,!s$%!u>$ap+01VQ87Q8pO6Q8=eO!%'P1!&X'Vp!$yL@?eQ6YeQ5^!uC&1u!sW+!&X08!sE+!vF,S9T!sE'm!sE+!&X7+S9U!&X3$!t5$9TQ9Up+0!$BR$`!uO$6Z!ua$Q5^Q6WQ6X!vt$2Q1EQ!&\k,g03Fj!&L{&fX!#Je+5=!&\~$f3fD!#8F5>!#8F&VO1S9W!#8F,V!s>%X!#3-&sf7!#na,f!$FF$9Y!#HB;!#H0/!%DM=6|!#YB/1Q5?!#GDD!#UeV96Q4Z!$44+S9Z!#EfGB!$fF37O2S9[!$dW&!%g>5!tm;!t@Vq!u0$[!+Fq,!$B<O!s+$!%fJ<!#S$$97f!#Fb%7m!#3F$!#SA+!#dF%\f3!#SC'3!%~K+4!#OR&!#4]%!$C53!#F|4!$6%/!#RK+7f=O1f>f:!$5z/!#Q`%i2h!%}+%1!s7$hi2i!s7&!+P4$ii2j5cstr!sF%j!#9D/9WQ!{+3!zu>!+G--1!$$AW]!#Lt+]!$?9Ga!$pT1f0f@f;O!+R_-!#IEF!uln1!#ltW!}3F!$Ul'9!vD,9!$t1HC!zr'5Q97Q2=!zN%9\!#kv9f0Q27f?O1f@f:!$%yS!vj0O=i2k3Haw!tV$k!s+$7i2l2H!%:2$li2m2H!%8g$m!s+$!#>6$!'`~$2fEO4O4i2n3A4!uS%ni2o3A47!s3$oi2p3A4!$Vp$pi2q3A0!#mh$qi2r3A3!s3%ri2s3A2!s3%si2t3A4!|9%ti2u3A!+hB%ui2v3HFM!s3$vi2w3Hag!s3$w!#;n$i2x3Hms!s9$x!s+$Li2y3Hg!%;L$yi2z3Hso!s3$z!%;YD{5Hfil!%<]${!sUE|3Hf!t7%|!sSE}3A1!s3%}!sSC!s+$x!%='>!sL+4!sr7126!sL15!sL=i2~1e!vX$~i303MHmpB2130i311T!s1$1i323HINpB0132i334HOUT!s4$3!s~+0!um:345Hstr!y_$34!vDD353HPB!sS$5!sSE63HHD!sS$6!sSE73HPV!sS$7!sSE82HW!sR$8!sRE92HS!sR$9!sRE:3Hsp!sS$:!sS?!{-$3;3Ho!zJ$3;i3<3Ha!{-$3<!w;E=4Eout!sT$=!sTE>3E!&7n$3>!u8E?2Lh!sR$?!sRE@2L!uc%@!sREA2Lw!sR$A!v7EB2HC!sR$Bi3C3H!%J0$3Ci3D2MF!s2$D!t?EE3HAG!sS$E!sSEF3HR!z$%F!sSEG3HR!tn%G!sSC!wcEH2Z!xe%H!sRC!s+$e!sxEI2Zs!sx$I!sxHd!ugEJ2C!xV%J!sREK2C!xV%K!xVEL4HGR!s`$3Li3M2!%OT$3M!t4EN2!%OS$3N!sREO4H!%OS%3O!sTEP5H!%N}&3P!sUEQ5Hlen!w6%Q!sUER3H!%O#$3R!sSES3H!%O#$3S!sS'!%O#:i3T4Elb!tV%Ti3U3Eh!s3%U!yGEV3Ew!sS%V!sSEW2H!}E%W!sREX2H!#8:$!%Tn'10!u6;Y2P1!sR$Yi3Z3P12!s3$Zi3[3P1!s@%[i3\3P!#<S$3\i3]3H!u[&]i3^3HDI!s3$^i3_1X!s1$_i3`1!#::$`i3a2m!so%ai3b4reg!sc%bo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bd_c : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_lookahead X < 2 ^ 31 -> getr regs 19 = zw (S + 5932) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfbc)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_flush_pending) : word) M s6u_rom)
    /\ DI m1 M (Defl6_5b_free.bd_reset (set_slid X 0))
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrU.f_deflate + 0xfdc)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  (* zlib 1.4 (       ): CLEAR_HASH ends with slid := 0, so the reset state is [bd_reset (set_slid X 0)] *)
  intros regs m1 m X HDI HRG Hlk P19. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6u_lookahead C180. unfold Defl6_5b_free.bd_reset.
  change (ds_lookahead (set_slid X 0)) with (ds_lookahead X).
  (* 1.4 (      ): first `sw zero,28(s3)` (slid := 0, S + 5960, DI_st_slid); insert goes through s3 = S + 5932 *)
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [El|El].
  - rewrite El in C180.
    run4b (HPINS ++ [(19, EAdd (EVar 32%nat) (ELit 5932))]) 16%nat [false] [RVal (ELit 0)] NoBounds (@nil Z).
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes (wbytes (wbytes (wbytes ?M0 (zw ?a0) _) (zw ?a1) _) (zw ?a2) _) (zw ?a3) _) _) =>
        pose proof (DI_st_slid _ _ _ _ _ _ _ _ _ _ _ HH m1 M0 X 0 a0 HDI ltac:(lia)) as HD0;
        pose proof (DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a1 HD0 ltac:(lia)) as HD1;
        pose proof (DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a2 HD1 ltac:(lia)) as HD2;
        pose proof (DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a3 HD2 ltac:(lia)) as HD3
    end.
    ex2. split; [exact Hms|]. split; [rewrite <- Defl6_5b_free.bd_reset_eq; exact HD3|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - pose proof (sx32_u64_nz (ds_lookahead X) ltac:(lia)) as Hsx.
    run4b (HPINS ++ [(19, EAdd (EVar 32%nat) (ELit 5932))]) 8%nat [true] [RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_lookahead X].
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a0) _) _) =>
        pose proof (DI_st_slid _ _ _ _ _ _ _ _ _ _ _ HH m1 M0 X 0 a0 HDI ltac:(lia)) as HD0
    end.
    ex2. split; [exact Hms|]. split; [exact HD0|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma bd_d0 : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> cs_avail_out (ds_strm X) = 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfdc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf20)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 12 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Ea. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) Z32. rewrite Ea in Z32.
  run4b HPINS 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma bd_d1 : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> cs_avail_out (ds_strm X) <> 0 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfdc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 12 = zw (cs_avail_out (ds_strm X)) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hav Ea. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) Z32.
  pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
  run4b HPINS 8%nat [false] [RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [cs_avail_out (ds_strm X)].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma bd_e : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> flush = 3 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xfec)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xff4)) : word) m s6u_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hf3. open_min. rewrite Hf3 in P11.
  run4b [(2, EVar 33%nat); (11, ELit 3)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma x68_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 12 = zw 0 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0xf20)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0xf28)) : word) M s6u_rom)
    /\ DI m1 M (set_last_flush X (-1))
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P12. open_di HDI. open_hregs HRG.
  run4b [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (18, EVar 34%nat); (12, ELit 0)] 4%nat NoDirs NoReads NoBounds (@nil Z).
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush].
  ex2. split; [exact Hms|]. split; [the_DI|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
