(*                   (zlib 1.4): the P twin of flush's 1.4              (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel
  RefFlushPend1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_4p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p Defl6_4p Defl6_5p TrStored6p Memset6_runp.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Defl6_5bp () := KReplay.lz_vm "#$nuC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[4D17b3D6P9DeflKit6p2DI!suj6Apip8DEFL_K6p!s{e8!s{$_1p4FR64C8!svZ5Hoare6ret_okC!wfk9SendModel4BINVC56Stdlib6ZArith6BinInt1Z3mulC!y'x>ds_lit_bufsize!|Z>Z02!tn<2le!tmy:ds_pending!t/l5Trees?tr_stored_blockK!}LC2I!v:?0!vX@1!~R25Logic2eq00!zP\8PropExec4getrK!#3~C1K!tR74True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2zw!{M=sub!vH83and00!tP_7BitsLib2BR!#3Z`2DP5DPImg5psegs!#6CoFd!supRZ!}Ky9ds_window!t-y7ds_prev!t+}head!t+}strm!w@~_siz!#6my<ds_hash!t1$!#4b9x00I!#4bZ6CatSim6msteps!#5Sgmkst!|De6Segs6p7s6p_rom!#C%;3nat!#47`6MemRel4cell!#5_<add!sC<6of_nat!tr<4bool!tsa9!#7V$Tac6reg_in!w$e:TrStored6p7SB_CLOBK!u8A2!#8>f6BR_out!sq_8DSLayout;dsl_scalars!swh:dsl_arrays!#E%lTreeM!s0$tree_len!t{i9dsl_pendA!{ef9!s7$!w`c!ss&6mapped!u\h8dsl_SIZE!sth=p!#F<&_bufC!#@i7no!uzg5cell!xWi8p!#=t%K!#5\?2!sEA1!{8l6ZIface7arr_len!s~xge!#3%h6p!#@H$!srjhea!{=aZ!#4i&z!#4iq6p!#@u$!tkg9zsl_inpu!#=_e<DeflBlkApi6p8zsl_outA!#G}n6RZmisc!syo3CST!uqr5rod!#Y5f!ts-GDo!}2s3arr!#FHx8cs!yi&!#U-;length!tMy:cs_out_!#L4{<cs_avai!{F$!xUo<region_facts!#Ew<po!#Tu<2lt!~vh6zp!#CBc!sr'5zp!#FEg!vG,5BRH_!#7D_!#Ez&3BRH!#N'8or!#K3g;sub_franges!#3niSlow6_1p6wf_lb!#XUo8apart_ijC4!yw&9micromega;ZifyClasses;rew_iff!|s$!v]2Peano2lt!siB5mkre!#NE34Znat5Nat2Z6inj_ltK!#`M:1!sb>9is_nonneg!|8<>pow_po!sN'I!#`0<0!sj<:pow!sf9!#5B+:comparison!sp>7!sL%e!#NV<list01I!vs5:ZM!v~,!s|$!xs$!#oS=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#U,A1!sxA=!sx0C!xo<4fin!#6|_:FillWinMem5apar!#>h,5Lists7ListDef3nth!xk=prod!#vJf!#CD/:zr_!#<v$sK!tHA!#lD83an!sA5!}232!}2@2!|lF8!sJF5!zhI3!{ZE2!sIE!slF7!ul@!sgF5!ukF6!sJF3!#8<75False!#>4g:in!#>3'<!#=5g6_5bp3FXG4Walk4Ftsb!vNE4!#sb@;bv_unsigne!#ode:Trees!|R%call_frame!#Yo79!w0$_i!#4_=!#xI&1!wTf<disj!#Bcl!#d}-tsb_src!tsf@!#DW,_hereC;!tw_2DP2Zd4DS6p9ds6p!#_?$!#EWn4p7BR_self!vqpCA6P_TR_STORED_BLOCK!#~==N00!{KA5bv_eq!zE88eq_ind_r!v6vback!#Laoin_Fd!#G39x01!#3mw:tsb0_siz!#L&s8ds!s~&!uH77f_equal!w|<tran!sa96eq_sym!$7,x5cstrm!$6}p8RZ!sC%!s{o6in_GDoK!#Cu?!#JL/2!#>jC5Psatz!#<N7!sO82!tLN1!s{K5!sOK7!{wx9!{w%trm!t,~head!t,~prev!t,x;!t,$!$,t%!#;Wd>cell!s<%!#_O_!#c2@set!$,ip!#e5%8arr_fill!~5e8Callee6p;memset_clob!#41o!#wk$_i!#f/;3fs!#m7r3ZRF!t>=snd!#3EM3!~tK4!#GZ=3Pol!$Jm>1Z!t6F3Op201!$F%a;!$F%$_even!$Md@3Sem7reg!#vCb7MemFill6fill!#}e`!sq'5ms_bb!spg<sam!~a$side!#VuiF!sz/!#3k~!$Hw&!$#r-!#xSfA!$/7,!sE%!#FCq@!$/C$!v:,!#S^E7!#8Ee?cell!tE-!syg!ss+!#Dg%!#Nle!sy,weaken!#Ec;in!$8]<3ltb!#<yw>!vc$2_!~,%0!t2x@!#;$&_head_eq!#<1r<!$,L%!#<5$!wzffield!yqj!#u4':zsl_l!s1$!svh8zsl_va!$2oa!st0!$5jc!st'A!ub,_within!$@x<to_na!#6Oy9!#}y$!$-4g!#]M$Rod6pAtrees_rod_clear!$'Kf!#A&/;got6p!t'%!wW`!u&'E!u$2!sI%!v3p3R6p!#5375proj1!#9lq9got!u;&!tB<2!tBsrom!vWk!#G{,dsh_rom!#Iwn8IMG6P_LO!szuHI!uso6GD_img!syo5in_GD!#D,iAcell_!#D2-".
Local Open Scope Z_scope.
(* [comment removed for export] *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
(* [comment removed for export] *)
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.
Variable SSAFE : deflate_state -> Z -> Prop.
Hypothesis SLOW : deflate_slow_run6p ROM SSAFE.
(* [comment removed for export] *)
Hypothesis MEMSET : memset_run6p.
Hypothesis TSB : tr_stored_block_run6p.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p FR64 := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p FR64).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p FR64).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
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
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold FR64; lia)) as H2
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
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold FR64; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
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
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.



(* [comment removed for export] *)
Definition dfC5b : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0x70)); (addr! (AddrP.f_deflate + 0xe4)); (addr! (AddrP.f_deflate + 0xf0)); (addr! (AddrP.f_deflate + 0x11c)); (addr! (AddrP.f_deflate + 0x170)); (addr! (AddrP.f_deflate + 0x1a0)); (addr! (AddrP.f_deflate + 0x1cc)); (addr! (AddrP.f_deflate + 0x320));
       (addr! (AddrP.f_deflate + 0xcc4)); (addr! (AddrP.f_deflate + 0xccc)); (addr! (AddrP.f_deflate + 0xcd4)); (addr! (AddrP.f_deflate + 0xd44)); (addr! (AddrP.f_deflate + 0xd98)); (addr! (AddrP.f_deflate + 0xd9c)); (addr! (AddrP.f_deflate + 0xda4)); (addr! (AddrP.f_deflate + 0xe4c)); (addr! (AddrP.f_deflate + 0xe54)); (addr! (AddrP.f_deflate + 0xf50)); (addr! (AddrP.f_deflate + 0xfcc));
       AddrP.f_flush_pending; (addr! (AddrP.f_flush_pending + 0x24)); (addr! (AddrP.f_flush_pending + 0x48)); (addr! (AddrP.f_flush_pending + 0x90));
       AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_deflate_slow; AddrP.f__tr_stored_block; AddrP.f_memset] [].
Local Ltac run5b pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC5b fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bd_a : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> getr regs 10 = zw (bs_code block_done) -> flush = 3 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd44)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw 0
    /\ getr R 2 = zw SP /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xde4)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P10 Hf3. open_di HDI. open_hregs HRG. cbn [bs_code] in P10.
  rewrite Hf3 in P20.
  run5b [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 3); (10, ELit 1)] 20%nat
    [true; false; false; false; true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition Ftsb : franges := [(S, ds6p_SIZE); (PB, PBL); (SP - 32, 32)].

Lemma tsb0_window : forall s, ds_window (tr_stored_block s None 0 0) = ds_window s.
Proof. intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s None 0 0). Qed.
Lemma tsb0_prev : forall s, ds_prev (tr_stored_block s None 0 0) = ds_prev s.
Proof. intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1p.keeps_prev eq_refl s None 0 0). Qed.
Lemma tsb0_head : forall s, ds_head (tr_stored_block s None 0 0) = ds_head s.
Proof. intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1p.keeps_head eq_refl s None 0 0). Qed.
(* [comment removed for export] *)
Lemma tsb0_strm : forall s, ds_strm (tr_stored_block s None 0 0) = ds_strm s.
Proof. intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s None 0 0). Qed.
Lemma tsb0_sizes : forall s, DeflSlow6_1p.ds_sizes (tr_stored_block s None 0 0) = DeflSlow6_1p.ds_sizes s.
Proof. intros. exact (k_tr_stored_block DeflSlow6_1p.ds_sizes true true DeflSlow6_1p.keeps_sizes eq_refl s None 0 0). Qed.
Lemma keeps_lookahead : keeps ds_lookahead true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma tsb0_lookahead : forall s, ds_lookahead (tr_stored_block s None 0 0) = ds_lookahead s.
Proof. intros. exact (k_tr_stored_block ds_lookahead true true keeps_lookahead eq_refl s None 0 0). Qed.
Lemma tsb0_hash_size : forall s, ds_hash_size (tr_stored_block s None 0 0) = ds_hash_size s.
Proof. intros. exact (k_tr_stored_block ds_hash_size true true DeflSlow6_1p.keeps_hash_size eq_refl s None 0 0). Qed.

Lemma call_tsb : forall regs m1 m X (ra' : word),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X None 0 0) <= PBL ->
  getr regs 10 = zw S -> getr regs 11 = zw 0 -> getr regs 12 = zw 0 -> getr regs 13 = zw 0 ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_stored_block X None 0 0)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_5bp ()) [] "#3_Vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003n!sW%5TS1Cp,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Dg0088S1Ef3f2f1O<g009Hf1O1g00:Ng00;fS1Fg00<CS1G!sf$!sB$=hS1HQ!u@%IO2S1Jf3O2g00>FS1Kg00>bg00@CS1Lf4g00AbS1Mg00BDS1N!sh$BbS1OQ1OO4O1Q1J!sc$C@S1P!u?%CZS1Qf8g00DaS1RQ15Q1H!vc$!w0$SO1S1Tg00EDS1Ug00E`S1V!sL$TO2dO!t[%FCS1Wp,1SO1O3Q!t%$Q1Qf9Q!sw,1!sw&XO1S1YQ1UQ!sm&Y!sm&Q1WQ1O!sg1:Q!t`02!sm$!xK&ZO1S1[O1S1\!st-\!st>;!t]1!sg$]O1S1^!sg-^!sg><!t]1!tW&_!sd-_!sd,g00GMS1`!xu$!sY$!z9$aO2S1b!s~1=!s~-3O1!sv-!s7%!s{&f9O3f9Q!z6HQ1DQ1Ef=f<f;!z+$GjS1cg00HES1dg00ILS1e!vw-!vz%!s+/!s%22Q!w4%fO1!s$,S1g!s5/!s9%h!s}7!s/%gO1S1i!sW3j!tV:!sO4kg00JY!ui=O6S1l!v61Q1Jf=f<O;Q!uu$KhS1m!v^M>f=g00M7S1nf<!|]$NWS1o!s2&P5S1p!s2&QSS1qf<O1O?Q1c!xJ$Ng00S1S1rf<O1Q1r!~4&O3!sG/TQS1s!sG%s!sG-PQ1NQ1G!s?%!~n'O3O2O2!}$$V4S1tQ1>!s%$tQ1B!s%$cg00VNS1uQ1eg00WWS1vp,2fxfB!yy$<!w/1!w8/!xV/!xq/7O1S1wO1S1x!wT1!wb3yQ1UO3S1zf@g00X^S1{O5Q!tN'1f>f0Q1{O5!uu&!{'NAf0Q1Lf?Q1MQ1NO1Q!#4~&<!sp$Ng00YoS1|!s1%ZNS1}Q1efCf2f1f0O5Q1KQ1bf3O2S1~Q1Kg00[VS20f4g00\3S21f!|s$!tB$O2S22Q!sh%6f5f4f3O5!#8S$!#8Y%23!s/%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S24Q1Pg00\SS25g00]3f0g00^@!x9$_UO3S26!~m,3f1O2S27Q1QfDf1O2O!t@+31r!t&$!xw&i242m'pB0124O2i251R!s3$5O2f0Q1dQ1eQ1hQ1jQ1kQ!|$7?f>!|$$Q!{{OAf@Q1nf?O1Q1o!s,%p!s,%qf?!{g0Q1r!s?%!{b6Q1s!sB%!{]7?!{]7!tvSBfAQ1nf@!tv%!s,$p!s,%qf@!tv4@!tv>@!tv;@!tv5Q!}N7Q!}I$!{t+FQ1zfDQ!|02B!|0\E!|0%C!|0;Q!|'$!{<&G!{~+!{0'!{'%!z~%!zy&24Q!zQ+!zH%H!zH/!zC/!z='!z8/!wlNDfCQ1nfB!wl%!s,$p!s,%qfB!wl4C!wl>C!wl;C!wl7!s{-D!s{>D!s{;D!s{3!xgGJQ1zfH!xg3F!xg\I!xg%G!xgHK!xgYL!xgO!vq'F!vq>G!vq;G!vq5!s]-H!s];H!s]1!wNGNQ1zfL!wN3J!wN\M!wN%K!wNHO!wNYP!wNUsfJ!vS;K!vS1g00`5S28!#9$CMfLf=!uM$g00a@S29!sY/fM!sR'fLO8!sK%bQS2:Q1e!sB%fLO4!s>%caS2;fLO1!s5%e>S2<!sM'p!sM,fMS2=!tY+fM!wc$g00gZS2>!sz%g00hdS2?O3S2@Q1cQ2>fMg00j2S2Ap,1pO1Q1JO3S2B!#Lc$kES2C!v&$A!s}&0O1!x&$@O1S2DO3O1S2EQ!sK'fOf1O1Q!s?'F!#<}&61x!wO$6!wO%!s$'!tQ$!v61N!v6+M!v6$Q!v1%!s=$fM!ub$Q2;fM!v+$Q!v#%N!sV&!sC%!uz-N!z_%2>!sf%Q2?!s7,Q!uh0!yT$!u>-P!u>-!y_-!u60!|NGSQ1zfQ!|N3O!|N\R!|N%P!|NHT!|NYU!|NN!x+2P!x++O!x+/Q!x+$P!x++P!x+/Q!sV$P!x+5Q!ws+Q!x++S2G!s:'!x/1S2H!x23S!zJ0I!x5=!tu'R!tu$Q!tu+Q!tu/R!tu$Q!tu5R!tu+R!y{3R!y{AT!y{D!yyGWQ1zfU!yy3S!yy\V!yy%T!yyHX!yyYY!yyO!wb$T!wb$S!wb+T!wb/U!wb$T!wb5U!wQ+U!yY-J!s:'!yY3K!wh3W!yY0L!wk;!t`$U!t`/V!t`$U!t`5V!t`+V!yD3V!yDAX!yDB!yBG[Q1zfY!yB3W!yB\Z!yB%X!yBH\!yBY]!yBO;fW!wM/Y!wM$X!wM5Y!w<+Y!wM3Y!y+3M!wP3[!y+0N!wS9!tQ'Z!tQ$Y!tQ5Z!t@+Z!tQ3Z!xxA\!xx@!xvG_Q1zf]!xv3[!xv\^!xv%\!xvH`!xvYa!xvO!wA$\!wA$[!wA5]!w0+]!wA3]!wAA_!wAB!t61^!s}+^!t63^!t6A`!t6>!xOGcQ1zfa!xO3_!xO\b!xO%`!xOHd!xOYe!xOO!w+-`!vs+a!w+3a!w+Ac!w+@!sh$b!sy3b!syAd!sy<!w}GgQ1zfe!w}3c!w}\f!w}%d!w}Hh!w}Yi!w}O>fd!vo3e!voAg!vo>!sf$f!sfAh!sf:!wUGkQ1zfi!wU3g!wU\j!wU%h!wUHl!wUYm!wUQh!v\Ak!v\:fV!#]ROkfjQ1nfiO1Q1o!s,%p!s,%qfi!#]R%g00k^S2OQ1efkg00lgS2P!ti'!#r>$g00n5S2Qg00nTS2R!s8$o3S2S!vU$nfjO1O2g010KS2T!s:/O7!yD$!t''11cS2U!t''_Q2Q!s%$RO1O1S2VQ!sw&o!sc%Q!sr&o!sr92oS2W!sr-!se+p!se1p!se-g014;S2X!sj'5LS2Y!sj%!v`&1SQ1q!sX$6!sV%6XS2Z!sV$!sH$!sD'!#UT$17gS2[!sA23!sA%9?S2\!wrMlfk!sg'<g01:RS2]!sK$!vk&!u~&!uF&!sQ'5O!#G6'!#5AHpQ1zfn!|j3l!|j\o!|j%m!|jHq!|jYr!|jO!y6$mQ!{&3!z#'!y;'nfl!y;/!s5&!yz/nQ!zi0!z\-m!z\1m!s`6!zW:!s`0p!s`0X!s`&!zM7m!zM&Q!zH%n!z,+m!zH&Q2[!s<2!#85$!z>Nofn!sb'<Q!z9-m!z9%!s,$!u$$!sL'!z92!us'o!vU<n!vU1n!vU3o!vU<!s`0p!s`0X!s`&!vU7n!vU1o!v?+n!vU-!s<1!vUTpfo!sb'!vU0n!vU%!s,$!u$$!sL'5!}fQtQ1zfr!}f3p!}f\s!}f%q!}fHu!}fYv!}fTq!yK<p!yK1p!yK3r!yK<q!yK1q!yK3r!yK9q!yK1r!y5+q!yK-!s<1!yKTsfr!sb'!yK0q!yK%!s,$!u$$!sL'5!|x7s!uq<r!uq1r!uq3s!uq9r!uq1s!u[+r!uq-!s<1!uqTtfs!sb'!uq0r!uq%!s,$!u$$!sL'5!|<OxQ1zfv!|<3t!|<\w!|<%u!|<Hy!|<Yz!|<Tu!xg<t!xg1t!xg3v!xg9u!xg1v!xQ+u!xg-!s<1!xgTwfv!sb'!xg0u!xg%!s,$p!s,%!sL%5!{X0!u5$w!u59v!u51w!tw+v!u5-!s<1!u5Txfw!sb'!u50v!u5%!s,$p!s,%!sL%5!ztM|Q1zfz!zt3x!zt\{!zt%y!ztH}!ztY~!ztO!x'$y!x'9x!x'1z!wm+y!x'-!s<1!x'T{fz!sb'!x'0y!x'%!s,$p!s,%!sL%5!z8-!te${!tO+z!te-!s<1!teT|f{!sb'!te0z!te%!s,$p!s,%!sL%5!yhJp+01AQ1zf~!yk3|!yk[p+01@!yn%}!ynGp+01B!yqXp+01C!ytO!wg$}!wQ+|!wg-~!s<+}!wgV!uj%~!se'!wj0}!wj%!s,$p!s,%!sL%5!yO+[!sf$!tP+~!tPZA!sm$!sh'!tS0~!tS%!s,$p!s,%!sL%5!y=LEQ1z!w8$!y@2!tH$!yC_D!yC$!xu$!yFKF!yF\G!yFO!w^$B!w^'!u_$!waZD!vX&!sk$B!wd2!s:&Q1o!s0+p!s0+!sX+5!yC&!tGQ!tL%!sm&C!tG6C!tG+C!tG+C!tG+CO1O5!y7JI!y7&G!y76E!y7_H!y7+F!y7KJ!y7\K!y7O!wRQG!u9&!vx$E!wR$1cg01;bS2^!sG$O1Q1c!sz&!s6+Q2=g01=7S2_!t1@!t#&FO1O8!vU$!si%!zm%>!w`&!$T4&DO2S2`Q1DO!#b12!x9$!#pT@!yX1G!yX+G!yX+G!yX+G!yXNM!yX&K!yX6I!yX_L!yX+J!yXKN!yX\O!yXK!sH%f0Q!xl%I!xl2J!xl'Q!xgII!xg'K!sd%!xg-JQ!xZ=L!#v0B!t`,K!t`RJ!t`'!wA$K!t`/K!t`>M!#rT>!z:1K!z:+K!z:+K!z:+K!z:NQ!z:&O!z:6M!z:_P!z:+N!z:KR!z:\S!z:S!xK,M!xKRM!xK'O!uR$!xK/N!xK>P!#wyB!tNKN!tN'P!tS$!tN/O!tN>Q!#t]<!yq1O!yq+O!yq+O!yq+O!yqNU!yq&S!yq6Q!yq_T!yq+R!yqKV!yq\W!#5,T!x9KP!x9'R!v1$!x9/R!x9>T!#ypA!w:%!sf=U!#yp:!xw1S!xw+S!xw+S!xw+S!xwNY!xw&W!xw6U!xw_X!xw+V!xwKZ!xw\[!xwU!wQ$U!wQ>X!wQIV!wQ+V!wQ+V!wQ+VO1O5f0!sZ2W!sZ+W!sZ+W!sZ+W!x,%!$Sd&!#rR&!tb$O1O2Q1FQ1_!$Tp,2S2a!wj&!sX/o!sX-!$UD6!#__&!sM-s!sM2g01>GS2bg01?[S2c!tp&XO!v9$!s5$!sW&1S2d!t'00Q21g01A:S2eQ1Ng01AZS2f!sh/O2O1S2gg01C;S2h!sA/S2iO2!sk%Q!sf$Q!sa%!t<'O2S2jO1S2kQ!s_%!tU,lO2S2m!tZ&KQ1OQ!sr$1KQ2kQ2g!y-%O!#]vJp+01^!|2&\!|26Z!|2_]!|2+[!|2K_!|2\`!#JdM!z85Z!#es$!y~<[!y~I[!y~9Q2bQ!yt+[!yt%!ye5!xx0!sO'!y[%nQ!yV+!s<$S2oO2Q!xu2o!xu,n!xu1!uH7\!uHI\!uHF\!uHK\!uH,p!uH,!s<$S2q!uH5q!uH,p!{=Tb!{=&`!{=6^!{=_a!{=+_!{=Kc!{=\d!{=[!xS$^!xSI_!xSF_!xSK_!xS,r!xS,!s<$S2s!xS5s!xS,r!zs>!tw$`!twF`!twK`!tw,t!tw,!s<$S2u!tw5u!tw,t!zJRf!zJ&d!zJ6b!zJ_e!zJ+c!zJKg!zJ\h!zJ[!x&$b!x&Fc!x&Kc!x&,v!x&,!s<$S2w!x&5w!x&,v!yy2!tN/d!tNKd!tN,x!tN,!s<$S2y!tN5y!tN,x!yPPj!yP&h!yP6f!yP_i!yP+g!yPKk!yP\l!yPQ!wY/f!wYKg!wY,z!wY,!s<$S2{!wY5{!wY,z!#3z3!t/7h!t/,|!t/,!s<$S2}!t/5}!t/,|!x`Nn!x`&l!x`6j!x`_m!x`+k!x`Ko!x`[20!#32T!w:7j!w:'!w7,!s9&!w43!sE'k!sE&!w@&!sx4!sF&!s&$2!sf6l!sfBl!sf,!x?I22!x?%20!x?6n!x?^21!x?+o!x?J23!x?\4!x?O!vq1n!vqBo!vq,g01D^!u{C5flushp,2ra!v0/,2HH!un&!xD%D!sD$!tG$!s0$g01F7S2~Q1_!%B#&!s%/!%AJ$30O1S31!s2%2O1S33O2S34O2S35O2S36!t0-Op,1SO2S37!uS$0p,1S!%:F3!%:71XO1S38O1S39!un$!s$-S3:O2S3;Q34O2O2S3!uD&g01FTS3=!vt$!$F{%!vn&0!$G4+2aO2S3>!sc+?!tw/!$<s'!s^,U!s^0@!s^+A!s^1W!s^3!$4N'!#TV$!#=g'2S3BO2S3C!sp+D!sp1A!sp3!$S,,2S3E!s^+F!s^1Y!s^3!s7&!w03!x%%GO1S3H!vo'IO2S3J!t$+K!t$/g01G0S3L!yr$!t--!s8+Q2mO2S3M!se+N!sb/H<S3O!sb,3=!sb$!s8'!#A2%2dO2S3PO2S3Q!sm+RO2S3!yN$TO2S3UO2S3VO2S3WO2S3XO2S3Y!#4K$36Q3Y!#3nI7!#3n%5!#3n423!#3n^6!#3n&24!#3nJ8!#3n[9!#3nM!v<&cQ3<Q3X!vEJ;!vE&9!vE67!vE_:!vE+8!vEK<!vE\=!vEO!v<%cQ3?Q3W!vEJ?!vE&=!vE6;!vE_>!vE+<!vEK@!vE\A!vEO!v<%cQ3AQ3V!vEJC!vE&A!vE6?!vE_B!vE+@!vEKD!vE\E!vEO!v<%cQ3DQ3U!vEJG!vE&E!vE6C!vE_F!vE+D!vEKH!vE\I!vEO!v<%cQ3FQ3T!vEJK!vE&I!vE6G!vE_J!vE+H!vEKL!vE\M!vEO!v<%cQ3KQ3S!vEJO!vE&M!vE6K!vE_N!vE+L!vEKP!vE\Q!vEO!v<%cQ3NQ3R!vEJS!vE&Q!vE6O!vE_R!vE+P!vEKT!vE\!%;BN!v<$g01IG!#Jb_g01JYS3ZQ1l!sb'Q1J!$EP$1cQ!#Id/2?O2S3[!#Cb'\!~R&1cg01KaS3]Q1KQ3[!#F}13E!#JY&^O2S3_!sV%L;S3`Q1l!#Ji4SO1S3a!#FR$bO2S3c!sC$8O1S3!#Xj%!s`:!%^e-2Q!#K;&S3eO1S3!%d@'S3gO2S3hQ1_!st@1Q!sZ/iO2S3jQ1IO3!sW'!$uQ-!wn%S3kO2S3lO2S3m!zyJX!zy&V!zy6T!zy_W!zy+U!zyKY!zy\Z!zyO\Q3m!yR&3l!vEJ\!vE&Z!vE6X!vE_[!vE+Y!vEK]!vE\^!#8~Ql!vE$_Q3k!vEJ`!vE&^!vE6\!vE__!vE+]!vEKa!vE\b!vEO_Q3kg01MJ!u,&3HWF!#^-+!%qc&!%SK'2Q3=!s5,Q!#Xr+9O1S3nO2S3oO2S3pO2g01N`S3q!#6`]Q2R!$wZ&g01P5S3rg01P`S3s!sA-!tc&O!%sQ+S3tg01Q8S3u!vu&3sQ21Q3=g01Q]S3vQ2R!#TK$R?S3w!w?$OO2S3x!$xr'!ur'!sD&!t%,yO<g01RYS3z!#]712!#u%%S3{O1S3|!#W>&1Q3{!s>%}Q3zQ2jO1S3~!sD'kO2S40g01S>S41Q1_Q33O2S4!uL+_O2S43!sU&33!ue+3!x9$1000S44!s/'!%lx$!s\'6g01SfS47g01TBS48!t,%f1O3pB0000i272Ha!y#$7S49Q46Q47!t9'!t-+!y[$7S4:Q!to&nO2S4;Q!td,n!td,o!td,<!s/'=!t#&!tO&n!tO,!tI'>!tI1o!tI3?f1Q3wg01Tfg01UL!uZ'O2Q43eS4@O1S4AQ4<f4Q!s3%BQ44g01UmS4Cg01VMS4D!y^$W9S4EQ!s3'YS4F!}G$g01X7S4G!s3+US4Hg01Y9S4I!s;'YdS4Jg01ZCS4KQ4Kg01ZcS4Lg01[CS4M!$1Y$[nS4N!yk+4Og01\QS4PQ!s<&!yc+4QO4g01]8S4RO7g01]XQ!t;&Q4LO2S4Sg01^:f0f2Q3wQ25g01^lS4TO2Q1P!s6%_Lf0f!v#$TO3dg01`8!tJ%f1O3O4S4Ui284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q3tf0i2;7__arith!s<$;i2<7__sat17!s7$<i2=!s7&5!s7$=i2>!s7&4!s7$>!s='?!s=&6!s7$?!se'@5cstr0!s5$@i2A4cstr!s4$AO4Q3r!}l$!%'9&Q!s%7VO1S4!s'$WO1S4XO1S4YO1S4ZO1S4[O1S4\!zX&!#4y&HQ1wO1S4]O2S4^Q!#3$3Q3v!~b5yQ4\Q4]!~k&!sb%_O<Q3|Q3}Q3~Q40Q42Q45Q49Q4:Q4;Q4=Q4>Q4?Q!zT$Q!zM$Q4C!z6$Q!z>&Q!z9&Q!z4&Q4H!xm,JQ!yx$Q4LQ!yn$Q4QQ!yY+!tQ%`O4Q4RO7Q4SQ4U!xL%!x@%!x7&4^f!v}%;!w:%!wW%!wc/!wX/!wO%!wG'O@g01`WS4ag01adS4bg01b@S4!#:L$NO2S4dQ2Rg01b`Q1D!#8&$2sp!#8/0O6S4eg01d:S4f!s`%!#;A&S4gO4S4hQ4bQ4d!w<+4eQ!s?%iO2Q!#96c4X!y`'RQ4X!#8z/4O1S4jO2S4k!xv:RQ1OQ3xQ4XQ4j!xl'!sX$lO<Q!#8O4!$+Y%S4mO1S4n!#8O+4m!s>%o!yC~!yC1O!yC-!u$$p!yCDk!yC]!w&&4XQ4\O2S4qQ3=Q4j!zf&r!v}9!vt%4l!|k&4_O<S4sQ4nQ!vF~!vF3p!vF$!|XEr!v;US4t!v>'O@Q4aQ!{Q+4X!{L,u!{Le!|G'X!#631!{V+!#4v%!xw%v!#5KL!wg&!{R8a!{R'wO1S4x!{R-w!s>%y!#5o~!#5o5!{GEv!{Ga4qQ4rQ4sQ4xQ4yQ!xL4iQ4uO2g01dZS4zQ!#w<$!#tS$!#U4%;!#U4-3^O2S4{!#SK$g01e5S4|!y4$!#5~%p,1SQ3:O4Q!s>1!#SC/!sC41`Q1b!x4$:O1S4}O2S4~Q4}O!w+%dO1S50O3S51O3S52O3S53Q3cQ3dO3S54!#U&%53Q!#U;%S55!s:-!#Ts$S56!s7&!%_W057O2S58O2S59O2S5:O2S5;O2!yU6b!yU&5<O1S5=!yU,5<!s>%>!yUN1N!yX3g01eUS5?Q1Nf!su$@Q!#Ca+f3S5A!yg7g01fWS5B!z'9!#6n@g01g;S5Cg01gbS5D!wR$3O2S5E!zW&S5F!sk@g01hES5GQ1NQ5E!#7c%3!vb$HO3S5IQ!t+$hhS5J!tB$!x^%_O2S5KQ10Q32O!xC$L!t?&O7S5MQ1MQ4KO1Q5MO8!|&;i2B4__x1pB012B!s}$!#z_%f0O2S5N!#]`$f0!t^&!#J<$!$/?,!w'%P!sM&1!sM&!#zi&!#IB,Bf0p,1SfcO2!}BYQ4zQ3FQ5;Q5=Q!y<S!y?8iKS5R!w;$!yE$2O2S5Sf!#43'O4S5T!#48'!yO9Q!yJ:!x`BQ!x['g01iiS5U!s4$!yQ%!&Gd%2S5V!xX'IO2S5WO3S5XO3S5YQ5CQ!x[0Z!x[,Z!x[=!xS%i2C4__x!#Ud$C!v;&1cQ!xZ-1Ff1!tD$O2S5[!xa-!xW-1Ff2!sJ+\!x^6!s+$Cf0!#V5-!#3;%fSO3!xs]4{Q5:!xsH!uR&!xj4Q!xe&Sf1!xj&!}f$]O4S5^!x`Bg01jLS5_!#31T!}~$Q5V!#:M'!y7FVQ!y201!y2+`Q5WO3O3!sy$E!xy-a!xy,a!xyC!xq%i2D4__x3!s4$D!vS,!#:Z$5!~A$!s0$\f0!xw$!s?&Qf2!$/9&f2Q1Ff3!zh&bO2S5cf1!y$9!s+$D!y-8p,1Sf7O4!y2-!#PC'E!#PZ%!u=%Ei2F!s7&!uH%F!y<354Q59Q!#5#'3cf0O2Q3=f0Q20!#;>%!$Bt$!#:B4!$HL%S5dO1S5e!#:B,d!s>%f!#4+Lp-0!zC;!#3cZ!#3`G!#9=&bO2O3S5g!z:OVQ4P!so'g!so'dO2S5hO3!z&+!z#,_!u4mE!tvUI!t`+g01k0S5i!sZ7f4O6S5jO7S5k!{~KG4__p!#;b$G!x6,!yg%!#;[$!{Q$l!|0$3=f1Q20Q5l!yq-]!sT%f1!|:$3=f2Q5QO2O2!#3x$m!|,:Gf0!sb+!#64+:!si%:Q3E!#6u$n!sK,4~!sE,20Q!#D$$2S5oO2O2g01kTS5pO2S5qO2f:!|w$9O4S5r!|z-!#7-Mg01l1S5sQ5!&NP$5tei2H2Hx!vK$H!s+$6Q54e!}A$5Q58!}A-h!}A1h!#`_%O2Q5eQ!|j~!|jtg!|j%u!|j[uQ5K!|_8!z`J!zX?gO2S5v!zX1v!w0-!z9<Q!y&[Q5te!xm15!xm%6Q57!xm-j!xm1j!#?+%!xm~!xmzi!xm%w!xm[w!#=Z$!xmxiO2S5x!xm1x!w0-!xm~!xm+6e!td-!#4s&!xj+!#4s$!xbV!ug-!#C`;!s+%]!#IC-f3Q5SO4!y/x`!xq0S5y!xtN`!#Ci07O2S5z!#Cd%!#C^,{!#<]C!#;=85O6S5|!s[<{!s^;6O6S5}O7O7!zKND!zQ%i2I4__p!#K%$I!wy3!#;X&0O2S5~!x{%5\O2O2S60Q3]f4!#;~+2f1O2S61!{'%5c!sL%2f5O!#E2=!{/%!s+$If0Q5q!ss%p,1S!#<2,;!sr%3!#Kf6:f9O6!{mk7eO4!s$,Q3Zg01m?S64p!$2Z-S65eQ65Q4z!#=h&}Q1b!#H/$1b!#NB,!#Yv$!#=w$3S6!%XN$>p+02d!s<,7Q!#\k-4~!sn'p,1S!un%8!sE'E!sE-!#]=,O2S69O2S6:O2S6!#Zj8!$jD%S6<O1S6!#Zj,6!#Zj$6!#Zj`Q!#Z[+!}do!#w3+!&lY1]O1S6?O!$X}+6@O2S6A!#Mz/!#F>GL!#7{5!tx\4}O2S6B!#[K$nYS6CQ!#9}-1aO2S6DO3S6!trI6!tr3!~?C!}k+Q6@f0!yB$f0!#[O04}Q1`f1!t[&F!yf%6F!#[M92spfh!#[N^66Q6;!te,4~!#9M+!#Fp$!zk6e!zk'GO1S6H!zk-G!s>%I!#9|R!#?f=!#9v$@f2!#Vi+2!#\F,6J!#:#x!y1%!y7&!#9F$4O2Q6DO3Q6BO3S6K!#@;Y6K!sg$!#:/+6L!#:/Cj!s@<!#:-;6LQ!#9k%!#9mNG!#9_$i2J4__p!#Wo$J!wj3!yA%1`Q6F!|a&M!#E_/6M!s=&N!yW%]f3!#:'0Q1`Q1`f2!{K&O!sU&P!#BC/6P!s=&!#OL$!%g3%!#BK:!#:B$!s+$Jf0Q5pQ5nQ63!|0%!#9{n66e!|F$7Q6:Q1=!|F+g01o<S6RQ1<f0O2S6S!uB$Q6S!|W&p+01Af1Q6HQ!|/O!{~;T!{\~E!{I&T!{I[T!{I3U!#7d_!#7N'6AO3S6V!#DR06W!thNV!sj$!#7WK!|%%S6X!{a31`f0!z}$!zc&Y!zz1Y!s=&Z!#>=$[!s_+f1Q!#;R$\f!s@$]!#Wq$20Q6\!s@&^!{N9S6_f0Q!yw%:!'#-%f9!#f}Z!$?j%!{<+7!{<%8Q69Q6=Q6!#g7H!zTV!#fmVG!xs-!x/%S6`!s-$!#?7NIQ5CQ6`!#?75!#hQ[!#8t/VQ!#>z$a!{c/!{?Ba!#hD1!zNI!wD&!#EM$6^!#?0%Q5OQ6\O!#g~-Q6P!#?#%O!#gk:!#?+%!#II%!yd/!yL/E!s+$!#gA0!y=M!y@7^!y@~!y@%!y8%S6b!y@TY!xJ$b!y@jY!y@4`!y@&c!y@Nc!y@X!s+$!#nH320!#<m$!#3v$d!s-$!y[+[Q6d!y[/\!#5E%3!#=D%e!#51%f!yp&e!#n]B!$0<%!#P&49!#n^6!z,;!#O\&g01ofQ64p+02!&Rm%!$%w+Q1bQ4}O7S6geQ6g!%Re&!$;6&3O1g02!$Q:%!#7v'PQ1?!w=%!$P#%g021]Q1Nf0O2!$P{%!sk'!$}\,!sD,5!#[w/1OO2!%K8-2f!#G;$h!#IY$2O!$Pm%g!&F\<6h!&FP'!sg+!&2_$!u%%!#UB&!#y5$O!#AP$!#9Y&O!sb0hO1f1O3S6i!#?u%i!#Nn,;!#N^%!x,+i2K1j!w~$K!su-!%$V,!u]&!u1,!uM$34O2g022?S6jQ64!sD0!$RX%!s$,i2L3off!zX$L!$Ra$xO1O2i2M3Hnz!s>$Mg023O!xT&ep,1p!#TD$!$Th07S6keQ6kp,3TSB!sT&f!s'%!#Ug+!si%!yD$+02hQ1b!sm1Q1Op,6MEMCPYf2g024!ym$g0268S6lQ52!$`871Q3e!#R?-mO2S6nQ1I!#CgV!#T]=!#3b@!#Q7$!#d|06mO2O3S6o!#3_'!#QICK!yc%0!sb$S6p!x~$!$,@'O1!}]-!#GbN!#[p$Q6nO2e!v5~!v55!#8U$oQ5W!#8G%I!v&NQ20Q6pQ1IO2Q5O!v%l!s}$n!s}%!yg&6lO2O2eO7Q3`Q64!sE&3!zl$bg027KQ1!'/P/Q64!$@/0!{F&f!{K+VO=p+02ap+02`!w:T!$>CB!$7>XQ5CQ4O!#H}'q!sVHQ!#<l+!$?4:!#4P'1OO2S6r!s4'!$U3&O2!$?TZ!vW=1Q1_Q4}O2!$Yq+!s4$!%7Y%~!sE'S6sO2S6t!$Yv%6u!s/%!$Y|/4}!$Y|2!$Yy/6s!$Yy0!w|96uf7!$Yf$6v!x1^!w\F4PQ!$;<$!$;1$1:O1!#q&-!wl>6rQ6t!wT2F!wZL!#>K5f1f0p+02_p+02^p+02]p+02\p+02[p+02ZOO!$h@IjQ1Wg028bS6wO1!#8q%!$hJ3!%N?1!'Kz0!#9o$h!}J-!$h;'!%N04;!$gY8!%MN9!y,$!$gW,!uKJkQ1WQ!uF'i!uF6g!uFEi!uF7h!uFKm!uFG!uDJl!$m'%j!u?6h!$m'^k!uN+iQ!$m'Im!$m'[n!$m'M!v0Cm!xN/k!v56i!xNEk!xN7j!xNKo!xNA!u5An!u5/!%R\12!tU$!u5El!u57k!u5B1Qf4!$<3$Qp+030!u;?!z[I30!z[&n!wL6l!z[_o!uL+!&k]3S6x!z^:31!z^[3!#xo%y!zaK!v,<!xI,!v224!v26!xI7n!xI16x!x456!x4$!t{7!td81!td/o!td15!w%$f1!tdCo!td/1!wa&n!z/E7!z/-3!z/7!z#J4!z#%32!z#530!z#^33!z#'31!z#5z!z#;5!z#\!x&$S6{!z#K!v#33!x;-31!v+17!|H%3!x;B32!x;/4Q6z!w~5:!yy%!tu4!sz<3!sz/5!vq&2!y7E;!y7-7!y75!y5J8!y5&6!y564!y5_7!y5+5!#;kI39!y2\!w;$S6|!y2K!wN75!wN/7!u2&4!wNE>!x_%!tJ2g02:CS6}Q16!'T-$6f1O1!un$PQ16f2O1!ub$!'W\&6Rf3f2O2!s/%!x<$S6~!sx%!sI,2!t:%Rf2!#\5&!ss$3O1!sA$!tP&S70Q6~!sB&4O1!t$$!sB&g02:!%,x&3f0n20010!s#$12!s-%0i2N2b!vM%Ni2O2b!$Gg$Oi2P1n!s1$PQ!uO47!un%N!s+$O!s+$Pf0Q1<Q1zQ1WQ1yO1S7!%&t'yO2!uL+!sK%!uN$Q1<Q7!us$dO4i2Q1HpB212Q!w4'!sR%y!'y;&<!so$dO3Q71O3g02;ES72Q1=Q71!sV$!{T3;f0!z#$!{S1?!zn%;!{S&i2R1b!u^$Rf6Q1zf0O6!sq5:!|G&8!sr1>!|[$f:!sr&g02;c!z'0!#T<;39f;!sw&L!s-&!#6T173p+02if3Q1NQ!$I1$0O2S7!#{h+p,!&D]$!#sX$!$5x%75!sS$!#=?$76Q5sQ1lf2!{p%!s\+!$LM'!s\'7g02=:S78!~I=f3!$'m43<!$'m%79O1!#aA&1Q79O!tf$!$>eW!$'d>!$>P\!$={RH!#z9-7:Q!$&\[7:Q5|!$&@XS7;!$&22!$<p'QO!$%m,Q1cQ!$<d&20f2!$fV$7<O2O2f!$`y9!s+$!$%I%S7=!$Qy/!#i4&<!y=%<Q3>!y=%>!sK-U!sK4@!sK%?!sK-W!sK4C!sK%@!$S85!sK,!$S8$7A!sK-Y!sK4J!sK%!#;1$K!%e~+f<O2S7C!sL&MO!#h$/!sS&!&Y>&6@O2S7D!sY%E!sY$!s?$!vR$,1Sf<f9O5!#W9,!#[gN!u3,`f3O2S7FQ3=f3!t/+!~$1!%8A$f3!}J+G!wX6!sK,!wX&H!wX6!sK,!wX&I!wX6!sK,!wX&J!wX6!sK,!wX&K!wX6!sK,!wX&L!wX4!ut$M!sL&!wX2O2O2eO8!{Y$Hf0O1!#4o%!sq$NQ3]Q7K!s9$!sm&O!#5&%4!#5&+!u#,4!tZ%4!u#+PQ!#5&?5!#5&5>!#5&&Q!#5&/Q!#5&V!s%/!}|'!$Lu@!#_r%f!s<+]f3!$:&,7R!$M2$!$MO-S!sH/!s2/O!$MVx!#xz$wO2S7S!$1tY7S!$M^0SO2!$M[37T!#6tC!$M@<}!$N7Q7O6S7U!s[R8O6S7V!s[R9O6S7W!#8};T!s^;:O6S7X!$<\%!$<bRD!#9N-!s+$Ji2S4__p4!s4$Si2T4__p5!s4$Ti2U4__p6!s4$US7Y!{4?!$Om+f5Q3]f6Q3]f7Q3]f8Q3]Q62f9!~J/!#:%9!$On/!s+$J!s+$S!s+$T!s+$US7Z!#:G/!#41&>!~U%>!#41'[!#413>O2S7\!sL&!#41%!#5j2!sm,!#5j%!#6Y3!sH,!#6Y%^!#7H2!sH,!#7H%_!#82,!sC,!#82%`!se&7D!to%a!sE$!#8p+!$%H5>f9O:!#:0e5O2S7bQ3=f5!#:095!t|%5!t|+c!#:05!sK,!uf&d!#:05!sK,!vU&e!#:05!sK,!wD&f!#:05!sK,!#8/%g!x}6!sK,!x}&h!x}4!ut$i!sL&!#:0G1f4O2S7j!t>,4~!t8,!$B^$S7k!sR$0!t-%l!#:I%6!#:I,4~f6!s[%6!s[+m!#:C@7!#:C5@!#:C&n!#:C/n!#:CSQ1!$<TY!$BN-_!#9SN!$B&I!$45+Q5j!#GeQ!uM+6[!wu&!$A;%f!#xA$3!#G8<!#3f,!{k$@!ws%@!{k+o!{k6!sK,!{k&p!{k6!sK,!{k&q!{k6!sK,!{k&r!{k6!sK,!{k&s!{k6!sK,!{k&t!{k4@O2S7u!sL&!{k4f@!$D-&4!#3ue7O2S7vQ3=f7!#3u97!u#%7!w0+w!w06!sK,!w0&x!w06!sK,!w0&y!w06!sK,!w0&z!w06!sK,!w0&{!w06!sK,!w0&|!w04!ut$}!sL&!#3uG0f6O2S7~Q5p!#3L%8O2f0n!#Z`&!#~L$Qf0O1n21!s<'2110!#['%!sF/01!sF11!sFL!s+$6!}M$sQ64f0O2S80!t`&1!|U06eO!&8;$!+H<D;Q73O;Q2=!#_u%9f;O!#de8!sd7<!#Y'%9!#`>6!sy':f<O!#dFJ!&-\%3!&-\53!&-\^3!&-\'3!&-\J3!&-\[3!&-\N!w+F>!u0&;!w+?=f?O3Q!+;t1!sA%>!ss/@!ss&=!#]~381f8!v&%!+3q1@!sf+81!+3r-!s>$Q8!'=Q&;Q8!#eB%!'yJ$@!sY'!'yK&!t\&f@!x0%2>!sh&!'oH,@!%F_0!vt$!&oC+3?!}K$!&oC$!'k@+B!'&V?!s$'!uO6A!v7,!v2$>!v252!ug/!sV$Q82!ug,2!ug/!u0$!sE,!ug'?fA!uV+A!ug3A!ugA@!ug8C!ugF!}#JD!}#&B!}#6@!}#_C!}#+A!vt53!}&;E!}&\F!}&N!xu2C!xu2!&7?4!xr-D!xr%3!xr,3!xr/D!xr%3!xr2BfD!xa+D!xr3D!xrAC!xr8F!xrH!u+'E!tB$!uU%!'Cb3S84!uD,4!uD/E!uD%4!uD2CfE!u3+E!uD3E!uDAD!uD8G!uDD!{6JH!{6&F!{66D!{6_G!{6+E!v^55!{6;I!{6\J!{6O!xR$G!xR-!&;{4!xO+5!xO/H!xO%5!xO2FfH!x>+H!xO3H!xOAG!xO8J!xOF!tn$!u6%!'E53S86!u-/I!u-%6!u-2GfI!tu+I!u-3I!u-AH!u-8K!u-B!zUJL!zU&J!zU6H!zU_K!zU+I!vQ57!zU;M!zU\N!zUO!x<'!&@&4!x9-L!x9%7!x92JfL!x$+L!x93L!x9AK!x98N!x9D!ta'M!#8[,J!|X:!tv'K!+UU%Q!+U=%B!t[3L!t[0F!tH5!yYJP!yY&N!yY6L!yY_O!yY+M!#GAJQ!yV\R!yVO!wS$O!wS-L!wSBNfP!y:+P!yK3P!yKAO!yK8R!'HbB!tK,O!+SM'!+S?$H!t03P!t00!+S+3!xvJT!xv&R!xv6P!xv_S!xv+Q!xvKU!xv\V!xvO!w$'QfS!x<+T!xM3T!xMAS!xM8V!'G&B!+Qw$K!st3T!st0!+Qd1!x7J!&AB%3!&AB53!&AB^3!&AB'3!&ABJ3!&AB[3!&ABN2>fW!w}3X!w}AW!w}8Z!'EF@M!sl3X!sl0!+PU/!wsJ!&Bp%3!&Bp53!&Bp^3!&Bp'3!&BpJ3!&Bp[3^!wsQ[!wbA[!wb8^!wb:g02>LS88!w4G_!w4&]!w46[!w4_^!w4+!+SG3S89!w7;`!w7\!+SPIfaQ88!v->!'Bi%3!'Bi1b!zP$!v-_!'Bi'3!'Bi3S8:!v-;!'Bl'S8;!v1K1Qfdf!$Fy+!'Bu5S8<!v:/f]Q4z!v%5]!v%&[!v%1ap+03Y!+Y_%!v%X\f]!v%&Z!}?K^!y-+1~Q!,0q'c!,0q6!vBKc!vB-_!yS9fRQ1=!$?/$Q!%9-$!#l&,!%2Q%1O2S8=O2Q3=Q8=!#l6%!$1E$Q!s>$!}~/^f2!}h+f0!sr42O2S8!#{v$Q8!#{w&!$ZV$3f0!wu&!$2N,Q!sS%!#l02!st&3O2S8?!st&?!%W4'sQ51Q!s>$!th/`f4!th4!sw34O2S8!#pq$Q8!#q?&p+02hf5!tm61Q!sS%!tm'4~!sn&5O2S8A!sn&A!%FN&5sQ50Q!s>$!tg/bf6!tg5!sq+6O2S8B!sq&B!%=h+2>!#y87!&&y&8CO!#y8,8C!#y8PQ6XQ!%8C,@!%8Ck!vY+0Q!uK$5p!v%0df8!v%-!#o|H1!sF2!#o|B1!#o|C!{w$64!{w%!tm/]!#:,9S8DeQ8DQ4z!#62T^Q!#5r38;!~b0d!~bOS8EQ8<O2!tZ$!#l}D!tL$!,;$R!u/'1nQ8:O1Q1o!s-&p!s-&q!s-$!,4I0!sA&!,/Z8!sC&s!sC-!s@%G!s@&!,;22fOg02>fp+03[O1Q1PQ4cQ4dQ1NO2S8Fg02@FS8!sd&8G!sN&O3g02A^S8H!sR%Q4dQ!&FQ&Q1Nf0f1i2V1pn200112V!$Rq0W1t!y8$W!&6n,rQ89O1S8I!u;$9O1O4S8J!sG/p+03\!uS%!s0%O4S8KQ8HQ8FQ4d!s+$c!t]+f0f1!tL7!tG%S8LQ4f!sS&8J!v=$!tB$!s<-KQ1G!t8+f0O6O!#8`$NQ8I!t],O3Q!u{=0!tP=!uq0!#;$$!&]l3S8MO1S8!xF%!s1$!s;$P!sb,!sB$!sb$!v,%Qg02B;S8R!v/$P!v]3]!v]+!sV&SQ8Q!v`-!v3/P!v3$M!v32S!v3&!sf$f1O6Q!t:&!sp%!ss$!v$$!|e%S8T!sD$Tf0!tG&^O1O1i2X1!%3D$X!tq6O3S8U!uZ/O3S8VQ8RQ8TQ8U!s%$V!t7&8T!t7'W!sD$Wf0!so&!t7$!t22O2S8XQ8XQ3wQ8WQ8XO2O6!sp+Q8X!vF-8Ng02BY!w+'!s>'f0O4O6!x{$!ua'Q8V!vt,!s0-!$Z=%!w6+2!s^%!y],O!sC-3!wM&1N!{/0!y]G!z;&!yf4^!yf5Y!to$Q8Y!+7A$G!s0$S8Z!xR/!wW2^!uJ+^!s[&!s2+f2!uB,Z!s?-3Q4z!#5]RafbQ1n!u0&!'ZI3S8[O1S8\Q1oQ!s1%]Q1p!s1&^Q1q!s1&_!#6%2!s<$`!#6+<!sF$a!#6/9!sC$b!#622Q72Q2b!%=2$3_O1!s3$!ucQb!+o9$o!ue&!+s\3S8c!#8T%cO1S8d!uW$!s1$eO?!xg$!tT+o!tT`!u<&`O1f0Q8dQ!t-5p!t-j!tx&!t8&!t5/g02C5S8!#BV&_O1Q8f!t:j!u6&!tD$O?i2Y1c!tF$Yg02DS!t0C!&P==p+03a!t%$f!xy/!wU,!vW,!uM,!#^n$LfRQ1NQ!$bH$75Q!$a|$!'xXG3bO1O8!$bM%77g02EhS8g!s`GcO1!$b@7!%nt&8hO!#Fe-hO1S8i!#FhO7;Q!$]~&!$]_$!$]@$!$\y$!$\Z$!$\;$!$\&&!'CC0!'K/23!'Nz,!s$1!sj$!$\;$Q1bO!$\9l!$\/%!+7l+EO2S8j!tB$3]Q!$[x$!$[Y$!$[:$!$Zs$!$ZT$!$Z5$!$Y|&!uR08i!u93O2O2eO:!#IA,!$Z%'!$Yw$!x}Id!x}$!$ZH$7PQ!xxIeO1!$Z67!%m%&8k!xx0kO1S8l!xxQYQ!$PW&!$P8$!$P#&!x`Bn!x`3Q7]Q7^Q7_Q!$O0$!$N~%!xd&!$N|x!$Nr%Q!xf-c!s+$d!s+$e!s+$f!s+$g!s+$h!s\$!$LZ%!xf1l!xfFj!sk$kQ!$L<$!xfIf!xf$!$Le$7m!xfJgO1!#RG7!'_q%S8mO1S8!&eE,!s7%oO2S8p!$Lb~!$Lb~!$Lb/6!$LbwQ6FO!$LcG!$LI$!$L&$!$Kc$!$KD$!$J}$!$J^$!$JM&!|8A40!#5r:!$Jul!$Jk%!{n/w!s+$x!s+$y!s+$z!s+${!s+$|!s\$!$HS%!{n1oO!{nE!$HX&!{hIh!{h$!$I%~!$I%E!$Hw$!u#Ia!u#$!$IH2f4!&i+i2V!&x92V!#^$$!&wY'_O2S8q!&i+K2VQ1_!#L1&!sb$r!&i763!''4&8sO1S8t!#3D,!'\T$8u!%Qrm!%LM@QQ4PQ5K!%U}AQ8q!&qXc2V!&qX$8v!w%$_!&qX$8w!v|:!vi$8r!&qX-8xQ8tQ!v;~!v;25K!&qXH8w!&qXU8y!v>'!&l2+!&z'$V!&qX'8zO!&qXcV!&qS,V!&qN+_!&qI$8{!wEC!&q?=3!&yk&8|O1S8}!{--|!s>%~!wq~!wq7!&q?C8{!&q?i8}Q8~!&q?,S90!x6%8zQ!&vWfR!#4L,R!#4G$43!&~jA!w{'!wr8!&v3&91O1S92!wr,9!s>&3!#3z~!#3z/O!#3zH43!wra8vQ8wQ8xQ92Q93Q!}#4hQ!|n$1!%o+'!%oG,Q!&J?$>O2O2Q5tQ3]Q77Q7NQ5pf0Q7GQ8nQ!#CgB!$tB2!s%/4|Q4Dg02G;S94g02GgS95Q1Ng02HPS96!x%$QQ4\!wb%7Q!sD$Q!s?%4ZO2S98!s4'WO2S99O3S9:O3g02I9S9;O2S9<!t5%Q94!se'!sn+8!sw1YO2S9=Q!tF+!'@'$S9>O3O3O3Q!sv%?!sv'?!t#4!sm%[O2S9@!t2:XO2S9A!s:'9!sC02VO2S9B!s:'>g02Ie!v,%J!vQ%IO2!sR'RO2S9CO3S9DO3S9EO3S9F!tw%!ty+G!tp4!te5!tZ:4!tZ$HQ!t+%IO3O3S9J!t&-K!t&'!s/>!v72\O2S9L!tY-9!sv-M!s[4HQ9F!sE+N!uAF=!uJ4HQ9E!u1%O!v70P!st'!tD+N!xD4?!sJ4M!sJ=N!sJ=!sA5<!tC=<!t^F<!s/FN!sAO!u{5M!sAO!s/G!t$P!yqG!{A+!u{8!#7?$!xa%S9Q!{}'!s$~!s$:S9R!%2j7!s+0?Q1Nf4O2S9Sf7!%2p,9T!&F6+!sJ$6O2S9U!sJ1VO4S9W!&YW/7!t3<5O2S9X!sg1Y!sV+!%4O&7!sT&7O2S9ZO4S9[!s|-!sL-]O4S9\O4O4S9]!%4?}9O2S9^Q5C!&v~+3!&JK$9_!%4OG9_!%4O+9^Q5HO3S9!&7r+S9!&wT,!u4t1!-N,$2S9bQ5CQ!u%Wb!%6R&KQ5zO3S9cO3S9d!u7-e!u7D!&5gb!uC$3!u>$f!&5r$9g!s-&h!uN$b!uNId!sS$g!u2-i!u2w!t6%!u+&aO2S9j!tnH!w8&jQ5XO3S9k!uQ0O7S9l!t|x`!vaU^!tc-m!tc~!vVI!vH&!tc/n!tcxh!tcU!z'/o!tc~^!tcI`!tc4p!#4,v4Q!%CI/S9qQ7W!&?u,7XO8!s$%S9r!s1,s!%?cNi2Z4__x!%?Q$Zi2[4__x!%?Q$[i2\4__x!%?Q$\i2]4__x7!s4$]!#dH%B!&hf7!s%/cQ1Kf3!#;@$tQ3=f6Q20f3Q3:!#aA$!sH&5!#:K$u!#ay&f5!+9m$f!#aj'S9vQ3!&@N,4!%P0$9w!&@N$6O!'/i&6!s`&!#}H$9w!sc%x!sc+f7!sG&4O2O2f8!s_+8Q5bO2S9yf7!sZ%z!sZ/3:!sS%S9{!sV+!sn%5!sn$!sZ&|!sZ,8!%UC$9}f!s,$~!s=&:Q1Ff5!'1Y$:0O2S:1f8!sc$:2!uX08!uX%:3!s-&4f;!tz+;Q1Ff6!sk&5O2S:6Q:!uh$S:7!sl09!sd&!st'9f:!sl+:!tp$Q:!tM&!&0b'!#aB$!ud$:;f?O2f!-bB&:<!$;G7!s+8S:=!#j49!%E$$Z!s+$[!s+$\!s+$]!#jR$!s+$IS:>!&Zi$3pf!'I-+!#R>'!#W2$2sp!$'h+!#rt+f7f:f<f=f>f|f}f~p+01@OB!#T6$i2^!'4a$2!&[\$^i2_!s7&!'_@$_i2`!s7&!|M%`i2a!s7&!|X%a!#TV-i2b3Hi!%ei$b!$G]+f3O2S:!#{O$PQ7j!#S{%g!#W|5!-\3$2S:@O1S:A!#W|+:@!s>%B!#TRC!}59!#Gx%!#N2-:!#M[&:C!sE&!s/+!sN,L!#NQ3H!s/'>Q9CO3S:DO3S:EO!#NR':F!slFAQ!#T;0:G!tIIBO3S:H!s^-I!u2'!s/=!sy6!#Q%'BQ!u6%!#Ro,:K!v,3!tkH!#Qa'B!v6&L!uV0M!sr3!t56C!wm7!s/%8Q!ul0!x?'!s/,K!t-4M!u4I!#Ti,:O!st4!v}F!t@,!xg'!sn,!s/>!sS5!t:GK!t$F!v25!vM5!w:4!wU>!sS?!u&G!s\+F!sw7!#R@-!s$~!s$BS:P!#R='!#Ohx9j!#MJS9k!#B8+:Q!#B8B!#MPD!#KfD!#J2D!#HoD!#GTD!#F9D!#Dv,7W!#CV%:R!#Ca&!%\CSZ!#CN$!#CF$!#C>/!#C5@5f6O2S:S!#C5'5Q1Ff0!#?T%TO2S:U!#B;$vQ9xQ9zQ9|Q:2Q:7Q::f?!#>`L!#>]XS:Vf0Q5pf=!#>TT<f>f?f@!#>P%p+01AO!#=]$!#ke$^!#>?$!#>4$!#>%4!#=z1!%WS$:WQ3]Q7m!$$W$!$\+,!%KE+!%VM%:X!#>;5!+c/%S:YO1S:Z!#>;,Y!s>%[!#kga!#jX?9Q9>O3S:\O3S:]!#8a'^!sa@=O!#93+_!#5'&!s/+^!s/3!#f,+N!sJ4_!sA3!sS+!t$6!s/s!t^,!u34!sA>!u35!ur?!#?l7!v_/`!sY'`!t7=`!td4!sA>`!sAO!xN8O!tm-a!sb<!tIZ^!sAE!uT5!sJ0!#<&@S:b!sA;!s$sS:c!#<,~1!',_09f!&mO$:d!&}7$:e!#bmY:e!sg&f!#<W,g!#9q'!#V@P!#9`AB!#UxGQ6P!%eR+!''y$Q!#PLbh!#PL'?!#8vT>f@fAfBp!,f:&!s0$Cp+01D!#PU&!#8~U0f7!$k6$5p!$9s8S:i!$9v~Q2CQ5tO1S:j!'-U1jQ53!+mx/3eQ!&l<1!s;$i2c3A0!'9$$ci2d3A2!$MO$di2e3A1!s@%e!'|?j!$:924!$:92H!+r0,:kO2S:l!'|LLVQ:k!$:F%!sb%mO<!$6Z~!$6Z4!+2q-!tQ%n!~++!$+~9:l!++Td!$9z%:oQ3=Q:k!$9z$:p!++T9!vE$:m!$9z-:q!vF~!vF6:n!$9zH:p!$9zU:!+:R'!$9z14!$9z+:s!$4{c4!$9z,4!$9z+:k!$9z$:t!wEC!$9z+!$6u$!wB~!wB6!$9KC:t!zW^!$9-&:s!$9-i!#3A+R!#3<+O!|s&u!+8}B!w:&O<!$64%!$8b~!$8b3!~bFu!~ba:oQ:pQ:q!uT&!{g4hQ!{V$!#=4'!%qu'!$8b+@O!$8by!$&O99W!&66'9Y!$%7-!$%f3!$$n+9[O4S:vf7Q!$$s%:w!#C&B!$#/~12Q1!+6Y$:x!#C@ZxQ9cO3S:y!#C@,z!#uh|:x!tqH:y!#uh2:{!tcw!t6&!#y2N!u8+O7S:|!vHx`!vHU!#|T,:}!#HG+!#wl+:~!#HRrQ!#p]9U!#p]df!#p&$3!#p]$fi2g!s7&!#p]$gi2h!s7&!u>%hi2i!s7&!uI%i!#4Q-!#GZ,!#pL6:AQ!#ou[!#ct,!~iE!#bYD!}0E!{mE!zRE!y7-!#aBvQ!#_46U!#_4h!+WW$g!xc%!xXA!#_&2:XQ:ZQ!#^:^!#TJ,!x[F!#R]+!}1w!#QB8U!#QBp!w4N!#Pt~QQ!#Pl9U!#Pl6!s;0i2j3A0!%@,$ji2k3A3!#Pl$ki2l3A1!s@%l!#PljW!#Pl2W!#Pl1IO2S;0!#P_LWQ1I!$d#&!sb$1!#P_~!#P_<5W!#DpB;0!#PTdW!#PT$;!vR%I!#PT$;!$Z=9!v:%;1!#PT-;4!$cP~!$cP5W!#PTH;!$YiUS;5!v>'!#PT2W!#PT';6!#PTdW!#PT,W!$cP+I!#PT$;7!wEC!#PT~!#PT=!wB&!#PTC;7!#PTe;6!#PTjW!#PT,!~|'O!~;&8!#PTB!w:&!#PT~!#PT<!~bF8!~ba;2Q;3Q;4!uT&!{g4hQ!{V$1!#PT'W!#PT3C!#PT~!#PT5!#PO%Tf7Q9VO4f1Q5S!#PO,:v!s1+!$Ru$]!'V4$S;9!#PG~!#PGCxO2S;:!#PBY;:!$PK,!sv%ZO2O3O3S;;!#KN+;<!#PU|;:!u+H;;!#PU2;=!tcw!t6&!#PUN!u8+O7S;>!#PU|!vHQ!#PU,;?!#PU6;@!#PU~!#PU-W!#FJ3s!#PURm!#Oz$4!#PU$mi2n!s7&!#PU$ni2o!s7&!u>%oi2p!s7&!uI%p!#4R-!#Fm-!#PU|!~wE!#PUD!}0E!{mE!zRE!y7-!#PU~!#PU/!y'J!#PUBm!xn%!xc%!xXA!#PU~!x[G!#PU+!}1w!#PU8!w+J!#PUJ!w4N!#PU~!#PU;!,g}&3B!#PU,!s;0i2q3A0!%9z$qi2r3A4!#@&$ri2s3A!,-\%s!#PUjY!#PU2Y!#zC4ZO1S;AO2S;B!#P]LYQ;A!#P]%!sb%C!#z>~!#z>B!tQ%D!#E+CB!#PhdY!#Ph%EQ3=Q;A!#Ph%F!#LI9!vE$;C!#Ph/G!vF~!vF6;D!#PhIF!#PhVH!v>'!#Ph2Y!#Ph+I!#PhdX!{1,!s2$!{+%4j!xh&J!,+3B!wN&!#Ph~!#Ph6!,+0$!zWFJ!#L]aEQ;FQ;G!uT&!w\4uQ!wKf2R!#3V,R!#3Q+O!wK&K!#Q&B!wK,!#Q&~!#Q&9!wKFK!wKj!#Q&%!wK3h!wK%1!#Q&'Y!#Q&3J!#Q&w!$?z%<!s/j!%%T4?!sAF!%3X-J!$B^$;L!s^4!%-<j!s/~!s/O!%,:X!s/4!vG+!s/5!t$Q!u3I!%,k8S;M!s=7!s$u!#Xl=!s+&]f6!$&C+f6!#Xe&S!s=/O4!%,N/6!$&f7!sa+Xf6Q9U!s\$6!sJ5S!#Ya&N!#Ya~!#YaC1Q1SO1O2S;O!#YfZO!+g~&IO2O3S;P!#TT,Q!#Y[}O!#V9HP!#Y[3R!tcxk!tcUj!tc-S!#Y[}!tcP!#Y[-T!tcC!$`Tq!{FQ9qQ7V!$}w-W!#U>+!#[W&U!#QLe!$NTCc!+fq$!'5Y'!'P~$Q1cQ!$aK/3!+o+%S;V!$yi/!$zO%;W!$}1'S;X!$yi%6!s\$Q;W!s_%Y!${u+6Q5b!$|6$S;ZQ!$|e'I!sh%O2S;[!sS/3:O2S;\f8O2S;!$|a,!sV-^Q3]Q!$}E,:0O2S;_!$}A%;`!u'07!u'&a!s-&bf9!${n'9Q:5O2Q;a!s_%!+fP&:4!sJ0!t`%d!$|v&;e!vO$;f>O2f@!$dCRS;f!$R]Q!+k/,!#`l&!-;F&!#Vj&!#Va,!#`b@A!#Cj$i2t!#`/$5!#`Q$ti2u!s7&!z8%ui2v!s7&!zC%vi2w!s7%6!#DV$w!#D2-!#Vz-!#`bn!#=+$!$st>!$t['!$stXG!s/F!tL4!$_B+!%KV-CO!$_B&!sV'C!t4O!$t:X!$wR4!$uEF!sS5!v\P!$vPO!sA5O!s/a!v>P!yG5!sw/!$bN8S;g!s3/h!sF3!s$y!#cS+N!#i0e!sHE!#?BC!#>#D!#<d~!#<d77V!#;~2!#;ye!#;p=3!#;p+20f3Q:TO2S;iO2O2Q;VQ;YQ;[Q;^Q;`Q;cQ;ef>!#8\R!#8SL!#l3'!#8JH!#l%6!#Tk$!#U7$!%fX$u!#8&$!#7w@!#l%q!}5&!$pzN!$r65!sA>_!s/~!s/2!tC6!$snr!$p88!s/1!#Ro4!$sMj!s/,!$s5=aQ!$qP6S;j!s3/k!sH5!s$]!#6'N!#rX,!#H2~!#H2/Q6M!#3A+!+uF%!#C~c?!~ZK!#sW>A!~bY!#sW~!#sW;!ud'3I!#sW,!s;0i2x3A0!$#~$xi2y3A5!s3%yi2z3A!,zv%z!#sWj[!#sW2[!#sW03dO2S;!$ngM[Q3d!#sO%!sb%!$ng~!$ng=5h!#gFC!$n\e[!#sD%n!v0$d!#sD%o!#n}9!v:$;!$n\/;p!$E-~!$E-5h!#sDIo!#sDVq!v>'!#sD2[!#sD+r!#sDg[!#sD,[!#sD'!z0%s!#sDB!wN&!#sD~!#sD<!zWFs!#nwanQ;oQ;p!#sD&!w\3uQ!wKf2R!#3C,R!#3>+O!wK&t!#sDB!wK,!$EH~!$EH:!wKEt!wKj!#sD%!wK3h!wK%!#<M'!-k''!#sE,QO!&$[~!#o}~!#sHR!%=I:AQ!%}f$!%7I&;u!t#4!#si~!#si~!#si~DQ!vG+!s//!#rP~!#rP-S;v!#rSF7Q9UO4f7Q9T!#r<1!$LS5!#qu&!$Lc'X!,@l-!#r/&!$v3~!$v3C38O2S;!$v-Z;x!#rv&f!#r&$!$v6,;!$v6};!$rlH;!$v63;!$v6w!#r&%!tcP!#r&-!$v6}!tcQ!#r&-!$v67;~!%?b~!%?b7f2!%?a+!#p7$S<0Q1cQ!%nL-f6O2S<1!sD%2Q3]Q!#ox+f7O2S<3!#oz&<4!sE$!#oi'f8!#o8'<5!sA$!#oT'f9!sA,6!#\M'Q!%k'O<7!#P~Q]!#Q+7;Q3P!/$c-!#n0R!$EX-!#Ps%i2{!#ma%!+{}${i2|!s7&!%>e$|!#>`-!#Q=-!$OVq!#8:$!#mu~!#mu&M!s84!%c@=N!s/4!%fLE!#mW~!#mW~!#mW1!ui5!v+5!#m&6!#km~!#km8!%#Ne!#:HD!#9,D!#7jD;!%#N~!%aj@!%}p&!#jR$S<8Q<2Q<4Q<5Q!#5-,!%aP~!%aP$!#j[&!#4yM!$WbB!#^o-{!#4d@!$Wbt!{]&!#jb~!#jb~!#jb~!#jbZ!%_v8!%^/,<9!td4!#k'<<9Q!#iu-!s$o!#40N!#ir,!#Av~!#Av8Q6M!%ZZ,!#i{$!#?{i?!~$O!$^^J!~0N!#j,~!#j,:!ue,3P!#j-+!s<2i2}3A0!xL%}i2~3A!$1G%~i303A!-<K$30!#j/jZ!#j/2ZO!$^`230O1S<:O2S<;!#j7LZQ<:!#j7%!sb%<!$^`~!$^`B!tQ%=!#^DB<;!#jBdZ!#jB$<>Q3=Q<:!#jB$<?!#e{9!vE$<<!#jB-<@!vF~!vF6<=!#jBH<?!#jBU<A!v>'!#jB2Z!#jB'<B!#jBgZ!#jB,Z!#jB'!xh%C!#jBB!wN&!#jB~!#jB<!zWFC!zWa<>Q<?Q<@!uT&!w\4uQ!wKf2R!#3V,R!#3Q+O!wK&D!#jBB!wK,!#jB~!#jB9!wKFD!wKj!uT%!wK4h!wK%!#<l'!+KP+!#jB+M!#jBz1NQ!#cME9Xf8!#c?,8!s='U!s=/!%14$!#cM/!sO+Z!+ia0!sj-!sW9!s6'2!&]O%8O2!s\0!sV,9!$WM&<E!$WM~!$WMC2Q!032$S<F!#dIY<F!+zr&!sx%]O2!#eI&G!%2=%<G!#_U+<H!#d\|<F!u4H<G!#d\2<I!#d\|!tcQ!#d\,<J!#d\|!tcQ!#d\,<K!tcC!$W`~!$W`GX!,oP-!+oO8;O6!$Bx2S<L!#Kxfi314__x8pB0131!#L-K!#g%&4!&6i+20f4!&V\27f8!sE%8!$W;$20f!&N]$<!+[7%S<!,p'05!$VC$<O!$XP$!&Uz-20f3!&V9$Q<O!sb%P!sb&9y!$VN/20f4!&Us%!&Sg$<QQ3]Q!&U_,<1!sB,R!sk&;d!&TO&:1!+qU$S<S!$WW&9!&UY&:6!&Td&<T!u00:!u0&U!u0%!&V0-3:O2Q<U!s\%V!$X'%@O2fB!#ZvRS<W!#P-V31!#P47;!'@>-!#P132lQ2k!#i4BC!#=H,!$;/4{!#=<-!#P--!#hvq!#hyt!sn5!$VY=!#hya!$WR<!&QO8!&UR,<X!sY'!#iB~!#iBU!tg,!#iBu!sA<!s/7!$Vk-!s$~!s$-!#Cm'!#AaD!#iyD!#?eD!#>JD!#=/D!#;l~!#;l7!&ja+!#k5p3!-h{4!#:X6!#z@&!&Me%<NQ<PQ<QQ<RQ<SQ<TQ<V!$hHT!#7:X!#kA'!#71O!#kD6A!#72X!#kDt!#kG~!#kG~!#kG~!#kGeKQ!$U;y!#4VE!#jG+!#EMhp!#EEWQ6f!#EF-Q6fQ4}!#EG%!#APo?!}ER!#ja>!#AYY!#ja~!#ja;!uk,m!#ja,!s<1i323A07pB2132i333A!$u;$33i343A!/RC$34f5OOQ8_g02K7!'Vs&6Q8^g02LV!s7-]g02N5!s7-\g02OT!s7,7!#ZR$r!s8&!x{'PQ1N!'~w$!wL%!'xt2cO!+/z:c!%OF-O3S<YO2O2i351z!zU$5!tA's!tA6!tW&`O!+1E/S<Z!tc0!tF-!t+%!t#1G!t#1!sc-!tC&`!u37f!/+`,!'zu$!s|&4z!tj0_O!+31;!sE+!t&,S<[!v:+!sE+!v</\O2p+03HQ4zQ<[Q<\p+03Dp+03CO4O4Q8bf0O6Q8a!+,1$`f2O6O4i364Esz3!x{$6i374Esz2!s4$7i384Esz1!s4$8i393Esz!s3$9O4Q4zQ8EQ8<!ta$|Q!+7y,g02Q5Q1e!'w;%b!+8'&fT!#3$'f6!#`\+20f6Q21f5O!'eI%!#`g7!&aN4!/q5$2S<]O!'pc,<]O!+>D+3zf;!sC-f;!sB$!$Lj\!#I^,!&aB+<!#8Q'!#J@3!sA+!sJ5!#|Q+!&ZO;!$G5H!$G#49Sf7Q9Z!#ba/!#a^07Q9X!sW$!#c4-!$G[:!sa4!$HN$!%:o'<_!#:5B!&o~W!'@],3HO2S<`!#\IH`Q4PQ9!-Q>6!tkm!te%6?O2S<aQ5CQ!tk+S<b!tnG!#ci%a!%=+,!+45$3S<c!#^T,d!u4C!t:AcQ5CQ9!&]\&S<e!su`:d!ua$a!su+f!su+!$Ex+!$&{~!$&{0<0Q<2Q1KQ<3!#]B$g!~G$`f4Q1a!%6#%<h!#[|&\f7!#[1'7Q1Ff4!/#K%!$E6&i!#[m/6!#[m%j!#]w/;_Q<j!sU%k!t#'b!sC'9}!%5W&<l!#A>%!'2G&7O2!%5<X!#A\P!#AV3<Q21fAO1fB!$,2?8f;!%579!s+$!#r%-!-8|%i3:5cstr!#8j$!'~T$!#\-H!#7n4!0[U%S<m!#7n/m!#7n0=!#7n-=!#7nAQ!#7kG!'Xf4H!'0M1<n!#7K&n!#8Q5!$\]':\!sY-o!sY'o!sY?!s/&9Q!'/6/!sa3!tN0!#8sA!#7,yj!#55/!#6zGk!#6zK!#56D!#4aD!#44,!$C]+!$C[~!#4'$!$CI$gQ<hQ<iQ<kQ<l!%-uQ!$C@U>Q21fCO1!,4p,!~-9=!%-s?!~/6!}~A!#Vz5!}~5!0b-%S<p!}~0p!}~1?!}~/?!}~?!$$i-!#8V$!wT0!|k+:!%[P$!|/,S<q!#Aq=!#@W&3!s65]O4!,h13!sE-S!,h12!sj7!s63@!#A\$!}RZ5|!}$G!&tV,!#@|Y<bQ5}!}fF!|z,7U!|xX!,e^/!xD61cf3Q!+1q$ZO!#tO+2f3!-zC$Q!-k4$3O2f8!|dL!-z]53=fBQ20fHQ21fG!#K@$Q!',k$BO2fBfH!|c$f:fAfDO9!|K-!$-oE!|W=!#V+~!#V+9f5Q21f4O1!#V$'!s80!$3&-3zf6!}U/6!~-%r!}XJ!x1&!}4@6J!$kH-!s20!$l:,!|<C!{z@!&~K%^!/+|$!-nV/!#J%u!/64$!'X$+5j!t6/F!|1P!#9e-KQ6F!-mK$!#_8$@f!+:g%!we%f2!+4],!{`7Gf0Q3!,iU$f?f;p+01h!+HRR!{-1!yA7!y231Q1_!-}N%!-Z^&!s4$3!-Z^,1aO2S<!-Yt'S<!-Zd%!-Z[/1a!-Z[?<!-Z[G<tQ6v!zZ0!z]8S!#S+17R!,yL\!#PE@!$4>$EQ5VO3S<u!yP$b!z[a!#8pB!'jr$!/=?6!#9O@!/UB$!-]#'<!,z=+!#8CV!#81/KQ20f0f1O2!/e/$cf4Q1Kf3!/<X'KQ<M!xQ1!#8&=f0!|-%!{Q$!+qz%!#Le'f=p+01k!/3e/!-^YW!{q1f2O<i3;3Ha!#`j$;i3<3Ha1!s3$<i3=2Hc!s2$=!uv$!{$%!#je$2fUO4O4i3>3HFM!t%$>!#>a$i3?4HGR'!s_$?i3@3_H5!s3$@f1f0O2!#8J'1012!#8S%!sz$Qi3A3_H4!sS$A!sSEB3_H3!sS$B!sSEC3_H!u\%C!sSED3_H!u|%D!sSEE3_H!s3$3E!sSEF2_H!sR$F!sR'1!sR62!sR$G3Hag!sS$Gi3H3HB!u6%H!s`+0!s`82i3I3Hms!w[$I!ss'J3Hfr!sf$Ji3K3HB!wg%K!ss?0!+Eb%3I!uOC!s+$4!sL7126!sL15!sL=i3L1e!u,$Li3M4Hsrc!s4$Mi3N3Hcf!s3$Ni3O4HBRH!s4$Oi3P3A!0@$$3Pi3Q3A0!s3%Qi3R3A0!#U1$Ri3S4Wlb!v3%S!wH%i3T3BA!yX%T!x%EU3BA!wH%U!sSEV3BA!yX%V!sS?!wb%W3HIN!sS$Wi3X4HOUT!s4$X!sa+!wc:i3Y5Hstrm!sU$Y!teEZ3HPB!sS$Z!sSE[3HHD!sS$[!sSE\3HPV!sS$\!sSE]2HW!sR$]!sRE^2H!wv%^!sRE_3Hsp!sS$_!w<E`3Hol!sS$`i3a3Hao!s3$a!w;Eb4Eout!sT$b!sTEc3E!'ft$3c!u8Ed2Lh!sR$d!sREe2L!uc%e!sREf2Lw!sR$f!v7Eg2HC!sR$gi3h3HGR!s3$hi3i2MF!s2$i!t?Ej3HAG!sS$j!sSEk3HR!z$%k!sSEl3HR!tn%l!sSC!wcEm2Z!xe%m!sREn2Zi!sR$n!sREo2Zs!sR$o!sREp2C!xb%p!usEq2C!xb%q!sREr2C!xb%r!xbEs4HGR!s`$3si3t2MP!s2$t!t4Eu2M!}V%u!sREv4Hag!yY%v!sTEw5Hpend!sU$w!sUEx5Hlen!w<%x!sUEy3Ha!#;W$y!sSEz3Hs!#AA$z!sS'!#=N<{4Elb!tV%{i3|3Eh!s3%|!xyE}3Ew!sS%}!sSE~2H!}Q%~!sRD402HBpB0140!u6+!#>|8Qi412P1!sR$1i422P2!s2$2i433P13!s3$3i443P1!s@%4i453P1!sY%5i463P1!tF$46i475Hroom!s5$7i483HBI!s3$8i494Hret!s4$9i4:3HD!sA%:i4;3ra'!s3$;i4<1X!s1$<i4=1!sq%=i4>2m!tA%>i4?4reg!vV$4?o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac other9' A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

(* zlib 1.4 (                  ): CLEAR_HASH zeroes slid (int, S + 5960), the layout's cell 59 since the slid landing
   (p17), so the store updates the model state: 1.3.1's BR_st_gap / DI_st_gap (a gap of the layout then) become
   BR_st_slid / DI_st_slid with `set_slid s v`, as D6U/DeflKit6u's (kept in this text: DeflKit6p has no slid store) *)
Lemma BR_st_slid : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid s v).
Proof.
  intros m s v HB. pose proof HB as (A & B & C & D & E & G & H & I & J).
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _).
  unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *.
  split; [apply (DSLayout.dsl_upd_slid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc);
          unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|].
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|].
  split; [exact C|].
  split; [dsred; other9' D|].
  split; [dsred; exact E|].
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia); [exact G | intros x Hx; apply (DeflKit6p.HFS_d S p zp ds sp DEFL_K6p); cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|].
  split; [apply mapped_wbytes; exact H|]. split; [apply mapped_wbytes; exact I|].
  intros x Hx; apply wbytes_grows; exact (J x Hx).
Qed.

Lemma DI_st_slid : forall m1 m X v, DI m1 m X -> DI m1 (wbytes m (zw (S + 5960)) (Z_to_le_bytes 4 v)) (set_slid X v).
Proof.
  intros m1 m X v HDI. destruct HDI as (HB & HR & HS3). split; [apply BR_st_slid; exact HB|].
  split; [dsred; eapply (DeflKit6p.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]|]. dsred; exact HS3.
Qed.

Lemma bd_b : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> flush = 3 -> hs = 32768 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xde4)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_memset) : word) M s6p_rom)
    /\ DI m1 M (set_head X (arr_set (ds_head X) (hs - 1) 0))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS R /\ getr R 10 = zw HD /\ getr R 11 = zw 0 /\ getr R 12 = zw (2 * (hs - 1)) /\ getr R 2 = zw SP /\ getr R 18 = zw (S + 5932)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe1c)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 18]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hf3 Hhs. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_hash_size C132. rewrite Ehs, Hhs in C132. sc_cell Hsc ds6p_head C120.
  rewrite Hf3 in P20.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4%nat ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T.
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T. rewrite Hhs in MHm, HHD.
  run5b [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, ELit 3)] 14%nat
    [false] [RVal (EVar 36%nat); RVal (ELit 32768)] [(36%nat, 2 ^ 63)] [HD].
  pose proof (DI_st_head _ _ _ _ _ _ _ _ _ _ _ HH m1 m X (HD + 65534) (hs - 1) 0 0 HDI ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HDI2.
  ex2. split; [exact Hms|]. split; [rewrite Hhs in HDI2 |- *; exact HDI2|]. split; [hregs_via HRG Hfr|].
  rewrite Hhs. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma cells2_filled0 : forall (m0 m' : word -> option byte) P n f k,
  cells DPImg.psegs m0 P 2 2 n f -> filled m' P (P + 2 * k) (ms_bb 0) -> same_outside m0 m' P (P + 2 * k) ->
  0 <= k <= n -> 0 <= P -> P + 2 * n <= 2 ^ 64 ->
  cells DPImg.psegs m' P 2 2 n (fun i => if i <? k then 0 else f i).
Proof.
  intros m0 m' P n f k Hc Hf Hs Hk Hp0 Hpn i Hi.
  destruct (Z.ltb_spec i k) as [Hik|Hik].
  - unfold cell. cbn [rdn Z_to_le_bytes].
    rewrite (Hf (zw (P + 2 * i))) by (rewrite u_zw_small by lia; lia).
    rewrite (Hf (bv_add (zw (P + 2 * i)) 1%bv)).
    2:{ unfold zw. rewrite Z2bv_add1. fold (zw (P + 2 * i + 1)). rewrite u_zw_small by lia. lia. }
    reflexivity.
  - apply (cell_same_outside DPImg.psegs m0 m' P (P + 2 * k)); [exact (Hc i Hi) | exact Hs | lia | lia | cbn; lia].
Qed.

Lemma arr_fill_head_eq : forall (hd : arr) k i, 0 <= k -> 0 <= i < arr_len hd ->
  arr_get (arr_fill hd 0 k 0) i = (if i <? k then 0 else arr_get hd i).
Proof.
  intros hd k i Hk Hi. rewrite arr_get_fill. rewrite Z.max_r by lia. rewrite Z.add_0_l.
  replace (arr_inb hd i) with true by (symmetry; apply arr_inb_spec; lia).
  destruct (Z.leb_spec 0 i); [| lia]. cbn [andb]. destruct (i <? k); reflexivity.
Qed.

Lemma call_ms : forall regs m1 m X,
  DI m1 m X -> hs = 32768 ->
  getr regs 10 = zw HD -> getr regs 11 = zw 0 -> getr regs 12 = zw (2 * (hs - 1)) -> getr regs 1 = ((waddr! (AddrP.f_deflate + 0xe1c)) : word) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memset) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe1c)) : word) m' s6p_rom)
    /\ DI m1 m' (set_head X (arr_fill (ds_head X) 0 (hs - 1) 0))
    /\ (forall a w v, cell DPImg.psegs m a w v -> (a + Z.of_nat w <= HD \/ HD + 2 * hs <= a) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r memset_clob = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_Defl6_5bp ()) [] "#/w#p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LQ!sp&8!sM%>O1S1?pB1000S1@Q1@g003ng005TS1Ap,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006cS1Bg0088S1Cf2f1f0O<g00C@S1Dg00BDS1Eg00TQS1F!s`$O1g00=hS1G!uJ7!s%+:O1!s$5S1HO3Q1D!uH%CZS1If5g00DaS1JQ15Q!s{&!v]$KO1S1Lg00EDS1Mg00E`S1N!sL$LO2dO3S1OO2g00FCS1Pg012oS1Qp,1p!t9%R!t9'Q1If6Q!t/,1!t/&SO1S1TQ1MQ!s}&T!s}$O2Q1Pg00BbS1UO1!sl/7Q!tu02!sr$!x5&VO1S1WO1S1X!sy-X!sy0;fS1Y!sd'!s^&Zg00GMS1[Q!w#+!sH$3O1O2S1\O2S1]!tU18!tU-3O1!t=-!s^'!tB&JQ1;Q!wo01!s+'1!s;:1!uJ/^O1S1_O1S1`!x=7!xC'a!tP';Q1a!tK$Q1<eS1bO3f5Q!zIHQ1BQ1Cf8f7f6!z?$GjS1cg00HES1dg00ILS1e!uB:!u32!uT+!wT$f!tz1g!u55h!s}7!s/%gO1S1i!sW3j!tV:!sO4kg00JY!ui=O6S1l!v61Q1Yg00<CS1m!x|/7O1S1nO2S1of8f7O;Q!v<$KhS1p!v}M9f8g00M7S1qf7!~#$NWS1r!s2&P5S1s!s2&QSS1tf7O1O?Q1c!z9$Eg00S1S1uf7O1Q1u!tm&O3!sG+Q1F!sB%F!sB-!s?%m!s?%!uJ'O3O2O2!}t$V4S1vQ1=!s%$vQ1@!s%$cg00VNS1wQ1eg00WWS1xp,2fxf=!{=4!xa/!x-/!s2+!xq0!s$3S1yQ1MO3S1zf;g00X^S1{O5Q!t>'1!t>'a!sM&|f0Q1{O5S1}!ur&!{GN<f0g02RGS1~f:g02SfS20!v@$sf:O1Q1UQ1\Q1UO5O2O<!t+$Eg00YoS21!s1%ZNS22Q1ef>!#7U%5g01KaS23g00>FS24g00[VS25f3g00\3S26f2O1O2Q!#5t'2Q24Q25!s7+Q1YQ1Z!w~-2O2S27f!wl$S28Q24Q1Uf4O2S29!sb%f5Q26f4O1O2g01F7S2:!si$GQ1:O1S2;O2S2<O2S2=Q!t~%7f6f5f4O5!#:Q$!s+/S2>!s/%i201vpB1120i211w!s1$1i221a!s1$2Q16Q15O1S2?Q1Dg00\SS2@g00]3!vx$U?!yk$_UO3S2A!#61+3f1O2S2BQ1If?!s2%CO3!tC'31r!t,$!zT&i242m'pB0124O2i251R!s3$5O2f0Q1dQ1eQ1hQ1jQ1kQ!}w5of:f9!}X$Q!}SO<f;Q1q!xt%r!s,%!y&&tf:!}?0Q1u!s?%!}:::!}:;:!}:7!tvS=f<Q1qf;!tv%!s,$s!s,%tf;!tv4;!tv>;!tv;;!tv5Q!#3'6Q!~~$!}a+AQ1zf?!}S$Q!}SW@f0Q1~f>Q!}I+>!}I:Q!}D$!{?&B!}?'Q!{,'!{$%!z{%!zv&2?Q!zN+!zE%Cf1O2!zB'!z=/!z7'!z2/!wfN?f>Q1qf=!wf%!s,$s!s,%tf=!wf4>!wf>>!wf;>!wf7!s{-?!s{>?!s{;?!s{3!xaGEQ1zfC!xa]D!xa%B!xa,B!xaGF!xaYG!xaO!vk'A!vk>B!vk;B!vk5!s]-C!s];C!s]1!wHGIQ1zfG!wH]H!wH%F!wH,F!wHGJ!wHYK!wHUFfE!vM;F!vM1g00`5!#8kCHfGf=!uJ$g00a@S2D!sY/fH!sR'fGO8!sK%bQS2EQ1e!sB%fGO4!s>%caS2FfGO1!s5%e>S2G!sM'p!sM,fMS2H!tY+fH!wj$g00gZS2I!sz%g00hdS2J!x,%2IfHg00j2S2K!#>_&oO3!#Nt$kES2L!uy$?!sw&0O1g00AbS2MQ1>O1S2NO3O1S2OQ!sP'fJf1O1Q!s?%!#<d&61x!wH$6!wH%!s$'!tP$!v21I!v2+H!v2$Q!v,%!s=$fH!u^$Q2FfH!v$$Q!u{%I!sV&!sC%!uv-I!u[+!sf$Q!ul-IQ!ug3Q!u;/K!u;4!u65!|AGNQ1zfL!|A]M!|A%K!|A,K!|AGO!|AYP!|AN!w~2K!w~+J!w~/L!w~$K!w~+K!w~/L!sV$K!w~5L!wm+L!w~3L!w~AN!w~H!tl'M!tl$L!tl+L!tl/M!tl$L!tl5M!t[+M!tl3M!tlAO!tlD!yjGRQ1zfP!yj]Q!yj%O!yj,O!yjGS!yjYT!yjO!w\$O!w\$N!w\+O!w\/P!w\$O!w\5P!wK+P!w\3P!w\AR!w\F!tW$P!tW/Q!tW$P!tW5Q!tF+Q!tW3Q!tWAS!tW:S2P!y6OVQ1zfT!y6]U!y6%S!y6,S!y6GW!y6YX!y6OFfR!wJ/T!wJ$S!wJ5T!w9+T!wJ3T!wJAV!x{B!tK,U!tK$T!tK5U!t:+U!tK3U!tKAW!tK@!xjGZQ1zfX!xj]Y!xj%W!xj,W!xjG[!xjY\!xjO!w;$W!w;$V!w;5X!w&+X!w;3X!w;AZ!w;B!t61Y!s}+Y!t63Y!t6A[!t6>!xIG^Q1zf\!xI]]!xI%[!xI,[!xIG_!xIY`!xIO!v~-[!vm+\!v~3\!v~A^!v~@!sh$]!sy3]!syA_!sy<!wwGbQ1zf`!ww]a!ww%_!ww,_!wwGc!wwYd!wwOIf_!vi3`!viAb!vi>!sf$a!sfAc!sf:!wOGfQ1zfd!wO]e!wO%c!wO,c!wOGg!wOYh!wOQc!vVAf!vV:fV!#\XOffeQ1qfdO1Q1r!s,%s!s,%tfd!#\X%g00k^S2QQ1effg00lgS2R!ti'!#t]$g00n5S2Sg00nTS2T!s8$o3S2U!vw$qfe!#h4%0KS2V!s:/O7!y>$!t''11cS2W!t''ZQ2S!s%$TO1O1S2XQ!sw&r!sc%Q!sr&r!sr6!#j8,ZQ!s`,s!s`1s!s`-g014;S2Y!tY'5LS2Z!sj%!v[&1SQ1t!sX$6!sV%6XS2[!sV$!sH$!sD'!#Td$17gS2\!sA23!sA%9?S2]!wmMgff!sg'<g01:RS2^!sK$!vf&!uy&!uF&!sQ'5O!#Fh'!#50HkQ1zfi!|_]j!|_%h!|_,h!|_Gl!|_Ym!|_O!y'$hQ!zw3!yt'!y5'qfg!y5/!s5&!yo/iQ!z^0!zQ-h!zQ1h!s`5!zQ;!s`0s!s`0Y!tB&!zG7h!zG&Q!zB%i!z#+h!zB&Q2\!s<2!#7|$!z8Njfi!sb'<Q!z3-!xG$!u[$!xU+!sL%!z32!us'j!vU<i!vU1i!vU3j!vU<!s`0s!s`0Y!tB&!vU7i!vU1j!v?+i!vU-!s<1!vUTkfj!sb'!vU0i!vU%!s,$!u$$!sL'5!}`QoQ1zfm!}`]n!}`%l!}`,l!}`Gp!}`Yq!}`Tl!yE<k!yE1k!yE3m!yE<l!yE1l!yE3m!yE9l!yE1m!y/+l!yE-!s<1!yETnfm!sb'!yE0!w[$r!s,%!wi&!sL%5!|r7n!uq<m!uq1m!uq3n!uq9m!uq1n!u[+m!uq-!s<1!uqTofn!sb'!uq0m!uq%!s,$!u$$!sL'5!|6OsQ1zfq!|6]r!|6%p!|6,p!|6Gt!|6Yu!|6Tp!xa<o!xa1o!xa3q!xa9p!xa1q!xK+p!xa-!s<1!xaTrfq!sb'!xa0!u<$r!s,%!w/&!sL%5!{R0!u5$r!u59q!u51r!tw+q!u5-!s<1!u5Tsfr!sb'!u50q!u5%!s,$s!s,%!sL%5!znMwQ1zfu!zn]v!zn%t!zn,t!znGx!znYy!znO!w}$t!w}9s!w}1u!wg+t!w}-!s<1!w}Tvfu!sb'!w}0!v?$r!s,%!vM&!sL%5!z2-!te$v!tO+u!te-!s<1!teTwfv!sb'!te0u!te%!s,$s!s,%!sL%5!ybK{Q1zfy!yb]z!yb%x!yb,x!ybG|!ybY}!ybO!wU$x!w?+w!wU-y!s<+x!wUW!vP$!sb%!wU0!uq$r!s,%!v#&!sL%5!y:+\fz!tJ+y!tJW{fz!sb'!tJ0y!tJ%!s,$s!s,%!sL%5!xwHp+01@Q1zf}!xz]~!xz%|!xz,|!xzFp+01A!x}Xp+01B!y$O\f|!wC+{!wCW~f}Q1tf|!wC3!u^$r!s,%!ul&!sL%5!xe&!t2M!wO$f~Q1tf}!t53}!t5%!s,$s!s,%!sL%5!xPJDQ1z!vT$!xS\p+01C!xV$!w~$!xY+!s4$!x\JE!x\\F!x\O!w:QB!uF%1t!wG$!w@$1cg01;bS2_!sG$O1Q1c!sz&!s6+Q2Hg01=7S2`!t1@!t#&AO1O8!vb$!si%!z@%!{0%Q1[!sW'O2S2aQ!sF%!#`a/!x3$!#nr@!yF,!tt+r!s0+s!s0+t!s0&!yRLH!yR&F!yR`G!yR+E!yR0E!yRJI!yR\J!yRK!sH%f0Q!xf%D!xf2E!xf'Q!xaID!xa'F!sd%!xa-EQ!xT=G!#tHB!t`,F!t`RE!t`'G!sd%!t`-F!t`>H!#pr>!z41F!z4+F!z4+F!z4+F!z4NL!z4&J!z4`K!z4+I!z40I!z4JM!z4\N!z4S!xE,H!xERH!xE'J!uQ%!xE-I!xE>K!#v9B!tNKI!tN'K!tS$!tN/J!tN>L!#r{<!yk1J!yk+J!yk+J!yk+J!ykNP!yk&N!yk`O!yk+M!yk0M!ykJQ!yk\R!#4yT!x3KK!x3'!zA$L!x3/M!x3>O!#x0A!w4%!sf=P!#x0:!xq1N!xq+N!xq+N!xq+N!xqNT!xq&R!xq`S!xq+Q!xq0Q!xqJU!xq\V!xqU!s^$P!wK>S!wKIQ!wK+Q!wK+Q!wK+QO1O5f0!sZ2R!sZ+R!sZ+R!sZ+R!x#%!$Q0&!#pu&!tb$O1O2!$bV&!$R<'2S2b!ww&!sX/r!sX-!$Rh6!#^6&!sM-F!sM2g01>GS2cg01?[S2d!tp&SO!v9$!s5$!sW&1S2e!t'05Q26g01A:S2fQ1Eg01AZS2g!sh/O2O1S2hg01C;S2i!sA/S2jO2!sk%Q!sf$Q!sa%!t<'O2S2kO1S2lQ!s_%!tU,mO2S2n!}a&4Q1UQ!sr%4Q2lQ2h!y-%O!#\MJp+01Y!|+&W!|+`X!|++V!|+0V!|+JZ!|+\[!#JFM!z25U!#dD$!yx<V!yxIV!yx9Q2cQ!yn+V!yn%!y_5!xr0!sO'!yU%oQ!yP+!s<$S2pO2Q!xo2p!xo,o!xo1!uH7W!uHIW!uHFW!uHKW!uH,q!uH,!s<$S2r!uH5r!uH,q!{7T]!{7&[!{7`\!{7+Z!{70Z!{7J^!{7\_!{7[!xM$Y!xMIZ!xMFZ!xMKZ!xM,s!xM,!s<$S2t!xM5t!xM,s!zm>!tw$[!twF[!twK[!tw,u!tw,!s<$S2v!tw5v!tw,u!zDRa!zD&_!zD``!zD+^!zD0^!zDJb!zD\c!zD[!tn$]!w|F^!w|K^!w|,w!w|,!s<$S2x!w|5x!w|,w!ys2!tN/_!tNK_!tN,y!tN,!s<$S2z!tN5z!tN,y!yJPe!yJ&c!yJ`d!yJ+b!yJ0b!yJJf!yJ\g!yJQ!wS/a!wSKb!wS,{!wS,!s<$S2|!wS5|!wS,{!#3n3!t/7c!t/,}!t/,!s<$S2~!t/5~!t/,}!xZNi!xZ&g!xZ`h!xZ+f!xZ0f!xZJj!xZ\k!~~U!w47e!w4'!w1,!s9&!w-3!sE'f!sE'!w:%!sx4!sF&!s&$2!sf6g!sfBg!sf,!x9Jm!x9&k!x9`l!x9+j!x90j!x9Jn!x9\o!#k0N!vk1i!vkBj!vk,g01D^!v0C5flushp,2ra!v=/,2HH!un&!x>%B!sD$!tG$!sN%!%31+1Q1`O1S30O1S31O2S3!uB$S33!sf-Up,1SO2S34!u1$5p,1S!%<p0!%>K4SO1S35!uG$!s$0S36O2S37Q3!t5$8O2S39!t:%g01FTS3:!vR$!$DX%O2S3;!tD%!$Dl+2bO2S3<!si&=O2S3>!t}/!$:\'O2S3?!sd'W!sd0@!sd&AO2S3B!sd0!%7L+S3C!sd$!t|'DO2S3E!t91K!sS,F!t9'!$PI,2S3G!sd&HO2S3I!sd1Z!sd,J!sd'!s:&!w$4^O1S3K!vg,LO2S3M!t'&NO2S3O!t'/g01G0S3P!yH$!t1%Q!t1&!s;+Q2nO2S3R!sk&!xS$T!sh/H<S3U!sh-VQ3:!sh$!s;'!#@W%2eO2S3WO2!sp&XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`!#3|$33Q3`!#3GH22!#3G$20!#3G^21!#3G'o!#3G/o!#3GH23!#3GZ24!#3GM!v6&cQ39Q3_!v?J6!v?&4!v?`5!v?'23!v?/23!v?J7!v?\8!v?O!v6%cQ3>Q3^!v?J:!v?&8!v?`9!v?+7!v?07!v?J;!v?\<!v?O!v6%cQ3BQ3]!v?J>!v?&<!v?`=!v?+;!v?0;!v?J?!v?\@!v?O!v6%cQ3EQ3\!v?JB!v?&@!v?`A!v?+?!v?0?!v?JC!v?\D!v?O!v6%cQ3IQ3[!v?JF!v?&D!v?`E!v?+C!v?0C!v?JG!v?\H!v?O!v6%cQ3OQ3Z!v?JJ!v?&H!v?`I!v?+G!v?0G!v?JK!v?\L!v?O!v6%cQ3TQ3Y!v?JN!v?&L!v?`M!v?+K!v?0K!v?JO!v?\!%7\N!v6$g02VV!#Ii]!$kt&XO1S3aO1S3bg01P5S3cg01P`S3dQ3b!sL'!s%$3bO1S3eO1S3fO1S3gO1S3hO2S3iQ3:Q1nQ1GQ18O1S3jO2S3kg01Q8S3l!vE&3dQ26Q3:g01Q]S3mQ3bQ1ng01R?S3n!w4$nO2S3oQ3hQ3jQ!s:%!sr%pO<S3qg01RYS3r!#Ly12L!#Ly$S3sO1!#GR&6Q3sO1O2Q3rQ2kO1S3t!sA'lO2S3ug01S>S3vQ1ZQ!#L;$w!u=$UQ1ZO2S3x!sU&3!sk$!s?$3!wW$1000S3y!s/'z!#J#&!s\${g01SfS3|g01TBS3}!t,%f1O3pB0000i272Ha!x=$7S3~Q3{Q3|!t9'!t-+!xq$7S40f1Q3ng01Tfg01UL!t7'O2Q3xeS41O1S42Q3yg01UmS43g01VMS44O1g01W9S45Q!s3'YS46Q1E!s3$X7S47!s3+US48g01Y9S49!s;'YdS4:g01ZCS4;Q4;g01ZcS4<g01[CS4=!#wA$[nS4>!x%+4?g01\QS4@Q!s<%!x'$4AO4g01]8S4BO7g01]XQ!t6&Q4<O2S4Cg01^:f0f2Q3nQ2@g01^lS4DO2Q1D!s6%_Lf0f2O2Q4DO3dg01`8!tE$Uf1O3O4S4Ei284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:Q3kf0i2;7__arith!s<$;i2<7__sat14!s7$<i2=!s7&3!s7$=!s='>5cstr0!s5$>S4Fi2?4cstr!s7$?O4O>Q2I!}Q%g02Wk!t|$Eg01adS4Gg01b@!s9%O2S4HQ3bg02XHQ1B!~#%2sp!~+1O6g01d:S4I!s]%!xx$UO4S4JO4S4KO3g02Y[!sC&4KO3O3Q1<Q!#N]%!#Q\%g01o<S4LQ1;f0O2S4MO2S4NQ3:Q4MQ27O2O2S4Ofnf1!#4z%2S4PO2i2@2Hx!zt$@!s+$6Q1<Q4!$%//2!$,T1!sQ$1126p,6MEMSETp+02Op+02Q!$^I,UQ1]Q1bQ!~55N!~5&4QO1S4R!~8,4Q!s>%SQ3tQ3uQ3wQ3zQ3~Q40Q!{t$p-0!u|$3!{c$Q!{k,eUS4TQ1Ef!sf$UQ!{k,f3S4V!zV,:Q!{\$Q!{W$fWS4W!sB7Q48!s=9=!tM$!|$%UO2S4Xg01g;S4Yg01gbS4Z!sA$3O2S4[O4Q4BO7S4\g01k0S4]!s{7f3O6S4^O7Q2MQ4;O1Q4\O8Q4CQ4E!{Z%!{N%!{E%i2A4__x1!ws$Ai2B4__p!s4%BS4_!v?&!#Tj&!xV%`f!#\^%!|d$2S4a!#4;,A!s+$BS4bf0Q3D!x/+fEO!|$%;!|$%!|4/!|'%!{x%Q4RQ!ww=!|%%e5S4cQ44g02Z8g02HPS4d!y%$TO2S4eg02G;S4fg02GgS4g!w'$eg02ZdS4h!sj$2[M!s-&n!%w;&4iQ!sl&XO2S4jO3!|:$I9S4kO2O2!y='O3!y?'Q!y0,Q!y'9!xgB[g02\LS4l!xr'HO2!xT+m!x/,!sk@XQ!yD$iiS4n!ye-ZO2S4og01nYS4p!t=%!sB'!%z#'4qO3S4rO3S4s!tG&!yB=!y:%!sg$DQ1Ef0Q1HO3S4!#;w&!$2U%[f!%{1-4uO!#:L0Af0!#tD+p+02RO2!y/`!#=1$2;O2S4vQ!#<~'2;!#<~'2<O2S4w!#<x%4x!s/'y!#<D%!#<l$2;!#<l+!#<f%4z!#<f/2<!#<f2{Q42Q4xf4Q!#<Q$|!#3[+!#3^7iKS4}!sA$TQ1Ef2O2S4~f1Q!#<`%O4S50!yiD!#3i9!~l94O6S5!yYAg01hES52!y:'!y\%oQ!#4'%!&$c%2S53O3O3S54!z/%hhS55!sQ&10Q30O1O3S56!y^'7S57!{%I!tI6!zo$53Q4qO!tD$Q4@Q!t<,;O3S58!zoJi2C4__x!#GA$C!#51$!wj,1cf!%v6%f0!{$%f!#nu$!#i&%59!#b{$f!%vM'[f2!{F,O2S5:O2S5;!y43!#5_$C!#5e$f0Q3C!{],!#5l+HO!#?#$;i2D!#?#%6!s7$D!{t5i2E!sI&5!s7$E!sO-!#6<CvQ4yQ4zQ!zq'Q!zj$!za3!zG'!zB,!#:nVXQ4YQ4X!wf&!sSE@Q!x;,7!x;;!#9{'Q1UO2Q4wO2f!#B5$;!vO;!vD<!#@~$!#@^+!%{z-]O2S5<O2O2f2f1!#?U5P!#?U%5=!#Jd-5=!#Jd$!#:V;Q!~r8Q!~m&!~c$!~r$3O2S5>O4S5?!~h[!#9j@Q4YQ53!#9]&5@!}RB!}1%!}X:!#3%%1!#3%'A!}h&S5BO3!~h-C!~h,!u'9!tV[5AO3S5D!t;-!~nC!~f%i2F4__x3!s4$FS5E!wi,!z#$f0f!#O7$f1!~z%5:!#Sp$S5F!sH&1f!s5$GQ3:f2!#3%,!x1%H!#TG&!~p8FS5I!#;O-Q!#H:$7O!&'V+f6!~z'!{@:!{4&!#UK%!#H>&2Ip+02O!{803eg02]3Q1|!#S4%1UO2S5JO2p+02Hp+02Kp+02Jp+02IO@!#YDISQ1PQ1yO1S5K!#H}%{O!&02/bf!#p_$!$,&+<g02^>S5Lf1Q1OO2Q!&=$$c!#X>8U!#X>4Q1cg02^hS5Mf0!u\,5<g02`3S5NQ1U!#<8$O!sQ%a=S5P!tm$!sV1O4!t9$!#K_,Rf0!#K_'!%G}+2!#Ku,S5Q!tZ-!%am,i2G4me!&,5%GO2i2H5regs!s7%H!$$WJ2TQ!vi%!$RG2!v5$!vS%!&={$L!&3~$5R!va&S5S!vd<V!vd8Q!v?$Q!v:%R!v:CS!v:/!u|;!ut'!uk%!uiJU!#_z%S!#_z_T!#_z'R!#_z/R!#_zIV!#_z[W!#_zM!v&CV!xm&!%fQ1!xJ>X!xJET!xJCU!xJO!u7AW!u7&U!~i12Q!&;g'!{722Q!{%+!uZ31If4f1O2!u`&Y!u`EU!u`CV!u`M!z|J!$T&%2!$T&_2!$T&'2!$T&/2!$T&I2!$T&[2[f1O2S5T!{#K!u|;!xe%W!xe14!xe<4!xe@6!xe$!tc3!x\3W!x\CX!x\G!uF8Z!uF&X!uF15Q1|f1!uF75!uF@7!{,-\!{,:Mf1!uD/Q!#:g'!ug,X!sI1!ug5Y!#:_73!$tJ?!#:9K!$TC%2!$TC_2!$TC'2!$TC/2!$TCI2!$TC[2_!{P%U!{PK!uv3\!y&&Z!y&17Q1|f3!y&78!y&@:!{J%U!xy84!xyC[!sI1!xy5\!xy86!xyD!u6-9!u6@;!{:-`!{:<5!u?C\!sI1!u?5]!u?87!$|^A!{8H!$U7%2!$U7_2!$U7'2!$U7/2!$U7I2!$U7[2c!{8%V!{8K!xG';!xG@>!zW%V!x>88!x>C_!sI1!x>5`!x>8:!%%vB!ux1C!ux&d!z7<9!twC`!sI1!tw5a!tw8;!$|n?!z5H!$Uz%2!$Uz_2!$Uz'2!$Uz/2!$UzI2!$Uz[2!$UzN!yr2A!#3;,f!x&<<!x&Cc!sI1!x&5d!x&8>!%%rA5Mf=!tICd!sI1!tI5e!tI8?!$|`=!yKH!$Vk%2!$Vk_2!$Vk'2!$Vk/2!$VkI2!$Vk[2!$VkN5Mf?!wNCgf@!wNAh!wN8B!%%0?!t%%hfA!t%Ai!t%8C!$|~:!xOI!$W%%2!$W%_2!$W%'2!$W%/2!$W%I2!$W%[2!$W%N!w-%jfC!w-Al!w-8F!w-:g02:CS5WQ16!s^$1!#@{$!#@`%6f2O1!uQ$!&Nh&4Lf3!$+Y$L!&a?$O3S5X!sx%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!uf&S5YQ5X!sB&4O1!t$$!sB&g02:a!vu&3f0n20010!s#$12!s-%0i2I2b!v?%Ii2J2b!#|p$Ji2K1n!s1$KQ!uO45Y!un$I!s+$J!s+$Kf0Q1;Q1zQ5K!#`x&yO2!uD+!sC%!uF$Q1;Q5KO2O3dO4i2L1HpB21!w'&<!&iT&y!&qz,y!&qz$5!$+q$;ES5ZQ1<Q5K!sV$!{5230f0!yf$!#GS0KQ1|!&Um%S5[O3i2M1b!uW$MfBQ1zf0O6!|%5o!|%&m!ss1JQ1|f!%Ev$!ta$>LS5\!|yF3!$T[%3!$T[_3!$T['2!$T[/2!$T[I3!$T[[3!$T[IfKQ5\!u}>1!vu&o!vu1L!#Tc3!v6Q0!v6+n!v60n!v6J2!v6S1IfN!#?>+33!v<AfGg01dZS5]!zs6!v0&!zt&5[!#7&WofG!uw&m!uw0m!uwJ1!uw,8Q29Q!&p:'N!&p:<!vGKM!vG-2!vG9f0g02bN!#8\$G!#<v/4cQ4HQ!$8i+!sA'1]O4Q43Q4HO1S5^O3S5_f3Q!#pZ&!sO+f0!#pa$0Q!#v`$!#v\5o!#v\&`O1S5a!#v_,`!s>%b!$73A1!#ve7!#vKD!#tQ+g01jLS5c!sM;!$&H95O6S5d!#t-J!s+$F!s+$!$#t-EQ5FQ!#G/%!#s_3Q1[f3!$#b-!s$%f!~P$!x3+!#sm/!s+$Bf0g01kTS5e!#sx+f7!w],6O5!#spFg01l1S5fQ5!#YB%ge!u7$!#t%%O7Q2HQ5_!yP&O3Q1<Q!sT$Q4MO2S5h!uP&!y$-!#uN%!st$i!$1#$5i!y4'5fQ5^Q!s>$!#>U,32f2!#>?'f0!sw92O2S5j!sw&j!sw&fTf3!z1532!z1'kO1S5l!z1-k!s>%m!#}m;5EQ!#wn79O!#wn\f0O1!uq'jO2Q5e!ut04f4!ut-n!#?2&!$3y$Lf0O1n21!s<'211000!s'$!sF%!wp%!w_$h!s}01!#B4;1N`S5n!$OjbTO1Q3bQ3cQ3d!s7-!$6b%!'3y&nO2S5oQ!$O23Q3m!s[+!sS'!#@n%!{t'!$OM$Q3oO<Q5aQ!#3-<!$-rD!$%v?qQ4@Q4?!$-['!$-+95o!$,t/!xd=4!v2&!$Rd$3hO1S5pO2S5q!$RL,1!'1b$5rO1S5sO2S5t!vC9!u{'Q5pQ5s!vB&!sX%uO<S5v!v:~Q4?Q!$NQ'!tB%w!vEDt!vECS5x!vH'O@g01`WS5yQ4GQ4!yo+g01b`!$LA>S5zQ4JO4!s]&3bQ!s7&S5{O2Q!{Da3bQ3e!x3,3e!{:&!x$%4O1S5|O2S5}!wxB3eQ5!$&~&!sX%~O<!#4]50!#4]%60O1S6!$3I,60!s>%2!xL~!xL'|O2S63!xLD}!{kSeQ5p!#7\%|!yZ%64!vV:!vM$5~!{P&5uO<Q61Q!ut{6!$3F$!{7D64!uiKO@Q5yQ5{!zS'e!zS'!zPd2X!#6i,X!#6d+Z!#6_$65!#6_9XQ1Z!#6U&Z!#6P0!zE51!zE'6O1S67!zE-6!s>%8!zEzo!#7#H65!z:O5qQ5tQ5vQ67Q68Q!#3z-Q!#3u+X!wi'Q!#3>fa!wl,!s2$!#;R+!'GR'69!wy&:!{k:aQ69!wy&69!#;K1lQ!#@H=!wJa>!t?+!wRI:!wRX!u8%!wR93a!wRo2T!|@-T!wR,U!wE&;!|@:TQ1UQ5J!|8A3!|8'<O1S6=!|8-<!s>%>!wlzX!wdJ;!|8Y=Q6>!|8;T!|8pbQ3f!#<P,f!#<P/VO1S6?O2S6@!#<PBfQ6?!|<'!sX$A!ww84!ww'BO1S6C!ww-B!s>%D!#<P~!#<P$!tn%E!x&D@!#<PRf!#<P'6?!#<P%F!vV:!vM$6A!#<P/CQ!ut{6E!#<PIF!#<PZf!#<Pk3bQ3g!zP-g!zP0^O1S6GO2S6H!zPCgQ6G!zP'!sX$I!zP85!zP'JO1S6K!zP-J!s>%L!zP~!zP'!tn$M!weDH!zPSg!zP,G!zP&N!vV:!vM$6I!zP0KQ!ut{6M!zPJN!zP[g!zPph!vp$iQ3kQ3q!y\66!y\'OO1S6P!y\-O!s>%QQ4F!wd3h!wd+3j!wd&R!wd:!$|=$p!wd0PQ6Q!zZzA!wdJR!wd[h!wd/]!#i~R9fQ!#g,$3!%<9/3!%<90S6SO2S6T!#g3:!%<?'S6U!#g62X!#g6TS6V!#g92W!#g9,!%<s5S6W!uu&!'WHDQQ6T!'WIS!vJ+qQ6TO1Q1r!s-&s!s-&t!s-$O?S6X!#wt&EQ1u!sD&!'L28!sC&!'H,5!s@&!'Pv0S6Y!$Wr$m!u]Fp+038!x8%!ub$!'@,0!uE$!ug++038!'@3,!sC,!s?$!&K#$F!s3%!&1u$Q!sL'!%N/,!&mn11o!&Yz$g02clS6Z!se&!&Z&&1!%ea,!sC-!&xA%!',y/!t7$!s<&I!tj+!&}A,!tX3!&y+4!zb%!$>T@!s$%!yWGS!|@&9!|@09!#pG2;f0!w<6;!w</:!w<2<!w<';!w</;!w<2<!w<E!vr&;!w7?;!w7?<!v{/<!w76<!w7D>!w7J!uv-=!uv'<!uv/<!uv2=!uvL<!uv?<!uv?=!ub/=!uv6=!uvD?!uvF!z,GW!z,&=!z,0=!z,8!vg'?!vg'>!vg/?!vg2@!vgL?!vg??!vg?@!vS/@!vg6@!vgDB!vgH!u['@!u[2A!u[L@!u[?@!u[?A!uG/A!u[6A!u[DC!u[D!yBG[!yB&!&Q{/3A!yB8!vL$B!vL2D!vLLC!vL?C!vL?D!v8/D!vL6D!vLDF!vLF!uL-E!uLLD!uL?D!uL?!&Lt-3E!uL6E!uLD!&M6@!xpI_!xp&!&QA/3E!xp8!v='G!v=LF!v=?G!v=?H!v%/H!v=6H!v=DJ!v=D!td7H!td?!&Jp-3I!td6I!tdD!'^X@!wyGc!wy&!&O-/3I!wy7!uU5J!uU?!&Fj-3L!uU6L!uUD!'\/@!tB6M!t-/M!tB6M!tBD!'[]>!voGg!vo&!&L2/3M!{j8!u31O!tw/P!u36P!u3D!'Y4>!sn,Q!t&6Q!t&D!&FL:!v5Ik!v5&!&IN/3Q!v58!t_$S!ts6T!tsD!'V0<!sl,U!slD!'UQ:!u_Go!u_&U!u_0U!u_=W!t]D!'Rs:Q5]!'fx2r!tY,!tT$X!tT0X!tT2S6[O8S6\!v:$E!&}R%1SQ6[O4S6]!s=$FQ6[O1S6^!s4$Q!&~E%!#7YIXO1O2S6_O7S6`Q!#5y7X!#3J'S6a!~12frO3S6b!x%%!tj&2JO3S6c!s:'!v[1S6d!v^2ft!v[:S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2g02eQ!x_05_p+03Y!w,-6[fMf!%0r$cQ24p,1S!$<r+37!}/$5g!$7=4f2!sK%2!$68%S6l!$4A$f!s3$mQ5e!$6x3f3O2S6nQ3:f3!s]+o!#]]5]!#]]&pO1S6q!#]],!%wv$6r!#\_4!$;i/1EQ4cQ44Q4fQ!%Hl%dQ1EQ3bO2S6s!s:0!xi&O2S6tQ4eO3S6uO3Q4kO2S6v!sn:aO2S6w!s:'j!s^&x!s^+!#^8'!%?A$!%710!s+%!#^H$f4!s<05>f4!%C2,6z!s5/O4f!sj2!sp3TQ1Ef4O2S6{O4S6|!sd/!t8,!sV,~O4O4O4!%8Uw!%Cb&5r!v{%}Q4Y!%7u,W!s<%~!#`k'!#e~?~!%7B+6}Q4sO3S70O!%8L'71!%8L+!u9t_O2S72Q4YQ!t|V72!%\p&6O2S73O3S74!u/+!u+C!$E99!tL@74!ty$}!tyH!vq,!%<e'[O!ts$5Q4YQ72!ty6!$F[86O6S76O8O8!$F]Ni2N4__x4!s4$N!$Fk5!#4G&f2f3!#3x$3Q25f!&[I'[f0!$=x+O2S77O2S78!#>o'4f2!{w$79Q3:f4!sb%3!#B`&23Q!%Hh$3!s:$f4!&4U%5f4!%<X%!sz$:O2S7;!+?}$f7!#7+'!s+/!$G|6N!s+$Bf0Q5e!$mb,p,1S!$H4,5f8fbO!vF%;i2O!%HP$4!vQ%Oi2P!s7%5!#iY$P!#iG-i2Q3Hi!$[F$Q!$DD+!vH$5eQ5e!$D,8S7<!$\R,!$D0%!sI,Q2LQ5gO1S7=!$I4/g022?S7>Q5!'`>$36O3eQ!s6,2JO3e!#7t5X!#7t%7?O1S7@!#7t+7?!s>%A!#mU<_Q!%[,$8p!#Z2$1\O!%['GS7BQ7@Q!t%9!%Kp8!%`98!%YxF!#3a9^!}1G4[Q!~s%CQ4YQ!%R:,!%R7H!s]&!%Q`J!|o1cf1!{T&0!{e$!%QH%!s:&1!#4a%D!%Q-8Bf0Q34!w]'_!w]0!%M@MS7EQ!&<L+2JO2S7F!t@$eO?Q5]Q6]Q6kg02fh!#@L0Q6[fI!#@H$!$P~$0O2S7G!#@851!#3>$1!#?Y&7H!|5&!z;$IQ2L!sX&!&=y3!&=m'VO1S7JO1S7!&:#+7LO2S7M!#A?+!se-!+O{-!+Us1SO1S7N!sl'!s$,S7OO2S7!'}3$1f0Q6l!|Z6\!|Z'QO1S7!%hX,7!%hX$7!%TI6!#AM=6sQ!#@D'!sB4!#@n,6t!#@W$k!%c+-!#@h4~!#@/+!#?K%3!#@9/6{!#?x2!#@j+!#?m~11!#?m&7T!%QT/!}YB!%Oy,7TQ!%Q$/!#=Qw!~+$7T!#=QM7TQ5DO3Q4YQ!%l-'!tk,g02hH!vjl!%Rz+>!tI$LO2!tH%!vmV!sl,OO2!%Sb-6!#?#P!#>w$Q!#>n43!~V,25f3!%Sd'!#>2%7D!#>'/5HO2S7!%Os$!&Ow&25f2!u[$!#?`1!u$$2O2Q5e!#>ILf!%?0,!#>:+8p,1Sf5faO6!#6=,O!s+$!#>$/!#=y,6m!$[7&!tt$7M!u?$3:f4Q!#3D+!$[<80!$[<B7BQ7EO:Q5]Q6^Q6jfE!s1$`Q6ig02hlS7VQ1e!#7/+!#SO?6_!#Pg,!sP+!#Pl+!&JQ/Y!sh+1oO2S7W!w&'gQ23Q6lQ!#Pa&6oQ6qQ!#OhF!#5D'6y!s/'v!#4k-S7X!#NX?5!#NX25!#NX,7Yf2!#NXK5!#NX%5O2S7ZO4S7[!ss1\!t;26{!sF1]!s5/!#6%F!#M#x!#6;$!#LtVT!#K#&q!s/'!y1%VO2Q4?O3S7^O3!#6\~1EQ!#LA%!#6\Q7^!#5:$!#Mg'!#LyD7O6S7_!#LyR!#4x$i2R4__x5!s4$R!#C60!#5:0!#L@&!#L[/4!yz%`Q3:f5!#L6+!|i'Yf2Q1n!#A<$a!#5f0;f5!#5f'5Q1Yf3!sP&f4!s+$8!#LeQR!#Lk0!~H,!#5\'!+n#+!#Lz/aO9!#5bK!#L7A!#L/1!#Kr$!tY,7WO3e!#JE<!$g1hYQ4q!z0+!$9w924!wi,!#R&&!$c|C7b!v,%!wz$6!#]]'!%{a-7c!uUD!#Mw&!#sH+p!'7N$!tLA!tI&!#MyX1!$v|5!%z3Z5!%xHP53!#3u%d!#@H%!#N/R!%m62qQ7d!#G0$!#NER!%xwBf!$oT$!#NU47aO2!%xZCF!|n-!xH/O!$sq/!#NgMfA!#NN%aQ6hf=!s1$bQ6gg02j?S7e!#ri/Yfrf9g02kRS7fQ5_Q1l!s='ZQ1EQ!#Nf$7HQ7IQ5fQ1lf2O2f0Q6lg02=:!#hl&!$>L4f3Q7RQ7!&6->!s%/!#6/+!}~4!#=C35>f3!#<b-g!&%l-!#L6+!#LF+~!#Kz~EQ1^O2S7h!#H-/S7i!#KxMh!%vK98O2S7j!&%0'!{h5!%$h:d!s@;76!s@<_!#=B;!#<'88O6S7k!s[<!vm9!v5[7jO3S7l!uz/!te:9O6O7!s$+!%'GSi2S4__p!$}W$Si2T4__p!%xi$Ti2U4__p!#d2$Ui2V4__p!#>?$VS7m!{9<!#>0$!%/Y-;!#=g%f4Q23f5Q23f6Q23f7!#Xd'!%?T%!#M,&2!#Lg%!#>#$8!#>P$O2!%+\B!s+$S!s+$T!s+$U!s+$VS7of0!#Yx+!#Ii'9!tA%9Q3G!#?b$p!sK-Z!sK4M!sK%q!sH&!&k}'f9O2S7r!sL&R!tz'S7s!sr'W!sr4@!sH%t!sH'R!sH4!#[[%u!sH%p,1S!sC-!&Dv$7v!#\B&!'_8&!&nb0!#[\+O1O2!tu%w!sh$!sU$!w\$!&0i59f6!#@z/!#<V<!vL,af3O2S7xQ3:f3!t+,!sG'!u5$!#Qe'!u5'y!sg-!uw'!sK,!uw&z!sK-W!sK4!vf&{!sK&!#wl&!&H7%7|!xd6!sc,!xd&}!xd6!sK,!xd&~!xd43O2S80!sL&!xd+!s$'S81O2eO8!#DD,!#S$$!#9N$4O2!#RlJ0!#Rl1O6O6Q5]Q6cQ6fQ!&KH&p,1SQ4M!u,$Q4MQ7FO2O2f_f1f7!}C%!%0u&!sl%Q6ce!sl$dQ6e!sl+!#E[+!sq-!vF%!sq$3!sq9d!sh$2Of_f1Q4P!sE1!#P$$!s$,!wn$\!s+$]!s+$!$%9S!$%q$82!$9m682!$5Q&6!'J0,e!$,9FrQ6[O;ei2W3BG!#LR$Wi2X3BMP!s3$X!us%n2!#WH$010121!x-/i2Y3BMS!s3$Y!sSEZ4Bag!#7/$Z!sTE[4Ble!#pb$[!sTE\5Bpend!s5$\!sUE]3Btl!s3$]!sSE^3Bar!s3$^!sSE_3Bsc!s3$_!sS'1!sS6212L!zM$XQ6YQ5]!x~&Q!+E;Dp!$]0$O2S83!+1Y&!s;/4!+:o-Q!+;Q:!sW-5!+;W'!s;-6O7S8!so0!#P?+!so-6SO2S88!zh'SO2O7S89!s^$Y!tO&!+'z5!t7'6S8!&=E$[!sR$!sI$!sE-4S8!$ZV$\!sB53S8!}z%]!$]VT!sk+<S8=!'Wx0!$a'$!v$'Q6!t|/5S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2Q!#_{-8!x9?83Q84f9!#>{'!#8\+!#_{/!se+!#V8+!xs/8!wp%D!~R'!#`27!#ny4<!#ny%8EO1S8FQ!#ny'8E!s>%G!#`aG1!#o&6!#no'!#nf,S8H!$139eO2S8I!#oC,uO3S8J!#oFE!s+46{f6!#`k%6O2S8KO4f6!#JU,6!sT07Z!sC3!#K5'8L!#az-!#K'%2Q5>!#K'z!$0^/fO2S8M!#^WG8MQ4@Q!$0K-8N!$0K}9O2S8OQ4YQ!tnP!#Ia$8O!#TU,h!#b?~!#Ur,8O!#qH'!$0SI!#bw$8O!tkL!stAhQ4lQ5D!tI'!sr'7k!#bp$!#brT!s+$Ri2`4__x6!s4$`!s+$!#bx7!#b{$!#b`-77!#C1&P!#3~$f4!|<%QQ3:f6!#c,2!#Cw$!#Co%Q!$0q'5Q5HO2f6!#XX'6Q7:O2f5!t%%S!#@+$f5!$1/%4O2O3f:!#c<7!#LI<!#cB-`!#YD'!$15/!'<?,!#5k,AO1O!'Xa,!#cZ1?!$-9$;!#Ic,!#c_v!#7_583O2!$0e87!#76&TO1S8U!#76,!s7$VO2S8WQ!#bD'7ceS8XQ8UQ8W!#Yt=!||$!$/ik!#3#?!%4'$!#{;&Q!&gxK!{M-!$/1+!%73$f0O!%kU%a!$-o8=!#;y+v!#dRI!vP<!#dRB!#;0-8J!#::1!$&X67gO4S8Y!#dxZd!#d$P!&_e'4O2S8ZO3S8[!#e'3S8\!#4{_53Q4lQ8[!#4{2!#ezQ!&aO$!#ez/S8]!#5bU!#5H1cf!#4L&0Q7:!#f%'S8^!#4<%2Q5HO!sJ'2Q8R!#f92!#49<!z-$;!#3Y,!#3u-!$j0$!zJ+yp+01[!$#'/!#fYMp+02?!#f\$87Q8C!#E#4!#IB085Q86!#Du/W!#Du6W!#4<,Z!#Iw/!#Dp%_!#Dp?8FQ!#DAR!#Cx4!#Cm-!#DS%tg02IeS8`!${g$J!$+k$ZO2S8aQ4e!#dB%!#D:U!#gA+!#D55!#Cf0!#Dp3!#DB6!$#G0!~4C!#Bd~11!,qt$2S8b!#BiZbQ!#e>0!#B^|b!#B^Yb!#B^ijQ4lQ5A!#B^r!s+$!#BV?!#B=$!#B4&7U!|i$!#AO+f4!#AGzW!#AG0r!#AGD>p+01X!#AG~Q5_!#41285!#AB$!#@R?!#~0aoQ4YQ4o!z6+!#~0=ZQ1Z!#}~D!v$%Q2!#}{$XO1!s\$!u;D!#}n&A!#7C+r!#@?~!#@?2!#6t18`!s+$aQ6tO3!#6d%!#@`:!#@PD!#?;hZ!#?;P4!#>}1c!#>}c!#>d+f3O3S8dQ24Q7n!#>_O?!#>_4r!#>_,!xj'up+01W!#>_^;!#>_%9Q8BQ5ZQ1!'w3/!#`M&e!s>$QQ1efR!#`H1f0!#`<%!$kX-8O!$kX18fO7i2a1z!vN$aS8g!t;&!#pN+8gg02lfS8h!vc$!tA,p+039!tD;!t>+O2O7!t'%p+027!''q/1JO6!sr,8!#bZ2!tR,!sz/!uq$O7!s7$cQ4`!#A8$!%>X+2O2!vO'@!#?Z$mBf1Q1\O2Q1U!sq0:O1f1O3!#nn'2000!vL$!%Bm$U!&xW/7:O2!uX$O!#x{$ag02m_p+03;fT!$D\5!t83O2Q1\f2fDf@!#P,5:!#P,&iO1S8j!#P,,i!s>%k!#4';!~f6!wq$4i!~],S8l!~^2S8m!#P@N!'3C,!#PKYYQ4r!~++n!sVBrQ!$M80!'3KF4!#yl&1UQ4uO2S8oQ24Q4!+v0$!'39>3>O2S8p!}d-!#7U=jQ!wR>!#8W'!':G,q!#8WJ!t$;!$7Dt!'0W,8c!$5UX5!,}x&!|$'!'-lVt!$55[1f0O>!#585!-%T0f1O3g02oC!sD/\f1!x4B1EQ!|+[8n!ziJ8o!vL/Q!z<h!#>V=8l!#>@<!',/\\!}}B[Q4@!#Hj+!#I`a!#?-$!#I`4!tka!'+V-!#?GN!w3,!#9|+f!#Se$8d!#47'!$bM'!$nL$!#?M@!&3>/!#>+-@O1O2f7f6p+01S!&7BHO5O6i2b2Hi!t~$bi2c1!s1%c!#>p9!#>2-fO7ei2d2C!'QV$dQ8e!#=F&88g030iQ!#=#-!}%-S8q!$'N$8:Q8Ag032F!#X+1!#xw%g033Zg034j!#y%63g0368S8rp+023g037F!#XQ/Z!#XQ2!$-O$!#X%^!$V^:!#V6$|f4Q6z!$}--!#a@&!$dQ;!$?x-!#VN~!#VNC2Q1K!#?+$s!#VNZs!${^&LO2S8tO3S8u!#V\~!#U|&s!tyIuQ!$UJ9!${&T!s+$!$zz?1!$b@/1Q77O2S8vO!$U-+3!$`s+!$zL$L!#pm23!#p\$4O2S8w!s:&4!sN$!$zVb!+&x+!$cG45f8f<!$z[&!s+$!#U]v!tO'3L!$yh'!s;,8r!#UjE!#A|&N!~G,f!#SU~!$y=~!$y=9!|R%xQ!$R4V!s]&!$y=eLO!$y=4L!#CT:Bf0Q3J!wY,i!$y<Z!t:%!y&0!tA%eO>Q8:eQ5]Q8;Q8@Q5ZQ2cQ2eQ!#:T,!+1L+!$5R7f0O2S8y!#DJ$!s3%z!#Q9%2Q8h!+E9-!#w;$S8{!t,+!#R2$!t0=8yQ!st,!+0f%ep+01F!#R$0!sh=3W!#F4&eO2S8|O7!#ln/9!uW@3WQ8|f:!#49'!sQ,!#lz/!sg-!#z9+3WO2S8}O!$2cN=!#QL&~O!&?>,8~O1O2!#mBG!#<B9!$j`34~!$jQ-f5Q7Y!$km0!#l[%5!s647]!$k%H!#<O~7NO2S90!#<JY90!$k4,!sv$35O2S91!$k%~!$k%,90!u%H!t{+91O!$k%;!$jfZ!s+$!$j^?24f1!#<D+!#<\15!s>%5!#<H$!$-Z,4O2O2S9!#<k'!#<Z+f5!#<Y'!$jJa3W!}#/!#<c8;!$jD~Q5_!tP-8}!$,W88!~&&93O1S94!~,,!s7%!z1$6!$,W/Q94Q96!#=<DX!#45,b!#==I!t%<!$hY~!$hYX53O3S97!}g$!#=@58]!$gf]!'aA$0f!w_$8!#<y2!{/-!{,$9!#Y^EV!zN0fe!#YX[0O?i2e2Zi!s6$eQ8{!#;-&8;!#=8$<Q8?!$$K3!+HD+!#<&3V!vo$GQ1Eg038]f0O1g039=!z_/Q1UO!$_A$c!#OV-!$V]+!#;-/P!#;-595O!$$vk!z1&!$Em7fO2!$FG+8JO3S9:O!%6Y8!$%M'6sQ!'rf$!$$}\8!$F>%8O2O4f8Q6{!s,$!sQ/8K!$$Z-f8!#QJ2!s|9!s6%!t&$7O2!%$P0!sF+5>!su1O!$%_~!$%_G!#R7$9;!#<kZ;!#<k21KO2S9<!#<k~!#<k-;!#<kN;!#4D&!tx%WO2S9=!#?k&JO2S9>O3S9?!#=7<!#__V!#l+%!tB%SO2S9@!u''!#`^_!uJ%<Q9@O3Q4lQ9?!s}4!$lL8:!%9,$!$'edi2f4__x!#IF$fi2g4__x!$bz$g!#7V3!s%5cQ24f5f7!#4A$7!$Fu$!$Ge&!sE&7f8!sE%8Q25f7Q99!#Ua27!#Ua$8!#8G'!sP$5f6O2S9AO2f7!#8c&1Uf5O!''D&9A!sc$!~g$3f=!#@R7!#@^N!$,E$f!s+$g!#@p1P!#@m32mQ!,,a'!$,U%1Q!+`{3!s>%O2O1S9B!#AI2p+01H!%$M$>!#:B,!#ASv!#8v68V!$,u%X!#W4JS!#9},b!$'d~!$'d%!#9t19:!$E'A!#7~55Q5>O4f2Q7[!#8J;5!#9:$5!$:]N!$x#:_!#B2J!~Z%>!#L_&KO2O3S9CO!%'m<!#4g[9=!#4\l53Q9=!#4\%C!s}3!$Ey$!#Lkuf5!#ZP'25!#b;$S9D!#ZY/1Uf3!~y,DQ9A!$FF$9!$F?7!#LPL3Q!~I3@!~I:@!~I'!|4-ep!,P5&K!#Lo/!$/3P1kO?Q8<!#EK$=Q8>Q5]Q2_fQO!,Sa+!s3&!,F$K37O1O8S9E!#Yk$QO3S9!'w-$IfQ!,@s&S9GQ2PO2S9HO2S9IO2Q5]g03:]S9JfQO1g03<<S9K!s2&=Wg03?2!#G4+g03@CQ9J!#F]%Q9K!s0&p+01dO3f9f8O7g03@^!s[0B7!s[C6O4Q5]!ur-9Ig03BR!s8%!ss0Ck!&PV]O<p+01`!#HZ$!%1~-1cQ24g03E@S9L!#u='g03FTS9!#qB%!%MG%!%2H%3Gh!tW^f3g03I;!xI@!''T7;!#RV&NO1S9O!#RV,!s7$!xM$!&QH<7mQ7of0Q7sQ7tQ7uQ!%#C$!$~n%!%#H'2;!#=l$S9R!$~yf!$~o%!%$O+C!t,'SQ!$|/$9O>!#;\,!$|1$!#MA$9L!#Xu+!wO4!$|IY8Q5]Q9FQ9HQ7eQ!|C&!yx&p+01\Q!%8F$!s@%8fQ!yF55f!}OJ:O1O8!%8o-Eh!s]G;O1f3Q9OQ!x;F23Q!%-R$!%-3$!%,z&!#P`/9B!#PU&O2!xi,!xMf9S!tH$y!s+$z!s+${!s+$|!s+$}!s+$~Q1cQ!%%|&!tf1!-_v'!s$/eO:!x}4!w8L<!w8$!%&Ye9GQ2P!%%k,a!%%e-25!#6U%!u#$f>f1p+01Z!%%p79G!%%p&!sM&Y!sM7!%%p'8=e!$=I%!$?E$!%%2'8D!,HV18_!&Uw7!$>?/!s='!#m?-!#WB$!,3R395!#;^+!/Fn$9TO!,,}2!s9%4Q2l!#WB,!s$%!u>$ap+01VQ88Q8qO6Q8>eO!%+G1!&Y2Vp!$zC@?eQ6XeQ5]!uC&1u!sW+!&Y78!sE+!vF,S9U!sE'm!sE+!&Y>+S9V!&Y:$!t5$9UQ9Vp+0!$CN$`!uO$6Y!ua$Q5]Q6VQ6W!vt$1Q1EQ!&]r,g03JM!&N&&fX!#KI+5<!&^,$f3fD!#8F5>!#8F&WO1S9X!#8F,!&#r$9Y!#3-&rf7!#oE,f!$GB$9Z!#H~;!#Hl/!%E?=6{!#Y~/1Q5>!#H$D!#VIV97Q4Y!$50+S9[!#FJGA!$gB37O2S9\!$eS&!%h05!tm;!t@Vp!u0$\!+Gx,!$C8O!s+$!%g<<!#Sd$98f!#GF%7n!#3F$!#S}+!#e&%]f3!#T#'3!&#M+!%TQ'!#4]%!$D13!#G`4!$6}/!#S/+6f=O1f>f:!$6v/!#RD%i2h!%~-%1!s7$hi2i!s7&!+Q;$ii2j5cstr!sF%j!#9D/9XQ!{+3!zu>!+H5-1!$%%W!$Tv,\!$@5G`!$qP1f0f@f;O!+Sf-!#J%F!uln1!#mXW!}3F!$Vh'9^!vD+9^!{+I!zr'4Q98Q2<!zN%9]!#lZ9f0Q26f?O1f@f:!$&aS!vj0O=i2k3Haw!tV$k!s+$7i2l2H!%;%$li2m2H!%9^$m!s+$!#>6$!'b,$2fEO4O4i2n3A4!uS%ni2o3A47!s3$oi2p3A4!$Wl$pi2q3A0!#nL$qi2r3A3!s3%ri2s3A2!s3%si2t3A4!|9%ti2u3A!+iI%ui2v3HFM!s3$vi2w3Hag!s3$w!#;n$i2x3Hms!s9$!',[$Li2y3Hg!%<C$yi2z3Hso!s3$z!%<PD{5Hfil!%=T${!sUE|3Hf!t7%|!sSE}3A1!s3%}!sSC!s+$x!%=z>!sL+4!sr7126!sL15!sL=i2~1e!vX$~i303MHmpB2130i311T!s1$1i323HINpB0132i334HOUT!s4$3!s~+0!um:345Hstr!y_$34!vDD353HPB!sS$5!sSE63HHD!sS$6!sSE73HPV!sS$7!sSE82HW!sR$8!sRE92HS!sR$9!sRE:3Hsp!sS$:!sS?!{-$3;3Ho!zJ$3;i3<3Ha!{-$3<!w;E=4Eout!sT$=!sTE>3E!&8p$3>!u8E?2Lh!sR$?!sRE@2L!uc%@!sREA2Lw!sR$A!v7EB2HC!sR$Bi3C3H!%K#$3Ci3D2MF!s2$D!t?EE3HAG!sS$E!sSEF3HR!z$%F!sSEG3HR!tn%G!sSC!wcEH2Z!xe%H!sRC!s+$e!sxEI2Zs!sx$I!sxHd!ugEJ2C!xV%J!sREK2C!xV%K!xVEL4HGR!s`$3Li3M2!%PK$3M!t4EN2!%PJ$3N!sREO4H!%PJ%3O!sTEP5H!%Ot&3P!sUEQ5Hlen!w6%Q!sUER3H!%Ov$3R!sSES3H!%Ov$3S!sS'!%Ov:i3T4Elb!tV%Ti3U3Eh!s3%U!yGEV3Ew!sS%V!sSEW2H!}E%W!sREX2H!#8:$!%Ue'10!u6;Y2P1!sR$Yi3Z3P12!s3$Zi3[3P1!s@%[i3\3P!#<S$3\i3]3H!u[&]i3^3HDI!s3$^i3_1X!s1$_i3`1!#::$`i3a2m!so%ai3b4reg!sc%bo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma bd_reset_eq : forall s : deflate_state,
  set_insert (set_strstart (set_block_start s 0) 0) 0 = set_insert (set_block_start (set_strstart s 0) 0) 0.
Proof. intros s. destruct s; reflexivity. Qed.

Definition bd_reset (X : deflate_state) : deflate_state :=
  if ds_lookahead X =? 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X.

Lemma bd_c : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> getr regs 18 = zw (S + 5932) -> 0 <= ds_lookahead X < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe1c)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_flush_pending) : word) M s6p_rom)
    /\ DI m1 M (bd_reset (set_slid X 0))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xe3c)) : word)
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  (* zlib 1.4 (       ): CLEAR_HASH ends with slid := 0, so the reset state is [bd_reset (set_slid X 0)], as D6U/Defl6u_4b *)
  intros regs m1 m X HDI HRG P18 Hlk. open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_lookahead C180. unfold bd_reset.
  change (ds_lookahead (set_slid X 0)) with (ds_lookahead X).
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [El|El].
  - rewrite El in C180.
    run5b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(18, EAdd (EVar 32%nat) (ELit 5932))]) 14%nat [false] [RVal (ELit 0)] NoBounds (@nil Z).
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes (wbytes (wbytes (wbytes ?M0 (zw _) _) (zw ?a1) _) (zw ?a2) _) (zw ?a3) _) _) =>
        pose proof (DI_st_slid m1 M0 X 0 HDI) as HDG;
        pose proof (DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a1 HDG ltac:(lia)) as HD1;
        pose proof (DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a2 HD1 ltac:(lia)) as HD2;
        pose proof (DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ 0 a3 HD2 ltac:(lia)) as HD3
    end.
    ex2. split; [exact Hms|]. split; [rewrite <- bd_reset_eq; exact HD3|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - pose proof (sx32_u64_nz (ds_lookahead X) ltac:(lia)) as Hsx.
    run5b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS ++ [(18, EAdd (EVar 32%nat) (ELit 5932))]) 6%nat [true] [RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_lookahead X].
    ex2. split; [exact Hms|]. split; [apply DI_st_slid; exact HDI|].
    split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma bd_d0 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> cs_avail_out (ds_strm X) = 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe3c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xd9c)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 12 = zw 0 /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Ea. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) Z32. rewrite Ea in Z32.
  run5b OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS 8%nat [true] [RVal (ELit 0)] NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma bd_d1 : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 31 -> cs_avail_out (ds_strm X) <> 0 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe3c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS R /\ getr R 10 = zw strm /\ getr R 11 = zw flush /\ getr R 12 = zw (cs_avail_out (ds_strm X)) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG Hav Ea. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_avail_out) Z32.
  pose proof (sx32_u64_nz (cs_avail_out (ds_strm X)) ltac:(lia)) as Hsx.
  run5b OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HPINS 8%nat [false] [RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [cs_avail_out (ds_strm X)].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* [comment removed for export] *)
Lemma bd_e : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> flush = 3 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xe4c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xe54)) : word) m s6p_rom)
    /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m P2 P11 Hf3. open_min. rewrite Hf3 in P11.
  run5b [(2, EVar 33%nat); (11, ELit 3)] 4%nat [false] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
Lemma x34_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_5bp.FXG.Walk.HREGS regs -> getr regs 12 = zw 0 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xd9c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_last_flush X (-1))
    /\ getr R 2 = zw SP /\ getr R 12 = zw 0
    /\ (forall r : reg, reg_in r [10]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P12. open_di HDI. open_hregs HRG.
  run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, ELit 0)] 4%nat NoDirs NoReads NoBounds (@nil Z).
  di_fwd HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end) [KLastFlush].
  ex2. split; [exact Hms|]. split; [the_DI|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

End Walk.
End FXG.
